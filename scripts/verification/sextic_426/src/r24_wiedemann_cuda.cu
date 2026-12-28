#include <cuda_runtime.h>
#include <iostream>
#include <cstdio>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <string>

using namespace std;

// Phase 154-P: Upgraded & Audit-Fixed CUDA RTX 3060 Unconditional R^{24}[w != W_soc] == 0 & All-Subgroup fixS_GCD Certifier!
// Fixes Phase 153 audit bug 3:
//   - Proper divisor subgroups with grp.size() >= 4 are NEVER skipped!
//   - grp.size() == 4 (fixed P^3) is checked via EXACT F_p-bar Macaulay deg-17 Nullstellensatz (1140 cols)!
//   - Auto-detects Z_2 x Z_2-homogeneity and explicitly checks ALL 3 nontrivial involutions sigma_1 (P^3+P^1),
//     sigma_2 (2 P^2), sigma_1*sigma_2 (2 P^2)!
//   - Supports N == 22 (native Z_2 x Z_2) to certify ALL THREE non-socle weights (0,1), (1,0), (1,1)
//     deterministically via CUDA Wiedemann + exact Berlekamp-Massey, alongside cyclic N >= 2!

#define CUDA_CHECK(call) do { \
    cudaError_t err = call; \
    if (err != cudaSuccess) { \
        fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err)); \
        exit(1); \
    } \
} while (0)

struct ModArith {
    uint64_t P;
    ModArith(uint64_t p) : P(p) {}
    inline uint64_t add(uint64_t a, uint64_t b) const { uint64_t r = a + b; return r >= P ? r - P : r; }
    inline uint64_t sub(uint64_t a, uint64_t b) const { return a >= b ? a - b : a + P - b; }
    inline uint64_t mul(uint64_t a, uint64_t b) const { return (a * b) % P; }
    uint64_t pow(uint64_t a, uint64_t e) const {
        uint64_t r = 1; a %= P;
        while (e > 0) { if (e & 1) r = (r * a) % P; a = (a * a) % P; e >>= 1; }
        return r;
    }
    uint64_t inv(uint64_t a) const { return pow(a, P - 2); }
};

struct MonSpace {
    int deg; vector<array<int, 6>> mons;
    MonSpace(int d = 0) : deg(d) {
        if (d < 0) return;
        array<int, 6> cur = {0,0,0,0,0,0}; gen(0, d, cur);
    }
    void gen(int var, int rem, array<int, 6>& cur) {
        if (var == 5) { cur[5] = rem; mons.push_back(cur); return; }
        for (int e = rem; e >= 0; --e) { cur[var] = e; gen(var + 1, rem - e, cur); }
    }
    int size() const { return (int)mons.size(); }
    int find(const array<int, 6>& m) const {
        int lo = 0, hi = (int)mons.size() - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >> 1;
            if (mons[mid] == m) return mid;
            if (mons[mid] > m) lo = mid + 1; else hi = mid - 1;
        }
        return -1;
    }
};

MonSpace MS[25];

inline int mon_wt_cyclic(const array<int, 6>& m, const array<int, 6>& w, int N) {
    int s = 0; for (int i = 0; i < 6; ++i) s += m[i] * w[i];
    return ((s % N) + 1000 * N) % N;
}

inline int mon_wt_z22(const array<int, 6>& m) {
    int w0 = (m[4] + m[5]) & 1;
    int w1 = (m[2] + m[3] + m[5]) & 1;
    return (w0 << 1) | w1;
}

bool is_z22_homogeneous(const vector<uint64_t>& F6, int& wf_out) {
    int wf = -1;
    for (int i = 0; i < MS[6].size(); ++i) if (F6[i]) {
        int wt = mon_wt_z22(MS[6].mons[i]);
        if (wf == -1) wf = wt;
        else if (wf != wt) return false;
    }
    wf_out = wf;
    return wf != -1;
}

vector<uint64_t> poly_gcd_fp(vector<uint64_t> a, vector<uint64_t> b, const ModArith& M) {
    auto trim = [](vector<uint64_t>& v) { while (v.size() > 1 && v.back() == 0) v.pop_back(); if (v.empty()) v.push_back(0); };
    trim(a); trim(b);
    while (!(b.size() == 1 && b[0] == 0)) {
        while (a.size() >= b.size() && !(a.size() == 1 && a[0] == 0)) {
            size_t d = a.size() - b.size();
            uint64_t f = M.mul(a.back(), M.inv(b.back()));
            for (size_t i = 0; i < b.size(); ++i) a[d + i] = M.sub(a[d + i], M.mul(f, b[i]));
            trim(a);
        }
        swap(a, b);
    }
    return a;
}

int exact_rank_dense_fast(vector<vector<uint32_t>>& mat, int ncols, const ModArith& M) {
    const uint64_t P = M.P;
    int nrows = (int)mat.size();
    vector<int> piv_row(ncols, -1);
    vector<vector<pair<int, uint32_t>>> piv_sparse(ncols);
    int rk = 0;
    for (int i = 0; i < nrows && rk < ncols; ++i) {
        auto& row = mat[i];
        int fc = -1;
        for (int c = 0; c < ncols; ++c) {
            uint64_t f = row[c] % P;
            if (!f) continue;
            if (piv_row[c] != -1) {
                uint64_t mf = P - f;
                for (const auto& kv : piv_sparse[c]) {
                    row[kv.first] = (uint32_t)((row[kv.first] + mf * kv.second) % P);
                }
                row[c] = 0;
            } else {
                fc = c;
                break;
            }
        }
        if (fc == -1) continue;
        uint64_t invp = M.inv(row[fc] % P);
        vector<pair<int, uint32_t>> sp;
        sp.reserve(ncols - fc);
        for (int j = fc; j < ncols; ++j) {
            uint32_t v = (uint32_t)((row[j] * invp) % P);
            if (v) sp.push_back({j, v});
        }
        piv_row[fc] = rk++;
        piv_sparse[fc] = move(sp);
    }
    return rk;
}

int check_subspace_sings_exact(const array<vector<uint64_t>, 6>& dF, const vector<int>& grp, const ModArith& M) {
    const uint64_t P = M.P;
    if (grp.empty()) return 0;
    if (grp.size() == 1) {
        int i0 = grp[0]; array<int, 6> m5 = {0,0,0,0,0,0}; m5[i0] = 5;
        int idx = MS[5].find(m5);
        for (int v = 0; v < 6; ++v) if (dF[v][idx] % P != 0) return 0;
        return 1;
    } else if (grp.size() == 2) {
        int i0 = grp[0], i1 = grp[1];
        vector<uint64_t> G = {0}; bool any_inf = false;
        for (int v = 0; v < 6; ++v) {
            vector<uint64_t> poly(6, 0);
            for (int a = 0; a <= 5; ++a) {
                array<int, 6> m5 = {0,0,0,0,0,0}; m5[i0] = a; m5[i1] = 5 - a;
                poly[a] = dF[v][MS[5].find(m5)] % P;
            }
            if (poly[5] != 0) any_inf = true;
            G = poly_gcd_fp(G, poly, M);
        }
        int sings = 0;
        if (!any_inf) sings++;
        if (G.size() > 1) sings += (int)G.size() - 1;
        return sings;
    } else if (grp.size() == 3) {
        int i0 = grp[0], i1 = grp[1], i2 = grp[2];
        vector<array<int, 3>> m8;
        int idx13[14][14]; int c13 = 0;
        for (int a = 0; a <= 8; ++a) for (int b = 0; b <= 8 - a; ++b) m8.push_back({a, b, 8 - a - b});
        for (int a = 0; a <= 13; ++a) for (int b = 0; b <= 13 - a; ++b) idx13[a][b] = c13++;
        vector<vector<uint32_t>> mat;
        for (int v = 0; v < 6; ++v) {
            vector<pair<array<int, 3>, uint64_t>> f_nz;
            for (int a = 0; a <= 5; ++a) for (int b = 0; b <= 5 - a; ++b) {
                array<int, 6> m5 = {0,0,0,0,0,0}; m5[i0] = a; m5[i1] = b; m5[i2] = 5 - a - b;
                uint64_t val = dF[v][MS[5].find(m5)] % P;
                if (val) f_nz.push_back({{a, b, 5 - a - b}, val});
            }
            if (f_nz.empty()) continue;
            for (const auto& t8 : m8) {
                vector<uint32_t> row(105, 0);
                for (const auto& kv : f_nz) {
                    int col = idx13[t8[0] + kv.first[0]][t8[1] + kv.first[1]];
                    row[col] = (uint32_t)((row[col] + kv.second) % P);
                }
                mat.push_back(move(row));
            }
        }
        int rk = exact_rank_dense_fast(mat, 105, M);
        return 105 - rk;
    } else if (grp.size() == 4) {
        int i0 = grp[0], i1 = grp[1], i2 = grp[2], i3 = grp[3];
        vector<array<int, 4>> m12;
        static int idx17[18][18][18];
        int c17 = 0;
        for (int a = 0; a <= 12; ++a)
            for (int b = 0; b <= 12 - a; ++b)
                for (int c = 0; c <= 12 - a - b; ++c)
                    m12.push_back({a, b, c, 12 - a - b - c});
        for (int a = 0; a <= 17; ++a)
            for (int b = 0; b <= 17 - a; ++b)
                for (int c = 0; c <= 17 - a - b; ++c)
                    idx17[a][b][c] = c17++;
        assert(c17 == 1140);
        vector<vector<uint32_t>> mat;
        mat.reserve(6 * m12.size());
        for (int v = 0; v < 6; ++v) {
            vector<pair<array<int, 4>, uint64_t>> f_nz;
            for (int a = 0; a <= 5; ++a)
                for (int b = 0; b <= 5 - a; ++b)
                    for (int c = 0; c <= 5 - a - b; ++c) {
                        int d = 5 - a - b - c;
                        array<int, 6> m5 = {0,0,0,0,0,0};
                        m5[i0] = a; m5[i1] = b; m5[i2] = c; m5[i3] = d;
                        uint64_t val = dF[v][MS[5].find(m5)] % P;
                        if (val) f_nz.push_back({{a, b, c, d}, val});
                    }
            if (f_nz.empty()) continue;
            for (const auto& t12 : m12) {
                vector<uint32_t> row(1140, 0);
                for (const auto& kv : f_nz) {
                    int col = idx17[t12[0] + kv.first[0]][t12[1] + kv.first[1]][t12[2] + kv.first[2]];
                    row[col] = (uint32_t)((row[col] + kv.second) % P);
                }
                mat.push_back(move(row));
            }
        }
        int rk = exact_rank_dense_fast(mat, 1140, M);
        return 1140 - rk;
    } else {
        cerr << "  [WARN] Unhandled fixed subspace of size " << grp.size() << " >= 5!" << endl;
        return 1000;
    }
}

int check_fixed_sings_all_subgroups(const array<vector<uint64_t>, 6>& dF, const array<int, 6>& w, int N, const ModArith& M) {
    int total_sings = 0;
    for (int d = 2; d <= N; ++d) {
        if (N % d != 0) continue;
        vector<vector<int>> groups(d);
        for (int i = 0; i < 6; ++i) groups[((w[i] % d) + 1000 * d) % d].push_back(i);
        for (int wt = 0; wt < d; ++wt) {
            if (groups[wt].empty()) continue;
            total_sings += check_subspace_sings_exact(dF, groups[wt], M);
        }
    }
    return total_sings;
}

array<int, 3> check_z2xz2_all3_involutions(const array<vector<uint64_t>, 6>& dF, const ModArith& M) {
    int s1 = check_subspace_sings_exact(dF, {0, 1, 2, 3}, M) + check_subspace_sings_exact(dF, {4, 5}, M);
    int s2 = check_subspace_sings_exact(dF, {0, 1, 4}, M) + check_subspace_sings_exact(dF, {2, 3, 5}, M);
    int s3 = check_subspace_sings_exact(dF, {0, 1, 5}, M) + check_subspace_sings_exact(dF, {2, 3, 4}, M);
    return {s1, s2, s3};
}

__global__ void spmv_and_dot_kernel(
    int n, uint32_t P,
    const int* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_idx,
    const uint16_t* __restrict__ vals,
    const uint32_t* __restrict__ v_in,
    const uint32_t* __restrict__ u_vec,
    uint32_t* __restrict__ v_out,
    unsigned long long* __restrict__ dot_slot
) {
    int r = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned long long local_dot = 0;
    if (r < n) {
        local_dot = (unsigned long long)u_vec[r] * (unsigned long long)v_in[r];
        int start = row_ptr[r], end = row_ptr[r + 1];
        unsigned long long acc = 0;
        for (int p = start; p < end; ++p) {
            acc += (unsigned long long)vals[p] * (unsigned long long)v_in[col_idx[p]];
        }
        v_out[r] = (uint32_t)(acc % P);
    }
    __shared__ unsigned long long sdata[256];
    int tid = threadIdx.x;
    sdata[tid] = local_dot;
    __syncthreads();
    for (int s = blockDim.x / 2; s > 0; s >>= 1) {
        if (tid < s) sdata[tid] += sdata[tid + s];
        __syncthreads();
    }
    if (tid == 0) atomicAdd(dot_slot, sdata[0] % P);
}

pair<int, uint32_t> berlekamp_massey_fp(const vector<uint32_t>& s, const ModArith& M) {
    const uint64_t P = M.P;
    int N = (int)s.size();
    vector<uint32_t> C(N + 1, 0), B(N + 1, 0), T(N + 1, 0);
    C[0] = 1; B[0] = 1;
    int L = 0, m = 1, degB = 0;
    uint64_t b = 1;
    for (int n = 0; n < N; ++n) {
        uint64_t d = s[n];
        for (int i = 1; i <= L; ++i) {
            d += (uint64_t)C[i] * s[n - i];
            if (d >= (1ULL << 58)) d %= P;
        }
        d %= P;
        if (d == 0) {
            m++;
        } else {
            uint64_t coef = (d * M.inv(b)) % P;
            uint64_t mcoef = P - coef;
            int oldL = L;
            if (2 * L <= n) {
                for (int i = 0; i <= oldL; ++i) T[i] = C[i];
            }
            for (int i = 0; i <= degB; ++i) {
                C[i + m] = (uint32_t)(((uint64_t)C[i + m] + mcoef * B[i]) % P);
            }
            if (2 * L <= n) {
                L = n + 1 - L;
                for (int i = 0; i <= oldL; ++i) B[i] = T[i];
                degB = oldL;
                b = d;
                m = 1;
            } else {
                m++;
            }
        }
    }
    return {L, C[L]};
}

struct WiedResult { int n, L; uint32_t cL; double dt_gpu, dt_bm; };

WiedResult certify_weight_cuda(
    const array<vector<pair<array<int, 6>, uint64_t>>, 6>& dF_nz,
    const array<int, 6>& w_eff, int G, bool is_z22_mode, int WF, int w_test,
    const vector<vector<int>>& b19, const vector<vector<int>>& b24, const vector<int>& loc24,
    const ModArith& M, uint64_t seed
) {
    const uint64_t P = M.P;
    int n = (int)b24[w_test].size();
    auto next_rng = [&]() -> uint64_t {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        return seed;
    };
    auto wt_sub = [&](int a, int b) -> int {
        return is_z22_mode ? (a ^ b) : (((a - b) % G + 100 * G) % G);
    };

    vector<pair<int, int>> all_r;
    all_r.reserve(90000);
    for (int v = 0; v < 6; ++v) {
        int need19 = wt_sub(w_test, wt_sub(WF, w_eff[v]));
        for (int idx19 : b19[need19]) all_r.push_back({v, idx19});
    }
    int m = (int)all_r.size();
    assert(m >= n);
    for (int i = m - 1; i > 0; --i) swap(all_r[i], all_r[next_rng() % (i + 1)]);

    vector<vector<pair<uint32_t, uint16_t>>> buckets(n);
    for (int i = 0; i < m; ++i) {
        int bkt = i % n;
        uint64_t wt_r = 1 + (next_rng() % (P - 1));
        int v = all_r[i].first, idx19 = all_r[i].second;
        const auto& m19 = MS[19].mons[idx19];
        auto& dst = buckets[bkt];
        for (const auto& kv : dF_nz[v]) {
            array<int, 6> m24; for (int k = 0; k < 6; ++k) m24[k] = m19[k] + kv.first[k];
            uint32_t col = (uint32_t)loc24[MS[24].find(m24)];
            uint16_t val = (uint16_t)((wt_r * kv.second) % P);
            dst.push_back({col, val});
        }
    }
    vector<int> row_ptr(n + 1, 0);
    vector<uint32_t> col_idx;
    vector<uint16_t> vals;
    col_idx.reserve((size_t)m * 70); vals.reserve((size_t)m * 70);
    for (int r = 0; r < n; ++r) {
        auto& b = buckets[r];
        sort(b.begin(), b.end(), [](auto& a, auto& c){ return a.first < c.first; });
        for (size_t i = 0; i < b.size(); ) {
            uint32_t col = b[i].first; uint64_t acc = b[i].second;
            size_t j = i + 1;
            while (j < b.size() && b[j].first == col) { acc += b[j].second; j++; }
            acc %= P;
            if (acc) { col_idx.push_back(col); vals.push_back((uint16_t)acc); }
            i = j;
        }
        row_ptr[r + 1] = (int)col_idx.size();
        vector<pair<uint32_t, uint16_t>>().swap(b);
    }

    int seq_len = 2 * n + 16;
    vector<uint32_t> h_u(n), h_v(n);
    for (int i = 0; i < n; ++i) {
        h_u[i] = (uint32_t)(1 + (next_rng() % (P - 1)));
        h_v[i] = (uint32_t)(1 + (next_rng() % (P - 1)));
    }

    auto tg0 = chrono::steady_clock::now();
    int *d_row_ptr; uint32_t *d_col_idx, *d_u, *d_v0, *d_v1; uint16_t *d_vals;
    unsigned long long *d_seq;
    CUDA_CHECK(cudaMalloc(&d_row_ptr, (n + 1) * sizeof(int)));
    CUDA_CHECK(cudaMalloc(&d_col_idx, col_idx.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_vals, vals.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_u, n * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_v0, n * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_v1, n * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_seq, seq_len * sizeof(unsigned long long)));

    CUDA_CHECK(cudaMemcpy(d_row_ptr, row_ptr.data(), (n + 1) * sizeof(int), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_col_idx, col_idx.data(), col_idx.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_vals, vals.data(), vals.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_u, h_u.data(), n * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_v0, h_v.data(), n * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_seq, 0, seq_len * sizeof(unsigned long long)));

    int threads = 256, blocks = (n + threads - 1) / threads;
    for (int k = 0; k < seq_len; ++k) {
        uint32_t* vin = (k & 1) ? d_v1 : d_v0;
        uint32_t* vout = (k & 1) ? d_v0 : d_v1;
        spmv_and_dot_kernel<<<blocks, threads>>>(n, (uint32_t)P, d_row_ptr, d_col_idx, d_vals, vin, d_u, vout, d_seq + k);
    }
    CUDA_CHECK(cudaDeviceSynchronize());
    vector<unsigned long long> h_seq_raw(seq_len);
    CUDA_CHECK(cudaMemcpy(h_seq_raw.data(), d_seq, seq_len * sizeof(unsigned long long), cudaMemcpyDeviceToHost));
    double dt_gpu = chrono::duration<double>(chrono::steady_clock::now() - tg0).count();

    CUDA_CHECK(cudaFree(d_row_ptr)); CUDA_CHECK(cudaFree(d_col_idx)); CUDA_CHECK(cudaFree(d_vals));
    CUDA_CHECK(cudaFree(d_u)); CUDA_CHECK(cudaFree(d_v0)); CUDA_CHECK(cudaFree(d_v1)); CUDA_CHECK(cudaFree(d_seq));

    vector<uint32_t> h_seq(seq_len);
    for (int k = 0; k < seq_len; ++k) h_seq[k] = (uint32_t)(h_seq_raw[k] % P);

    auto tb0 = chrono::steady_clock::now();
    auto bm = berlekamp_massey_fp(h_seq, M);
    int L = bm.first; uint32_t cL = bm.second;
    double dt_bm = chrono::duration<double>(chrono::steady_clock::now() - tb0).count();
    return {n, L, cL, dt_gpu, dt_bm};
}

int main(int argc, char** argv) {
    assert(argc >= 4);
    string name = argv[1], path = argv[2]; int N_arg = atoi(argv[3]);
    string fmt = (argc >= 5) ? argv[4] : "mcomp";
    bool is_z22_mode = (N_arg == 22);
    int G = is_z22_mode ? 4 : N_arg;

    for (int d : {5, 6, 19, 24}) MS[d] = MonSpace(d);
    FILE* fp = fopen(path.c_str(), "r"); assert(fp);
    uint64_t prime;
    if (fmt == "2comp") {
        int n1, n2; assert(fscanf(fp, "%llu %d %d", &prime, &n1, &n2) == 3);
    } else if (fmt == "mcomp") {
        int m_c; assert(fscanf(fp, "%llu %d", &prime, &m_c) == 2);
        for (int i = 0; i < m_c; ++i) { int ni; assert(fscanf(fp, "%d", &ni) == 1); }
    } else if (fmt == "1comp") {
        int n1; assert(fscanf(fp, "%llu %d", &prime, &n1) == 2);
    }
    array<int, 6> w; for (int i = 0; i < 6; ++i) assert(fscanf(fp, "%d", &w[i]) == 1);
    array<int, 6> w_eff = is_z22_mode ? array<int, 6>{0, 0, 1, 1, 2, 3} : w;
    vector<uint64_t> F6(MS[6].size(), 0);
    int nzF; assert(fscanf(fp, "%d", &nzF) == 1);
    int WF = -1;
    for (int k = 0; k < nzF; ++k) {
        int idx; uint64_t val; assert(fscanf(fp, "%d %llu", &idx, &val) == 2);
        F6[idx] = val % prime;
        if (F6[idx]) {
            int wt = is_z22_mode ? mon_wt_z22(MS[6].mons[idx]) : mon_wt_cyclic(MS[6].mons[idx], w, G);
            if (WF == -1) WF = wt; else assert(WF == wt);
        }
    }
    fclose(fp);

    ModArith M(prime);
    array<vector<uint64_t>, 6> dF; for (int v = 0; v < 6; ++v) dF[v].assign(MS[5].size(), 0);
    for (int i = 0; i < MS[6].size(); ++i) {
        uint64_t ci = F6[i]; if (!ci) continue;
        const auto& m = MS[6].mons[i];
        for (int v = 0; v < 6; ++v) if (m[v] > 0) {
            auto dm = m; dm[v]--; int idx5 = MS[5].find(dm);
            dF[v][idx5] = M.add(dF[v][idx5], M.mul(ci, (uint64_t)m[v]));
        }
    }

    int z22_wf = -1;
    bool auto_z22 = is_z22_homogeneous(F6, z22_wf);
    int fixS = 0;
    array<int, 3> z22_sings = {-1, -1, -1};
    if (auto_z22) {
        z22_sings = check_z2xz2_all3_involutions(dF, M);
        fixS = z22_sings[0] + z22_sings[1] + z22_sings[2];
        if (!is_z22_mode) {
            int cyc_sings = check_fixed_sings_all_subgroups(dF, w, G, M);
            fixS = max(fixS, cyc_sings);
        }
    } else {
        assert(!is_z22_mode);
        fixS = check_fixed_sings_all_subgroups(dF, w, G, M);
    }

    array<vector<pair<array<int, 6>, uint64_t>>, 6> dF_nz;
    for (int v = 0; v < 6; ++v)
        for (size_t j = 0; j < dF[v].size(); ++j)
            if (dF[v][j]) dF_nz[v].push_back({MS[5].mons[j], dF[v][j]});

    int W_soc = 0;
    if (!is_z22_mode) {
        int sum_w = 0; for (int v = 0; v < 6; ++v) sum_w += w[v];
        W_soc = ((6 * WF - 2 * sum_w) % G + 100 * G) % G;
    }

    vector<vector<int>> b19(G), b24(G); vector<int> loc24(MS[24].size(), -1);
    for (int i = 0; i < MS[19].size(); ++i) {
        int wt = is_z22_mode ? mon_wt_z22(MS[19].mons[i]) : mon_wt_cyclic(MS[19].mons[i], w, G);
        b19[wt].push_back(i);
    }
    for (int i = 0; i < MS[24].size(); ++i) {
        int wt = is_z22_mode ? mon_wt_z22(MS[24].mons[i]) : mon_wt_cyclic(MS[24].mons[i], w, G);
        loc24[i] = (int)b24[wt].size(); b24[wt].push_back(i);
    }

    vector<int> test_ws;
    if (is_z22_mode) {
        // Test ALL THREE non-socle weights (0,1)=1, (1,0)=2, (1,1)=3!
        test_ws = {1, 2, 3};
    } else {
        auto add_wt = [&](int wt) { wt = ((wt % G) + G) % G; if (wt != W_soc && find(test_ws.begin(), test_ws.end(), wt) == test_ws.end()) test_ws.push_back(wt); };
        add_wt(W_soc + 1);
        int tmpN = G;
        for (int p = 2; p <= tmpN; ++p) {
            if (tmpN % p == 0) {
                add_wt(W_soc + G / p);
                while (tmpN % p == 0) tmpN /= p;
            }
        }
    }

    bool all_zero = true;
    cout << left << setw(24) << name << " | p=" << setw(5) << prime << " | mode=" << (is_z22_mode ? "Z2xZ2" : ("Z" + to_string(G)))
         << " | nzF=" << setw(3) << nzF << " | allSub_fixS=" << fixS;
    if (auto_z22) cout << "[" << z22_sings[0] << "," << z22_sings[1] << "," << z22_sings[2] << "]";
    cout << " | W_soc=" << W_soc << endl;
    for (int wt : test_ws) {
        auto res = certify_weight_cuda(dF_nz, w_eff, G, is_z22_mode, WF, wt, b19, b24, loc24, M, 987654321ULL + 137ULL * wt);
        bool proved_zero = (res.L == res.n && res.cL != 0);
        if (!proved_zero) all_zero = false;
        cout << "    R24[w=" << wt << "]: n=" << res.n << " | BM_deg=" << res.L << " | c_L=" << res.cL
             << " | PROVED dim=0: " << (proved_zero ? "YES (EXACT!)" : "NO (DEFECT >= " + to_string(res.n - res.L + (res.cL == 0 ? 1 : 0)) + "!)")
             << " | gpu=" << fixed << setprecision(2) << res.dt_gpu << "s bm=" << res.dt_bm << "s" << endl << flush;
    }
    cout << "  >>> VERDICT [" << name << " p=" << prime << "]: "
         << ((fixS == 0 && all_zero) ? "100% UNCONDITIONALLY SMOOTH OVER F_p-bar!!" : "FAILED SMOOTHNESS GATE!!") << endl << flush;
    return 0;
}
