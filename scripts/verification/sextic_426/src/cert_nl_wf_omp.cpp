#include <iostream>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <array>
#include <algorithm>
#include <cassert>
#include <iomanip>
#include <chrono>
#include <cmath>
#include <cstring>
#include <set>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

// Audited Multi-Component Two-Prime Noether-Lefschetz Certifier (c_NL, ker_wt, Ob_2)
// Incorporates all three independent audit fixes:
//   1. Dynamic `coeffs` vector supporting arbitrary m_comp (including m >= 9).
//   2. Exhaustive Ob_2 over ALL symmetric pairs when ker <= 14 + strict deduplication & disjointness of ver_pairs when ker > 14.
//   3. Exact F_p-bar Nullstellensatz on fixed P^3 (grp.size() == 4, deg 17, 1140 cols) for ALL divisor subgroups d | N,
//      never skipping grp.size() >= 4 on proper subgroups, PLUS automatic full check of ALL 3 nontrivial involutions
//      sigma_1, sigma_2, sigma_1*sigma_2 whenever F is Z_2 x Z_2-homogeneous!
// Also supports N == 22 for native Z_2 x Z_2 (4-block XOR grading) alongside standard cyclic N >= 2!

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
    int deg;
    vector<array<int, 6>> mons;
    MonSpace(int d = 0) : deg(d) {
        if (d < 0) return;
        array<int, 6> cur = {0,0,0,0,0,0};
        gen(0, d, cur);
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
            if (mons[mid] > m) lo = mid + 1;
            else hi = mid - 1;
        }
        return -1;
    }
};

MonSpace MS[25];
void init_mon_spaces() { for (int d : {5, 6, 7, 12, 13, 18, 19, 24}) MS[d] = MonSpace(d); }

struct Poly { int deg; vector<uint64_t> c; Poly(int d = 0) : deg(d), c(d >= 0 ? MS[d].size() : 0, 0) {} };

array<Poly, 6> jacobian_F6(const Poly& F, const ModArith& M) {
    array<Poly, 6> dF;
    for (int v = 0; v < 6; ++v) dF[v] = Poly(5);
    for (int i = 0; i < MS[6].size(); ++i) {
        uint64_t ci = F.c[i]; if (!ci) continue;
        const auto& m = MS[6].mons[i];
        for (int v = 0; v < 6; ++v) if (m[v] > 0) {
            auto dm = m; dm[v]--;
            int idx5 = MS[5].find(dm);
            dF[v].c[idx5] = M.add(dF[v].c[idx5], M.mul(ci, (uint64_t)m[v]));
        }
    }
    return dF;
}

struct QuotientBlock {
    int ncols, rk, dim_free;
    vector<int> free_cols;
    vector<uint32_t> red_mat;
    bool has_lift = false;
    vector<int> pos_to_col;
    vector<int> orig_row;
    vector<uint32_t> diag_inv;
    vector<vector<uint16_t>> U_rows;
    vector<vector<uint16_t>> L_cols;
};

QuotientBlock compute_quotient_omp(vector<vector<uint32_t>>& mat, int ncols, const ModArith& M, bool save_lift = false) {
    int nrows = (int)mat.size(); const uint64_t P = M.P;
    assert(P < 65536);
    const double dP = (double)P, invP = 1.0 / dP;
    auto mod_exact = [&](double x) -> uint32_t {
        int64_t r = (int64_t)(x - floor(x * invP) * dP);
        if (r < 0) r += (int64_t)P;
        if (r >= (int64_t)P) r -= (int64_t)P;
        return (uint32_t)r;
    };
    vector<int> col_to_pos(ncols), pos_to_col(ncols);
    for (int i = 0; i < ncols; ++i) col_to_pos[i] = pos_to_col[i] = i;
    const int PB = 64, BS = 64;
    struct PivBlock { int start_pos, n; vector<uint16_t> U_tri, U_tail; };
    vector<PivBlock> blocks;
    vector<vector<uint16_t>> cur_pivs;
    vector<int> orig_row;
    vector<uint32_t> diag_inv;
    vector<vector<uint16_t>> L_rows;
    int cur_start = 0, rk = 0;

    auto swap_pos = [&](int p1, int p2) {
        if (p1 == p2) return;
        int c1 = pos_to_col[p1], c2 = pos_to_col[p2];
        pos_to_col[p1] = c2; pos_to_col[p2] = c1; col_to_pos[c1] = p2; col_to_pos[c2] = p1;
        for (auto& blk : blocks) {
            int off = blk.start_pos + blk.n, w = ncols - off;
            int j1 = p1 - off, j2 = p2 - off;
            for (int r = 0; r < blk.n; ++r) swap(blk.U_tail[(size_t)r * w + j1], blk.U_tail[(size_t)r * w + j2]);
        }
        for (auto& pv : cur_pivs) swap(pv[p1], pv[p2]);
    };
    auto flush_cur_pivs = [&]() {
        if (cur_pivs.empty()) return;
        int n = (int)cur_pivs.size(), off = cur_start + n, w = ncols - off;
        PivBlock blk{cur_start, n, vector<uint16_t>(n * n, 0), vector<uint16_t>((size_t)n * w, 0)};
        for (int r = 0; r < n; ++r) {
            for (int c = r; c < n; ++c) blk.U_tri[r * n + c] = cur_pivs[r][cur_start + c];
            for (int j = 0; j < w; ++j) blk.U_tail[(size_t)r * w + j] = cur_pivs[r][off + j];
        }
        blocks.push_back(move(blk)); cur_pivs.clear(); cur_start = off;
    };

    vector<double> batch((size_t)BS * ncols), Lbuf((size_t)BS * (PB + BS));
    vector<vector<uint16_t>> batch_L;
    for (int r0 = 0; r0 < nrows && rk < ncols; r0 += BS) {
        int nb = min(BS, nrows - r0);
        for (int i = 0; i < nb; ++i) {
            double* bi = &batch[(size_t)i * ncols];
            const uint32_t* src = mat[r0 + i].data();
            for (int c = 0; c < ncols; ++c) bi[col_to_pos[c]] = (double)src[c];
        }
        if (save_lift) {
            batch_L.assign(nb, {});
            for (int i = 0; i < nb; ++i) batch_L[i].reserve(rk + nb);
        }
        for (size_t bidx = 0; bidx < blocks.size(); ++bidx) {
            const auto& blk = blocks[bidx];
            int sp = blk.start_pos, n = blk.n, off = sp + n, w = ncols - off;
            bool do_mod = (((bidx + 1) & 3) == 0) || (bidx + 1 == blocks.size());
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nb; ++i) {
                double* bi = &batch[(size_t)i * ncols]; double* Li = &Lbuf[(size_t)i * (PB + BS)];
                for (int k = 0; k < n; ++k) {
                    uint32_t f = mod_exact(bi[sp + k]); Li[k] = (double)f; bi[sp + k] = 0.0;
                    if (f) { const uint16_t* ut = &blk.U_tri[k * n]; for (int c = k + 1; c < n; ++c) bi[sp + c] -= (double)f * (double)ut[c]; }
                }
                if (save_lift) {
                    auto& bl = batch_L[i];
                    for (int k = 0; k < n; ++k) bl.push_back((uint16_t)Li[k]);
                }
                if (w > 0) {
                    double* bo = bi + off;
                    int k = 0;
                    for (; k + 3 < n; k += 4) {
                        double l0=Li[k], l1=Li[k+1], l2=Li[k+2], l3=Li[k+3];
                        if (l0||l1||l2||l3) {
                            const uint16_t *u0=&blk.U_tail[(size_t)k*w], *u1=&blk.U_tail[(size_t)(k+1)*w],
                                           *u2=&blk.U_tail[(size_t)(k+2)*w], *u3=&blk.U_tail[(size_t)(k+3)*w];
                            for (int j = 0; j < w; ++j) bo[j] -= l0*u0[j]+l1*u1[j]+l2*u2[j]+l3*u3[j];
                        }
                    }
                    for (; k < n; ++k) { double lk = Li[k]; if (!lk) continue; const uint16_t* uk = &blk.U_tail[(size_t)k*w]; for (int j=0;j<w;++j) bo[j] -= lk*uk[j]; }
                    if (do_mod) for (int j = 0; j < w; ++j) bo[j] = (double)mod_exact(bo[j]);
                }
            }
        }
        for (int i = 0; i < nb && rk < ncols; ++i) {
            double* bi = &batch[(size_t)i * ncols];
            for (size_t k = 0; k < cur_pivs.size(); ++k) {
                int pp = cur_start + (int)k; uint32_t f = mod_exact(bi[pp]); bi[pp] = 0.0;
                if (save_lift) batch_L[i].push_back((uint16_t)f);
                if (!f) continue;
                const uint16_t* pv = cur_pivs[k].data();
                for (int j = pp + 1; j < ncols; ++j) if (pv[j]) bi[j] -= (double)f * (double)pv[j];
            }
            int p = -1;
            for (int j = rk; j < ncols; ++j) { uint32_t v = mod_exact(bi[j]); bi[j] = (double)v; if (v && p == -1) p = j; }
            if (p == -1) continue;
            if (p != rk) { swap_pos(rk, p); for (int ii = i; ii < nb; ++ii) swap(batch[(size_t)ii*ncols + rk], batch[(size_t)ii*ncols + p]); }
            uint64_t invp = M.inv((uint64_t)bi[rk]);
            vector<uint16_t> new_pv(ncols, 0); new_pv[rk] = 1;
            for (int j = rk + 1; j < ncols; ++j) new_pv[j] = (uint16_t)(((uint64_t)bi[j] * invp) % P);
            orig_row.push_back(r0 + i);
            diag_inv.push_back((uint32_t)invp);
            if (save_lift) L_rows.push_back(move(batch_L[i]));
            cur_pivs.push_back(move(new_pv)); rk++;
        }
        if ((int)cur_pivs.size() >= PB) flush_cur_pivs();
    }
    flush_cur_pivs();

    QuotientBlock qb; qb.ncols = ncols; qb.rk = rk; qb.dim_free = ncols - rk;
    qb.free_cols.resize(qb.dim_free);
    for (int fc = 0; fc < qb.dim_free; ++fc) qb.free_cols[fc] = pos_to_col[rk + fc];

    vector<uint32_t> red_pos((size_t)ncols * qb.dim_free, 0);
    for (int fc = 0; fc < qb.dim_free; ++fc) red_pos[(size_t)(rk + fc) * qb.dim_free + fc] = 1;
    for (int bi = (int)blocks.size() - 1; bi >= 0; --bi) {
        const auto& blk = blocks[bi];
        int sp = blk.start_pos, n = blk.n, off = sp + n, w = ncols - off;
        for (int r = n - 1; r >= 0; --r) {
            int pos_i = sp + r;
            uint32_t* dst = &red_pos[(size_t)pos_i * qb.dim_free];
            vector<uint64_t> acc(qb.dim_free, 0);
            const uint16_t* ut = &blk.U_tri[r * n];
            for (int c = r + 1; c < n; ++c) {
                uint64_t rv = ut[c]; if (!rv) continue;
                uint64_t mrv = P - rv;
                const uint32_t* src = &red_pos[(size_t)(sp + c) * qb.dim_free];
                for (int fc = 0; fc < qb.dim_free; ++fc) acc[fc] += mrv * src[fc];
            }
            const uint16_t* uo = &blk.U_tail[(size_t)r * w];
            for (int j = 0; j < w; ++j) {
                uint64_t rv = uo[j]; if (!rv) continue;
                uint64_t mrv = P - rv;
                const uint32_t* src = &red_pos[(size_t)(off + j) * qb.dim_free];
                for (int fc = 0; fc < qb.dim_free; ++fc) {
                    acc[fc] += mrv * src[fc];
                    if (acc[fc] >= (1ULL << 58)) acc[fc] %= P;
                }
            }
            for (int fc = 0; fc < qb.dim_free; ++fc) dst[fc] = (uint32_t)(acc[fc] % P);
        }
    }
    qb.red_mat.assign((size_t)ncols * qb.dim_free, 0);
    for (int pos = 0; pos < ncols; ++pos) {
        int col = pos_to_col[pos];
        memcpy(&qb.red_mat[(size_t)col * qb.dim_free], &red_pos[(size_t)pos * qb.dim_free], (size_t)qb.dim_free * sizeof(uint32_t));
    }

    if (save_lift) {
        qb.has_lift = true;
        qb.pos_to_col = move(pos_to_col);
        qb.orig_row = move(orig_row);
        qb.diag_inv = move(diag_inv);
        qb.U_rows.resize(rk);
        for (const auto& blk : blocks) {
            int sp = blk.start_pos, n = blk.n, off = sp + n, w = ncols - off;
            for (int r = 0; r < n; ++r) {
                auto& ur = qb.U_rows[sp + r];
                ur.assign(ncols - (sp + r), 0);
                for (int c = r; c < n; ++c) ur[c - r] = blk.U_tri[r * n + c];
                for (int j = 0; j < w; ++j) ur[(off + j) - (sp + r)] = blk.U_tail[(size_t)r * w + j];
            }
        }
        qb.L_cols.resize(rk);
        for (int k = 0; k < rk; ++k) {
            qb.L_cols[k].resize(rk - (k + 1));
            for (int i = k + 1; i < rk; ++i) qb.L_cols[k][i - (k + 1)] = L_rows[i][k];
        }
    }
    return qb;
}

bool lift_in_quotient(const QuotientBlock& qb, const vector<uint32_t>& b_in, vector<uint32_t>& y_out, const ModArith& M) {
    assert(qb.has_lift);
    const uint64_t P = M.P;
    int rk = qb.rk, ncols = qb.ncols;
    vector<uint32_t> b(ncols);
    for (int pos = 0; pos < ncols; ++pos) b[pos] = b_in[qb.pos_to_col[pos]] % P;
    vector<uint32_t> z(rk, 0);
    for (int r = 0; r < rk; ++r) {
        uint64_t zr = b[r] % P;
        z[r] = (uint32_t)zr;
        if (!zr) continue;
        uint64_t mzr = P - zr;
        const uint16_t* ur = qb.U_rows[r].data();
        int len = ncols - r;
        for (int d = 0; d < len; ++d) if (ur[d]) b[r + d] = (uint32_t)((b[r + d] + mzr * ur[d]) % P);
    }
    for (int j = 0; j < ncols; ++j) if (b[j] % P != 0) return false;
    y_out = move(z);
    for (int r = rk - 1; r >= 0; --r) {
        uint64_t acc = y_out[r];
        const uint16_t* lr = qb.L_cols[r].data();
        int len = rk - (r + 1);
        for (int d = 0; d < len; ++d) {
            uint64_t yi = y_out[r + 1 + d];
            if (yi && lr[d]) acc = (acc + (P - yi) * lr[d]) % P;
        }
        y_out[r] = (uint32_t)((acc * qb.diag_inv[r]) % P);
    }
    return true;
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

// EXACT F_p-bar check on a single coordinate subspace spanned by `grp` (supports size 1, 2, 3, 4!):
//   - size 1: point evaluation
//   - size 2: univariate GCD on P^1
//   - size 3: Macaulay deg-13 Nullstellensatz on P^2 (C(15,2) = 105 cols)
//   - size 4: Macaulay deg-17 Nullstellensatz on P^3 (C(20,3) = 1140 cols)
//   - size >= 5: NEVER silently skipped -> returns 1000!
int check_subspace_sings_exact(const array<Poly, 6>& dF, const vector<int>& grp, const ModArith& M) {
    const uint64_t P = M.P;
    if (grp.empty()) return 0;
    if (grp.size() == 1) {
        int i0 = grp[0]; array<int, 6> m5 = {0,0,0,0,0,0}; m5[i0] = 5;
        int idx = MS[5].find(m5);
        for (int v = 0; v < 6; ++v) if (dF[v].c[idx] % P != 0) return 0;
        return 1;
    } else if (grp.size() == 2) {
        int i0 = grp[0], i1 = grp[1];
        vector<uint64_t> G = {0}; bool any_inf = false;
        for (int v = 0; v < 6; ++v) {
            vector<uint64_t> poly(6, 0);
            for (int a = 0; a <= 5; ++a) {
                array<int, 6> m5 = {0,0,0,0,0,0}; m5[i0] = a; m5[i1] = 5 - a;
                poly[a] = dF[v].c[MS[5].find(m5)] % P;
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
                uint64_t val = dF[v].c[MS[5].find(m5)] % P;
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
        auto qb = compute_quotient_omp(mat, 105, M, false);
        return qb.dim_free;
    } else if (grp.size() == 4) {
        // EXACT F_p-bar Nullstellensatz on fixed P^3 = {x_{i0}, x_{i1}, x_{i2}, x_{i3}}:
        // Four+ quintics dF[v]|_{P^3} have ZERO common roots in P^3(F_p-bar) if (m_12 * dF[v]|_{P^3})
        // has FULL rank C(17+3, 3) = 1140 in F_p[u0, u1, u2, u3]_17!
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
                        uint64_t val = dF[v].c[MS[5].find(m5)] % P;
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
        auto qb = compute_quotient_omp(mat, 1140, M, false);
        return qb.dim_free;
    } else {
        cerr << "  [WARN] Unhandled fixed subspace of size " << grp.size() << " >= 5!" << endl;
        return 1000;
    }
}

int check_fixed_sings_exact_gcd(const array<Poly, 6>& dF, const array<int, 6>& w, int N, const ModArith& M) {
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

// Check ALL 3 nontrivial involutions of Z_2 x Z_2 with standard weights W_22 = (00,00,01,01,10,11):
//   sigma_1     = (0,0,0,0,1,1): fixed P^3 {0,1,2,3} and P^1 {4,5}
//   sigma_2     = (0,0,1,1,0,1): fixed P^2 {0,1,4} and P^2 {2,3,5}
//   sigma_1*s_2 = (0,0,1,1,1,0): fixed P^2 {0,1,5} and P^2 {2,3,4}
array<int, 3> check_z2xz2_all3_involutions(const array<Poly, 6>& dF, const ModArith& M) {
    int s1 = check_subspace_sings_exact(dF, {0, 1, 2, 3}, M) + check_subspace_sings_exact(dF, {4, 5}, M);
    int s2 = check_subspace_sings_exact(dF, {0, 1, 4}, M) + check_subspace_sings_exact(dF, {2, 3, 5}, M);
    int s3 = check_subspace_sings_exact(dF, {0, 1, 5}, M) + check_subspace_sings_exact(dF, {2, 3, 4}, M);
    return {s1, s2, s3};
}

int mon_wt_z22(const array<int, 6>& m) {
    // W_22 = (00, 00, 01, 01, 10, 11) -> encoded as 2*w0 + w1 in {0,1,2,3}
    int w0 = (m[4] + m[5]) & 1;
    int w1 = (m[2] + m[3] + m[5]) & 1;
    return (w0 << 1) | w1;
}

bool is_z22_homogeneous(const Poly& F6, int& wf_out) {
    int wf = -1;
    for (int i = 0; i < MS[6].size(); ++i) if (F6.c[i]) {
        int wt = mon_wt_z22(MS[6].mons[i]);
        if (wf == -1) wf = wt;
        else if (wf != wt) return false;
    }
    wf_out = wf;
    return wf != -1;
}

int exact_rank_r24_omp(const vector<vector<pair<int, uint32_t>>>& sparse_rows, int ncols, const ModArith& M) {
    const uint64_t P = M.P; const double dP = (double)P, invP = 1.0 / dP;
    auto mod_exact = [&](double x) -> uint32_t {
        double q = floor(x * invP);
        int64_t r = (int64_t)(x - q * dP);
        r %= (int64_t)P; if (r < 0) r += (int64_t)P; return (uint32_t)r;
    };
    vector<int> col_to_pos(ncols), pos_to_col(ncols);
    for (int i = 0; i < ncols; ++i) col_to_pos[i] = pos_to_col[i] = i;
    const int PB = 64, BS = 64;
    struct PivBlock { int start_pos, n; vector<uint16_t> U_tri, U_tail; };
    vector<PivBlock> blocks;
    vector<vector<uint16_t>> cur_pivs;
    int cur_start = 0, rk = 0;
    auto swap_pos = [&](int p1, int p2) {
        if (p1 == p2) return;
        int c1 = pos_to_col[p1], c2 = pos_to_col[p2];
        pos_to_col[p1] = c2; pos_to_col[p2] = c1; col_to_pos[c1] = p2; col_to_pos[c2] = p1;
        for (auto& blk : blocks) {
            int off = blk.start_pos + blk.n, w = ncols - off;
            int j1 = p1 - off, j2 = p2 - off;
            for (int r = 0; r < blk.n; ++r) swap(blk.U_tail[(size_t)r * w + j1], blk.U_tail[(size_t)r * w + j2]);
        }
        for (auto& pv : cur_pivs) swap(pv[p1], pv[p2]);
    };
    auto flush_cur_pivs = [&]() {
        if (cur_pivs.empty()) return;
        int n = (int)cur_pivs.size(), off = cur_start + n, w = ncols - off;
        PivBlock blk{cur_start, n, vector<uint16_t>(n * n, 0), vector<uint16_t>((size_t)n * w, 0)};
        for (int r = 0; r < n; ++r) {
            for (int c = r; c < n; ++c) blk.U_tri[r * n + c] = cur_pivs[r][cur_start + c];
            for (int j = 0; j < w; ++j) blk.U_tail[(size_t)r * w + j] = cur_pivs[r][off + j];
        }
        blocks.push_back(move(blk)); cur_pivs.clear(); cur_start = off;
    };
    int n_total = (int)sparse_rows.size();
    vector<double> batch((size_t)BS * ncols), Lbuf((size_t)BS * (PB + BS));
    for (int r0 = 0; r0 < n_total && rk < ncols; r0 += BS) {
        int nb = min(BS, n_total - r0);
        fill(batch.begin(), batch.begin() + (size_t)nb * ncols, 0.0);
        for (int i = 0; i < nb; ++i) {
            double* bi = &batch[(size_t)i * ncols];
            for (const auto& kv : sparse_rows[r0 + i]) bi[col_to_pos[kv.first]] = (double)kv.second;
        }
        for (const auto& blk : blocks) {
            int sp = blk.start_pos, n = blk.n, off = sp + n, w = ncols - off;
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nb; ++i) {
                double* bi = &batch[(size_t)i * ncols]; double* Li = &Lbuf[(size_t)i * (PB + BS)];
                for (int k = 0; k < n; ++k) {
                    uint32_t f = mod_exact(bi[sp + k]); Li[k] = (double)f; bi[sp + k] = 0.0;
                    if (f) { const uint16_t* ut = &blk.U_tri[k * n]; for (int c = k + 1; c < n; ++c) bi[sp + c] -= (double)f * (double)ut[c]; }
                }
            }
            if (w <= 0) continue;
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nb; ++i) {
                double* bi = &batch[(size_t)i * ncols + off]; const double* Li = &Lbuf[(size_t)i * (PB + BS)];
                int k = 0;
                for (; k + 3 < n; k += 4) {
                    double l0=Li[k], l1=Li[k+1], l2=Li[k+2], l3=Li[k+3];
                    const uint16_t *u0=&blk.U_tail[(size_t)k*w], *u1=&blk.U_tail[(size_t)(k+1)*w], *u2=&blk.U_tail[(size_t)(k+2)*w], *u3=&blk.U_tail[(size_t)(k+3)*w];
                    if (l0||l1||l2||l3) for (int j = 0; j < w; ++j) bi[j] -= l0*u0[j]+l1*u1[j]+l2*u2[j]+l3*u3[j];
                }
                for (; k < n; ++k) { double lk = Li[k]; if (!lk) continue; const uint16_t* uk = &blk.U_tail[(size_t)k*w]; for (int j=0;j<w;++j) bi[j] -= lk*uk[j]; }
                for (int j = 0; j < w; ++j) bi[j] = (double)mod_exact(bi[j]);
            }
        }
        for (int i = 0; i < nb && rk < ncols; ++i) {
            double* bi = &batch[(size_t)i * ncols];
            for (size_t k = 0; k < cur_pivs.size(); ++k) {
                int pp = cur_start + (int)k; uint32_t f = mod_exact(bi[pp]); bi[pp] = 0.0;
                if (!f) continue;
                const uint16_t* pv = cur_pivs[k].data();
                for (int j = pp + 1; j < ncols; ++j) if (pv[j]) bi[j] -= (double)f * (double)pv[j];
            }
            int p = -1;
            for (int j = rk; j < ncols; ++j) { uint32_t v = mod_exact(bi[j]); bi[j] = (double)v; if (v && p == -1) p = j; }
            if (p == -1) continue;
            if (p != rk) { swap_pos(rk, p); for (int ii = i; ii < nb; ++ii) swap(batch[(size_t)ii*ncols + rk], batch[(size_t)ii*ncols + p]); }
            uint64_t invp = M.inv((uint64_t)bi[rk]);
            vector<uint16_t> new_pv(ncols, 0); new_pv[rk] = 1;
            for (int j = rk + 1; j < ncols; ++j) new_pv[j] = (uint16_t)(((uint64_t)bi[j] * invp) % P);
            cur_pivs.push_back(move(new_pv)); rk++;
        }
        if ((int)cur_pivs.size() >= PB) flush_cur_pivs();
    }
    return rk;
}

int dense_rank_small(vector<vector<uint32_t>>& mat, int ncols, const ModArith& M) {
    int nrows = (int)mat.size(); const uint64_t P = M.P; int r = 0;
    for (int c = 0; c < ncols && r < nrows; ++c) {
        int piv = -1; for (int i = r; i < nrows; ++i) if (mat[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(mat[r], mat[piv]); uint64_t invp = M.inv(mat[r][c]);
        for (int j = c; j < ncols; ++j) mat[r][j] = (uint32_t)((mat[r][j] * invp) % P);
        for (int i = r + 1; i < nrows; ++i) {
            uint64_t f = mat[i][c]; if (!f) continue; uint64_t mf = P - f;
            for (int j = c; j < ncols; ++j) mat[i][j] = (uint32_t)((mat[i][j] + mf * mat[r][j]) % P);
        }
        r++;
    }
    return r;
}

vector<vector<uint32_t>> dense_nullspace_mod(vector<vector<uint32_t>>& mat, int ncols, const ModArith& M) {
    int nrows = (int)mat.size(); const uint64_t P = M.P;
    vector<int> piv_row(ncols, -1), piv_cols; int r = 0;
    for (int c = 0; c < ncols && r < nrows; ++c) {
        int piv = -1; for (int i = r; i < nrows; ++i) if (mat[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(mat[r], mat[piv]); uint64_t invp = M.inv(mat[r][c]);
        for (int j = c; j < ncols; ++j) mat[r][j] = (uint32_t)((mat[r][j] * invp) % P);
        #pragma omp parallel for schedule(static) if(nrows > 100)
        for (int i = 0; i < nrows; ++i) {
            if (i == r) continue;
            uint64_t f = mat[i][c]; if (!f) continue; uint64_t mf = P - f;
            for (int j = c; j < ncols; ++j) mat[i][j] = (uint32_t)((mat[i][j] + mf * mat[r][j]) % P);
        }
        piv_row[c] = r++; piv_cols.push_back(c);
    }
    vector<vector<uint32_t>> basis;
    for (int c = 0; c < ncols; ++c) if (piv_row[c] == -1) {
        vector<uint32_t> v(ncols, 0); v[c] = 1;
        for (int pc : piv_cols) { uint32_t val = mat[piv_row[pc]][c]; if (val) v[pc] = (uint32_t)((P - val) % P); }
        basis.push_back(move(v));
    }
    return basis;
}

int mon_wt_cyclic(const array<int, 6>& m, const array<int, 6>& w, int N) {
    int s = 0; for (int i = 0; i < 6; ++i) s += m[i] * w[i];
    return ((s % N) + 1000 * N) % N;
}

void run_cert(const string& name, const string& path, int N_arg, const string& fmt, bool do_r24, bool do_ob2) {
    bool is_z22_mode = (N_arg == 22);
    int G = is_z22_mode ? 4 : N_arg;

    auto wt_add = [&](int a, int b) -> int {
        return is_z22_mode ? (a ^ b) : ((a + b) % G);
    };
    auto wt_sub = [&](int a, int b) -> int {
        return is_z22_mode ? (a ^ b) : (((a - b) % G + 100 * G) % G);
    };
    auto wt_scale = [&](int k, int a) -> int {
        return is_z22_mode ? ((k & 1) ? a : 0) : (((k * a) % G + 100 * G) % G);
    };

    FILE* fp = fopen(path.c_str(), "r"); assert(fp);
    uint64_t prime; int m_comp = 2;
    vector<int> ns;
    if (fmt == "2comp") {
        int n1, n2; assert(fscanf(fp, "%llu %d %d", &prime, &n1, &n2) == 3);
        m_comp = 2; ns = {n1, n2};
    } else if (fmt == "1comp") {
        int n1; assert(fscanf(fp, "%llu %d", &prime, &n1) == 2);
        m_comp = 1; ns = {n1};
    } else {
        assert(fscanf(fp, "%llu %d", &prime, &m_comp) == 2);
        ns.resize(m_comp);
        for (int i = 0; i < m_comp; ++i) assert(fscanf(fp, "%d", &ns[i]) == 1);
    }
    array<int, 6> w; for (int i = 0; i < 6; ++i) assert(fscanf(fp, "%d", &w[i]) == 1);
    Poly F6(6); int nzF; assert(fscanf(fp, "%d", &nzF) == 1);
    for (int k = 0; k < nzF; ++k) { int idx; uint64_t val; assert(fscanf(fp, "%d %llu", &idx, &val) == 2); F6.c[idx] = val % prime; }
    vector<vector<vector<uint32_t>>> Ts(m_comp);
    for (int ci = 0; ci < m_comp; ++ci) {
        Ts[ci].assign(ns[ci], vector<uint32_t>(462, 0));
        for (int r = 0; r < ns[ci]; ++r) {
            int nz; assert(fscanf(fp, "%d", &nz) == 1);
            for (int k = 0; k < nz; ++k) { int idx; uint32_t val; assert(fscanf(fp, "%d %u", &idx, &val) == 2); Ts[ci][r][idx] = val % prime; }
        }
    }
    fclose(fp);

    array<int, 6> w_eff = is_z22_mode ? array<int, 6>{0, 0, 1, 1, 2, 3} : w;
    auto get_mon_wt = [&](const array<int, 6>& m) -> int {
        return is_z22_mode ? mon_wt_z22(m) : mon_wt_cyclic(m, w, G);
    };

    int WF = -1;
    for (int i = 0; i < MS[6].size(); ++i) if (F6.c[i]) {
        int wt = get_mon_wt(MS[6].mons[i]);
        if (WF == -1) WF = wt; else assert(WF == wt);
    }
    assert(WF != -1);

    ModArith M(prime); auto t0 = chrono::steady_clock::now();
    auto dF = jacobian_F6(F6, M);

    int z22_wf = -1;
    bool auto_z22 = is_z22_homogeneous(F6, z22_wf);
    int fixed_sings = 0;
    array<int, 3> z22_sings = {-1, -1, -1};
    if (auto_z22) {
        z22_sings = check_z2xz2_all3_involutions(dF, M);
        fixed_sings = z22_sings[0] + z22_sings[1] + z22_sings[2];
        if (!is_z22_mode) {
            int cyc_sings = check_fixed_sings_exact_gcd(dF, w, G, M);
            fixed_sings = max(fixed_sings, cyc_sings);
        }
    } else {
        assert(!is_z22_mode);
        fixed_sings = check_fixed_sings_exact_gcd(dF, w, G, M);
    }
    cerr << "  [stage] fixS done: fixed_sings=" << fixed_sings;
    if (auto_z22) cerr << " (Z2xZ2 s1[P3+P1]=" << z22_sings[0] << ", s2[2P2]=" << z22_sings[1] << ", s1s2[2P2]=" << z22_sings[2] << ")";
    cerr << " (" << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s)" << endl;

    auto partition_by_wt = [&](int deg) {
        vector<vector<int>> buckets(G); vector<int> local_idx(MS[deg].size(), -1);
        for (int i = 0; i < MS[deg].size(); ++i) {
            int wt = get_mon_wt(MS[deg].mons[i]);
            local_idx[i] = (int)buckets[wt].size(); buckets[wt].push_back(i);
        }
        return make_pair(buckets, local_idx);
    };
    auto [b6, loc6] = partition_by_wt(6);
    auto [b7, loc7] = partition_by_wt(7);
    auto [b12, loc12] = partition_by_wt(12);
    auto [b13, loc13] = partition_by_wt(13);
    auto [b18, loc18] = partition_by_wt(18);

    array<vector<pair<array<int, 6>, uint64_t>>, 6> dF_nz;
    for (int v = 0; v < 6; ++v)
        for (size_t j = 0; j < dF[v].c.size(); ++j)
            if (dF[v].c[j]) dF_nz[v].push_back({MS[5].mons[j], dF[v].c[j]});

    int sum_R6 = 0, sum_R12 = 0, sum_R18 = 0;
    vector<QuotientBlock> Q6(G), Q12(G), Q18(G);
    vector<vector<pair<int, int>>> row18_meta(G);

    for (int wt = 0; wt < G; ++wt) {
        int nc = (int)b6[wt].size(); vector<vector<uint32_t>> mat;
        for (int v = 0; v < 6; ++v) {
            int w_dFv = wt_sub(WF, w_eff[v]);
            int need_u = wt_sub(wt, w_dFv);
            for (int u = 0; u < 6; ++u) if ((is_z22_mode ? w_eff[u] : ((w_eff[u] % G + G) % G)) == need_u) {
                vector<uint32_t> row(nc, 0);
                for (const auto& kv : dF_nz[v]) {
                    auto m6 = kv.first; m6[u]++;
                    int li = loc6[MS[6].find(m6)];
                    row[li] = (uint32_t)((row[li] + kv.second) % prime);
                }
                mat.push_back(move(row));
            }
        }
        Q6[wt] = compute_quotient_omp(mat, nc, M, false); sum_R6 += Q6[wt].dim_free;
    }
    for (int wt = 0; wt < G; ++wt) {
        int nc = (int)b12[wt].size(); vector<vector<uint32_t>> mat;
        for (int v = 0; v < 6; ++v) {
            int need7 = wt_sub(wt, wt_sub(WF, w_eff[v]));
            for (int idx7 : b7[need7]) {
                vector<uint32_t> row(nc, 0); const auto& m7 = MS[7].mons[idx7];
                for (const auto& kv : dF_nz[v]) {
                    array<int, 6> m12; for (int k = 0; k < 6; ++k) m12[k] = m7[k] + kv.first[k];
                    int li = loc12[MS[12].find(m12)];
                    row[li] = (uint32_t)((row[li] + kv.second) % prime);
                }
                mat.push_back(move(row));
            }
        }
        Q12[wt] = compute_quotient_omp(mat, nc, M, false); sum_R12 += Q12[wt].dim_free;
    }
    for (int wt = 0; wt < G; ++wt) {
        int nc = (int)b18[wt].size(); vector<vector<uint32_t>> mat;
        for (int v = 0; v < 6; ++v) {
            int need13 = wt_sub(wt, wt_sub(WF, w_eff[v]));
            for (int idx13 : b13[need13]) {
                vector<uint32_t> row(nc, 0); const auto& m13 = MS[13].mons[idx13];
                for (const auto& kv : dF_nz[v]) {
                    array<int, 6> m18; for (int k = 0; k < 6; ++k) m18[k] = m13[k] + kv.first[k];
                    int li = loc18[MS[18].find(m18)];
                    row[li] = (uint32_t)((row[li] + kv.second) % prime);
                }
                mat.push_back(move(row));
                if (do_ob2) row18_meta[wt].push_back({v, idx13});
            }
        }
        Q18[wt] = compute_quotient_omp(mat, nc, M, do_ob2); sum_R18 += Q18[wt].dim_free;
    }
    cerr << "  [stage] Q6/12/18 done: R6=" << sum_R6 << " R12=" << sum_R12 << " R18=" << sum_R18 << " (" << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s)" << endl;

    int sum_w = 0;
    for (int v = 0; v < 6; ++v) sum_w = wt_add(sum_w, is_z22_mode ? w_eff[v] : ((w_eff[v] % G + G) % G));
    int WA = wt_sub(wt_scale(3, WF), sum_w);
    int W_soc = wt_sub(wt_scale(6, WF), wt_scale(2, sum_w));
    int dimA = Q12[WA].dim_free;

    auto extract_K = [&](const vector<vector<uint32_t>>& Tmat) {
        vector<vector<vector<uint32_t>>> T_wt(G);
        for (int wt = 0; wt < G; ++wt) {
            int nc = (int)b6[wt].size(); vector<vector<uint32_t>> blk;
            for (const auto& vec : Tmat) {
                vector<uint32_t> sub(nc, 0); bool any = false;
                for (int li = 0; li < nc; ++li) if (vec[b6[wt][li]]) { sub[li] = vec[b6[wt][li]]; any = true; }
                if (any) blk.push_back(move(sub));
            }
            int r = 0;
            for (int c = 0; c < nc && r < (int)blk.size(); ++c) {
                int piv = -1; for (int i = r; i < (int)blk.size(); ++i) if (blk[i][c]) { piv = i; break; }
                if (piv == -1) continue;
                swap(blk[r], blk[piv]); uint64_t invp = M.inv(blk[r][c]);
                for (int j = c; j < nc; ++j) blk[r][j] = (uint32_t)((blk[r][j] * invp) % prime);
                for (int i = r + 1; i < (int)blk.size(); ++i) {
                    uint64_t f = blk[i][c]; if (!f) continue; uint64_t mf = prime - f;
                    for (int j = c; j < nc; ++j) blk[i][j] = (uint32_t)((blk[i][j] + mf * blk[r][j]) % prime);
                }
                r++;
            }
            blk.resize(r); T_wt[wt] = move(blk);
        }
        vector<vector<uint32_t>> eqs_A;
        for (int k = 0; k < G; ++k) {
            int wt18 = wt_add(WA, k), dim18 = Q18[wt18].dim_free; const auto& red18 = Q18[wt18].red_mat;
            for (const auto& Gvec : T_wt[k]) {
                vector<pair<array<int, 6>, uint64_t>> Gnz;
                for (size_t li = 0; li < Gvec.size(); ++li) if (Gvec[li]) Gnz.push_back({MS[6].mons[b6[k][li]], Gvec[li]});
                vector<vector<uint32_t>> block_rows(dim18, vector<uint32_t>(dimA, 0));
                for (int j = 0; j < dimA; ++j) {
                    const auto& m12 = MS[12].mons[b12[WA][Q12[WA].free_cols[j]]];
                    for (const auto& kv : Gnz) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = m12[t] + kv.first[t];
                        const uint32_t* rptr = &red18[(size_t)loc18[MS[18].find(m18)] * dim18];
                        uint64_t gval = kv.second;
                        for (int fc = 0; fc < dim18; ++fc) if (rptr[fc]) block_rows[fc][j] = (uint32_t)((block_rows[fc][j] + gval * rptr[fc]) % prime);
                    }
                }
                for (auto& br : block_rows) { bool nz = false; for (auto x : br) if (x) { nz = true; break; } if (nz) eqs_A.push_back(move(br)); }
            }
        }
        return dense_nullspace_mod(eqs_A, dimA, M);
    };

    vector<vector<vector<uint32_t>>> Ks(m_comp);
    vector<int> cs(m_comp, -1);
    for (int ci = 0; ci < m_comp; ++ci) Ks[ci] = extract_K(Ts[ci]);

    auto build_mul_A = [&](const vector<uint32_t>& Avec, int k) {
        int dim6 = Q6[k].dim_free, wt18 = wt_add(WA, k), dim18 = Q18[wt18].dim_free;
        const auto& red18 = Q18[wt18].red_mat;
        vector<pair<array<int, 6>, uint64_t>> Anz;
        for (int j = 0; j < dimA; ++j) if (Avec[j]) Anz.push_back({MS[12].mons[b12[WA][Q12[WA].free_cols[j]]], Avec[j]});
        vector<vector<uint32_t>> mul_mat(dim6, vector<uint32_t>(dim18, 0));
        for (int i = 0; i < dim6; ++i) {
            const auto& m6 = MS[6].mons[b6[k][Q6[k].free_cols[i]]];
            for (const auto& kv : Anz) {
                array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = m6[t] + kv.first[t];
                const uint32_t* rptr = &red18[(size_t)loc18[MS[18].find(m18)] * dim18];
                uint64_t aval = kv.second;
                for (int fc = 0; fc < dim18; ++fc) if (rptr[fc]) mul_mat[i][fc] = (uint32_t)((mul_mat[i][fc] + aval * rptr[fc]) % prime);
            }
        }
        return mul_mat;
    };

    auto compute_cNL_by_wt = [&](const vector<uint32_t>& Avec, vector<int>& per_wt_ker) {
        int tot = 0;
        per_wt_ker.assign(G, 0);
        for (int k = 0; k < G; ++k) {
            auto mm = build_mul_A(Avec, k);
            int r = dense_rank_small(mm, Q18[wt_add(WA, k)].dim_free, M);
            per_wt_ker[k] = Q6[k].dim_free - r;
            tot += r;
        }
        return tot;
    };
    auto compute_cNL = [&](const vector<uint32_t>& Avec) {
        vector<int> dummy; return compute_cNL_by_wt(Avec, dummy);
    };

    for (int ci = 0; ci < m_comp; ++ci) if (!Ks[ci].empty()) cs[ci] = compute_cNL(Ks[ci][0]);

    bool all_K_nonempty = true;
    for (int ci = 0; ci < m_comp; ++ci) if (Ks[ci].empty()) all_K_nonempty = false;
    int rk_A = 0, c_comb[3] = {-1, -1, -1}, c_inter = -1;
    vector<int> ker_by_wt(G, -1);
    vector<uint32_t> A_gamma;
    if (all_K_nonempty) {
        vector<vector<uint32_t>> tmp; for (int ci = 0; ci < m_comp; ++ci) tmp.push_back(Ks[ci][0]);
        rk_A = dense_rank_small(tmp, dimA, M);
        // BUG 1 FIXED: dynamic coefficients supporting ANY m_comp >= 1!
        vector<vector<uint64_t>> coeffs(3, vector<uint64_t>(m_comp, 1));
        uint64_t s1 = 7, s2 = 19;
        for (int ci = 0; ci < m_comp; ++ci) {
            coeffs[0][ci] = 1;
            if (ci == 0) { coeffs[1][ci] = 1; coeffs[2][ci] = 3; }
            else {
                s1 = (s1 * 3 + 17 * (uint64_t)ci + 2) % (prime - 1) + 1;
                s2 = (s2 * 5 + 29 * (uint64_t)ci + 3) % (prime - 1) + 1;
                coeffs[1][ci] = s1;
                coeffs[2][ci] = s2;
            }
        }
        for (int t = 0; t < 3; ++t) {
            vector<uint32_t> Ac(dimA, 0);
            for (int ci = 0; ci < m_comp; ++ci)
                for (int j = 0; j < dimA; ++j) Ac[j] = (uint32_t)((Ac[j] + coeffs[t][ci] * Ks[ci][0][j]) % prime);
            if (t == 1) {
                c_comb[t] = compute_cNL_by_wt(Ac, ker_by_wt);
                A_gamma = Ac;
            } else {
                c_comb[t] = compute_cNL(Ac);
            }
        }
        int tot_int = 0;
        for (int k = 0; k < G; ++k) {
            int dim6 = Q6[k].dim_free, dim18 = Q18[wt_add(WA, k)].dim_free;
            vector<vector<uint32_t>> stk(dim6, vector<uint32_t>(m_comp * dim18, 0));
            for (int ci = 0; ci < m_comp; ++ci) {
                auto mm = build_mul_A(Ks[ci][0], k);
                for (int i = 0; i < dim6; ++i)
                    for (int j = 0; j < dim18; ++j) stk[i][ci * dim18 + j] = mm[i][j];
            }
            tot_int += dense_rank_small(stk, m_comp * dim18, M);
        }
        c_inter = tot_int;
    }
    cerr << "  [stage] c_NL done: c_comb=[" << c_comb[0] << "," << c_comb[1] << "," << c_comb[2] << "] c_inter=" << c_inter << " ker_wt=[";
    for (int k = 0; k < G; ++k) cerr << (k ? "," : "") << ker_by_wt[k];
    cerr << "] (" << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s)" << endl;

    // === REAL STEP-4 Ob_2 EVALUATOR (BUG 2 FIXED: exhaustive for ker <= 14, deduplicated disjoint ver_pairs for ker > 14!) ===
    int ob2_ker_dim = -1, ob2_lift_fails = 0, ob2_consistent = -1, ob2_rkM = -1, ob2_ver_fail = -1, ob2_dimW = -1;
    if (do_ob2 && all_K_nonempty && sum_R18 == 426 && fixed_sings == 0) {
        int WP = wt_sub(WA, WF);
        int dimP = Q6[WP].dim_free;
        vector<vector<vector<uint32_t>>> im_rref(G);
        vector<vector<int>> im_pivs(G), non_pivs(G);
        ob2_dimW = 0;
        for (int w6 = 0; w6 < G; ++w6) {
            int wt18 = wt_add(WA, w6), dim18 = Q18[wt18].dim_free;
            auto mat = build_mul_A(A_gamma, w6);
            int r = 0; vector<int> pcols;
            for (int c = 0; c < dim18 && r < (int)mat.size(); ++c) {
                int piv = -1; for (int i = r; i < (int)mat.size(); ++i) if (mat[i][c]) { piv = i; break; }
                if (piv == -1) continue;
                swap(mat[r], mat[piv]); uint64_t invp = M.inv(mat[r][c]);
                for (int j = c; j < dim18; ++j) mat[r][j] = (uint32_t)((mat[r][j] * invp) % prime);
                for (int i = 0; i < (int)mat.size(); ++i) {
                    if (i == r) continue;
                    uint64_t f = mat[i][c]; if (!f) continue; uint64_t mf = prime - f;
                    for (int j = c; j < dim18; ++j) mat[i][j] = (uint32_t)((mat[i][j] + mf * mat[r][j]) % prime);
                }
                pcols.push_back(c); r++;
            }
            mat.resize(r);
            vector<uint8_t> is_piv(dim18, 0); for (int pc : pcols) is_piv[pc] = 1;
            vector<int> np; for (int j = 0; j < dim18; ++j) if (!is_piv[j]) np.push_back(j);
            ob2_dimW += (int)np.size();
            im_rref[wt18] = move(mat); im_pivs[wt18] = move(pcols); non_pivs[wt18] = move(np);
        }

        vector<pair<array<int, 6>, uint64_t>> Anz;
        for (int j = 0; j < dimA; ++j) if (A_gamma[j]) Anz.push_back({MS[12].mons[b12[WA][Q12[WA].free_cols[j]]], A_gamma[j]});

        struct KerLift {
            int wt;
            vector<pair<array<int, 6>, uint64_t>> Gnz;
            array<vector<pair<array<int, 6>, uint64_t>>, 6> dG;
            array<vector<pair<array<int, 6>, uint64_t>>, 6> Qv;
            vector<pair<array<int, 6>, uint64_t>> divQ;
        };
        vector<KerLift> lifts;
        for (int k = 0; k < G; ++k) {
            auto mm = build_mul_A(A_gamma, k);
            int dim6 = Q6[k].dim_free, wt18 = wt_add(WA, k), dim18 = Q18[wt18].dim_free;
            vector<vector<uint32_t>> mmT(dim18, vector<uint32_t>(dim6, 0));
            for (int i = 0; i < dim6; ++i) for (int j = 0; j < dim18; ++j) mmT[j][i] = mm[i][j];
            auto ker_k = dense_nullspace_mod(mmT, dim6, M);
            int nc18 = (int)b18[wt18].size();
            for (const auto& g_coords : ker_k) {
                KerLift kl; kl.wt = k;
                for (int i = 0; i < dim6; ++i) if (g_coords[i]) kl.Gnz.push_back({MS[6].mons[b6[k][Q6[k].free_cols[i]]], g_coords[i]});
                vector<uint32_t> b18_vec(nc18, 0);
                for (const auto& akv : Anz)
                    for (const auto& gkv : kl.Gnz) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = akv.first[t] + gkv.first[t];
                        int li = loc18[MS[18].find(m18)];
                        b18_vec[li] = (uint32_t)((b18_vec[li] + akv.second * gkv.second) % prime);
                    }
                vector<uint32_t> y_sol;
                bool ok = lift_in_quotient(Q18[wt18], b18_vec, y_sol, M);
                if (!ok) { ob2_lift_fails++; continue; }
                vector<uint32_t> chk(nc18, 0);
                for (int r = 0; r < Q18[wt18].rk; ++r) {
                    uint64_t yr = y_sol[r]; if (!yr) continue;
                    auto [v, idx13] = row18_meta[wt18][Q18[wt18].orig_row[r]];
                    const auto& m13 = MS[13].mons[idx13];
                    kl.Qv[v].push_back({m13, yr});
                    for (const auto& dfkv : dF_nz[v]) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = m13[t] + dfkv.first[t];
                        int li = loc18[MS[18].find(m18)];
                        chk[li] = (uint32_t)((chk[li] + yr * dfkv.second) % prime);
                    }
                }
                for (int j = 0; j < nc18; ++j) if (chk[j] != b18_vec[j]) { ob2_lift_fails++; break; }
                for (const auto& gkv : kl.Gnz)
                    for (int v = 0; v < 6; ++v) if (gkv.first[v] > 0) {
                        auto dm = gkv.first; dm[v]--;
                        kl.dG[v].push_back({dm, (gkv.second * (uint64_t)gkv.first[v]) % prime});
                    }
                vector<uint32_t> divQ_full(MS[12].size(), 0);
                for (int v = 0; v < 6; ++v)
                    for (const auto& qkv : kl.Qv[v]) if (qkv.first[v] > 0) {
                        auto dm = qkv.first; dm[v]--;
                        int idx12 = MS[12].find(dm);
                        divQ_full[idx12] = (uint32_t)((divQ_full[idx12] + qkv.second * (uint64_t)qkv.first[v]) % prime);
                    }
                for (int idx12 = 0; idx12 < MS[12].size(); ++idx12)
                    if (divQ_full[idx12]) kl.divQ.push_back({MS[12].mons[idx12], divQ_full[idx12]});
                lifts.push_back(move(kl));
            }
        }
        ob2_ker_dim = (int)lifts.size();

        if (ob2_ker_dim == 0) {
            ob2_consistent = 1;
            ob2_rkM = 0;
            ob2_ver_fail = 0;
        } else {
            auto proj_Wobs = [&](int wt18, vector<uint32_t> vec) -> vector<uint32_t> {
                const auto& rref = im_rref[wt18]; const auto& pivs = im_pivs[wt18];
                int dim18 = (int)vec.size();
                for (size_t r = 0; r < rref.size(); ++r) {
                    int pc = pivs[r]; uint64_t f = vec[pc]; if (!f) continue;
                    uint64_t mf = prime - f;
                    for (int j = pc; j < dim18; ++j)
                        if (rref[r][j]) vec[j] = (uint32_t)((vec[j] + mf * rref[r][j]) % prime);
                }
                const auto& np = non_pivs[wt18];
                vector<uint32_t> out(np.size());
                for (size_t i = 0; i < np.size(); ++i) out[i] = vec[np[i]];
                return out;
            };

            auto eval_raw_proj = [&](const KerLift& A, const KerLift& B) -> vector<uint32_t> {
                int wt18 = wt_add(WP, wt_add(A.wt, B.wt));
                int nc18 = (int)b18[wt18].size(), dim18 = Q18[wt18].dim_free;
                const auto& red18 = Q18[wt18].red_mat;
                vector<uint64_t> poly18(nc18, 0);
                auto add_prod = [&](const vector<pair<array<int, 6>, uint64_t>>& P1,
                                    const vector<pair<array<int, 6>, uint64_t>>& P2, bool neg) {
                    for (const auto& e1 : P1) for (const auto& e2 : P2) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = e1.first[t] + e2.first[t];
                        int li = loc18[MS[18].find(m18)];
                        uint64_t cf = (e1.second * e2.second) % prime;
                        if (neg) cf = (prime - cf) % prime;
                        poly18[li] += cf;
                    }
                };
                for (int v = 0; v < 6; ++v) { add_prod(A.Qv[v], B.dG[v], false); add_prod(B.Qv[v], A.dG[v], false); }
                add_prod(A.divQ, B.Gnz, true); add_prod(B.divQ, A.Gnz, true);
                vector<uint64_t> acc(dim18, 0);
                for (int li = 0; li < nc18; ++li) {
                    uint64_t cf = poly18[li] % prime; if (!cf) continue;
                    const uint32_t* rptr = &red18[(size_t)li * dim18];
                    for (int fc = 0; fc < dim18; ++fc) if (rptr[fc]) {
                        acc[fc] += cf * rptr[fc];
                        if (acc[fc] >= (1ULL << 58)) acc[fc] %= prime;
                    }
                }
                vector<uint32_t> vec(dim18);
                for (int fc = 0; fc < dim18; ++fc) vec[fc] = (uint32_t)(acc[fc] % prime);
                return proj_Wobs(wt18, move(vec));
            };

            auto prod_Gab = [&](const KerLift& A, const KerLift& B) {
                vector<uint32_t> acc12(MS[12].size(), 0);
                for (const auto& e1 : A.Gnz) for (const auto& e2 : B.Gnz) {
                    array<int, 6> m12; for (int t = 0; t < 6; ++t) m12[t] = e1.first[t] + e2.first[t];
                    int idx12 = MS[12].find(m12);
                    acc12[idx12] = (uint32_t)((acc12[idx12] + e1.second * e2.second) % prime);
                }
                vector<pair<array<int, 6>, uint64_t>> nz;
                for (int i = 0; i < MS[12].size(); ++i) if (acc12[i]) nz.push_back({MS[12].mons[i], acc12[i]});
                return nz;
            };

            vector<vector<uint32_t>> red18_W(G);
            for (int wt18 = 0; wt18 < G; ++wt18) {
                int nc18 = (int)b18[wt18].size(), dim18 = Q18[wt18].dim_free, dimW = (int)non_pivs[wt18].size();
                red18_W[wt18].assign((size_t)nc18 * dimW, 0);
                if (dimW == 0) continue;
                const auto& red18 = Q18[wt18].red_mat;
                #pragma omp parallel for schedule(static)
                for (int li = 0; li < nc18; ++li) {
                    vector<uint32_t> vec(dim18);
                    const uint32_t* rptr = &red18[(size_t)li * dim18];
                    for (int fc = 0; fc < dim18; ++fc) vec[fc] = rptr[fc];
                    auto pw = proj_Wobs(wt18, move(vec));
                    uint32_t* dst = &red18_W[wt18][(size_t)li * dimW];
                    for (int w = 0; w < dimW; ++w) dst[w] = pw[w];
                }
            }

            // BUG 2 FIXED: exhaustive over ALL symmetric pairs when ker <= 14; strictly deduplicated & disjoint when ker > 14!
            vector<pair<int, int>> train_pairs, ver_pairs;
            if (ob2_ker_dim <= 14) {
                for (int a = 0; a < ob2_ker_dim; ++a)
                    for (int b = a; b < ob2_ker_dim; ++b) {
                        train_pairs.push_back({a, b});
                        ver_pairs.push_back({a, b});
                    }
            } else {
                set<pair<int, int>> tr_set, vr_set;
                int avg_dimW = max(1, ob2_dimW / G);
                int target_train = min(max(16, (dimP + 60) / avg_dimW + 4), 32);
                int nd_tr = min(target_train / 2 + 2, ob2_ker_dim);
                for (int a = 0; a < nd_tr; ++a) { tr_set.insert({a, a}); train_pairs.push_back({a, a}); }
                for (int a = nd_tr; a < min(nd_tr + 6, ob2_ker_dim); ++a) { vr_set.insert({a, a}); ver_pairs.push_back({a, a}); }
                uint64_t seed = 123456789ULL;
                int max_pairs = ob2_ker_dim * (ob2_ker_dim + 1) / 2;
                int target_ver = min(16, max(0, max_pairs - target_train));
                int guard = 0;
                while (((int)train_pairs.size() < target_train || (int)ver_pairs.size() < target_ver) && guard++ < 50000) {
                    seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
                    int a = (int)((seed >> 16) % ob2_ker_dim);
                    seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
                    int b = (int)((seed >> 16) % ob2_ker_dim);
                    pair<int, int> pr = {min(a, b), max(a, b)};
                    if (tr_set.count(pr) || vr_set.count(pr)) continue;
                    if ((int)train_pairs.size() < target_train) { tr_set.insert(pr); train_pairs.push_back(pr); }
                    else if ((int)ver_pairs.size() < target_ver) { vr_set.insert(pr); ver_pairs.push_back(pr); }
                }
            }

            vector<vector<vector<uint32_t>>> pair_rows(train_pairs.size());
            #pragma omp parallel for schedule(dynamic)
            for (int pi = 0; pi < (int)train_pairs.size(); ++pi) {
                int a = train_pairs[pi].first, b = train_pairs[pi].second;
                int wt18 = wt_add(WP, wt_add(lifts[a].wt, lifts[b].wt));
                int dimW = (int)non_pivs[wt18].size();
                if (dimW == 0) continue;
                auto rhs = eval_raw_proj(lifts[a], lifts[b]);
                auto Gab = prod_Gab(lifts[a], lifts[b]);
                const auto& rW = red18_W[wt18];
                vector<vector<uint32_t>> rows(dimW, vector<uint32_t>(dimP + 1, 0));
                for (int w = 0; w < dimW; ++w) rows[w][dimP] = rhs[w];
                for (int r = 0; r < dimP; ++r) {
                    const auto& m6 = MS[6].mons[b6[WP][Q6[WP].free_cols[r]]];
                    vector<uint64_t> acc(dimW, 0);
                    for (const auto& gkv : Gab) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = m6[t] + gkv.first[t];
                        const uint32_t* wptr = &rW[(size_t)loc18[MS[18].find(m18)] * dimW];
                        uint64_t cf = gkv.second;
                        for (int w = 0; w < dimW; ++w) if (wptr[w]) {
                            acc[w] += cf * wptr[w];
                            if (acc[w] >= (1ULL << 58)) acc[w] %= prime;
                        }
                    }
                    for (int w = 0; w < dimW; ++w) rows[w][r] = (uint32_t)(acc[w] % prime);
                }
                pair_rows[pi] = move(rows);
            }

            vector<vector<uint32_t>> sys;
            for (auto& pr : pair_rows) for (auto& r : pr) sys.push_back(move(r));
            int nr = (int)sys.size(), rkM = 0;
            vector<int> piv_col;
            for (int c = 0; c < dimP && rkM < nr; ++c) {
                int piv = -1; for (int i = rkM; i < nr; ++i) if (sys[i][c]) { piv = i; break; }
                if (piv == -1) continue;
                swap(sys[rkM], sys[piv]);
                uint64_t invp = M.inv(sys[rkM][c]);
                for (int j = c; j <= dimP; ++j) sys[rkM][j] = (uint32_t)((sys[rkM][j] * invp) % prime);
                for (int i = 0; i < nr; ++i) {
                    if (i == rkM) continue;
                    uint64_t f = sys[i][c]; if (!f) continue; uint64_t mf = prime - f;
                    for (int j = c; j <= dimP; ++j) sys[i][j] = (uint32_t)((sys[i][j] + mf * sys[rkM][j]) % prime);
                }
                piv_col.push_back(c); rkM++;
            }
            bool consistent = true;
            for (int i = rkM; i < nr; ++i) if (sys[i][dimP] != 0) { consistent = false; break; }
            ob2_consistent = consistent ? 1 : 0;
            ob2_rkM = rkM;
            ob2_ver_fail = 0;

            if (consistent && !ver_pairs.empty()) {
                vector<uint32_t> P_coords(dimP, 0);
                for (int i = 0; i < rkM; ++i) P_coords[piv_col[i]] = sys[i][dimP];
                vector<pair<array<int, 6>, uint64_t>> Pnz;
                for (int r = 0; r < dimP; ++r) if (P_coords[r]) Pnz.push_back({MS[6].mons[b6[WP][Q6[WP].free_cols[r]]], P_coords[r]});
                #pragma omp parallel for schedule(dynamic) reduction(+:ob2_ver_fail)
                for (int pi = 0; pi < (int)ver_pairs.size(); ++pi) {
                    int a = ver_pairs[pi].first, b = ver_pairs[pi].second;
                    int wt18 = wt_add(WP, wt_add(lifts[a].wt, lifts[b].wt));
                    int dimW = (int)non_pivs[wt18].size();
                    if (dimW == 0) continue;
                    auto rhs = eval_raw_proj(lifts[a], lifts[b]);
                    auto Gab = prod_Gab(lifts[a], lifts[b]);
                    int nc18 = (int)b18[wt18].size(), dim18 = Q18[wt18].dim_free;
                    const auto& red18 = Q18[wt18].red_mat;
                    vector<uint64_t> poly18(nc18, 0);
                    for (const auto& pkv : Pnz) for (const auto& gkv : Gab) {
                        array<int, 6> m18; for (int t = 0; t < 6; ++t) m18[t] = pkv.first[t] + gkv.first[t];
                        int li = loc18[MS[18].find(m18)];
                        poly18[li] += (pkv.second * gkv.second) % prime;
                    }
                    vector<uint64_t> acc(dim18, 0);
                    for (int li = 0; li < nc18; ++li) {
                        uint64_t cf = poly18[li] % prime; if (!cf) continue;
                        const uint32_t* rptr = &red18[(size_t)li * dim18];
                        for (int fc = 0; fc < dim18; ++fc) if (rptr[fc]) {
                            acc[fc] += cf * rptr[fc];
                            if (acc[fc] >= (1ULL << 58)) acc[fc] %= prime;
                        }
                    }
                    vector<uint32_t> vec(dim18);
                    for (int fc = 0; fc < dim18; ++fc) vec[fc] = (uint32_t)(acc[fc] % prime);
                    auto Pterm = proj_Wobs(wt18, move(vec));
                    bool bad = false;
                    for (int w = 0; w < dimW; ++w) if (Pterm[w] != rhs[w]) { bad = true; break; }
                    if (bad) ob2_ver_fail++;
                }
            }
        }
    }

    cerr << "  [stage] Ob2 done: ker=" << ob2_ker_dim << " dimW=" << ob2_dimW << " rkM=" << ob2_rkM << " cons=" << ob2_consistent << " vfail=" << ob2_ver_fail << " lfail=" << ob2_lift_fails << " (" << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s)" << endl;

    int dim_R24_nonsoc = -1; double dt_r24 = 0.0;
    if (do_r24 && sum_R18 == 426 && fixed_sings == 0) {
        auto tr0 = chrono::steady_clock::now();
        int w_test = is_z22_mode ? 1 : ((W_soc + 1) % G);
        auto [b19, loc19] = partition_by_wt(19);
        auto [b24, loc24] = partition_by_wt(24);
        int nc24 = (int)b24[w_test].size();
        vector<vector<pair<int, uint32_t>>> srows; srows.reserve(40000);
        for (int v = 0; v < 6; ++v) {
            int need19 = wt_sub(w_test, wt_sub(WF, w_eff[v]));
            for (int idx19 : b19[need19]) {
                const auto& m19 = MS[19].mons[idx19];
                vector<pair<int, uint32_t>> row; row.reserve(dF_nz[v].size());
                for (const auto& kv : dF_nz[v]) {
                    array<int, 6> m24; for (int k = 0; k < 6; ++k) m24[k] = m19[k] + kv.first[k];
                    row.push_back({loc24[MS[24].find(m24)], (uint32_t)kv.second});
                }
                srows.push_back(move(row));
            }
        }
        int rk24 = exact_rank_r24_omp(srows, nc24, M);
        dim_R24_nonsoc = nc24 - rk24;
        dt_r24 = chrono::duration<double>(chrono::steady_clock::now() - tr0).count();
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << left << setw(22) << name << " | p=" << setw(5) << prime
         << " | mode=" << (is_z22_mode ? "Z2xZ2" : ("Z" + to_string(G)))
         << " | fixS=" << fixed_sings;
    if (auto_z22) cout << "[" << z22_sings[0] << "," << z22_sings[1] << "," << z22_sings[2] << "]";
    cout << " | R6=" << sum_R6 << " R12=" << sum_R12 << " R18=" << sum_R18
         << " | R24=" << dim_R24_nonsoc << "(" << fixed << setprecision(1) << dt_r24 << "s)"
         << " | dimK=[";
    for (int ci = 0; ci < m_comp; ++ci) cout << (ci ? "," : "") << Ks[ci].size();
    cout << "] rkA=" << rk_A << " | c=[";
    for (int ci = 0; ci < m_comp; ++ci) cout << (ci ? "," : "") << cs[ci];
    cout << "] | c_comb=[" << c_comb[0] << "," << c_comb[1] << "," << c_comb[2] << "]"
         << " | c_inter=" << c_inter
         << " | ker_wt=[";
    for (int k = 0; k < G; ++k) cout << (k ? "," : "") << ker_by_wt[k];
    cout << "] | Ob2(ker=" << ob2_ker_dim << ",dimW=" << ob2_dimW << ",rkM=" << ob2_rkM << ",cons=" << ob2_consistent << ",vfail=" << ob2_ver_fail << ",lfail=" << ob2_lift_fails << ")"
         << " | tot=" << dt << "s" << endl;
}

int main(int argc, char** argv) {
    init_mon_spaces();
    assert(argc >= 4);
    string name = argv[1], path = argv[2];
    int N = atoi(argv[3]);
    string fmt = (argc >= 5) ? argv[4] : "2comp";
    bool do_r24 = (argc >= 6) ? (atoi(argv[5]) != 0) : true;
    bool do_ob2 = (argc >= 7) ? (atoi(argv[6]) != 0) : true;
    run_cert(name, path, N, fmt, do_r24, do_ob2);
    return 0;
}
