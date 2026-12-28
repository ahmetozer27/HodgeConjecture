// Deterministic exact F_p Jacobian ring R^{25} = 0 smoothness certifier across all 27 D_{27}-characters
// for the G_{162}-invariant sextic fourfold family X_{t1, t2} subset P^5:
//   F(x) = sum_{i=0}^5 x_i^6 + t1 * sum_{i=0}^5 x_i^3 x_{i+1}^3 + t2 * (u0^2 u1 + u1^2 u2 + u2^2 u0)
// where u_k = x_k x_{k+3}.
// By Macaulay's theorem, the socle degree of a smooth sextic in P^5 is 6*(6-2) = 24, so
// dim R^{25} = 0 over F_p rigorously certifies unconditional smoothness of X_{t1, t2} over F_p-bar.
//
// Compile (Linux / Windows GCC):   g++ -O3 -std=c++17 -fopenmp src/verify_smoothness_r25.cpp -o verify_smoothness_r25
// Compile (macOS Apple Clang):     clang++ -O3 -std=c++17 src/verify_smoothness_r25.cpp -o verify_smoothness_r25
// Run:                             ./verify_smoothness_r25

#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <iomanip>
#include <string>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

struct MonSpace {
    int deg;
    vector<array<int, 6>> mons;
    MonSpace(int d = 0) : deg(d) {
        array<int, 6> cur{};
        gen(0, d, cur);
    }
    void gen(int v, int rem, array<int, 6>& cur) {
        if (v == 5) { cur[5] = rem; mons.push_back(cur); return; }
        for (int e = rem; e >= 0; --e) { cur[v] = e; gen(v + 1, rem - e, cur); }
    }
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

inline int d27_wt(const array<int, 6>& m) {
    int w0 = (m[3] + m[4] + m[5]) % 3;
    int w1 = (m[0] + m[4] + m[5]) % 3;
    int w2 = (m[0] + m[1] + m[5]) % 3;
    return w0 * 9 + w1 * 3 + w2;
}

template<int P>
int check_dim_R25(int t1, int t2, const MonSpace& M20, const MonSpace& M25,
                  const vector<vector<int>>& b20, const vector<vector<int>>& b25,
                  const vector<int>& loc25, const vector<pair<int, int>>& w_orbits) {
    int inv_tbl[P];
    inv_tbl[0] = 0;
    for (int a = 1; a < P; ++a) {
        int iv = 1;
        while ((a * iv) % P != 1) iv++;
        inv_tbl[a] = iv;
    }

    vector<pair<array<int, 6>, int>> dF[6];
    auto add_term = [&](array<int, 6> m, int cf) {
        cf = ((cf % P) + P) % P;
        if (!cf) return;
        for (int v = 0; v < 6; ++v) if (m[v] > 0) {
            auto dm = m; dm[v]--;
            int c = (cf * m[v]) % P;
            if (c) dF[v].push_back({dm, c});
        }
    };
    for (int i = 0; i < 6; ++i) { array<int, 6> m{}; m[i] = 6; add_term(m, 1); }
    for (int i = 0; i < 6; ++i) { array<int, 6> m{}; m[i] = 3; m[(i + 1) % 6] = 3; add_term(m, t1); }
    add_term({2, 1, 0, 2, 1, 0}, t2);
    add_term({0, 2, 1, 0, 2, 1}, t2);
    add_term({1, 0, 2, 1, 0, 2}, t2);

    int wt_e[6];
    for (int v = 0; v < 6; ++v) { array<int, 6> e{}; e[v] = 1; wt_e[v] = d27_wt(e); }
    auto add_w = [](int a, int b) {
        int a0 = a / 9, a1 = (a / 3) % 3, a2 = a % 3;
        int b0 = b / 9, b1 = (b / 3) % 3, b2 = b % 3;
        return ((a0 + b0) % 3) * 9 + ((a1 + b1) % 3) * 3 + ((a2 + b2) % 3);
    };
    int max_b20 = 0;
    for (int w = 0; w < 27; ++w) max_b20 = max(max_b20, (int)b20[w].size());

    int total_def = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total_def)
    for (int oi = 0; oi < (int)w_orbits.size(); ++oi) {
        int w = w_orbits[oi].first, mult = w_orbits[oi].second;
        int ncols = (int)b25[w].size();
        vector<vector<pair<int, uint8_t>>> rows;
        rows.reserve(6 * max_b20);
        for (int idx_local = 0; idx_local < max_b20; ++idx_local) {
            for (int v = 0; v < 6; ++v) {
                int need20 = add_w(w, wt_e[v]);
                if (idx_local >= (int)b20[need20].size()) continue;
                const auto& m20 = M20.mons[b20[need20][idx_local]];
                vector<pair<int, uint8_t>> r;
                r.reserve(dF[v].size());
                for (const auto& kv : dF[v]) {
                    array<int, 6> m25;
                    for (int k = 0; k < 6; ++k) m25[k] = m20[k] + kv.first[k];
                    r.push_back({loc25[M25.find(m25)], (uint8_t)kv.second});
                }
                rows.push_back(move(r));
            }
        }
        vector<vector<pair<int, uint8_t>>> piv(ncols);
        vector<uint8_t> work(ncols, 0);
        int rk = 0;
        for (const auto& r : rows) {
            if (rk == ncols) break;
            int first = ncols;
            for (const auto& kv : r) {
                work[kv.first] = kv.second;
                if (kv.first < first) first = kv.first;
            }
            int cur = first;
            while (cur < ncols) {
                uint8_t f = work[cur];
                if (!f) { cur++; continue; }
                if (!piv[cur].empty()) {
                    uint8_t mf = P - f;
                    for (const auto& pk : piv[cur])
                        work[pk.first] = (uint8_t)((work[pk.first] + mf * pk.second) % P);
                    work[cur] = 0;
                    cur++;
                } else {
                    uint8_t iv = (uint8_t)inv_tbl[f];
                    vector<pair<int, uint8_t>> np;
                    np.push_back({cur, 1});
                    work[cur] = 0;
                    for (int j = cur + 1; j < ncols; ++j)
                        if (work[j]) {
                            np.push_back({j, (uint8_t)((work[j] * iv) % P)});
                            work[j] = 0;
                        }
                    piv[cur] = move(np);
                    rk++;
                    break;
                }
            }
        }
        total_def += mult * (ncols - rk);
    }
    return total_def;
}

int main() {
    MonSpace M20(20), M25(25);
    vector<vector<int>> b20(27), b25(27);
    vector<int> loc25(M25.mons.size());
    for (size_t i = 0; i < M20.mons.size(); ++i) b20[d27_wt(M20.mons[i])].push_back((int)i);
    for (size_t i = 0; i < M25.mons.size(); ++i) {
        int w = d27_wt(M25.mons[i]);
        loc25[i] = (int)b25[w].size();
        b25[w].push_back((int)i);
    }
    // Group the 27 D_{27}-characters into 6 orbits under cyclic shift sigma: x_i -> x_{i+1}
    int perm_w[27];
    for (int w = 0; w < 27; ++w) {
        const auto& m = M25.mons[b25[w][0]];
        array<int, 6> sm = {m[5], m[0], m[1], m[2], m[3], m[4]};
        perm_w[w] = d27_wt(sm);
    }
    vector<bool> seen(27, false);
    vector<pair<int, int>> w_orbits;
    for (int w = 0; w < 27; ++w) if (!seen[w]) {
        int cnt = 0, cur = w;
        while (!seen[cur]) { seen[cur] = true; cnt++; cur = perm_w[cur]; }
        w_orbits.push_back({w, cnt});
    }

    cout << "=========================================================================\n";
    cout << "=== EXACT F_p JACOBIAN RING R^{25} SMOOTHNESS CERTIFIER (ALL 27 D_27) ===\n";
    cout << "=========================================================================\n";
    cout << "  Orbit count = " << w_orbits.size() << " (total characters = 27)\n\n";

    struct Case { string lbl; int p, t1, t2; bool expect_smooth; };
    vector<Case> cases = {
        // Negative-control singular check (caught in audit: GM-only checks miss 108 A_1-nodes!)
        {"SINGULAR_CTRL_X01_p7",     7,  0,  1, false},
        // C_18 non-split node mod 7 (lifts over Z_49)
        {"C18_NODE_1_1_p7",          7,  1,  1, true},
        // C_hidden generic simple points mod 13
        {"CHIDDEN_SIMP_1_2_p13",    13,  1,  2, true},
        {"CHIDDEN_SIMP_1_7_p13",    13,  1,  7, true},
        // Off-C_18 calibration controls mod 19
        {"OFF_CTRL_1_1_p19",        19,  1,  1, true},
        {"OFF_CTRL_3_4_p19",        19,  3,  4, true},
        // C_18 points mod 19, 31, 37, 43
        {"C18_SIMP_3_2_p19",        19,  3,  2, true},
        {"C18_NODE_7_4_p19",        19,  7,  4, true},
        {"C18_SIMP_14_2_p31",       31, 14,  2, true},
        {"C18_SIMP_1_17_p37",       37,  1, 17, true},
        {"C18_SIMP_6_3_p37",        37,  6,  3, true},
        {"C18_SIMP_13_6_p37",       37, 13,  6, true},
        {"C18_SIMP_16_2_p37",       37, 16,  2, true},
        {"C18_SIMP_3_20_p43",       43,  3, 20, true},
        {"C18_SIMP_8_10_p43",       43,  8, 10, true},
    };

    int fails = 0;
    for (const auto& c : cases) {
        int def = -1;
        if (c.p == 7)       def = check_dim_R25<7>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        else if (c.p == 13) def = check_dim_R25<13>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        else if (c.p == 19) def = check_dim_R25<19>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        else if (c.p == 31) def = check_dim_R25<31>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        else if (c.p == 37) def = check_dim_R25<37>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        else if (c.p == 43) def = check_dim_R25<43>(c.t1, c.t2, M20, M25, b20, b25, loc25, w_orbits);
        bool smooth = (def == 0);
        bool ok = (smooth == c.expect_smooth);
        if (!ok) fails++;
        cout << "  " << left << setw(24) << c.lbl
             << " p=" << setw(2) << c.p
             << " (t1=" << setw(2) << c.t1 << ", t2=" << setw(2) << c.t2 << ")"
             << " | dim R^{25} = " << setw(4) << def
             << " | " << (smooth ? "SMOOTH_Fpbar" : "SINGULAR    ")
             << " | " << (ok ? "PASS" : "FAIL") << "\n";
    }
    cout << "\nSummary: " << (cases.size() - fails) << "/" << cases.size() << " checks passed.\n";
    return fails == 0 ? 0 : 1;
}
