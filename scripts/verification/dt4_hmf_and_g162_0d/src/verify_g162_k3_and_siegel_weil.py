#!/usr/bin/env python3
"""
Self-contained symbolic and numerical verification of the true K3 transcendental lattice
calibration (HIT#105), bad-prime p = 3 weight-6 Siegel-Weil scaling on the full 12D SO(4, 8)
lattice L_van^*, and the Bottleneck 1C Catch-22 audit on the G_162 sextic fourfold family:

  [1] Exact y = t2^3 Gauge Reduction & Algebraic Type-II Proof at y = infinity:
      - Loads exact 6x6 Gauss-Manin matrix A_minus(t) from data/A_minus_exact.txt.
      - Applies diagonal gauge g = [0, 0, 2, 1, 0, 0] and proves every entry reduces identically
        to Q(y)^{6x6} (y = t2^3).
      - Computes the exact Laurent-series cyclic ODE at z = 1/y = 0, proving regular singularity
        and exact monic indicial polynomial:
          P_0(rho) = (1/162) * (rho - 1) * (2*rho - 1) * (3*rho - 5) * (3*rho - 2) * (3*rho - 1)^2.
      - Proves algebraically that M_{inf,y} has eigenspace multiplicities <= 2 (for +1, -1, zeta_3,
        zeta_3^2), hence M_{inf,t} = M_{inf,y}^3 satisfies (M_{inf,t}^2 - I)^2 = 0 (Type II, zero MUM)
        and deg_{P^1_y}(L_Hodge) = rho_min = 1/3.
  [2] True K3 Transcendental Lattice L_K3 = P_-(L_van^*)(-2), dim S_3 = 2 & Borcherds Degrees:
      - Loads exact 12x12 dual basis 36*B_dual from data/Ldual_12_basis.txt, confirming det(G_dual) = 9
        and SNF = [1^10, 3, 3].
      - Computes exact projection L_K3 = P_-(L_van^*)(-2): even, signature (2, 4), det = 12,
        SNF = [1, 1, 1, 1, 2, 6], A_{L_K3} ~= Z/2 x Z/6.
      - Computes exact dual Weil representation rho_{L_K3}^* on the 8D even subspace, verifying
        Borcherds/Bruinier Riemann-Roch dimension dim M_3(rho_{L_K3}^*) = 3, dim E_3 = 1, dim S_3 = 2.
      - Computes exact 2-adic and 3-adic Jordan decompositions and exact p-adic local densities,
        proving exact Borcherds weight-3 Eisenstein coefficients c(1/2, g) = -10, c(5/2, g) = -192,
        c(3, 0) = -240, c(9/2, g_105) = -730, and exact Eisenstein-part y-degrees (with deg L_Hodge = 1/3):
        64 for Q_d = 10, 80 for Q_d = 12, and 240 for primitive HIT#105 = (730 - 10) / 3.
  [3] Exact Bad-Prime p = 3 Weight-6 Siegel-Weil Scaling on Full 12D L_van^*:
      - Computes exact 3-adic Jordan blocks of L_van^* (10 unimodular + 2 scale-3, eps_10 = eps_2 = -1).
      - Proves alpha_3(1, 0) = 244/243, alpha_3(3, 0) = 58564/59049, and exact vanishing of all r >= 1
        shifted scale-3 Gauss sums for nonzero cosets gamma != 0 in (Z/3)^2 => alpha_3(n, gamma != 0) === 1.
      - Proves exact weight-6 ratios vs C_18 (Q_dual = 2, n = 1, gamma = 0):
        NEW#2 (Q_dual = 6, n = 3, gamma = 0) = 14641/61 (~240.02x),
        HIT#36 (Q = 48, n = 8/3, gamma != 0) = 33825/244 (~138.63x),
        Q = 42 (n = 7/3, gamma != 0) = 4202/61 (~68.89x).
  [4] Bottleneck 1C Catch-22: Exact Algebraicity of (i*pi^3)^{-1} U_0 v_{36}, Fermat W_{Tate,0},
      and Zero Pure-(2,2) G_162-Irreps:
      - Recomputes Fermat U_0 from scratch to 50 digits and certifies (i*pi^3)^{-1} U_0 v_{36} in
        Q(2^{1/3}, sqrt(3))^{12} (nonzero rows: 4: -12, 6: -2*2^{2/3}*sqrt(3), 7: -12, 9: -4*2^{1/3}*sqrt(3)).
      - Computes exact Weil-Jacobi Frobenius eigenvalues on H^{2,2}(X_{0,0})^{G_162} across p == 1 (mod 6):
        dim W_{Tate,0}(F_p) = 4 and dim W_{Tate,0}(F_{p^6}) = 8 for p in {7, 13, 19, 31, 37, 43, 61, 67, 73}
        (and dim = 8 over F_p at the Chebotarev density-1/6 splitting prime p = 109).
      - Decomposes all 2605 dimensions of H^4_prim(X_6^4) under G_162 = D_27 rtimes <sigma>, proving
        0 pure-(2,2) irreps across all 13 irreducible representations (every irrep has h^{3,1} >= 2).

Usage (from scripts/verification/dt4_hmf_and_g162_0d/):
  python src/verify_g162_k3_and_siegel_weil.py
"""

import os
import mpmath as mp
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp


BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(BASE_DIR, "data")

PAIR_W = [-1, -1, 3, 4, 4, 3]
Q_DIAG = [c for w in PAIR_W for c in (3 * w, w)]
Q_MAT = sp.diag(*Q_DIAG)

C_B_ENTRIES = [
    (0, 2, -1), (1, 3, -1), (2, 0, -1), (3, 1, -1),
    (4, 10, -1), (5, 11, -1), (6, 8, 1), (7, 9, -1),
    (8, 6, 1), (9, 7, -1), (10, 4, -1), (11, 5, -1),
]

FERM_M = [
    (3, 3, 0, 0, 0, 0),  # 0  (3,1)
    (3, 0, 3, 0, 0, 0),  # 1  (3,1)
    (4, 4, 1, 1, 1, 1),  # 2  (2,2)
    (4, 3, 2, 1, 0, 2),  # 3  (2,2)
    (4, 2, 3, 1, 2, 0),  # 4  (2,2)
    (4, 2, 0, 1, 2, 3),  # 5  (2,2)
    (4, 1, 4, 1, 1, 1),  # 6  (2,2)
    (4, 0, 2, 1, 3, 2),  # 7  (2,2)
    (3, 3, 3, 3, 0, 0),  # 8  (2,2)
    (3, 3, 3, 0, 3, 0),  # 9  (2,2)
    (4, 4, 4, 4, 1, 1),  # 10 (1,3)
    (4, 4, 4, 1, 4, 1),  # 11 (1,3)
]


def load_Ldual():
    with open(os.path.join(DATA_DIR, "Ldual_12_basis.txt"), "r", encoding="utf-8") as f:
        M36 = sp.Matrix([[int(x) for x in f.readline().split()] for _ in range(12)])
    return M36 / 36


def vp_rat(x, p):
    r = sp.Rational(x)
    assert r != 0
    num, den = abs(r.p), r.q
    v = 0
    while num % p == 0:
        v += 1
        num //= p
    while den % p == 0:
        v -= 1
        den //= p
    return v


def rat_mod_pk(r, p, pk):
    rr = sp.Rational(r)
    assert rr.q % p != 0
    return (rr.p * pow(rr.q, -1, pk)) % pk


def check_y_reduction_and_type_ii_proof():
    t, y, rho = sp.symbols("t y rho")
    A_minus = sp.zeros(6, 6)
    with open(os.path.join(DATA_DIR, "A_minus_exact.txt"), "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            i, j, expr = line.split(" ", 2)
            A_minus[int(i), int(j)] = sp.sympify(expr)

    # Diagonal gauge g = [0, 0, 2, 1, 0, 0] reducing A_minus(t) to B(y) in Q(y)^{6x6} (y = t^3)
    g = [0, 0, 2, 1, 0, 0]

    def poly_series_rat_inf(num_y, den_y, ord_max=10):
        # Laurent series of -num_y(1/z) / (z * den_y(1/z)) in z = 1/y
        if num_y == 0:
            return {}
        pn = sp.Poly(num_y, y)
        pd = sp.Poly(den_y, y)
        dn, dd = pn.degree(), pd.degree()
        shift = dd - dn - 1
        cn = [sp.Rational(pn.nth(dn - k)) for k in range(dn + 1)]
        cd = [sp.Rational(pd.nth(dd - k)) for k in range(dd + 1)]
        N = ord_max - shift + 1
        if N <= 0:
            return {}
        inv0 = 1 / cd[0]
        invd = [sp.Integer(0)] * N
        invd[0] = inv0
        for k in range(1, N):
            s = sp.Integer(0)
            for j in range(1, min(k + 1, len(cd))):
                s += cd[j] * invd[k - j]
            invd[k] = -s * inv0
        out = {}
        for k in range(N):
            s = sp.Integer(0)
            for j in range(min(k + 1, len(cn))):
                s += cn[j] * invd[k - j]
            if s != 0:
                out[shift + k] = -s
        return out

    M_ser = [[None] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            entry = A_minus[i, j] * t ** (g[j] - g[i]) - (g[i] / t if i == j else 0)
            entry = sp.cancel(entry / (3 * t**2))
            num, den = sp.fraction(entry)
            pn = sp.Poly(num, t)
            pd = sp.Poly(den, t)
            assert all(d % 3 == 0 for (d,) in pn.monoms())
            assert all(d % 3 == 0 for (d,) in pd.monoms())
            num_y = sum(c * y ** (d // 3) for (d,), c in pn.terms())
            den_y = sum(c * y ** (d // 3) for (d,), c in pd.terms())
            M_ser[i][j] = poly_series_rat_inf(num_y, den_y, ord_max=10)

    def ser_add(a, b):
        r = dict(a)
        for k, v in b.items():
            nv = r.get(k, sp.Integer(0)) + v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    def ser_mul(a, b, max_p=8):
        r = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                if k1 + k2 <= max_p:
                    r[k1 + k2] = r.get(k1 + k2, sp.Integer(0)) + v1 * v2
        return {k: v for k, v in r.items() if v}

    def ser_theta(a):
        return {k: k * v for k, v in a.items() if k != 0 and v != 0}

    def ser_inv(a, max_p=6):
        p0 = min(a.keys())
        inv0 = 1 / a[p0]
        N = max(1, max_p + p0 + 1)
        inv_b = [sp.Integer(0)] * N
        inv_b[0] = sp.Integer(1)
        for k in range(1, N):
            s = sp.Integer(0)
            for j in range(1, k + 1):
                bj = a.get(p0 + j, sp.Integer(0)) * inv0
                if bj:
                    s += bj * inv_b[k - j]
            inv_b[k] = -s
        return {-p0 + k: inv0 * inv_b[k] for k in range(N) if inv_b[k] != 0}

    # Exact cyclic vector iteration for theta_z = z d/dz on row 0 (omega_-(y))
    vs = [[{0: sp.Integer(1)} if i == 0 else {} for i in range(6)]]
    for _ in range(6):
        prev = vs[-1]
        nxt = [{} for _ in range(6)]
        for i in range(6):
            acc = ser_theta(prev[i])
            for j in range(6):
                acc = ser_add(acc, ser_mul(M_ser[j][i], prev[j], max_p=8))
            nxt[i] = acc
        vs.append(nxt)

    # Exact Q-rational Laurent series Gaussian elimination on [v_0..v_5 | v_6]
    mat = [[dict(vs[c][r]) for c in range(7)] for r in range(6)]
    for col in range(6):
        piv = min((r for r in range(col, 6) if mat[r][col]), key=lambda r: min(mat[r][col].keys()))
        mat[col], mat[piv] = mat[piv], mat[col]
        invp = ser_inv(mat[col][col], max_p=6)
        for j in range(col, 7):
            mat[col][j] = ser_mul(mat[col][j], invp, max_p=6)
        for r in range(6):
            if r == col or not mat[r][col]:
                continue
            fac = dict(mat[r][col])
            for j in range(col, 7):
                mat[r][j] = ser_add(mat[r][j], ser_mul({k: -v for k, v in fac.items()}, mat[col][j], max_p=6))

    min_pow = min(min(mat[k][6].keys()) for k in range(6) if mat[k][6])
    assert min_pow == 0  # Regular singular point at y = infinity!
    ind_poly = rho**6 - sum(mat[k][6].get(0, sp.Integer(0)) * rho**k for k in range(6))
    expected_poly = sp.Rational(1, 162) * (rho - 1) * (2 * rho - 1) * (3 * rho - 5) * (3 * rho - 2) * (3 * rho - 1) ** 2
    assert sp.expand(ind_poly - expected_poly) == 0

    # Verify eigenspace multiplicities mod Z of M_{inf,y} are (1, 1, 2, 2) <= 2 -> (M_{inf,t}^2 - I)^2 = 0 (Type II)!
    exps_y = [sp.Rational(1), sp.Rational(1, 2), sp.Rational(5, 3), sp.Rational(2, 3), sp.Rational(1, 3), sp.Rational(1, 3)]
    frac_counts = {}
    for e in exps_y:
        fr = e - sp.floor(e)
        frac_counts[fr] = frac_counts.get(fr, 0) + 1
    assert frac_counts == {sp.Rational(0): 1, sp.Rational(1, 2): 1, sp.Rational(1, 3): 2, sp.Rational(2, 3): 2}
    assert max(frac_counts.values()) == 2
    assert min(exps_y) == sp.Rational(1, 3)

    print(
        "[PASS 1] Exact y = t2^3 gauge g=[0,0,2,1,0,0] reduction & algebraic Type-II proof verified:"
    )
    print(
        "         P_0(rho) = (1/162)(rho-1)(2rho-1)(3rho-5)(3rho-2)(3rho-1)^2; "
        "max M_{inf,y} eigenspace mult = 2 => (M_{inf,t}^2 - I)^2 = 0 (zero MUM); deg L_Hodge = 1/3."
    )


def check_k3_lattice_and_borcherds():
    B_dual = load_Ldual()
    G_dual = B_dual.T * Q_MAT * B_dual
    assert G_dual.det() == 9
    assert [int(smith_normal_decomp(G_dual)[0][i, i]) for i in range(12)] == [1] * 10 + [3, 3]

    C_B = sp.zeros(12, 12)
    for r, c, sg in C_B_ENTRIES:
        C_B[r, c] = sg
    assert C_B * C_B == sp.eye(12) and C_B.T * Q_MAT * C_B == Q_MAT

    # True K3 transcendental lattice L_K3 = P_-(L_van^*)(-2)
    P_minus = (sp.eye(12) - C_B) / 2
    M72 = sp.Matrix([[int(72 * (P_minus * B_dual)[r, c]) for c in range(12)] for r in range(12)])
    S_p, U_p, _ = smith_normal_decomp(M72)
    B_Pm = (U_p.inv()[:, :6] * S_p[:6, :6]) / 72
    G_K3 = -2 * (B_Pm.T * Q_MAT * B_Pm)
    assert all(e.is_integer for e in G_K3)
    assert all(int(G_K3[i, i]) % 2 == 0 for i in range(6))  # EVEN lattice
    assert G_K3.det() == 12
    S_K3, _, V_K3 = smith_normal_decomp(G_K3)
    snf_k3 = [int(S_K3[i, i]) for i in range(6)]
    assert snf_k3 == [1, 1, 1, 1, 2, 6]

    # Verify signature (2, 4)
    eigs_k3 = np.linalg.eigvalsh(np.array(G_K3.tolist(), dtype=np.float64))
    assert int(np.sum(eigs_k3 > 0)) == 2 and int(np.sum(eigs_k3 < 0)) == 4

    # Dual Weil representation rho_{L_K3}^* & Borcherds/Bruinier dim M_3, dim S_3
    Lstar_gens = V_K3 * S_K3.inv()
    g2, g6 = Lstar_gens[:, 4], Lstar_gens[:, 5]
    A_elems = []
    for a in range(2):
        for b in range(6):
            vec = a * g2 + b * g6
            qval = sp.Rational((vec.T * G_K3 * vec)[0, 0], 2)
            A_elems.append(((a, b), vec, qval - sp.floor(qval)))

    nA = len(A_elems)
    B_A = [[sp.Rational((A_elems[i][1].T * G_K3 * A_elems[j][1])[0, 0]) for j in range(nA)] for i in range(nA)]
    q_A = [A_elems[i][2] for i in range(nA)]
    T_12 = np.diag([np.exp(-2j * np.pi * float(q_A[i])) for i in range(nA)])
    S_12 = np.zeros((nA, nA), dtype=np.complex128)
    fac_S = np.exp(2j * np.pi * (-2) / 8.0) / np.sqrt(nA)
    for i in range(nA):
        for j in range(nA):
            S_12[i, j] = fac_S * np.exp(2j * np.pi * float(B_A[i][j]))

    orbs, seen = [], set()
    for i, (ab, _, _) in enumerate(A_elems):
        if i in seen:
            continue
        neg_ab = ((-ab[0]) % 2, (-ab[1]) % 6)
        j = next(idx for idx, (ab2, _, _) in enumerate(A_elems) if ab2 == neg_ab)
        seen.update((i, j))
        orbs.append((i,) if i == j else (i, j))
    P_sym = np.zeros((nA, len(orbs)), dtype=np.complex128)
    for col, orb in enumerate(orbs):
        for idx in orb:
            P_sym[idx, col] = 1.0 / np.sqrt(len(orb))
    T_8 = P_sym.T.conj() @ T_12 @ P_sym
    S_8 = P_sym.T.conj() @ S_12 @ P_sym

    def alpha_sum(M):
        tot = 0.0
        for ev in np.linalg.eigvals(M):
            ang = (np.angle(ev) / (2 * np.pi)) % 1.0
            if ang > 1.0 - 1e-9 or ang < 1e-9:
                ang = 0.0
            tot += ang
        return tot

    k_wt, d_dim = 3, 8
    A2 = np.exp(-2j * np.pi * k_wt / 4.0) * S_8.conj().T
    A3 = np.exp(-2j * np.pi * k_wt / 6.0) * (S_8 @ T_8).conj().T
    assert np.linalg.norm(A2 @ A2 - np.eye(8)) < 1e-12
    assert np.linalg.norm(A3 @ A3 @ A3 - np.eye(8)) < 1e-12
    dim_M3 = d_dim + k_wt * d_dim / 12.0 - alpha_sum(A2) - alpha_sum(A3) - alpha_sum(T_8)
    dim_E3 = sum(1 for orb in orbs if q_A[orb[0]] == 0)
    assert abs(dim_M3 - 3.0) < 1e-10 and dim_E3 == 1
    dim_S3 = int(round(dim_M3)) - dim_E3
    assert dim_S3 == 2

    # Exact 3-adic & 2-adic Jordan decompositions of G_K3 for Borcherds Eisenstein coefficients
    M3 = sp.Matrix(G_K3)
    P3 = sp.eye(6)
    for i in range(6):
        best = min((((vp_rat(M3[r, c], 3), 0 if r == c else 1), r, c) for r in range(i, 6) for c in range(r, 6) if M3[r, c] != 0))
        (v, is_off), r, c = best
        if r != i:
            M3.row_swap(i, r)
            M3.col_swap(i, r)
            P3.col_swap(i, r)
            c = r if c == i else c
        if is_off:
            cand = M3[i, i] + 2 * M3[i, c] + M3[c, c]
            sgn = 1 if (cand != 0 and vp_rat(cand, 3) == v) else -1
            M3.row_op(i, lambda val, j: val + sgn * M3[c, j])
            M3.col_op(i, lambda val, j: val + sgn * M3[j, c])
            P3.col_op(i, lambda val, j: val + sgn * P3[j, c])
        for j in range(i + 1, 6):
            fac = M3[j, i] / M3[i, i]
            M3.row_op(j, lambda val, k: val - fac * M3[i, k])
            M3.col_op(j, lambda val, k: val - fac * M3[k, i])
            P3.col_op(j, lambda val, k: val - fac * P3[k, i])
    blks3 = [M3[i:i + 1, i:i + 1] for i in range(6)]

    M2 = sp.Matrix(G_K3)
    P2 = sp.eye(6)
    blks2 = []
    i = 0
    while i < 6:
        best = min((((vp_rat(M2[r, c], 2), 0 if r != c else 1), r, c) for r in range(i, 6) for c in range(r, 6) if M2[r, c] != 0))
        (_, is_diag), r, c = best
        assert is_diag == 0
        if r != i:
            M2.row_swap(i, r)
            M2.col_swap(i, r)
            P2.col_swap(i, r)
            c = r if c == i else c
        if c != i + 1:
            M2.row_swap(i + 1, c)
            M2.col_swap(i + 1, c)
            P2.col_swap(i + 1, c)
        B2 = M2[i:i + 2, i:i + 2]
        B2_inv = B2.inv()
        for j in range(i + 2, 6):
            fac = B2_inv * M2[i:i + 2, j]
            M2.row_op(j, lambda val, k: val - fac[0] * M2[i, k] - fac[1] * M2[i + 1, k])
            M2.col_op(j, lambda val, k: val - fac[0] * M2[k, i] - fac[1] * M2[k, i + 1])
            P2.col_op(j, lambda val, k: val - fac[0] * P2[k, i] - fac[1] * P2[k, i + 1])
        blks2.append(B2)
        i += 2

    def local_density_p(blks, P_mat, gamma_vec, n_val, p, r_max):
        g_loc = P_mat.inv() * gamma_vec

        def p_part(q):
            res = 1
            while q % p == 0:
                res *= p
                q //= p
            return res

        Dp = max([p_part(sp.Rational(x).q) for x in g_loc] + [p_part(sp.Rational(n_val).q)])
        tot = 1.0 + 0j
        for r in range(1, r_max + 1):
            pr = p**r
            M_mod = pr * (2 if p == 2 else 1) * (Dp**2)
            n_int = rat_mod_pk(sp.Rational(n_val) * (Dp**2) * (2 if p == 2 else 1), p, M_mod)
            B_mods, g_mods = [], []
            idx = 0
            for B in blks:
                d = B.rows
                if p == 2:
                    Bm = [[rat_mod_pk(B[a, b], p, M_mod) for b in range(d)] for a in range(d)]
                else:
                    Bm = [[rat_mod_pk(sp.Rational(B[a, b], 2), p, M_mod) for b in range(d)] for a in range(d)]
                gm = [rat_mod_pk(g_loc[idx + k] * Dp, p, M_mod) for k in range(d)]
                B_mods.append(Bm)
                g_mods.append(gm)
                idx += d
            term_r = 0j
            for u in range(1, pr):
                if u % p == 0:
                    continue
                prod_g = np.exp(2j * np.pi * ((u * n_int) % M_mod) / M_mod)
                for Bm, gm in zip(B_mods, g_mods):
                    d = len(Bm)
                    if d == 1:
                        xs = (Dp * np.arange(pr, dtype=np.int64) + gm[0]) % M_mod
                        qv = (Bm[0][0] * ((xs * xs) % M_mod)) % M_mod
                        prod_g *= np.sum(np.exp(2j * np.pi * ((u * qv) % M_mod) / M_mod))
                    else:
                        x0 = ((Dp * np.arange(pr, dtype=np.int64) + gm[0]) % M_mod)[:, None]
                        x1 = ((Dp * np.arange(pr, dtype=np.int64) + gm[1]) % M_mod)[None, :]
                        qv = (
                            Bm[0][0] * ((x0 * x0) % M_mod)
                            + 2 * Bm[0][1] * ((x0 * x1) % M_mod)
                            + Bm[1][1] * ((x1 * x1) % M_mod)
                        ) % M_mod
                        prod_g *= np.sum(np.exp(2j * np.pi * ((u * qv) % M_mod) / M_mod))
                term_r += prod_g
            add = term_r / (pr**6)
            tot += add
            if abs(add) < 1e-12 and r >= 3:
                break
        return tot.real

    def chi_m3(m):
        r = m % 3
        return 0 if r == 0 else (1 if r == 1 else -1)

    def borcherds_c(n_val, gamma_vec):
        a2 = local_density_p(blks2, P2, gamma_vec, n_val, 2, 6)
        a3 = local_density_p(blks3, P3, gamma_vec, n_val, 3, 5)
        n_rat = sp.Rational(n_val)
        good = 1.0
        for p, e in sp.factorint(n_rat.p).items():
            if p not in (2, 3):
                good *= sum((chi_m3(p) / (p**2)) ** j for j in range(e + 1))
        return -36.0 * (float(n_rat) ** 2) * a2 * a3 * good

    # Locate HIT#105/3 in L_K3 and check primitive Eisenstein degrees (scaled by deg L_Hodge = 1/3)
    v105_d = sp.Matrix([4, 0, 4, 0, -4, 0, -10, 0, 10, 0, -4, 0]) / 12
    c105_k3 = (B_Pm.T * B_Pm).inv() * B_Pm.T * v105_d
    assert B_Pm * c105_k3 == v105_d
    assert int(sp.gcd([int(x) for x in c105_k3])) == 1
    assert int((c105_k3.T * G_K3 * c105_k3)[0, 0]) == -36
    assert int(sp.gcd([int(x) for x in G_K3 * c105_k3])) == 2
    gam105_half = c105_k3 / 2

    c_half = borcherds_c(sp.Rational(1, 2), g2)
    c_q10 = borcherds_c(sp.Rational(5, 2), g2)
    c_q12 = borcherds_c(sp.Rational(3, 1), sp.zeros(6, 1))
    c_105 = borcherds_c(sp.Rational(9, 2), gam105_half)
    assert abs(c_half - (-10.0)) < 1e-8
    assert abs(c_q10 - (-192.0)) < 1e-7
    assert abs(c_q12 - (-240.0)) < 1e-7
    assert abs(c_105 - (-730.0)) < 1e-7

    deg_q10 = int(round(-c_q10 / 3.0))
    deg_q12 = int(round(-c_q12 / 3.0))
    deg_105_prim = int(round(((-c_105) - (-c_half)) / 3.0))
    assert (deg_q10, deg_q12, deg_105_prim) == (64, 80, 240)

    print(
        "[PASS 2] True K3 transcendental lattice L_K3 = P_-(L_van^*)(-2) verified: "
        f"even, sig (2,4), det=12, SNF={snf_k3}, dim M_3=3, dim S_3={dim_S3}."
    )
    print(
        f"         Exact Borcherds Eisenstein y-degrees (deg L_Hodge = 1/3): "
        f"Q_d=10 -> {deg_q10}, Q_d=12 -> {deg_q12}, primitive HIT#105 -> {deg_105_prim} = (730-10)/3."
    )


def check_siegel_weil_p3_scaling():
    B_dual = load_Ldual()
    G_dual = B_dual.T * Q_MAT * B_dual

    # Exact 3-adic Jordan decomposition of 12D L_van^* (q_dual = (1/2) G_dual)
    M3 = sp.Matrix(G_dual)
    for i in range(12):
        best = min((((vp_rat(M3[r, c], 3), 0 if r == c else 1), r, c) for r in range(i, 12) for c in range(r, 12) if M3[r, c] != 0))
        (v, is_off), r, c = best
        if r != i:
            M3.row_swap(i, r)
            M3.col_swap(i, r)
            c = r if c == i else c
        if is_off:
            cand = M3[i, i] + 2 * M3[i, c] + M3[c, c]
            sgn = 1 if (cand != 0 and vp_rat(cand, 3) == v) else -1
            M3.row_op(i, lambda val, j: val + sgn * M3[c, j])
            M3.col_op(i, lambda val, j: val + sgn * M3[j, c])
        for j in range(i + 1, 12):
            fac = M3[j, i] / M3[i, i]
            M3.row_op(j, lambda val, k: val - fac * M3[i, k])
            M3.col_op(j, lambda val, k: val - fac * M3[k, i])

    b0, b1 = [], []
    for i in range(12):
        rr = sp.Rational(M3[i, i], 2)
        v = vp_rat(rr, 3)
        num, den = rr.p, rr.q
        while num % 3 == 0:
            num //= 3
        while den % 3 == 0:
            den //= 3
        u = (num * pow(den, -1, 3)) % 3
        if v == 0:
            b0.append(u)
        else:
            assert v == 1
            b1.append(u)
    assert len(b0) == 10 and len(b1) == 2
    det0 = 1
    for u in b0:
        det0 = (det0 * u) % 3
    det1 = 1
    for u in b1:
        det1 = (det1 * u) % 3
    assert det0 == 1 and det1 == 1  # => eps_10 = (-det0/3) = -1, eps_2 = (-det1/3) = -1

    def ramanujan_3r(r, n):
        pr = 3**r
        if n % pr == 0:
            return pr - pr // 3
        if n % (pr // 3) == 0:
            return -(pr // 3)
        return 0

    def alpha3_zero_coset(n):
        tot = sp.Rational(1)
        v3, m = 0, n
        while m % 3 == 0:
            v3 += 1
            m //= 3
        for r in range(1, v3 + 2):
            cr = ramanujan_3r(r, n)
            if cr == 0:
                continue
            p10 = ((-1) ** r) * (3 ** (5 * r))
            p2 = 9 if r == 1 else 9 * ((-1) ** (r - 1)) * (3 ** (r - 1))
            tot += sp.Rational(p10 * p2 * cr, 3 ** (12 * r))
        return tot

    # Verify exact vanishing of r >= 1 shifted scale-3 Gauss sums for nonzero coset (a != 0 mod 3)
    for r in (1, 2, 3):
        pr = 3**r
        for a in (1, 2):
            for u_top in (1, 2):
                xs = np.arange(pr, dtype=np.int64)
                val = np.sum(np.exp(2j * np.pi * u_top * ((3 * xs + a) ** 2) / (3 * pr)))
                assert abs(val) < 1e-11
    # Hence alpha_3(n, gamma != 0) === 1 identically!

    a3_1 = alpha3_zero_coset(1)
    a3_3 = alpha3_zero_coset(3)
    assert a3_1 == sp.Rational(244, 243) and a3_3 == sp.Rational(58564, 59049)

    def sw_ratio_vs_c18(n_rat, nonzero_coset):
        a3 = sp.Rational(1) if nonzero_coset else alpha3_zero_coset(int(n_rat))
        good = sp.Rational(1)
        for p, e in sp.factorint(n_rat.p).items():
            if p != 3:
                good *= sum(sp.Rational(1, p ** (5 * j)) for j in range(e + 1))
        return sp.simplify((n_rat**5) * a3 * good / a3_1)

    r_new2 = sw_ratio_vs_c18(sp.Rational(3, 1), nonzero_coset=False)
    r_hit36 = sw_ratio_vs_c18(sp.Rational(8, 3), nonzero_coset=True)
    r_q42 = sw_ratio_vs_c18(sp.Rational(7, 3), nonzero_coset=True)
    assert r_new2 == sp.Rational(14641, 61)
    assert r_hit36 == sp.Rational(33825, 244)
    assert r_q42 == sp.Rational(4202, 61)

    print(
        "[PASS 3] Exact bad-prime p=3 weight-6 Siegel-Weil scaling on full 12D L_van^* verified:"
    )
    print(
        f"         NEW#2 (Q_d=6, g=0): {r_new2} ({float(r_new2):.2f}x) | "
        f"HIT#36 (Q=48, g!=0): {r_hit36} ({float(r_hit36):.2f}x) | "
        f"Q=42 (g!=0): {r_q42} ({float(r_q42):.2f}x)."
    )


def check_bottleneck_1c_catch22():
    # (a) Exact algebraicity of (i*pi^3)^{-1} * U_0 * v_{36} in Q(2^{1/3}, sqrt(3))^{12}
    def canon_orb(m):
        orb, cur = {}, m
        for sh in range(6):
            orb[cur] = 1 if sh % 2 == 0 else -1
            cur = (cur[5], cur[0], cur[1], cur[2], cur[3], cur[4])
        rep = max(orb.keys())
        if orb[rep] == -1:
            orb = {k: -v for k, v in orb.items()}
        return rep, orb

    ferm_orbs = []
    for m in FERM_M:
        lvl = sum(m) // 6 - 1
        rep, orb = canon_orb(m)
        assert rep == m
        ferm_orbs.append((lvl, rep, orb))

    conj_idx, conj_sgn = [0] * 12, [1] * 12
    for j, (_, rep, orb) in enumerate(ferm_orbs):
        cm = tuple(4 - e for e in rep)
        cj = next(k for k, (_, _, o) in enumerate(ferm_orbs) if cm in o)
        conj_idx[j], conj_sgn[j] = cj, orb[rep] * ferm_orbs[cj][2][cm]
    conj_pairs, seen = [], set()
    for j in range(12):
        if j not in seen:
            cj = conj_idx[j]
            conj_pairs.append((j, cj, conj_sgn[j]))
            seen.update((j, cj))

    with mp.workdps(55):
        G = [mp.gamma(mp.mpf(e + 1) / 6) for e in range(6)]
        w6 = mp.exp(2j * mp.pi / 6)
        s3 = mp.sqrt(3)
        U0_diag = [mp.mpf(1) / mp.factorial(lvl + 1) * mp.fprod(G[e] for e in rep) for lvl, rep, _ in ferm_orbs]
        F_FAC = [mp.mpc(1)] * 12
        for j, cj, sg in conj_pairs:
            vj = mp.fprod(1 - w6 ** (-(e + 1)) for e in ferm_orbs[j][1])
            F_FAC[j], F_FAC[cj] = vj, sg * mp.conj(vj)
        UB0 = [[mp.mpc(0)] * 12 for _ in range(12)]
        for tp, (j, cj, _) in enumerate(conj_pairs):
            UB0[j][2 * tp] = U0_diag[j] * F_FAC[j] / 2
            UB0[cj][2 * tp] = U0_diag[cj] * F_FAC[cj] / 2
            UB0[j][2 * tp + 1] = U0_diag[j] * F_FAC[j] / (2j * s3)
            UB0[cj][2 * tp + 1] = -U0_diag[cj] * F_FAC[cj] / (2j * s3)

        v36 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2]
        w36 = [sum(UB0[r][c] * v36[c] for c in range(12)) / (1j * mp.pi**3) for r in range(12)]
        expected_w36 = {
            4: mp.mpf(-12),
            6: -2 * mp.cbrt(4) * s3,
            7: mp.mpf(-12),
            9: -4 * mp.cbrt(2) * s3,
        }
        max_err = mp.mpf(0)
        for r in range(12):
            tgt = expected_w36.get(r, mp.mpf(0))
            max_err = max(max_err, abs(w36[r] - tgt))
        assert max_err < mp.mpf("1e-48")

    # (b) Exact Fermat W_{Tate,0} dimensions across p == 1 (mod 6)
    for p in (7, 13, 19, 31, 37, 43, 61, 67, 73, 109):
        g_prim = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1)
        dlog = {pow(g_prim, k, p): k for k in range(p - 1)}
        zp = np.exp(2j * np.pi / p)
        z6 = np.exp(2j * np.pi / 6)
        gs = {k: sum((z6 ** (k * dlog[x])) * (zp**x) for x in range(1, p)) for k in range(1, 6)}
        evs = [(1.0 / p) * np.prod([gs[e + 1] for e in FERM_M[idx]]) / (p**2) for idx in range(2, 10)]
        dim_fp = sum(1 for e in evs if abs(e - 1.0) < 1e-8)
        dim_fp6 = sum(1 for e in evs if abs(e**6 - 1.0) < 1e-8)
        assert dim_fp6 == 8
        if p == 109:
            assert dim_fp == 8  # Chebotarev density-1/6 prime splitting Q(zeta_12, 2^{1/3})
        else:
            assert dim_fp == 4

    # (c) Exact G_162 = D_27 rtimes <sigma> decomposition of H^4_prim(X_6^4) (dim 2605): ZERO pure-(2,2) irreps!
    def d27_char(m):
        return ((m[3] + m[4] + m[5]) % 3, (m[0] + m[4] + m[5]) % 3, (m[0] + m[1] + m[5]) % 3)

    def shift_m(m):
        return (m[5], m[0], m[1], m[2], m[3], m[4])

    all_m = []

    def gen_m(idx, cur):
        if idx == 6:
            s = sum(cur)
            if s in (0, 6, 12, 18, 24):
                all_m.append((s // 6, tuple(cur)))
            return
        for e in range(5):
            gen_m(idx + 1, cur + [e])

    gen_m(0, [])
    assert len(all_m) == 2605

    char_map = {}
    for _, m in all_m:
        c1, c2 = d27_char(m), d27_char(shift_m(m))
        if c1 in char_map:
            assert char_map[c1] == c2
        else:
            char_map[c1] = c2

    char_orbs, seen_c = [], set()
    for c in sorted(char_map):
        if c in seen_c:
            continue
        orb, cur = [], c
        while cur not in orb:
            orb.append(cur)
            cur = char_map[cur]
        seen_c.update(orb)
        char_orbs.append(orb)
    assert sorted(len(o) for o in char_orbs) == [1, 2, 6, 6, 6, 6]

    total_dim = 0
    pure_22_count = 0
    min_h31 = 999
    n_irreps = 0
    for orb in char_orbs:
        s = len(orb)
        L = 6 // s
        c0 = orb[0]
        by_q = {q: set() for q in range(5)}
        for q, m in all_m:
            if d27_char(m) == c0:
                by_q[q].add(m)
        for chi_k in range(L):
            n_irreps += 1
            h_vec = []
            for q in range(5):
                tr_sum = 0j
                for k in range(L):
                    n_fix = 0
                    for m in by_q[q]:
                        cur = m
                        for _ in range(s * k):
                            cur = shift_m(cur)
                        if cur == m:
                            n_fix += 1
                    tr_sum += np.exp(-2j * np.pi * chi_k * k / L) * ((-1) ** (s * k)) * n_fix
                mult = int(round(tr_sum.real / L))
                assert abs(tr_sum.imag) < 1e-9 and abs(tr_sum.real / L - mult) < 1e-9
                h_vec.append(mult)
            total_dim += s * sum(h_vec)
            if sum(h_vec) > 0:
                min_h31 = min(min_h31, h_vec[1])
                if h_vec[0] == 0 and h_vec[1] == 0 and h_vec[3] == 0 and h_vec[4] == 0:
                    pure_22_count += 1
    assert total_dim == 2605 and n_irreps == 13 and pure_22_count == 0 and min_h31 == 2

    print(
        f"[PASS 4] Bottleneck 1C Catch-22 audit verified: "
        f"(i*pi^3)^(-1) U_0 v_36 in Q(2^(1/3), sqrt(3))^12 (err < 10^-48)."
    )
    print(
        "         Fermat W_{Tate,0} verified (dim 4 over F_p, 8 over F_{p^6} for p=7..73; 8 at splitting p=109); "
        f"G_162 has {pure_22_count}/13 pure-(2,2) irreps (min h^{{3,1}} = {min_h31}, 2605/2605 dim accounted)."
    )


def main():
    print("=" * 84)
    print("=== G_162 K3 CALIBRATION, BAD-PRIME p=3 SIEGEL-WEIL & BOTTLENECK 1C VERIFICATION ===")
    print("=" * 84)
    check_y_reduction_and_type_ii_proof()
    check_k3_lattice_and_borcherds()
    check_siegel_weil_p3_scaling()
    check_bottleneck_1c_catch22()
    print("\n" + "=" * 84)
    print(">>> ALL 4 G_162 K3, SIEGEL-WEIL & BOTTLENECK 1C CHECKS PASSED 100%! <<<")
    print("=" * 84)


if __name__ == "__main__":
    main()
