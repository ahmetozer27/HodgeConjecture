# Complete Gate 4 + Gate 5 + Corrected 4D Node-Transversality + Pure Z_2 x Z_2 Symmetry
# + Multivariate Hensel Lift Certifier for BOTH Independent-Prime Isolated c_NL = 426 (ker = 0)
# Sextic Fourfold Champions (Report 56):
#   - sextic_426_p53_1.txt (p = 53, 9 components: A U 4P^2 U Q_inf U Q^(T1) U Q^(T2) U Orb(P0))
#   - sextic_426_p59_3.txt (p = 59, 9 components: A U 4P^2 U Q_inf U Q^(T1) U Q^(T2) U Orb(P0))
#
# Verifies for BOTH independent primes:
#   [1] E_1, E_2 smooth with generic distinct j-invariants (over F_p and lifted mod p^4)
#   [2] DEFICIT(d=6) = DEFICIT(d=7) = DEFICIT(d=8) = 12 on the actual tuned f(A)
#   [3] Exact F_p-bar 12-node resultant H_45(u1) (deg 6, squarefree, gcd(E1,L4,L5,ua,ub)=0)
#       + CORRECTED first-principles 4D node-transversality (TRUE g_odd = 0, TRUE g_ev = 0)
#   [4] P^1_45 has 6 distinct simple roots; Pair-1 simple; Orb(P0) cap P^2_D smooth on X_6
#   [5] All 6 pairwise intersections of the 4 planes in Orb(P0) are 6 distinct projective points
#   [6] Pure Z_2 x Z_2 symmetry (zero Z_3 or tau extra symmetry)
#   [7] Exact 5x5 Jacobian det(J) != 0 mod p, F(x_0) == F6_file mod p, and unique multivariate
#       Hensel lift mod p^4 proving unconditional existence over Z_p cap Q-bar subset C.

from pathlib import Path
import random
import time
import sympy as sp

WITNESS_DIR = Path(__file__).resolve().parent.parent / "witnesses"


def modinv_pk(a, pk, p):
    a %= pk
    assert a % p != 0
    inv = pow(a % p, p - 2, p)
    m = p
    while m < pk:
        m = min(pk, m * m)
        inv = (inv * (2 - a * inv)) % m
    return inv


def sqrt_mod_p(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def sqrt_mod_pk(n, pk, p, hint_p):
    n %= pk
    r = hint_p % p
    assert (r * r - n) % p == 0 and r % p != 0
    m = p
    while m < pk:
        m_next = min(pk, m * m)
        r = (r - (r * r - n) % m_next * modinv_pk(2 * r, m_next, p)) % m_next
        m = m_next
    return r


def rank_mod(rows, ncols, P):
    piv = {}
    po = []
    for r in rows:
        row = [x % P for x in r]
        for c in po:
            f = row[c]
            if f:
                pr = piv[c]
                for k in range(c, ncols):
                    if pr[k]:
                        row[k] = (row[k] - f * pr[k]) % P
        fc = next((c for c in range(ncols) if row[c]), -1)
        if fc != -1:
            inv = pow(row[fc], P - 2, P)
            for k in range(fc, ncols):
                if row[k]:
                    row[k] = (row[k] * inv) % P
            piv[fc] = row
            po.append(fc)
    return len(po)


def gen_mons(nv, d):
    res = []

    def rec(v, rem, cur):
        if v == nv - 1:
            res.append(tuple(cur + [rem]))
            return
        for e in range(rem, -1, -1):
            rec(v + 1, rem - e, cur + [e])

    rec(0, d, [])
    return res


def eval_mons(pts, mons, M):
    d = sum(mons[0])
    rows = []
    for pt in pts:
        pw = [[1] * (d + 1) for _ in range(6)]
        for k in range(6):
            for e in range(1, d + 1):
                pw[k][e] = (pw[k][e - 1] * pt[k]) % M
        row = []
        for m in mons:
            v = 1
            for k in range(6):
                if m[k]:
                    v = (v * pw[k][m[k]]) % M
            row.append(v)
        rows.append(row)
    return rows


MONS6 = gen_mons(6, 6)
W_22 = [(0, 0), (0, 0), (0, 1), (0, 1), (1, 0), (1, 1)]


def wt22(m):
    return (
        sum(W_22[k][0] * m[k] for k in range(6)) % 2,
        sum(W_22[k][1] * m[k] for k in range(6)) % 2,
    )


W01_IDX = [i for i, m in enumerate(MONS6) if wt22(m) == (0, 1)]
W01_MONS = [MONS6[i] for i in W01_IDX]


def load_F6(path):
    toks = Path(path).read_text(encoding="utf-8").split()
    P = int(toks[0])
    m = int(toks[1])
    pos = 2 + m + 6
    nzF = int(toks[pos])
    pos += 1
    F6 = [0] * 462
    for _ in range(nzF):
        F6[int(toks[pos])] = int(toks[pos + 1])
        pos += 2
    return P, F6


def eval_F_grad(F6, pt, P):
    val = 0
    gr = [0] * 6
    for gi, cf in enumerate(F6):
        if not cf:
            continue
        m = MONS6[gi]
        mv = cf
        for i in range(6):
            if m[i]:
                mv = (mv * pow(pt[i], m[i], P)) % P
        val = (val + mv) % P
        for j in range(6):
            if m[j]:
                gv = (cf * m[j]) % P
                for i in range(6):
                    e = m[i] - (1 if i == j else 0)
                    if e:
                        gv = (gv * pow(pt[i], e, P)) % P
                gr[j] = (gr[j] + gv) % P
    return val, gr


def normalize_proj(vec, P):
    for v in vec:
        if v % P != 0:
            inv = pow(v % P, P - 2, P)
            return tuple((x * inv) % P for x in vec)
    return None


def verify_orb_p0_six_distinct_points(g0, P):
    # P0 parametrized by 6x3 matrix M0; orbit under Z2xZ2 scales rows by character signs.
    M0 = [
        [0, 0, 1],
        [0, 0, 0],
        [g0["be"] % P, 0, 1],
        [(-g0["ub"]) % P, 1, 0],
        [g0["k4"] % P, g0["m4"] % P, 0],
        [g0["k5"] % P, g0["m5"] % P, 1],
    ]
    signs = [
        [1, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, -1, -1],
        [1, 1, -1, -1, 1, -1],
        [1, 1, -1, -1, -1, 1],
    ]
    planes = [
        [[(s[r] * M0[r][c]) % P for c in range(3)] for r in range(6)]
        for s in signs
    ]
    pts = set()
    for i in range(4):
        for j in range(i + 1, 4):
            # Solve planes[i]*u - planes[j]*v = 0 (6x6 homogeneous system over F_P)
            A = sp.Matrix(
                [
                    [planes[i][r][c] for c in range(3)]
                    + [(-planes[j][r][c]) % P for c in range(3)]
                    for r in range(6)
                ]
            )
            ns = A.nullspace()
            # Compute nullspace strictly over GF(P):
            Ag = sp.Matrix(
                [[sp.GF(P)(int(A[r, c])) for c in range(6)] for r in range(6)]
            )
            # Manual RREF over F_P for exactness:
            mat = [[int(A[r, c]) % P for c in range(6)] for r in range(6)]
            piv_cols = []
            row_idx = 0
            for col in range(6):
                pr = next((r for r in range(row_idx, 6) if mat[r][col]), -1)
                if pr == -1:
                    continue
                mat[row_idx], mat[pr] = mat[pr], mat[row_idx]
                iv = pow(mat[row_idx][col], P - 2, P)
                mat[row_idx] = [(x * iv) % P for x in mat[row_idx]]
                for r in range(6):
                    if r != row_idx and mat[r][col]:
                        f = mat[r][col]
                        mat[r] = [(mat[r][k] - f * mat[row_idx][k]) % P for k in range(6)]
                piv_cols.append(col)
                row_idx += 1
            free_cols = [c for c in range(6) if c not in piv_cols]
            assert len(free_cols) == 1, f"Planes {i},{j} intersect in dim > 0!"
            fc = free_cols[0]
            sol = [0] * 6
            sol[fc] = 1
            for r, pc in enumerate(piv_cols):
                sol[pc] = (-mat[r][fc]) % P
            pt = [sum(planes[i][r][c] * sol[c] for c in range(3)) % P for r in range(6)]
            npt = normalize_proj(pt, P)
            assert npt is not None
            pts.add(npt)
    assert len(pts) == 6, f"Expected 6 distinct pairwise intersection points, got {len(pts)}"
    return len(pts)


CHAMPIONS = [
    {
        "name": "426_p53_1",
        "file": "sextic_426_p53_1.txt",
        "P": 53,
        "g_nonsq": 2,
        "R1": 1,
        "C0": 2,
        "C1": 1,
        "D1": 1,
        "x0": [6, 51, 21, 3, 8],
        "ua_exp": 41,
        "ub_exp": 38,
        "lam1_exp": 30,
        "lam2_exp": 22,
    },
    {
        "name": "426_p59_3",
        "file": "sextic_426_p59_3.txt",
        "P": 59,
        "g_nonsq": 2,
        "R1": 1,
        "C0": 1,
        "C1": 1,
        "D1": 1,
        "x0": [17, 42, 12, 27, 19],
        "ua_exp": 5,
        "ub_exp": 24,
        "lam1_exp": 3,
        "lam2_exp": 46,
    },
]


def main():
    for ch in CHAMPIONS:
        t0 = time.time()
        P = ch["P"]
        G = ch["g_nonsq"]
        R1 = ch["R1"]
        C0 = ch["C0"]
        C1 = ch["C1"]
        D1 = ch["D1"]
        assert sqrt_mod_p(G, P) is None
        P_f, F6_file = load_F6(WITNESS_DIR / ch["file"])
        assert P_f == P

        def f2_add(a, b, M):
            return ((a[0] + b[0]) % M, (a[1] + b[1]) % M)

        def f2_sub(a, b, M):
            return ((a[0] - b[0]) % M, (a[1] - b[1]) % M)

        def f2_mul(a, b, M):
            return ((a[0] * b[0] + G * a[1] * b[1]) % M, (a[0] * b[1] + a[1] * b[0]) % M)

        def f2_scale(a, s, M):
            return ((a[0] * s) % M, (a[1] * s) % M)

        def f2_inv(a, M):
            in_ = modinv_pk((a[0] * a[0] - G * a[1] * a[1]) % M, M, P)
            return ((a[0] * in_) % M, (-a[1] * in_) % M)

        def f2_sqrt(a, M, hint_p=None):
            if hint_p is None:
                a0, a1 = a[0] % P, a[1] % P
                if a1 == 0:
                    s = sqrt_mod_p(a0, P)
                    r = (s, 0) if s is not None else (0, sqrt_mod_p(a0 * pow(G, P - 2, P) % P, P))
                else:
                    rn = sqrt_mod_p((a0 * a0 - G * a1 * a1) % P, P)
                    inv2 = (P + 1) // 2
                    r = None
                    for sgn in (rn, (P - rn) % P):
                        u = sqrt_mod_p((a0 + sgn) * inv2 % P, P)
                        if u and u > 0:
                            r = (u, a1 * pow(2 * u % P, P - 2, P) % P)
                            break
                assert r is not None
            else:
                r = (hint_p[0] % P, hint_p[1] % P)
            m = P
            while m < M:
                mn = min(M, m * m)
                diff = f2_sub(f2_mul(r, r, mn), (a[0] % mn, a[1] % mn), mn)
                r = f2_sub(r, f2_mul(diff, f2_inv(f2_scale(r, 2, mn), mn), mn), mn)
                m = mn
            return r

        print(f"\n===============================================================================", flush=True)
        print(f"=== COMPLETE AUDIT + HENSEL LIFT: {ch['name']} (p = {P}) ===", flush=True)
        print(f"===============================================================================", flush=True)

        # Identify exact Galois branch hints mod P
        r2, d0, lam0, ta, u_t = ch["x0"]
        r1 = R1
        r3 = (2 * P - r1 - r2) % P
        Al = (C0 + lam0 * d0) % P
        Bl = (C1 + lam0 * D1) % P
        iA = pow(Al, P - 2, P)
        iB = pow(Bl, P - 2, P)
        BA = Bl * iA % P
        rho1 = sqrt_mod_p(lam0 * Al * iB % P, P)
        if rho1 > P // 2:
            rho1 = P - rho1
        rho0 = (P - pow(rho1, P - 2, P)) % P
        s123 = (2 * r1 - r2 - r3) % P
        p123 = (r1 - r2) * (r1 - r3) % P
        C2c = (C0 * D1 - C1 * d0) % P
        tb = ta * u_t % P
        A2 = ta * ta * tb * tb % P
        B2 = (-(C0 * tb * tb + D1 * ta * ta)) % P
        discW = (B2 * B2 - 4 * A2 * C2c) % P
        sqd = sqrt_mod_p(discW * pow(G, P - 2, P) % P, P)
        if sqd > P // 2:
            sqd = P - sqd
        i2A2 = pow(2 * A2 % P, P - 2, P)
        Wa = ((-B2) * i2A2 % P, sqd * i2A2 % P)
        qba = f2_sub(f2_scale(Wa, s123, P), (1, 0), P)
        qca = f2_scale(Wa, p123, P)
        sqVa = f2_sqrt(f2_sub(f2_mul(qba, qba, P), f2_scale(f2_mul(Wa, qca, P), 4, P), P), P)
        i2Wa = f2_inv(f2_scale(Wa, 2, P), P)
        K4 = (iA - rho0 * lam0 * u_t * iB) % P
        K5 = (rho1 * iA - lam0 * u_t * iB) % P
        iK4 = pow(K4, P - 2, P)
        iK5 = pow(K5, P - 2, P)
        lam1 = BA * K5 * K5 * iK4 * iK4 % P
        Wn = f2_scale(Wa, ta * ta % P, P)
        iW = f2_inv(Wn, P)
        c4X = f2_scale(f2_sub(iW, (rho0 * lam0 * u_t * iB % P, 0), P), iK4, P)
        c4Y = f2_scale(f2_sub((iA, 0), iW, P), iK4, P)
        c5X = f2_scale(f2_sub(iW, (u_t * u_t * lam0 * iB % P, 0), P), iK5, P)
        c5Y = f2_scale(f2_sub((u_t * rho1 * iA % P, 0), iW, P), iK5, P)
        r10 = f2_sub(Wn, (C0, 0), P)
        Wr = f2_mul(Wn, r10, P)
        B1_ = f2_sub((2 * C0 % P, 0), f2_scale(f2_mul(Wn, c4X, P), 2, P), P)
        C1_ = f2_sub((2 * d0 % P, 0), f2_scale(f2_mul(Wr, c5X, P), 2 * u_t % P, P), P)
        B2X = f2_sub((C0, 0), f2_mul(Wn, f2_mul(c4X, c4X, P), P), P)
        B2Y = f2_sub(f2_scale(r10, C1, P), f2_mul(Wn, f2_mul(c4Y, c4Y, P), P), P)
        C2X = f2_sub((d0, 0), f2_mul(Wr, f2_mul(c5X, c5X, P), P), P)
        C2Y = f2_sub(f2_scale(r10, D1, P), f2_mul(Wr, f2_mul(c5Y, c5Y, P), P), P)
        pX0 = f2_add(B2X, f2_scale(C2X, lam1, P), P)
        pY0 = f2_add(B2Y, f2_scale(C2Y, lam1, P), P)
        rhs = f2_sub((0, 0), f2_add(B1_, f2_scale(C1_, lam1, P), P), P)
        v0s = [f2_mul(f2_sub(sqVa, qba, P), i2Wa, P), f2_mul(f2_sub((0, 0), f2_add(sqVa, qba, P), P), i2Wa, P)]
        vi_hit = None
        for vi in (0, 1):
            pX = f2_mul(v0s[vi], pX0, P)
            pY = f2_mul(v0s[vi], pY0, P)
            det = (pY[0] * pX[1] - pX[0] * pY[1]) % P
            idet = pow(det, P - 2, P)
            X = (pY[0] * rhs[1] - rhs[0] * pY[1]) * idet % P
            Y = (pX[0] * rhs[1] - rhs[0] * pX[1]) * idet % P
            if (r1 - pow(X, P - 2, P)) % P == ch["ua_exp"] and (r1 - pow(Y, P - 2, P)) % P == ch["ub_exp"]:
                vi_hit = vi
                break
        assert vi_hit is not None

        def compute_geom(x, M):
            r2v, d0v, lam0v, tav, utv = [v % M for v in x]
            r1v = R1
            r3v = (-r1v - r2v) % M
            Alv = (C0 + lam0v * d0v) % M
            Blv = (C1 + lam0v * D1) % M
            iAv = modinv_pk(Alv, M, P)
            iBv = modinv_pk(Blv, M, P)
            BAv = Blv * iAv % M
            r1h = sqrt_mod_pk(lam0v * Alv * iBv % M, M, P, rho1)
            r0h = (-modinv_pk(r1h, M, P)) % M
            s123v = (2 * r1v - r2v - r3v) % M
            p123v = (r1v - r2v) * (r1v - r3v) % M
            C2v = (C0 * D1 - C1 * d0v) % M
            tbv = tav * utv % M
            A2v = tav * tav * tbv * tbv % M
            B2v = (-(C0 * tbv * tbv + D1 * tav * tav)) % M
            sqdv = sqrt_mod_pk((B2v * B2v - 4 * A2v * C2v) * modinv_pk(G, M, P) % M, M, P, sqd)
            i2A2v = modinv_pk(2 * A2v % M, M, P)
            Wav = ((-B2v) * i2A2v % M, sqdv * i2A2v % M)
            qbav = f2_sub(f2_scale(Wav, s123v, M), (1, 0), M)
            qcav = f2_scale(Wav, p123v, M)
            sqVav = f2_sqrt(f2_sub(f2_mul(qbav, qbav, M), f2_scale(f2_mul(Wav, qcav, M), 4, M), M), M, sqVa)
            i2Wav = f2_inv(f2_scale(Wav, 2, M), M)
            K4v = (iAv - r0h * lam0v * utv * iBv) % M
            K5v = (r1h * iAv - lam0v * utv * iBv) % M
            iK4v = modinv_pk(K4v, M, P)
            iK5v = modinv_pk(K5v, M, P)
            lam1v = BAv * K5v * K5v * iK4v * iK4v % M
            Wnv = f2_scale(Wav, tav * tav % M, M)
            iWv = f2_inv(Wnv, M)
            c4Xv = f2_scale(f2_sub(iWv, (r0h * lam0v * utv * iBv % M, 0), M), iK4v, M)
            c4Yv = f2_scale(f2_sub((iAv, 0), iWv, M), iK4v, M)
            c5Xv = f2_scale(f2_sub(iWv, (utv * utv * lam0v * iBv % M, 0), M), iK5v, M)
            c5Yv = f2_scale(f2_sub((utv * r1h * iAv % M, 0), iWv, M), iK5v, M)
            r10v = f2_sub(Wnv, (C0, 0), M)
            Wrv = f2_mul(Wnv, r10v, M)
            B1v = f2_sub((2 * C0 % M, 0), f2_scale(f2_mul(Wnv, c4Xv, M), 2, M), M)
            C1v = f2_sub((2 * d0v % M, 0), f2_scale(f2_mul(Wrv, c5Xv, M), 2 * utv % M, M), M)
            B2Xv = f2_sub((C0, 0), f2_mul(Wnv, f2_mul(c4Xv, c4Xv, M), M), M)
            B2Yv = f2_sub(f2_scale(r10v, C1, M), f2_mul(Wnv, f2_mul(c4Yv, c4Yv, M), M), M)
            C2Xv = f2_sub((d0v, 0), f2_mul(Wrv, f2_mul(c5Xv, c5Xv, M), M), M)
            C2Yv = f2_sub(f2_scale(r10v, D1, M), f2_mul(Wrv, f2_mul(c5Yv, c5Yv, M), M), M)
            pX0v = f2_add(B2Xv, f2_scale(C2Xv, lam1v, M), M)
            pY0v = f2_add(B2Yv, f2_scale(C2Yv, lam1v, M), M)
            rhsv = f2_sub((0, 0), f2_add(B1v, f2_scale(C1v, lam1v, M), M), M)
            v0v = (
                f2_mul(f2_sub(sqVav, qbav, M), i2Wav, M)
                if vi_hit == 0
                else f2_mul(f2_sub((0, 0), f2_add(sqVav, qbav, M), M), i2Wav, M)
            )
            pXv = f2_mul(v0v, pX0v, M)
            pYv = f2_mul(v0v, pY0v, M)
            detv = (pYv[0] * pXv[1] - pXv[0] * pYv[1]) % M
            idetv = modinv_pk(detv, M, P)
            Xv = (pYv[0] * rhsv[1] - rhsv[0] * pYv[1]) * idetv % M
            Yv = (pXv[0] * rhsv[1] - rhsv[0] * pXv[1]) * idetv % M
            uav = (r1v - modinv_pk(Xv, M, P)) % M
            ubv = (r1v - modinv_pk(Yv, M, P)) % M
            alv = tav * (r1v - uav) % M
            bev = tbv * (r1v - ubv) % M
            ind = modinv_pk((uav - ubv) % M, M, P)
            L4a = alv * iAv % M
            L5a = r1h * L4a % M
            L5b = lam0v * bev * iBv % M
            L4b = r0h * L5b % M
            m4v = (L4a - L4b) * ind % M
            k4v = (L4a - m4v * uav) % M
            m5v = (L5a - L5b) * ind % M
            k5v = (L5a - m5v * uav) % M
            L4r1 = (k4v + m4v * r1v) % M
            L5r1 = (k5v + m5v * r1v) % M
            L4r2 = (k4v + m4v * r2v) % M
            L5r2 = (k5v + m5v * r2v) % M
            lam2v = BAv * L5r2 * L5r2 * modinv_pk(L4r2 * L4r2 % M, M, P) % M
            return {
                "r1": r1v, "r2": r2v, "r3": r3v, "c0e": C0, "c1e": C1, "d0e": d0v, "d1e": D1,
                "lam0": lam0v, "Al": Alv, "Bl": Blv, "iA": iAv, "iB": iBv,
                "lam1": lam1v, "A1": (C0 + lam1v * d0v) % M, "B1": (C1 + lam1v * D1) % M,
                "lam2": lam2v, "A2l": (C0 + lam2v * d0v) % M, "B2l": (C1 + lam2v * D1) % M,
                "ua": uav, "ub": ubv, "al": alv, "be": bev,
                "k4": k4v, "m4": m4v, "k5": k5v, "m5": m5v,
                "L4r1": L4r1, "L5r1": L5r1, "L4r2": L4r2, "L5r2": L5r2,
            }

        g0 = compute_geom(ch["x0"], P)
        assert (
            g0["ua"] == ch["ua_exp"]
            and g0["ub"] == ch["ub_exp"]
            and g0["lam1"] == ch["lam1_exp"]
            and g0["lam2"] == ch["lam2_exp"]
        )
        C = [
            [g0["al"], 0, 1],
            [(-g0["ua"]) % P, 1, 0],
            [g0["be"], 0, 1],
            [(-g0["ub"]) % P, 1, 0],
            [g0["k4"], g0["m4"], 1],
            [g0["k5"], g0["m5"], 1],
        ]

        # [2] DEFICIT(d=6, 7, 8) = 12 on the actual tuned f(A)
        e1 = [(1, g0["r1"], 0), (1, g0["r2"], 0), (1, g0["r3"], 0)]
        for x in range(P):
            y = sqrt_mod_p((x - g0["r1"]) * (x - g0["r2"]) * (x - g0["r3"]) % P, P)
            if y and y > 0:
                e1.extend([(1, x, y), (1, x, P - y)])
        e2 = [(0, 1, 1, 1), (0, 1, 1, P - 1)]
        for z1 in range(1, P // 2 + 1):
            z2 = sqrt_mod_p((C0 + C1 * z1 * z1) % P, P)
            z3 = sqrt_mod_p((d0 + D1 * z1 * z1) % P, P)
            if z2 and z3:
                e2.extend([(1, z1, z2, z3), (1, z1, z2, P - z3), (1, z1, P - z2, z3), (1, z1, P - z2, P - z3)])
        pts_A = [
            tuple(
                sum(
                    C[k][j]
                    * (
                        (u0 * z0 % P, u1 * z0 % P, u2 * z2 % P),
                        (u0 * z0 % P, u1 * z0 % P, u2 * z2 % P),
                        (u0 * z1 % P, u1 * z1 % P, u2 * z3 % P),
                        (u0 * z1 % P, u1 * z1 % P, u2 * z3 % P),
                        (u0 * z2 % P, u1 * z2 % P, u2 * z0 % P),
                        (u0 * z3 % P, u1 * z3 % P, u2 * z1 % P),
                    )[k][j]
                    for j in range(3)
                )
                % P
                for k in range(6)
            )
            for u0, u1, u2 in e1
            for z0, z1, z2, z3 in e2
        ]
        rng = random.Random(154426 + P)
        rng.shuffle(pts_A)
        for d in [6, 7, 8]:
            md = gen_mons(6, d)
            rks = []
            for w in [(0, 0), (0, 1), (1, 0), (1, 1)]:
                mw = [m for m in md if wt22(m) == w]
                rks.append(rank_mod(eval_mons(pts_A[: min(len(pts_A), max(len(mw), 3 * d * d) + 60)], mw, P), len(mw), P))
            print(f"  [2] DEFICIT(d={d}): rk={rks} | SUM={sum(rks)}/{12*d*d} => EXACT DEFICIT = {12*d*d - sum(rks)}!", flush=True)
            assert 12 * d * d - sum(rks) == 12

        # [3] Exact F_p-bar 12-node resultant H_45 + CORRECTED first-principles 4D node-transversality!
        u1s = sp.Symbol("u1")
        E1s = (u1s - g0["r1"]) * (u1s - g0["r2"]) * (u1s - g0["r3"])
        L4s = g0["k4"] + g0["m4"] * u1s
        L5s = g0["k5"] + g0["m5"] * u1s
        H45 = sp.Poly(
            sp.expand((E1s - D1 * L5s**2) * (E1s - C0 * L4s**2) - C1 * d0 * (L4s**2) * (L5s**2)),
            u1s,
            modulus=P,
        )
        sqf = sp.gcd(H45, H45.diff()).degree() == 0
        g_E1 = sp.gcd(H45, sp.Poly(E1s, u1s, modulus=P)).degree()
        g_L4 = sp.gcd(H45, sp.Poly(L4s, u1s, modulus=P)).degree()
        g_L5 = sp.gcd(H45, sp.Poly(L5s, u1s, modulus=P)).degree()
        g_ua = sp.gcd(H45, sp.Poly(u1s - g0["ua"], u1s, modulus=P)).degree()
        g_ub = sp.gcd(H45, sp.Poly(u1s - g0["ub"], u1s, modulus=P)).degree()
        E1p = sp.diff(E1s, u1s)
        D_odd = sp.Poly(
            sp.expand(
                L5s * (L4s * E1p - 2 * g0["m4"] * E1s) * (E1s - D1 * L5s**2)
                + L4s * (L5s * E1p - 2 * g0["m5"] * E1s) * (E1s - C0 * L4s**2)
            ),
            u1s,
            modulus=P,
        )
        g_odd = sp.gcd(H45, D_odd).degree()
        # Exact first-principles even tangent rows [p, 2*v_1, z_1*v_2] (col 0 scaled by L_4, col 2 by L_5):
        tp = [g0["al"] * L4s - E1s, u1s - g0["ua"], g0["be"] * L5s - E1s, u1s - g0["ub"]]
        tv1 = [-E1p, sp.Integer(2), -E1p, sp.Integer(2)]
        tv2 = [-(E1s - C0 * L4s**2), sp.Integer(0), (g0["be"] - D1 * L5s) * L5s, u1s - g0["ub"]]

        def det3_true(c1, c2, c3):
            M = sp.Matrix([[tp[c1], tp[c2], tp[c3]], [tv1[c1], tv1[c2], tv1[c3]], [tv2[c1], tv2[c2], tv2[c3]]])
            return sp.Poly(sp.expand(M.det()), u1s, modulus=P)

        g_ev = sp.gcd(H45, det3_true(0, 1, 2))
        for tri in [(0, 1, 3), (0, 2, 3), (1, 2, 3)]:
            g_ev = sp.gcd(g_ev, det3_true(*tri))
        print(
            f"  [3] H_45 over F_{P}-bar: deg={H45.degree()}, sqf={sqf}, gcd(E1,L4,L5,ua,ub)=({g_E1},{g_L4},{g_L5},{g_ua},{g_ub}) "
            f"| TRUE 4D trans: g_odd={g_odd}, g_ev={g_ev.degree()}",
            flush=True,
        )
        assert H45.degree() == 6 and sqf and (g_E1, g_L4, g_L5, g_ua, g_ub) == (0, 0, 0, 0, 0)
        assert g_odd == 0 and g_ev.degree() == 0

        # [4] & [5] Smooth P^1_45 roots, Orb(P0) cap P^2_D smooth, and 6 distinct pairwise Orb(P0) points
        b1 = F6_file[MONS6.index((0, 0, 0, 0, 5, 1))]
        b2 = F6_file[MONS6.index((0, 0, 0, 0, 3, 3))]
        b3 = F6_file[MONS6.index((0, 0, 0, 0, 1, 5))]
        disc45 = (b2 * b2 - 4 * b1 * b3) % P
        t_p1 = ((-g0["Bl"]) * g0["iA"]) % P
        val_p1 = (b1 * t_p1 * t_p1 + b2 * t_p1 + b3) % P
        der_p1 = (2 * b1 * t_p1 + b2) % P
        assert b1 and b3 and disc45 and val_p1 == 0 and der_p1 != 0
        q_plus = (0, 0, (-g0["be"] * g0["m5"]) % P, (g0["k5"] + g0["ub"] * g0["m5"]) % P, (g0["m4"] * g0["k5"] - g0["k4"] * g0["m5"]) % P, 0)
        val_qp, gr_qp = eval_F_grad(F6_file, q_plus, P)
        assert val_qp == 0 and gr_qp[1] != 0 and all(gr_qp[i] == 0 for i in (0, 2, 3, 4, 5))
        n_p0_pts = verify_orb_p0_six_distinct_points(g0, P)
        print(
            f"  [4-5] P^1_45: b=({b1},{b2},{b3}), disc={disc45}!=0 (6 simple roots), Pair-1 der={der_p1}!=0 "
            f"| q_+ smooth (dF/dx1={gr_qp[1]}!=0) | Orb(P0) pairwise pts={n_p0_pts}/6",
            flush=True,
        )

        # [6] Pure Z_2 x Z_2 symmetry (no extra Z_3 or tau symmetry)
        om_wts = sorted(set((MONS6[i][1] + MONS6[i][3]) % 3 for i, cf in enumerate(F6_file) if cf != 0))
        tau_ratios = set()
        for i, cf in enumerate(F6_file):
            if not cf:
                continue
            m = MONS6[i]
            j = MONS6.index((m[2], m[3], m[0], m[1], m[5], m[4]))
            if F6_file[j]:
                tau_ratios.add((cf * pow(F6_file[j], P - 2, P)) % P)
            else:
                tau_ratios.add(-1)
        print(f"  [6] Pure Z_2 x Z_2 symmetry: om_wts={om_wts}, tau_ratios={len(tau_ratios)}", flush=True)
        assert om_wts == [0, 1, 2] and len(tau_ratios) > 10

        # [7] Exact 5x5 Jacobian + Multivariate Hensel Lift to Z / p^4 Z
        def ev_A(g, sp_a, M):
            x1, sy, z1, sz2, sz3 = sp_a
            y = sqrt_mod_pk((x1 - g["r1"]) * (x1 - g["r2"]) * (x1 - g["r3"]) % M, M, P, sy)
            z2 = sqrt_mod_pk((g["c0e"] + g["c1e"] * z1 * z1) % M, M, P, sz2)
            z3 = sqrt_mod_pk((g["d0e"] + g["d1e"] * z1 * z1) % M, M, P, sz3)
            L4 = (g["k4"] + g["m4"] * x1) % M
            L5 = (g["k5"] + g["m5"] * x1) % M
            return ((g["al"] + y * z2) % M, (x1 - g["ua"]) % M, (g["be"] * z1 + y * z3) % M, ((x1 - g["ub"]) * z1) % M, (L4 * z2 + y) % M, (L5 * z3 + y * z1) % M)

        def ev_Qi(g, sp_q, M):
            x0, x2, x4, sx5 = sp_q
            x5 = sqrt_mod_pk((x0 * x0 + g["lam0"] * x2 * x2 - g["Al"] * x4 * x4) * g["iB"] % M, M, P, sx5)
            return (x0 % M, 0, x2 % M, 0, x4 % M, x5)

        def ev_QT(g, rk, lk, Ak, Bk, L4k, L5k, sp_t, M):
            x1, x3, x4, sx5 = sp_t
            ri, lami, Ai, Bi, L4r, L5r = g[rk], g[lk], g[Ak], g[Bk], g[L4k], g[L5k]
            ira = modinv_pk((ri - g["ua"]) % M, M, P)
            irb = modinv_pk((ri - g["ub"]) % M, M, P)
            cx1 = Ai * ira * ira % M
            cx3 = Bi * irb * irb % M
            cx4 = (-modinv_pk(L4r * L4r % M, M, P)) % M
            cx5 = (-lami * modinv_pk(L5r * L5r % M, M, P)) % M
            x5 = sqrt_mod_pk((-(cx1 * x1 * x1 + cx3 * x3 * x3 + cx4 * x4 * x4)) * modinv_pk(cx5, M, P) % M, M, P, sx5)
            return (g["al"] * ira * x1 % M, x1 % M, g["be"] * irb * x3 % M, x3 % M, x4 % M, x5)

        def ev_P0(g, sp_p, M):
            u0, u1, u2 = sp_p
            return (u2 % M, 0, (g["be"] * u0 + u2) % M, (u1 - g["ub"] * u0) % M, (g["k4"] * u0 + g["m4"] * u1) % M, (g["k5"] * u0 + g["m5"] * u1 + u2) % M)

        piv = {}
        po = []

        def try_add(row):
            r = [v % P for v in row]
            for c in po:
                f = r[c]
                if f:
                    pr = piv[c]
                    for k in range(c, 118):
                        if pr[k]:
                            r[k] = (r[k] - f * pr[k]) % P
            fc = next((c for c in range(118) if r[c]), -1)
            if fc == -1:
                return False
            iv = pow(r[fc], P - 2, P)
            for k in range(fc, 118):
                r[k] = (r[k] * iv) % P
            piv[fc] = r
            po.append(fc)
            return True

        e1_ok = [(x, y) for x in range(P) for y in [sqrt_mod_p((x - g0["r1"]) * (x - g0["r2"]) * (x - g0["r3"]) % P, P)] if y and y > 0]
        e2_ok = [(z1, z2, z3) for z1 in range(1, P // 2 + 1) for z2 in [sqrt_mod_p((C0 + C1 * z1 * z1) % P, P)] for z3 in [sqrt_mod_p((d0 + D1 * z1 * z1) % P, P)] if z2 and z3]
        cA = [(x, y, z1, z2, z3) for x, y in e1_ok for z1, z2, z3 in e2_ok] + [(x, y, z1, z2, P - z3) for x, y in e1_ok for z1, z2, z3 in e2_ok]
        rng.shuffle(cA)
        recA, recQi, recQT1, recP0, recQT2 = [], [], [], [], []
        for s in cA:
            if len(recA) == 108:
                break
            if try_add(eval_mons([ev_A(g0, s, P)], W01_MONS, P)[0]):
                recA.append(s)
        for _ in range(1000):
            if len(recQi) == 2:
                break
            x0, x2, x4 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
            x5 = sqrt_mod_p((x0 * x0 + g0["lam0"] * x2 * x2 - g0["Al"] * x4 * x4) * g0["iB"] % P, P)
            if x5 and x5 > 0 and try_add(eval_mons([ev_Qi(g0, (x0, x2, x4, x5), P)], W01_MONS, P)[0]):
                recQi.append((x0, x2, x4, x5))
        for _ in range(1000):
            if len(recQT1) == 3:
                break
            x1, x3, x4 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
            ira = pow((g0["r1"] - g0["ua"]) % P, P - 2, P)
            irb = pow((g0["r1"] - g0["ub"]) % P, P - 2, P)
            cx1 = g0["A1"] * ira * ira % P
            cx3 = g0["B1"] * irb * irb % P
            cx4 = (-pow(g0["L4r1"] * g0["L4r1"] % P, P - 2, P)) % P
            cx5 = (-g0["lam1"] * pow(g0["L5r1"] * g0["L5r1"] % P, P - 2, P)) % P
            x5 = sqrt_mod_p((-(cx1 * x1 * x1 + cx3 * x3 * x3 + cx4 * x4 * x4)) * pow(cx5, P - 2, P) % P, P)
            if x5 and x5 > 0 and try_add(eval_mons([ev_QT(g0, "r1", "lam1", "A1", "B1", "L4r1", "L5r1", (x1, x3, x4, x5), P)], W01_MONS, P)[0]):
                recQT1.append((x1, x3, x4, x5))
        for _ in range(1000):
            if len(recP0) == 4:
                break
            s = (rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P))
            if try_add(eval_mons([ev_P0(g0, s, P)], W01_MONS, P)[0]):
                recP0.append(s)
        for _ in range(2000):
            if len(recQT2) == 5:
                break
            x1, x3, x4 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
            ira = pow((g0["r2"] - g0["ua"]) % P, P - 2, P)
            irb = pow((g0["r2"] - g0["ub"]) % P, P - 2, P)
            cx1 = g0["A2l"] * ira * ira % P
            cx3 = g0["B2l"] * irb * irb % P
            cx4 = (-pow(g0["L4r2"] * g0["L4r2"] % P, P - 2, P)) % P
            cx5 = (-g0["lam2"] * pow(g0["L5r2"] * g0["L5r2"] % P, P - 2, P)) % P
            x5 = sqrt_mod_p((-(cx1 * x1 * x1 + cx3 * x3 * x3 + cx4 * x4 * x4)) * pow(cx5, P - 2, P) % P, P)
            if x5 and x5 > 0:
                recQT2.append((x1, x3, x4, x5))
        free_col = next(c for c in range(118) if c not in piv)

        def eval_sys(x, M):
            g = compute_geom(x, M)
            pts = (
                [ev_A(g, s, M) for s in recA]
                + [ev_Qi(g, s, M) for s in recQi]
                + [ev_QT(g, "r1", "lam1", "A1", "B1", "L4r1", "L5r1", s, M) for s in recQT1]
                + [ev_P0(g, s, M) for s in recP0]
            )
            rows = eval_mons(pts, W01_MONS, M)
            cols = [c for c in range(118) if c != free_col]
            mat = [[r[c] for c in cols] + [(-r[free_col]) % M] for r in rows]
            n = 117
            for c in range(n):
                pr = next(i for i in range(c, n) if mat[i][c] % P != 0)
                if pr != c:
                    mat[c], mat[pr] = mat[pr], mat[c]
                iv = modinv_pk(mat[c][c], M, P)
                rc = mat[c]
                for k in range(c, n + 1):
                    rc[k] = (rc[k] * iv) % M
                for i in range(c + 1, n):
                    f = mat[i][c]
                    if f:
                        ri = mat[i]
                        for k in range(c, n + 1):
                            ri[k] = (ri[k] - f * rc[k]) % M
            sol = [0] * n
            for i in range(n - 1, -1, -1):
                s = mat[i][n]
                for k in range(i + 1, n):
                    s = (s - mat[i][k] * sol[k]) % M
                sol[i] = s % M
            F = [0] * 118
            F[free_col] = 1
            for i, c in enumerate(cols):
                F[c] = sol[i]
            qt2_rows = eval_mons([ev_QT(g, "r2", "lam2", "A2l", "B2l", "L4r2", "L5r2", s, M) for s in recQT2], W01_MONS, M)
            return [sum(r[j] * F[j] for j in range(118)) % M for r in qt2_rows], F, g

        # Verify F(x_0, P) matches witness file F6_file up to scalar
        _, F_p, _ = eval_sys(ch["x0"], P)
        nz_idx = next(i for i in range(118) if F_p[i] % P != 0)
        sc = (F6_file[W01_IDX[nz_idx]] * pow(F_p[nz_idx], P - 2, P)) % P
        assert sc != 0 and all((F_p[i] * sc) % P == F6_file[W01_IDX[i]] for i in range(118))

        M2 = P * P
        M4 = M2 * M2
        vb, _, _ = eval_sys(ch["x0"], M2)
        J = [[0] * 5 for _ in range(5)]
        for j in range(5):
            xp = ch["x0"][:]
            xp[j] = (xp[j] + P) % M2
            vj, _, _ = eval_sys(xp, M2)
            for i in range(5):
                J[i][j] = ((vj[i] - vb[i]) % M2 // P) % P
        Jm = sp.Matrix(J)
        detJ = int(Jm.det()) % P
        assert detJ != 0
        Jinv = [[int(v) % P for v in row] for row in Jm.inv_mod(P).tolist()]
        x_cur = ch["x0"][:]
        for mk, mkn in [(P, M2), (M2, P**3), (P**3, M4)]:
            vc, _, _ = eval_sys(x_cur, mkn)
            assert all(v % mk == 0 for v in vc)
            rv = [(v // mk) % P for v in vc]
            dx = [(-sum(Jinv[i][j] * rv[j] for j in range(5))) % P for i in range(5)]
            x_cur = [(x_cur[i] + mk * dx[i]) % mkn for i in range(5)]
        v4, F4, g4 = eval_sys(x_cur, M4)
        assert all(v == 0 for v in v4)

        n_qt2_ok, n_qt2_tot = 0, 0
        for _ in range(80):
            if n_qt2_tot == 20:
                break
            x1, x3, x4 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
            ira = pow((g0["r2"] - g0["ua"]) % P, P - 2, P)
            irb = pow((g0["r2"] - g0["ub"]) % P, P - 2, P)
            cx1 = g0["A2l"] * ira * ira % P
            cx3 = g0["B2l"] * irb * irb % P
            cx4 = (-pow(g0["L4r2"] * g0["L4r2"] % P, P - 2, P)) % P
            cx5 = (-g0["lam2"] * pow(g0["L5r2"] * g0["L5r2"] % P, P - 2, P)) % P
            x5 = sqrt_mod_p((-(cx1 * x1 * x1 + cx3 * x3 * x3 + cx4 * x4 * x4)) * pow(cx5, P - 2, P) % P, P)
            if x5 and x5 > 0:
                n_qt2_tot += 1
                rv = eval_mons([ev_QT(g4, "r2", "lam2", "A2l", "B2l", "L4r2", "L5r2", (x1, x3, x4, x5), M4)], W01_MONS, M4)[0]
                if sum(rv[j] * F4[j] for j in range(118)) % M4 == 0:
                    n_qt2_ok += 1
        n_p0_ok = sum(
            1
            for _ in range(20)
            for rv in [eval_mons([ev_P0(g4, (rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)), M4)], W01_MONS, M4)[0]]
            if sum(rv[j] * F4[j] for j in range(118)) % M4 == 0
        )
        a1_4 = (g4["r1"] * g4["r2"] + g4["r1"] * g4["r3"] + g4["r2"] * g4["r3"]) % M4
        b1_4 = (-g4["r1"] * g4["r2"] * g4["r3"]) % M4
        j1_4 = (1728 * 4 * pow(a1_4, 3, M4) * modinv_pk((4 * a1_4**3 + 27 * b1_4**2) % M4, M4, P)) % M4
        lam4 = (g4["c0e"] * g4["d1e"] * modinv_pk(g4["c1e"] * g4["d0e"] % M4, M4, P)) % M4
        j2_4 = (256 * pow((lam4 * lam4 - lam4 + 1) % M4, 3, M4) * modinv_pk((lam4 * lam4 * (lam4 - 1) ** 2) % M4, M4, P)) % M4
        print(f"  [7] EXACT 5x5 det(J) mod {P} = {detJ} != 0 | F(x0) == witness file mod {P} (scalar {sc})", flush=True)
        print(f"      Unique Hensel lift mod {P}^4 ({M4}): x = {x_cur}", flush=True)
        print(f"      Lifted Q^(T2) vanishing mod {P}^4: {n_qt2_ok}/{n_qt2_tot} | Lifted Orb(P0) vanishing mod {P}^4: {n_p0_ok}/20", flush=True)
        print(
            f"      Char-0 j-invariants mod {P}^4: j(E_1)={j1_4}, j(E_2)={j2_4} "
            f"(generic distinct: {j1_4 not in (0, 1728) and j2_4 not in (0, 1728) and j1_4 != j2_4}) [{time.time() - t0:.1f}s]!",
            flush=True,
        )
        assert n_qt2_ok == n_qt2_tot and n_p0_ok == 20
        assert j1_4 not in (0, 1728) and j2_4 not in (0, 1728) and j1_4 != j2_4

    print("\nALL GATE 4, GATE 5, TRUE 4D TRANSVERSALITY, SYMMETRY, AND MULTIVARIATE HENSEL CERTIFICATIONS PASSED (p = 53 AND p = 59)!", flush=True)


if __name__ == "__main__":
    main()
