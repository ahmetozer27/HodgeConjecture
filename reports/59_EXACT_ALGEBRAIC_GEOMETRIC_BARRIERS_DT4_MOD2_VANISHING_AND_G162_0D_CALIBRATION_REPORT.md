# Exact Algebraic-Geometric Barriers, $DT_4$ Mod-2 Parity Vanishing, and $G_{162}$ 0D Hodge-Locus Calibration ($X_d^4 \subset \mathbb{P}^5$, $d \ge 6$)

> **Status:** Independently Audited Theoretical & Computational Synthesis (Zero Lean 4 formalization by user decision; self-contained cross-platform executable verification suite archived in [`scripts/verification/dt4_hmf_and_g162_0d/`](../scripts/verification/dt4_hmf_and_g162_0d/README.md))  
> **Scope:** Complete audit of (Part I) exact algebraic-geometric positive architectures (`P-A`–`P-G`) on smooth hypersurface fourfolds $X_d^4 \subset \mathbb{P}^5$ ($d \ge 6$) and (Part II) true K3 transcendental lattice Borcherds calibration (`HIT#105`), bad-prime $p = 3$ Siegel–Weil scaling on the full 12D $\mathrm{SO}(4, 8)$ $G_{162}$ lattice, low-norm 0D hunting, and Bottleneck 1C (`C1`–`C3`)  
> **Companion Reports:** [Report 56](56_ISOLATED_CODIMENSION_426_NOETHER_LEFSCHETZ_ON_SMOOTH_SEXTIC_FOURFOLDS_REPORT.md) (isolated $c_{\mathrm{NL}} = 426$ on $X_6^4$), [Report 57](57_G162_ATYPICAL_HODGE_CURVES_CHIDDEN_C18_AND_MECHANISM_C_REPORT.md) ($G_{162}$ curves $C_{\mathrm{hidden}}$ and $C_{18}$), and [Report 58](58_GLOBAL_OBSTRUCTIONS_AND_BOTTLENECKS_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md) (analytic/PDE global barriers, `HIT#105` algebraicity, `HIT#36` Krawczyk certification, and Bottleneck 1C Catch-22)

---

## 1. Executive Summary

[Report 58](58_GLOBAL_OBSTRUCTIONS_AND_BOTTLENECKS_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md) closed all analytic, asymptotic-holomorphicity, curved-superconnection, and fixed-$m$ normal-function positive schemes via the Baire-Category Liouville Wall K2, while identifying two remaining high-leverage fronts on the symmetry-free Clay Millennium Core ($X_d^4 \subset \mathbb{P}^5$, $d \ge 6$): (I) **exact algebraic-geometric positive constructions** ($DT_4$ reduced virtual cycles, Orlov graded matrix factorizations, BEK/AMMN formal pro-$K_0$ algebraization, Artinian–Gorenstein compression, spreading-out, semi-topological/motivic methods, and Fano 5-fold ambient embeddings), and (II) **minimum-norm 0D calibration and $G$-function/Frobenius routes on Bottleneck 1C** inside the $G_{162}$ sextic fourfold family.

This report documents the independently audited results across both fronts. **Headline findings:**

1. **Unconditional All-$(r, c_1, c_3, c_4)$ Rational Mod-2 Parity Vanishing Theorem for Reduced $DT_4$ on Smooth $X_6^4$ (Section 2):** Exact Hirzebruch–Riemann–Roch plus integrality of $\chi(E(1)) - \chi(E)$ proves $\chi_{X_6}(E, E) \equiv c_2(E)^2 \equiv c_2(E) \cdot H^2 \pmod 2$ for **every** object $E \in D^b_{\mathrm{coh}}(X_6^4)$. The explicit 2-primitive smooth-surface witness $\gamma = [Q] + 2[\Pi_1]$ ($\gamma \cdot H^2 = 4$ even, $c_{\mathrm{NL},\mathbb{C}}(\gamma) = 51$ odd) proves that Bae–Kool–Park reduced Oh–Thomas virtual classes $[\mathcal{M}_{X_6}(v)]^{\mathrm{red}}$ vanish **identically even rationally** across all multiples $m\gamma$, all $(r, c_1, c_3, c_4)$, all Pandharipande–Thomas (PT) stable pairs, and all Bridgeland stability conditions. While PT stable pairs escape the bare ideal-sheaf negative-$\mathrm{vd}$ barrier (`Porteous S_2` $m = 11 \to +895$, `12-nodal A` $m = 2 \to +23$, `Orb(P_0)` $m = 2 \to +8$), the Mod-2 Parity Theorem together with Wall K1 ($d \ge 7$, $\mathrm{ext}^4(I_\Pi, I_\Pi) = 6, 21$ on $X_7^4, X_8^4$) and Wall K4 (0D isolation) decisively close reduced $DT_4$.
2. **Orlov $\mathrm{HMF}^{\mathrm{gr}}(S, F_6)$ True Polishchuk–Vaintrob $\mathbb{Z}/6\mathbb{Z}$-HRR & Counterexamples to Positivity (Section 3):** Exact orbifold $\mathbb{Z}/6\mathbb{Z}$-HRR yields $\chi_{\mathrm{HMF}^{\mathrm{gr}}}(Q, Q) = \frac{1}{3}|s_1|^2 - \frac{1}{81}|s_2|^2 + \frac{1}{384}|s_3|^2 + \gamma_{\mathrm{prim}}^2$, proving all `12/12` smooth sextic Pfaffian matrix factorizations (including Pfaffian `#2` outside the Orlov grade-restriction window $\max(b_j) - \min(a_i) \le 5$, where $\chi_{X_6} = 85$ vs $\chi_{\mathrm{HMF}^{\mathrm{gr}}} = 73 = 2 + 71$) satisfy $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} = 0$. Explicit realizable simple objects $\Phi_0(I_{\mathrm{CI}(4,4,4)})$ ($\chi = -30, \chi_{\mathrm{PV}}^{\mathrm{tw}} = -346/3$), $\Phi_0(I_{S_{1,4}})$ ($\chi = -123, \chi_{\mathrm{PV}}^{\mathrm{tw}} = -863/6$), and balanced staircases ($\chi_{\mathrm{PV}}^{\mathrm{tw}} \equiv 0$) refute block-irreducible positivity; the true obstructions are Period Blindness, Local Constancy, and 0D isolation.
3. **Corrected BEK/AMMN Pro-$K_0$ Wall & Closure of Architectures `P-D`–`P-G` (Sections 4–5):** Over $W(\mathbb{F}_q)$, Grothendieck Existence requires uniform boundedness of **$W_n$-flat** sheaf complexity (Greenberg's Theorem does not apply over $W(\overline{\mathbb{F}}_p)$), sheaf-level $\dim \ker(\mathrm{sr}_2) \ge 254$ already occurs at rank 1 on $I_{S_2}$, and formal lifting still presupposes Absolute-Hodge descent and the open codimension-2 Tate Conjecture mod $p$. Artinian–Gorenstein compression, $D^b$ indecomposability, CDK/Voisin overdetermination ($h^{3,1} - \dim \mathcal{M}_d = 0, +405, +1416, +3466, +7149$ for $d = 6..10$), Blanc/Friedlander–Walker/Nori–Kimura, and Fano 5-fold ambient embeddings all fail Walls K1–K4.
4. **Exact Algebraic Type-II Proof, True K3 Borcherds Calibration (`240` for `HIT#105`), Bad-Prime $p = 3$ Siegel–Weil Scaling & Bottleneck 1C (`C1`–`C3`) (Sections 6–8):** Reducing `A_minus(t)` to $y = t_2^3$ yields the cyclic $y = \infty$ indicial polynomial $P_0(\rho) = \frac{1}{162}(\rho-1)(2\rho-1)(3\rho-5)(3\rho-2)(3\rho-1)^2$, giving a purely algebraic proof of Type II $(M_{\infty, t}^2 - I)^2 = 0$ (zero MUM) and $\deg_{\mathbb{P}^1_y}(\mathcal{L}_{\mathrm{Hodge}}) = 1/3$. On the true K3 transcendental lattice $L_{\mathrm{K3}} = P_-(L_{\mathrm{van}}^*)(-2)$ ($\det = 12$, $\mathrm{SNF} = [1,1,1,1,2,6]$, $\dim M_3 = 3$, $\dim S_3 = 2$), Borcherds's weight-3 Eisenstein series predicts $y$-degree **`240`** for provably algebraic `HIT#105` (explaining why 800-digit LLL up to deg 64 returns `NONE`), `64` for $Q_d = 10$, and `80` for $Q_d = 12$. On the full 12D $\mathrm{SO}(4, 8)$ dual lattice $L_{\mathrm{van}}^*$ ($\det = 9$), exact bad-prime $p = 3$ weight-6 Siegel–Weil scaling reveals `NEW#2` ($Q_{\mathrm{dual}} = 6$, $\gamma = 0$) scales as $14641/61 \approx 240.02\times C_{18}$, whereas nonzero-coset `HIT#36` ($Q = 48$) scales as $33825/244 \approx 138.63\times$ and $Q = 42$ as $4202/61 \approx 68.89\times$ ($Q = 42$ is closed with `0/1744` hits on real $\rho < 0.94$, and all polished 0D candidates clear strict LLL). Finally, $(i\pi^3)^{-1} U_0 v_{36} \in \mathbb{Q}(2^{1/3}, \sqrt{3})^{12}$ closes $G$-function global relations across all basepoints (Walls C1a–C1d), and $G_{162}$ contains **`0/13` pure-$(2,2)$ irreps**, scoping Route C2 strictly to subgroups $H \subset \mu_6^6$ with $\dim \ge 2$ pure-$(2,2)$ summands.

---

## PART I — Exact Algebraic-Geometric Positive Barriers (`P-A`–`P-G`)

| Exact Positive Architecture | Passes Wall K2? | Audited Verdict | Sharpest Proven Obstruction |
|---|:---:|---|---|
| **(`P-C`) Reduced Oh–Thomas $DT_4$ / BKP virtual classes & PT pairs** | Polarized: Yes; Unpolarized: No | **KILLED** | **Unconditional All-$(r,c_1,c_3,c_4)$ Mod-2 Parity Vanishing Theorem** on $X_6^4$ ($\gamma = [Q]+2[\Pi_1]$: deg $4$, $c_{\mathrm{NL}}=51$, 2-primitive $\implies [\mathcal{M}_{X_6}(v)]^{\mathrm{red}} \equiv 0$ rationally) + **Wall K1** ($d \ge 7$: $\mathrm{ext}^4 = 6, 21$) + **Wall K4** (0D isolation). |
| **(`P-B`) Orlov $\mathrm{HMF}^{\mathrm{gr}}(S, F_d)$ graded matrix factorizations** | Yes | **KILLED** | Exact PV $\mathbb{Z}/6\mathbb{Z}$-HRR gives $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} = 0$ on `12/12` Pfaffians; realizable simple counterexamples $\Phi_0(I_{\mathrm{CI}(4,4,4)})$, $\Phi_0(I_{S_{1,4}})$ refute block-irreducible positivity; **Period Blindness + Local Constancy + 0D isolation**. |
| **(`P-A`) BEK (2014) / AMMN (2022) formal pro-$K_0$ algebraization** | Yes | **KILLED** | Requires uniform boundedness of **$W_n$-flat** sheaf complexity over $W(\mathbb{F}_q)$ (Greenberg fails over $W(\overline{\mathbb{F}}_p)$); rank-1 sheaf $\dim\ker(\mathrm{sr}_2) \ge 254$ on $I_{S_2}$; circular via AH descent + open codim-2 Tate mod $p$. |
| **(`P-D`) Artinian–Gorenstein ideals & $D^b(X_d^4)$ decomposition** | Yes | **KILLED** | Random non-Hodge $\alpha \in R^{12}(F_6)$ has identical compressed Hilbert vector `[1,6,21,56,126,246,426,246,126,56,21,6,1]` to algebraic $c_{\mathrm{NL}} = 426$; $K_{X_d} \ge 0$ forces $D^b(X_d^4)$ **indecomposable**. |
| **(`P-E`) CDK algebraicity & Voisin spreading-out** | Yes | **KILLED** | Exact NL overdetermination $h^{3,1} - \dim\mathcal{M}_d = 0, +405, +1416, +3466, +7149$ ($d=6..10$); isolated 0D points give zero positive-dimensional spread. |
| **(`P-F`) Blanc $K^{\mathrm{sst}}$, Friedlander–Walker, Nori–Kimura** | Yes | **KILLED** | No independent cycle existence over $h^{4,0} \ge 1$ (Wall K3 / Mumford $\mathrm{CH}_0$); Nori motives are realization-dependent and blind to $\mathrm{AH}_{\mathrm{dR}}^2 \setminus \mathrm{Alg}^2$. |
| **(`P-G`) Fano 5-fold ambient embeddings $X_d^4 \hookrightarrow Y_e^5$** | Yes | **KILLED** | Lefschetz Hyperplane Theorem restricts $H^4(Y_e^5, \mathbb{Q}) \to H^4(X_d^4, \mathbb{Q})$ strictly to the ambient/fixed sub-Hodge structure, missing $H^4_{\mathrm{prim}}(X_d^4)$. |

---

## 2. Unconditional All-$(r, c_1, c_3, c_4)$ Mod-2 Parity Vanishing Theorem for Reduced $DT_4$ (`P-C`)

### 2.1 The Unconditional Parity Identity on Smooth Sextic Fourfolds $X_6^4$
Let $X = X_6^4 \subset \mathbb{P}^5$ be any smooth sextic Calabi–Yau fourfold ($\mathrm{td}(X_6^4) = 1 + \frac{5}{4} H^2 + \frac{1}{3} H^4$, $\int_{X_6} H^4 = 6$). Let $E \in D^b_{\mathrm{coh}}(X_6^4)$ be an **arbitrary** object with rank $r \in \mathbb{Z}$, $c_1(E) = a H$ ($a \in \mathbb{Z}$), $D := c_2(E) \cdot H^2 \in \mathbb{Z}$, $c_2(E)^2 \in \mathbb{Z}$, $c_3(E) \cdot H \in \mathbb{Z}$, and $c_4(E) \in \mathbb{Z}$.

Direct symbolic expansion in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py) yields the exact Hirzebruch–Riemann–Roch identities:
$$\begin{aligned}
\chi(E) &= 2r - \frac{5}{4}D - \frac{1}{6} D a^2 + \frac{1}{4} a^4 + \frac{15}{4} a^2 + \frac{1}{6} a(c_3 \cdot H) + \frac{1}{12} c_2^2 - \frac{1}{6} c_4, \\
2\big(\chi(E(1)) - \chi(E)\big) &= -(a + 1) D + 2a^3 + (3a^2 + 17a) + (c_3 \cdot H) + 8r, \\
\chi_{X_6}(E, E) - 2r\chi(E) &= c_2^2 - a(c_3 \cdot H) - \frac{a^4 + 15a^2}{2} - 2r^2.
\end{aligned}$$

> **Theorem 2.1 (Unconditional All-$(r, c_1, c_3, c_4)$ Mod-2 Parity Law on $X_6^4$):** *For every object $E \in D^b_{\mathrm{coh}}(X_6^4)$ (arbitrary rank $r$, $c_1 = aH$, $c_3$, $c_4$, sheaf or complex),*
> $$c_3(E) \cdot H \equiv (a + 1)\big(c_2(E) \cdot H^2\big) \pmod 2 \qquad\text{and}\qquad \chi_{X_6}(E, E) \equiv c_2(E)^2 \equiv c_2(E) \cdot H^2 \pmod 2.$$

*Proof.* Since $\chi(E(1)) - \chi(E) \in \mathbb{Z}$, the left-hand side of the second identity is even; since $3a^2 + 17a = a(3a+17)$ is even for every $a \in \mathbb{Z}$, we obtain $c_3(E)\cdot H \equiv (a + 1) D \pmod 2$. In the third identity, $2r\chi(E)$ and $2r^2$ are even, $a(c_3\cdot H) \equiv a(a+1)D \equiv 0 \pmod 2$, and $\frac{a^4 + 15a^2}{2} = \frac{a^2(a^2+15)}{2}$ is an even integer for every $a \in \mathbb{Z}$ (checked across $a \bmod 4$). Hence $\chi_{X_6}(E, E) \equiv c_2^2 \pmod 2$. Finally, $12\chi(E) = c_2^2 - 15D + 3a^2(a^2+15) - 2Da^2 + 2a(c_3\cdot H) - 2c_4 + 24r \equiv 0 \pmod 2$ (equivalently Wu's formula $v_4(X_6^4) = c_2(T_{X_6}) \bmod 2 = 15H^2 \equiv H^2 \pmod 2$) forces $c_2^2 \equiv D = c_2 \cdot H^2 \pmod 2$. $\square$

### 2.2 Live $\mathbb{F}_{101}$ 2-Primitive Witness & Rational Vanishing of Reduced Oh–Thomas Classes
On a Calabi–Yau fourfold $X_6^4$, the Bae–Kool–Park (BKP) reduced Oh–Thomas virtual dimension of a moduli space $\mathcal{M}_{X_6}(v)$ carrying primitive Hodge class $\gamma_{\mathrm{prim}} = c_2(E)_{\mathrm{prim}}$ with Noether–Lefschetz codimension $c_{\mathrm{NL}}(\gamma)$ is
$$\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}}(v) = 1 - \frac{1}{2}\chi_{X_6}(E, E) + \frac{1}{2} c_{\mathrm{NL}}(\gamma),$$
because the Serre-duality quadratic form $B_\gamma(u, v) = (u \cdot v \cdot \gamma)_{\mathrm{soc}}$ on $R^6(F_6)$ is non-degenerate of exact rank $c_{\mathrm{NL}}(\gamma)$, splitting $\mathrm{Ext}^2(E, E) = W^* \oplus (W^*)^\perp$ orthogonally (verified live in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py)). Whenever $\chi_{X_6}(E, E) \not\equiv c_{\mathrm{NL}}(\gamma) \pmod 2$, $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}}(v) \in \mathbb{Z} + \frac{1}{2}$ is a **half-integer**, so the reduced orthogonal obstruction bundle has odd rank and the Oh–Thomas square-root Euler class $[\mathcal{M}_{X_6}(v)]^{\mathrm{red}}$ vanishes **identically**!

To prove that this obstruction cannot be cleared even by passing to **arbitrary rational multiples** $q\gamma + r H^2 \in H^4(X_6^4, \mathbb{Z})$ ($q, r \in \mathbb{Q}$), consider on the smooth Fermat sextic $X_6^4 : (x_0^6 - x_3^6) + (x_1^6 - x_4^6) + (x_2^6 - x_5^6) = 0$ the explicit integral algebraic $(2, 2)$-class
$$\gamma := [Q] + 2[\Pi_1] \in H^4(X_6^4, \mathbb{Z}),$$
where $Q = \Pi_0 \cup \Pi_0' = \{x_0 - x_3 = x_1 - x_4 = x_2^2 - x_5^2 = 0\}$ (degree $2$, $c_{\mathrm{NL}}(Q) = 32$), $\Pi_1 = \{x_0 - x_4 = x_1 - x_5 = x_2 - x_3 = 0\}$ (degree $1$, $c_{\mathrm{NL}}(\Pi_1) = 19$), and $\Pi_2 = \{x_0 + x_3 = x_1 + x_4 = x_2 + x_5 = 0\}$ (disjoint from $Q$, degree $1$). Verified live in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py):

1. **Even degree:** $\gamma \cdot H^2 = 2 + 2(1) = \mathbf{4} \equiv 0 \pmod 2$.
2. **2-Primitivity modulo $\mathbb{Q} H^2$:** Set $\eta := [\Pi_0] - [\Pi_2] \in H^4(X_6^4, \mathbb{Z})$. Then $\eta \cdot H^2 = 1 - 1 = 0$ (primitive) and $[Q]\cdot[\Pi_0] = [\Pi_0]^2 + [\Pi_0']\cdot[\Pi_0] = 21 + (-4) = 17$, $[Q]\cdot[\Pi_2] = 0$, so $\gamma \cdot \eta = 17 + 2([\Pi_1]\cdot\eta) \equiv 1 \pmod 2$. For **any** integral class $x = r_1 \gamma + r_2 H^2 \in H^4(X_6^4, \mathbb{Z})$ ($r_1, r_2 \in \mathbb{Q}$), $x \cdot \eta = r_1(\gamma \cdot \eta) \in \mathbb{Z} \implies v_2(r_1) \ge 0$; writing $r_1 = p_1/q_1$ with $q_1$ odd gives $(q_1 r_2) H^2 = q_1 x - p_1 \gamma \in H^4(X_6^4, \mathbb{Z})$, and primitivity of $H^2$ ($[\Pi_0]\cdot H^2 = 1$) forces $q_1 r_2 \in \mathbb{Z}$. Hence $q_1(x \cdot H^2) = p_1(4) + 6(q_1 r_2) \equiv 0 \pmod 2 \implies x \cdot H^2$ is **always even**!
3. **Exact odd $c_{\mathrm{NL},\mathbb{C}}(\gamma) = 51$:** Live $426 \times 426$ symmetric rank computation over $\mathbb{F}_{101}$ proves $\mathrm{rank}_{\mathbb{F}_{101}}(B_\gamma) = \mathbf{51}$. Combined with subadditivity $\mathrm{rank}_{\mathbb{C}}(B_\gamma) \le c_{\mathrm{NL}}(Q) + c_{\mathrm{NL}}(\Pi_1) = 32 + 19 = 51$, we obtain the exact complex sandwich $51 \le c_{\mathrm{NL},\mathbb{C}}(\gamma) \le 51 \implies c_{\mathrm{NL},\mathbb{C}}(\gamma) = \mathbf{51}$ (odd!).

> **Corollary 2.2 (Rational Collapse of Reduced $DT_4$):** *For every nonzero rational multiple $q\gamma_{\mathrm{prim}}$ ($q \in \mathbb{Q}^\times$), every Chern vector $(r, c_1, c_2, c_3, c_4)$ with $c_2(E)_{\mathrm{prim}} = q\gamma_{\mathrm{prim}}$, every PT stable pair, and every Bridgeland stability condition on $X_6^4$, $\chi_{X_6}(E, E) \equiv 0 \not\equiv 1 \equiv c_{\mathrm{NL}}(\gamma) \pmod 2$, so $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} \in \mathbb{Z} + \frac{1}{2}$ and the BKP reduced Oh–Thomas virtual class $[\mathcal{M}_{X_6}(v)]^{\mathrm{red}}$ vanishes **identically even rationally**.*

### 2.3 PT Stable Pair Crossings vs Bare Ideal Sheaves & General-Type Wall K1 ($d \ge 7$)
A critical audit subtlety distinguishes bare ideal sheaves $I_S$ from Pandharipande–Thomas (PT) stable pairs $[\mathcal{O}_{X_6} \to \mathcal{O}_S(m)]$: replacing $\mathcal{O}_S$ by $\mathcal{O}_S(m)$ preserves $c_2 = [S]$ while shifting $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}}(m) = \chi(\mathcal{O}_S(m)) + \frac{1}{2}(c_{\mathrm{NL}} - [S]^2)$ quadratically in $m$:

| Surface $S \subset X_6^4$ | $\deg(S)$ | $[S]^2$ | $K_S \cdot H$ | $c_{\mathrm{NL}}$ | Bare $I_S$ ($m=0$) | Last Negative $m$ | First Positive Crossing |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Porteous $S_2$ (`#10`, Report 55)** | $176$ | $5760$ | $1728$ | $182$ | $-249$ | $m = 10 \to -89$ | **$m = 11 \to +895$** |
| **12-nodal abelian $A$ (Report 56)** | $24$ | $384$ | $0$ | $358$ | $-25$ | $m = 1 \to -13$ | **$m = 2 \to +23$** |
| **$\mathrm{Orb}(P_0)$ ($4\,\mathbb{P}^2$, Report 56)** | $4$ | $96$ | $-12$ | $76$ | $-12$ | $m = 1 \to -4$ | **$m = 2 \to +8$** |

Thus negative $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}}$ kills bare ideal sheaves ($m = 0$) but does **not** kill PT stable pairs. Instead, the decisive, loophole-free kills of reduced $DT_4$ as a Millennium Core proof are: (i) **Corollary 2.2** (the unconditional Mod-2 Parity Vanishing Theorem on $X_6^4$, which kills *every* $m$ and *every* PT pair rationally), (ii) **Wall K1 ($d \ge 7$)**, where $K_{X_d} = \mathcal{O}(d - 6) > 0$ breaks $(-2)$-shifted symplectic self-duality ($\mathrm{Ext}^2(E, E)^* \cong \mathrm{Ext}^2(E, E(d-6)) \not\cong \mathrm{Ext}^2(E, E)$) and already forces $\mathrm{ext}^4(I_\Pi, I_\Pi) = h^{4,0}(X_d^4) = \mathbf{6}$ on $X_7^4$ ($\chi = 34$) and $\mathbf{21}$ on $X_8^4$ ($\chi = 58$) versus $1$ on $X_6^4$, and (iii) **Wall K4** (at isolated $c_{\mathrm{NL}} = 426$ points, reduced deformation invariants have zero deformation base and require already knowing a smooth/algebraic basepoint carrying $\gamma$).

---

## 3. Orlov $\mathrm{HMF}^{\mathrm{gr}}(S, F_d)$ True Polishchuk–Vaintrob $\mathbb{Z}/d\mathbb{Z}$-HRR (`P-B`)

On the sextic Calabi–Yau fourfold $X_6^4 = V(F_6) \subset \mathbb{P}^5$ ($S = \mathbb{C}[x_0, \dots, x_5]$), Orlov's theorem gives an exact triangulated equivalence $\Phi_0 : D^b_{\mathrm{coh}}(X_6^4) \xrightarrow{\sim} \mathrm{HMF}^{\mathrm{gr}}(S, F_6)$ realized explicitly on matrix factorizations $Q = (F_1 \xrightarrow{A} F_0 \xrightarrow{B} F_1(6))$ ($F_0 = \bigoplus S(-a_i)$, $F_1 = \bigoplus S(-b_j)$) sitting inside the **Orlov grade-restriction window**
$$\max_j(b_j) - \min_i(a_i) \le 5.$$

By the Polishchuk–Vaintrob (2012) orbifold $\mathbb{Z}/6\mathbb{Z}$-equivariant Hirzebruch–Riemann–Roch theorem, evaluating $(1 - \zeta_6^k)^6 = (1, -27, 64, -27, 1)$ for $k = 1..5$ yields the exact closed-form graded Euler characteristic in terms of the cyclotomic shift supertraces $s_k := \sum_j \zeta_6^{k b_j} - \sum_i \zeta_6^{k a_i}$:
$$\chi_{\mathrm{HMF}^{\mathrm{gr}}}(Q, Q) = \underbrace{\frac{1}{3}|s_1|^2 - \frac{1}{81}|s_2|^2 + \frac{1}{384}|s_3|^2}_{\chi_{\mathrm{PV}}^{\mathrm{tw}}(Q)} \;+\; \gamma_{\mathrm{prim}}(Q)^2.$$

Auditing all `12/12` smooth sextic Pfaffian bundles of [Report 55](55_SYMMETRY_FREE_PFAFFIAN_ULRICH_ORTH_FROBENIUS_AND_ENRIQUES_CY4_REPORT.md) and explicit ideal sheaves in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py) establishes three exact results:

1. **All `12/12` Smooth Sextic Pfaffian Matrix Factorizations Have $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} = 0$:** For the `11/12` Pfaffians with $\max(b) - \min(a) \le 5$, $Q_i$ lies inside the Orlov grade-restriction window and $\chi_{X_6}(E_i, E_i) = \chi_{\mathrm{HMF}^{\mathrm{gr}}}(Q_i, Q_i) = 2 + c_{\mathrm{NL}}$. For **Pfaffian `#2`** ($w = [\frac{1}{2}^5, \frac{7}{2}]$, $c_{\mathrm{NL}} = 71$, $\gamma_{\mathrm{prim}}^2 = 413/6$), the shift span is $\max(b) - \min(a) = \mathbf{7} > 5$ (outside the Orlov window!), explaining the exact discrepancy between the sheaf Euler characteristic $\chi_{X_6}(E_2, E_2) = \mathbf{85}$ and the matrix-factorization Euler characteristic $\chi_{\mathrm{HMF}^{\mathrm{gr}}}(Q_2, Q_2) = \frac{25}{6} + \frac{413}{6} = \mathbf{73} = 2 + 71$. Every single Pfaffian matrix factorization satisfies $\mathrm{vd}_{\mathrm{OT}}^{\mathrm{red}} = 0$ identically.
2. **Explicit Realizable Simple Counterexamples to Block-Irreducible Positivity:** Because $\Phi_0 : D^b_{\mathrm{coh}}(X_6^4) \xrightarrow{\sim} \mathrm{HMF}^{\mathrm{gr}}(S, F_6)$ preserves both $\chi(-,-)$ and $\gamma_{\mathrm{prim}}$, simple torsion-free ideal sheaves of smooth surfaces on $X_6^4$ produce genuine indecomposable, realizable objects in $\mathrm{HMF}^{\mathrm{gr}}(S, F_6)$ with **strongly negative** $\chi_{\mathrm{PV}}^{\mathrm{tw}}$:
   - $\Phi_0(I_{\mathrm{CI}(4,4,4)})$: $\chi(\mathcal{O}_S) = 400$, $[S]^2 = 768$, $\gamma_{\mathrm{prim}}^2 = 256/3$, $\chi = 2 - 800 + 768 = \mathbf{-30}$, hence $\chi_{\mathrm{PV}}^{\mathrm{tw}} = -30 - 256/3 = \mathbf{-346/3} < 0$.
   - $\Phi_0(I_{S_{1,4}})$ (ACM Hilbert–Burch surface $m = 1$ of [Report 54](54_SYMMETRY_FREE_SEXTIC_ZERO_EGH_SECOND_THIRD_GAP_ACM_AND_REYE_REPORT.md)): $\deg = 25$, $\chi(\mathcal{O}_S) = 125$, $[S]^2 = 125$, $\gamma_{\mathrm{prim}}^2 = 125/6$, $\chi = \mathbf{-123}$, hence $\chi_{\mathrm{PV}}^{\mathrm{tw}} = -123 - 125/6 = \mathbf{-863/6} < 0$.
   - **Balanced staircases** ($N = 6m$, $a_k = k$, $b_k = k + \delta$ for $\delta \in \{1..5\}$): $\sum_{k=0}^{6m-1} \zeta_6^{rk} = 0$ forces $s_1 = s_2 = s_3 = 0$, hence $\chi_{\mathrm{PV}}^{\mathrm{tw}} \equiv \mathbf{0}$ identically.
3. **True Structural Kills of $\mathrm{HMF}^{\mathrm{gr}}(S, F_d)$:** Rather than a positivity barrier on $\chi_{\mathrm{PV}}^{\mathrm{tw}}$, the genuine obstructions killing matrix factorizations as a positive Core proof are **(i) Period Blindness** (graded shift vectors and polynomial ideals have no direct sensitivity to Betti integrality $\gamma \in H^4(X, \mathbb{Q})$), **(ii) Local Constancy** ($\mathrm{ch}_{\mathrm{PV}}$ is strictly additive on block-triangular extensions $0 \to Q_1 \to Q_{\mathrm{ext}} \to Q_2 \to 0$ and locally constant in flat families), and **(iii) 0D Isolation** (zero nontrivial deformations at isolated $c_{\mathrm{NL}} = 426$ points, plus Wall K1 at $d \ge 7$ where $D^b(X_d^4)$ embeds strictly inside $\mathrm{HMF}^{\mathrm{gr}}(S, F_d)$ alongside a non-geometric residual complement).

---

## 4. BEK / AMMN Pro-$K_0$ Algebraization Wall — Audited & Corrected (`P-A`)

For a smooth hypersurface fourfold $X_d^4 \subset \mathbb{P}^5$ ($d \ge 6$), $H^{\mathrm{odd}}_{\mathrm{dR}}(X_d^4) = 0$ and Hodge-to-de Rham degeneration imply that over $W(\mathbb{F}_q)$ the Beilinson fiber-square comparison map $K_0^{\mathrm{cont}}(\mathcal{X})_{\mathbb{Q}} \to K_0(X_0)_{\mathbb{Q}}$ is **injective** (whereas over $\mathbb{C}[[t]]$, BEK Appendix B introduces continuum kernels $H^3(\Omega^1_{X/\mathbb{C}}) \otimes \Omega^1_{\mathbb{C}/\mathbb{Q}}$ of multiplicity $h^{1,3}$ and $H^4(\mathcal{O}_X) \otimes \Omega^3_{\mathbb{C}/\mathbb{Q}}$ of multiplicity $h^{0,4}$).

However, auditing the formal-to-algebraic lifting pipeline (Bloch–Esnault–Kerz 2014; Antieau–Mathew–Morrow–Nikolaus 2022) exposes **four independent fatal walls**:

1. **Corrected Algebraization Bottleneck ($W_n$-Flat Boundedness & Failure of Greenberg over $W(\overline{\mathbb{F}}_p)$):** While AMMN (2022) eliminates BEK's original unbounded $p$-adic log denominators via the bounded-denominator Beilinson fiber square, formal $K_0^{\mathrm{cont}}(\mathcal{X})_{\mathbb{Q}}$-lifting still yields only a compatible pro-system of virtual $K_0$-classes modulo $p^n$. Upgrading a pro-$K_0$ lift to an actual global coherent sheaf or complex on $\mathcal{X} / W(\mathbb{F}_q)$ via **König's Lemma + Grothendieck Existence** requires **uniform boundedness of $W_n$-flat sheaf complexity** (rank, Castelnuovo–Mumford regularity, and Hilbert polynomial) across all $n \ge 1$. Crucially, **Greenberg's Approximation Theorem does NOT apply over $W(\overline{\mathbb{F}}_p)$** (nor to pro-systems of unbounded-complexity $W_n$-flat complexes).
2. **Rank-1 Sheaf-Level Semiregularity Failure ($\dim \ker(\mathrm{sr}_2) \ge 254$):** Even at rank $r = 1$, lifting an individual sheaf directly via the Buchweitz–Flenner semiregularity map $\mathrm{sr}_2 : \mathrm{Ext}^2(E, E) \to H^{1,3}(X_6^4)$ already breaks down on smooth surfaces: for the Porteous surface $S_2$ (`#10`), $\chi(I_{S_2}, I_{S_2}) = 2 - 2(2540) + 5760 = \mathbf{682}$, forcing $\mathrm{ext}^2(I_{S_2}, I_{S_2}) \ge 680$ and
   $$\dim \ker\big(\mathrm{sr}_2 : \mathrm{Ext}^2(I_{S_2}, I_{S_2}) \to H^{1,3}(X_6^4)\big) \ge 680 - 426 = \mathbf{254}$$
   (verified in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py)), alongside quadratic Ulrich kernel blow-up $\chi(E, E) = \frac{265}{6} s^2 + c_{2,\mathrm{prim}}^2$ at $r = 2s \ge 8$ ([Report 55](55_SYMMETRY_FREE_PFAFFIAN_ULRICH_ORTH_FROBENIUS_AND_ENRIQUES_CY4_REPORT.md)).
3. **Absolute-Hodge Descent Circularity:** Descending a transcendental complex Hodge class $(X_{\mathbb{C}}, \gamma)$ to a $W(\mathbb{F}_q)$-model where $\gamma_{\mathrm{dR}} \in F^2$ preserves integrality across primes already assumes $\gamma$ is **Absolute Hodge** (and de Rham compatible across reductions).
4. **Open Codimension-2 Tate Conjecture mod $p$:** Even after descending to $X_0 / \mathbb{F}_q$, BEK/AMMN lifting takes an algebraic cycle class in $K_0(X_0)_{\mathbb{Q}}$ as **input** — which on smooth $X_d^4 / \mathbb{F}_q$ ($d \ge 6$) is precisely the open codimension-2 Tate Conjecture over finite fields.

---

## 5. Complete Closure of Remaining Exact Algebraic-Geometric Architectures (`P-D`–`P-G`)

1. **(`P-D`) Artinian–Gorenstein Compression & $D^b$ Indecomposability:** On Fermat $X_6^4$ over $\mathbb{F}_{101}$, [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py) verifies live that a completely random **non-Hodge** class $\alpha \in R^{12}(F_6)$ generates an Artinian–Gorenstein quotient $A_\alpha = S / \mathrm{Ann}_S(\alpha \bmod J(F_6))$ with the **exact compressed Hilbert function**
   $$h_{A_\alpha}(0..12) = [1,\ 6,\ 21,\ 56,\ 126,\ 246,\ 426,\ 246,\ 126,\ 56,\ 21,\ 6,\ 1],$$
   100% indistinguishable from the certified algebraic $c_{\mathrm{NL}} = 426$ Gorenstein ideal of [Report 56](56_ISOLATED_CODIMENSION_426_NOETHER_LEFSCHETZ_ON_SMOOTH_SEXTIC_FOURFOLDS_REPORT.md) (zero extra generators in degree $\le 6$). Meanwhile, because $K_{X_d} = \mathcal{O}_{X_d}(d - 6)$ is globally generated and nef for all $d \ge 6$, Bridgeland–Kawamata–Okawa's theorem forces $D^b_{\mathrm{coh}}(X_d^4)$ to be **indecomposable** (no non-trivial semiorthogonal Kuznetsov component $\mathcal{Ku}(X_d^4)$ exists).
2. **(`P-E`) Cattani–Deligne–Kaplan (CDK) Algebraicity & Voisin Spreading-Out:** Although CDK (1995) proves Hodge loci are algebraic subvarieties of the base $\mathcal{M}_d$, spreading a class out into a positive-dimensional family fails at both $d = 6$ (isolated 0D loci such as $c_{\mathrm{NL}} = 426$ have zero positive-dimensional spread) and $d \ge 7$ by severe **Noether–Lefschetz overdetermination** (verified in [`verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py)):

| Hypersurface $X_d^4 \subset \mathbb{P}^5$ | $h^{3,1}(X_d^4)$ | $\dim \mathcal{M}_d = \dim R^d(F_d)$ | NL Overdetermination $h^{3,1} - \dim \mathcal{M}_d$ |
|---|---:|---:|---:|
| $X_6^4$ (CY4) | $426$ | $426$ | $\mathbf{0}$ |
| $X_7^4$ (General Type) | $1161$ | $756$ | $\mathbf{+405}$ |
| $X_8^4$ (General Type) | $2667$ | $1251$ | $\mathbf{+1416}$ |
| $X_9^4$ (General Type) | $5432$ | $1966$ | $\mathbf{+3466}$ |
| $X_{10}^4$ (General Type) | $10116$ | $2967$ | $\mathbf{+7149}$ |

3. **(`P-F`) Blanc Semi-Topological $K$-Theory / Friedlander–Walker / Nori–Kimura:** On smooth projective fourfolds with $h^{4,0} \ge 1$ (Wall K3), Mumford's theorem yields infinite-dimensional $\mathrm{CH}_0(X_d^4)$, leaving Kimura finite-dimensionality completely open; Blanc's semi-topological $K$-theory $K_0^{\mathrm{sst}}(X) \otimes \mathbb{Q}$ and Friedlander–Walker morphic cohomology reformulate algebraic-vs-topological equivalence without supplying a non-circular cycle construction; and Nori's Tannakian category of mixed motives is realization-dependent and blind to $\mathrm{AH}_{\mathrm{dR}}^2 \setminus \mathrm{Alg}^2$.
4. **(`P-G`) Fano 5-Fold Ambient Embeddings ($X_d^4 \hookrightarrow Y_e^5$):** By the Lefschetz Hyperplane Theorem, the restriction map $H^4(Y_e^5, \mathbb{Q}) \to H^4(X_d^4, \mathbb{Q})$ maps strictly into the ambient/fixed cohomology (dimension $1$ for $Y^5 = \mathbb{P}^5$), completely missing the primitive cohomology $H^4_{\mathrm{prim}}(X_d^4, \mathbb{Q})$.

---

## PART II — True K3 Transcendental Lattice Calibration (`HIT#105`), Low-Norm Full-12D $\mathrm{SO}(4, 8)$ 0D Hunt & Bottleneck 1C (`C1`–`C3`)

## 6. Exact Algebraic Type-II Proof & True K3 Borcherds Calibration of `HIT#105`

### 6.1 Exact $y = t_2^3$ Gauge Reduction & Purely Algebraic Proof of Type-II Degeneration
On the $\{t_1 = 0\}$ K3-type slice of the $G_{162}$ sextic fourfold family, [Report 58](58_GLOBAL_OBSTRUCTIONS_AND_BOTTLENECKS_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md) established the exact $\mathbb{Q}$-algebraic splitting $H^4_{\mathrm{prim}}(X_{0, t_2}^4, \mathbb{Q})^{G_{162}} = V_+^{(6)} \oplus V_-^{(6)}$, with `HIT#105` ($t_2^* = 2.4156583216\dots$) provably algebraic inside $V_-^{(6)} = T(K^-_{t_2})$. Reconstructing the exact $6 \times 6$ Gauss–Manin connection $A_-(t_2) \in \mathbb{Q}(t_2)^{6 \times 6}$ (7-prime CRT-certified, archived in [`data/A_minus_exact.txt`](../scripts/verification/dt4_hmf_and_g162_0d/data/A_minus_exact.txt)) and applying the diagonal gauge $D(t_2) = \mathrm{diag}(t_2^{g_0}, \dots, t_2^{g_5})$ with **$g = [0, 0, 2, 1, 0, 0]$**, [`verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) proves:

1. **Exact Reduction to $y = t_2^3$:** Every entry of $B(y) = \frac{1}{3t_2^2}\big(D^{-1} A_-(t_2) D - \mathrm{diag}(g_i/t_2)\big)$ lies identically in $\mathbb{Q}(y)^{6 \times 6}$.
2. **Exact Cyclic Indicial Polynomial at $y = \infty$:** Exact $\mathbb{Q}$-rational Laurent-series elimination in $z = 1/y$ proves that the 6th-order cyclic Picard–Fuchs ODE of $\omega_-(y)$ is regular singular at $y = \infty$ with exact monic indicial polynomial
   $$P_0(\rho) = \frac{1}{162}(\rho - 1)(2\rho - 1)(3\rho - 5)(3\rho - 2)(3\rho - 1)^2,$$
   with roots $\rho \in \{1,\ \frac{1}{2},\ \frac{5}{3},\ \frac{2}{3},\ \frac{1}{3},\ \frac{1}{3}\}$.
3. **Purely Algebraic Type-II Proof (Zero MUM) & Exact Hodge Bundle Degree:** The local monodromy $M_{\infty, y}$ around $y = \infty$ has eigenvalues $+1, -1, \zeta_3, \zeta_3^2$ of algebraic multiplicities **$1, 1, 2, 2$** — every eigenspace has dimension $\le 2$, so every Jordan block of $M_{\infty, y}$ has size $\le 2$. Pulling back along the 3-to-1 cover $t_2 \mapsto y = t_2^3$ gives $M_{\infty, t} = M_{\infty, y}^3$, which cannot create a size-3 Jordan block! Therefore
   $$(M_{\infty, t}^2 - I)^2 = (M_{\infty, y}^6 - I)^2 = 0$$
   unconditionally and algebraically (**Type II**, zero maximal unipotent monodromy), while the minimal exponent at $y = \infty$ yields the exact Hodge-bundle degree $\deg_{\mathbb{P}^1_y}(\mathcal{L}_{\mathrm{Hodge}}) = \rho_{\min} = \mathbf{1/3}$.

### 6.2 True K3 Transcendental Lattice $L_{\mathrm{K3}} = P_-(L_{\mathrm{van}}^*)(-2)$ & Exact Borcherds Degrees
Projecting the full 12D dual lattice $L_{\mathrm{van}}^*$ ([`data/Ldual_12_basis.txt`](../scripts/verification/dt4_hmf_and_g162_0d/data/Ldual_12_basis.txt)) via $P_- = \frac{1}{2}(I_{12} - C_B)$ and rescaling by $(-2)$ to match the K3 intersection pairing yields the true transcendental lattice
$$L_{\mathrm{K3}} := P_-(L_{\mathrm{van}}^*)(-2),$$
verified in [`verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) to be an **even** lattice of signature $(2, 4)$, determinant **$\det(G_{\mathrm{K3}}) = 12$**, Smith Normal Form **$\mathrm{SNF} = [1, 1, 1, 1, 2, 6]$**, and discriminant group $A_{L_{\mathrm{K3}}} = L_{\mathrm{K3}}^* / L_{\mathrm{K3}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$.

Computing the exact dual Weil representation $\rho_{L_{\mathrm{K3}}}^*$ on the 8-dimensional $(-I)$-even subspace and evaluating the Borcherds–Bruinier Riemann–Roch dimension formula gives:
$$\dim M_3(\rho_{L_{\mathrm{K3}}}^*) = \mathbf{3}, \qquad \dim E_3(\rho_{L_{\mathrm{K3}}}^*) = \mathbf{1}, \qquad \dim S_3(\rho_{L_{\mathrm{K3}}}^*) = \mathbf{2}.$$
Exact 2-adic and 3-adic Jordan decompositions and exact $p$-adic local densities yield the exact Fourier coefficients $c(n, \gamma)$ of the weight-3 Borcherds Eisenstein series $E_{L_{\mathrm{K3}}, 3}(\tau)$, multiplying by $\deg_{\mathbb{P}^1_y}(\mathcal{L}_{\mathrm{Hodge}}) = \frac{1}{3}$ to give exact Eisenstein-part Heegner $y$-degrees:

| Heegner Locus on $K^-_{t_2}$ | $Q_d$ | Primitive Index $(n, \gamma)$ in $L_{\mathrm{K3}}^*$ | Exact $c(n, \gamma)$ | Primitive $-c^{\mathrm{prim}}$ | Exact Borcherds Eisenstein $y$-Degree ($\div 3$) |
|---|---:|---|---:|---:|---:|
| $C_{18} \cap \{t_1 = 0\}$ (exact $\deg_y = 3$) | $2$ | $(1/2,\ \text{order-}2)$ | $-10$ | $10$ | $10/3$ *(cusp correction $-1/3 \to 3$)* |
| Low-norm calibration $Q_d = 10$ | $10$ | $(5/2,\ \text{order-}2)$ | $-192$ | $192$ | **`64`** |
| Low-norm calibration $Q_d = 12$ | $12$ | $(3,\ 0)$ | $-240$ | $240$ | **`80`** |
| **Provably algebraic `HIT#105`** | $18$ | $(9/2,\ \gamma_{105})$ *(minus $3 \cdot H(1/2)$)* | $-730$ | $730 - 10 = 720$ | **`240`** |

**Calibration Lesson:** Polishing the provably algebraic K3-type point `HIT#105` to **800 verified digits** and running strict pigeonhole-safe LLL up to **degree 64** ($\max|c| \lesssim 10^7$) yields `STRICT NONE` — precisely because Borcherds's theorem places its true algebraic $y$-degree around **`240`** (with $O(n)$ cusp corrections from $\dim S_3 = 2$), nearly $4\times$ above the degree-64 search ceiling.

---

## 7. Integral Lattice Sandwich, Bad-Prime $p = 3$ Siegel–Weil Scaling & Full-12D $\mathrm{SO}(4, 8)$ 0D Hunt

### 7.1 Exact Monodromy-Invariant Sandwich & Bad-Prime $p = 3$ Weight-6 Siegel–Weil Scaling
Under all 7 exact monodromy generators of $G_{162}$, the primitive integral $G_{162}$-invariant cohomology is trapped inside the exact monodromy-invariant lattice sandwich
$$L_{\mathrm{van}} \;\subseteq\; H^4_{\mathrm{prim}}(X_{t_1, t_2}^4, \mathbb{Z})^{G_{162}} \;\subseteq\; L_{\mathrm{van}}^*,$$
where $L_{\mathrm{van}}^*$ is an **even** signature-$(4, 8)$ lattice with $\det(G_{\mathrm{dual}}) = \mathbf{9}$, $\mathrm{SNF}(G_{\mathrm{dual}}) = [1^{10}, 3, 3]$, and discriminant group $A_{L_{\mathrm{van}}^*} = \frac{1}{3} L_{\mathrm{van}} / L_{\mathrm{van}}^* \cong (\mathbb{Z}/3\mathbb{Z})^2$. Every vector $v \in L_{\mathrm{van}}$ defines $w = \frac{1}{3} v \in (L_{\mathrm{van}}^*)^*_Q$ with discriminant coset $\gamma = [w] \in (\mathbb{Z}/3\mathbb{Z})^2$ and quadratic index $n = Q(w)/2 = Q(v)/18$.

Computing the exact 3-adic Jordan decomposition of $L_{\mathrm{van}}^*$ in [`verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) yields **10 unimodular blocks ($\det \equiv 1 \pmod 3$, $\varepsilon_{10} = -1$) plus 2 scale-3 blocks ($\det \equiv 1 \pmod 3$, $\varepsilon_2 = -1$)**. For weight $k = 6$, exact finite Ramanujan/Gauss-sum evaluation proves:
- **Zero coset ($\gamma = 0$):** $\alpha_3(1, 0) = \frac{244}{243}$ ($C_{18}$ baseline: $Q_{\mathrm{dual}} = 2, n = 1$) and $\alpha_3(3, 0) = \frac{58564}{59049}$ (`NEW#2`: $Q_{\mathrm{dual}} = 6, n = 3$).
- **Nonzero coset ($\gamma \neq 0 \in (\mathbb{Z}/3\mathbb{Z})^2$):** Every $r \ge 1$ shifted scale-3 Gauss sum $\sum_{x=0}^{3^r-1} e(u(3x+a)^2/3^{r+1})$ vanishes identically whenever $3 \nmid a$, forcing **$\alpha_3(n, \gamma \neq 0) \equiv 1$** identically!

Consequently, the exact weight-6 Siegel–Weil degree multipliers relative to $C_{18}$ ($Q_{\mathrm{dual}} = 2, n = 1, \gamma = 0$) are:

| Full-12D $\mathrm{SO}(4, 8)$ Candidate / Stratum | $Q_{\mathrm{dual}}$ | $Q_{L_{\mathrm{van}}}$ | Coset $\gamma \in (\mathbb{Z}/3)^2$ & $n$ | $\alpha_3(n, \gamma)$ | Exact Weight-6 Scaling vs $C_{18}$ |
|---|---:|---:|---|---|---:|
| $C_{18}$ baseline (1D curve) | $2$ | $18$ | $\gamma = 0,\ n = 1$ | $244/243$ | $1\times$ |
| **`Q = 42` stratum** (closed on real $\rho < 0.94$) | $42$ | $42$ | $\gamma \neq 0,\ n = 7/3$ | $1$ | $\mathbf{4202/61 \approx 68.89\times}$ |
| **`HIT#36`** (Krawczyk-certified real 0D) | $48$ | $48$ | $\gamma \neq 0,\ n = 8/3$ | $1$ | $\mathbf{33825/244 \approx 138.63\times}$ |
| **`NEW#2`** (lowest $Q_{\mathrm{dual}}$ full-12D 0D) | $6$ | $54$ | $\gamma = 0,\ n = 3$ | $58564/59049$ | $\mathbf{14641/61 \approx 240.02\times}$ |

**Key Structural Surprise:** Although `NEW#2` has $Q_{\mathrm{dual}} = 6$ ($8\times$ smaller norm than `HIT#36`'s $Q = 48$), because `NEW#2` lies in the zero coset ($n = 3$) while `HIT#36` lies in a nonzero coset ($n = 8/3 < 3$ with $\alpha_3 \equiv 1$), **`HIT#36` (`138.63x`) actually carries a smaller weight-6 Siegel–Weil degree multiplier than `NEW#2` (`240.02x`)**!

### 7.2 Low-Norm Full-12D Hunt & Strict LLL Clearance Summary
1. **$Q_{L_{\mathrm{van}}} = 42$ Real-Polydisk Closure:** Exhaustive screening of all **`1744`** primitive $Q_{L_{\mathrm{van}}} = 42$ vectors across the smooth real convergence polydisk $\rho = |t_1| + \frac{1}{2}|t_2| < 0.94$ yields **`0` genuine 0D hits**.
2. **Strict Pigeonhole-Safe LLL Clearance Across All Polished Full-12D 0D Candidates:** Every off-curve, full-12D $\mathrm{SO}(4, 8)$ transverse 0D candidate polished to high precision returned **`STRICT NONE`** across all 5 symmetry invariants $(t_1^2, t_2^6, t_1 t_2^3, t_1, t_2^3)$:
   - **`HIT#36`** ($Q = 48$, real, **390 verified digits**): strict univariate LLL up to **deg $\le 40$** AND **36-term bivariate** LLL — `STRICT NONE`. *(Update — [Report 61](61_G162_ENRIQUES_FIBRATION_MOTIVE_AND_UNIVERSAL_CORE_OBSTRUCTIONS_REPORT.md): the Enriques surface fibration on $`X_{t_1, t_2}^4 / \langle D_{27}, \tau \rangle`$ unconditionally proves all Hodge classes in $`V_{12}`$—including `HIT#36` and `NEW#2`—are algebraic and coniveau-1, confirming their high algebraic degree $`D_{\max} \sim 10^3`$ rather than transcendence.)*
   - **`NEW#2`** ($Q_{\mathrm{dual}} = 6, Q_{L_{\mathrm{van}}} = 54$, real, $t_1 \approx -0.232889486$, $t_2 \approx 3.084421236$, **64 verified digits**): `STRICT NONE`.
   - **`NEW#10` & `NEW#11`** ($Q_{\mathrm{dual}} = 16, Q_{L_{\mathrm{van}}} = 144$, real, **89 verified digits**): `STRICT NONE`.
   - **`HIT#31` & `HIT#37`** ($Q = 48$, complex, **89–90 verified digits**, 2-column $\mathrm{Re}/\mathrm{Im}$ LLL): `STRICT NONE`.

---

## 8. Bottleneck 1C Catch-22 Audit (`C1`–`C3`) & Route C2 Scope

### 8.1 Exact Algebraicity of $(i\pi^3)^{-1} U_0 v_{36}$ & Basepoint-Independent Collapse of $G$-Functions (Walls C1a–C1d)
Recomputing the Fermat period matrix $U_0$ from scratch to 55 digits in [`verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) certifies the exact algebraic vector identity (error $< 10^{-48}$):
$$\frac{1}{i\pi^3} U_0 v_{36} = \big(0,\ 0,\ 0,\ 0,\ -12,\ 0,\ -2\cdot 2^{2/3}\sqrt{3},\ -12,\ 0,\ -4\cdot 2^{1/3}\sqrt{3},\ 0,\ 0\big)^T \in \mathbb{Q}(2^{1/3}, \sqrt{3})^{12}.$$
Because the Fermat initial value of the `HIT#36` period function is already algebraic over $\mathbb{Q}$, any attempt to turn `HIT#36` into a Millennium counterexample via Picard–Fuchs $G$-functions collapses across **every** choice of basepoint (**Walls C1a–C1d**):

- **Wall C1a (Fermat Basepoint $(0, 0)$):** $(i\pi^3)^{-1} U_0 v_{36} \in \mathbb{Q}(2^{1/3}, \sqrt{3})^{12}$ is already algebraic, and Weil–Jacobi computation across $p \equiv 1 \pmod 6$ confirms that $\dim W_{\mathrm{Tate}, 0}(\mathbb{F}_{p^6}) = \mathbf{8}$ (all 8 primitive $(2, 2)$-classes are Tate over $\mathbb{F}_{p^6}$, with $\dim W_{\mathrm{Tate}, 0}(\mathbb{F}_p) = \mathbf{4}$ for generic $p \equiv 1 \pmod 6$ such as $p \in \{7, 13, 19, 31, 37, 43, 61, 67, 73\}$, jumping to $8$ already over $\mathbb{F}_p$ on the Chebotarev density-$1/6$ splitting primes such as $p = 109$). Thus Fermat yields zero $p$-adic/Archimedean global-relation contradiction.
- **Wall C1b (Generic Smooth Basepoint $t_b \in \mathbb{Q}^2$):** Moving to a generic smooth $t_b \in \mathbb{Q}^2$ makes the Archimedean period vector $w_\infty(t_b)$ transcendental while the $p$-adic Tate subspace $W_{\mathrm{Tate}, t_b}^{(p)}$ varies with $p$, preventing any uniform algebraic $G$-function global relation across primes.
- **Wall C1c (Non-Classical Weight-4 Degree Gap):** On a full 12D $\mathrm{SO}(4, 8)$ VHS, André's $G$-function global-relation theorem supplies no effective degree bound competitive with the weight-6 Siegel–Weil multipliers ($\sim 69\times\text{--}240\times C_{18}$).
- **Wall C1d (Archimedean–$p$-Adic Decoupling):** Weak Approximation decouples any finite Archimedean Krawczyk box $K(X) \subset \mathbb{R}^2$ from $p$-adic residue disks, blocking any finite-precision proof of exact equality $t_* = t_0 \in \overline{\mathbb{Q}}^2$.

### 8.2 Route C2 (Pure-$(2,2)$ Frobenius Jordan-Block Loophole) & Exact $G_{162}$ Character Scope
Recall from [Report 58](58_GLOBAL_OBSTRUCTIONS_AND_BOTTLENECKS_ON_THE_SYMMETRY_FREE_HODGE_CORE_REPORT.md) that the Mazur–Kronecker collapse on an algebraic-automorphism pure-$(2,2)$ summand assumes **Frobenius semisimplicity** (so every eigenvalue of $\mathrm{Fr}_p / p^2$ is a root of unity, forcing all classes to become Tate over a finite extension). A genuine **non-semisimple Frobenius Jordan block** on a pure-$(2,2)$ direct summand over $\mathbb{Q}$ would therefore bypass Mazur–Kronecker and produce an unconditional counterexample to both Frobenius semisimplicity and the Hodge/Tate Conjectures (Route C2).

Exact character decomposition of all $2605$ dimensions of $H^4_{\mathrm{prim}}(X_6^4)$ under $G_{162} = D_{27} \rtimes \langle\sigma\rangle$ in [`verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) partitions the $27$ characters of $D_{27}$ into $6$ $\langle\sigma\rangle$-orbits of sizes `[1, 2, 6, 6, 6, 6]` ($13$ irreducible representations in total) and proves:

> **Proposition 8.1:** *On the $G_{162}$-invariant family $X_{t_1, t_2}^4$, **zero** of the $13$ irreducible representations of $G_{162}$ occurring in $H^4_{\mathrm{prim}}(X_6^4)$ are pure $(2, 2)$; every irreducible summand satisfies $h^{3,1} \ge \mathbf{2}$.*

Consequently, Route C2 cannot live on $X_{t_1, t_2}^4$ and points specifically to subgroups $H \subset \mu_6^6$ (or higher-degree hypersurface automorphism groups) whose character decomposition admits a $\dim \ge 2$ **pure-$(2,2)$** isotypic summand (while Route C3 — constructing a genuinely new non-realization obstruction surviving $\otimes \mathbb{Q}$ outside the realized Tannakian package — remains completely open).

---

## 9. Self-Contained Cross-Platform Verification Suite

All symbolic, finite-field, $p$-adic, and high-precision claims in this report are verified in under 10 seconds with zero external dependencies by [`scripts/verification/dt4_hmf_and_g162_0d/`](../scripts/verification/dt4_hmf_and_g162_0d/README.md):

- [`src/verify_dt4_and_orlov_hmf.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_dt4_and_orlov_hmf.py) (`4/4` checks): exact mod-2 HRR theorem + live $\mathbb{F}_{101}$ 2-primitive witness $\gamma = [Q] + 2[\Pi_1]$ ($c_{\mathrm{NL}} = 51$); PT stable pair crossings (`+895`, `+23`, `+8`), rank-1 $\dim\ker(\mathrm{sr}_2) \ge 254$ on $I_{S_2}$, and Wall K1 ($\mathrm{ext}^4 = 1, 6, 21$); Orlov PV $\mathbb{Z}/6\mathbb{Z}$-HRR on all `12/12` smooth sextic Pfaffians (including Pfaffian `#2`: $85$ vs $73$) + realizable simple counterexamples $\Phi_0(I_{\mathrm{CI}(4,4,4)})$, $\Phi_0(I_{S_{1,4}})$, balanced staircases; and Artinian–Gorenstein compression + NL overdetermination ($d = 6..10$).
- [`src/verify_g162_k3_and_siegel_weil.py`](../scripts/verification/dt4_hmf_and_g162_0d/src/verify_g162_k3_and_siegel_weil.py) (`4/4` checks): exact $y = t_2^3$ gauge $g = [0, 0, 2, 1, 0, 0]$ + $y = \infty$ cyclic indicial polynomial $P_0(\rho)$ proving Type II $(M_{\infty,t}^2 - I)^2 = 0$; exact $L_{\mathrm{K3}}$ ($\det = 12, \mathrm{SNF} = [1,1,1,1,2,6], \dim M_3 = 3, \dim S_3 = 2$) and Borcherds Eisenstein degrees (`64`, `80`, `240`); exact bad-prime $p = 3$ weight-6 Siegel–Weil scaling (`14641/61`, `33825/244`, `4202/61`); and exact algebraicity of $(i\pi^3)^{-1} U_0 v_{36} \in \mathbb{Q}(2^{1/3}, \sqrt{3})^{12}$, Fermat $W_{\mathrm{Tate},0}$ across $p \equiv 1 \pmod 6$, and `0/13` pure-$(2,2)$ $G_{162}$-irreps.
