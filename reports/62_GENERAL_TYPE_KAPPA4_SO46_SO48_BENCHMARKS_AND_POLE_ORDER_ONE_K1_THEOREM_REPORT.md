# Technical Report 62: General-Type κ = 4 SO(4,6) / SO(4,8) Hodge Benchmarks and the All-Even-Degree Pole-Order-1 K₁ᵃˡᵍ Theorem

**Author:** Ahmet Özer ([ORCID: 0009-0000-0059-8071](https://orcid.org/0009-0000-0059-8071))  
**Date:** December 31, 2026  
**Scope:** Independent computational and analytic core investigation — **zero modifications to Lean 4 source files** (`233` Lean files, `0 sorry`, `0` custom axioms).  
**Executable Verification Suite:** [`scripts/verification/kappa4_benchmarks_and_pole1_k1/`](../scripts/verification/kappa4_benchmarks_and_pole1_k1/README.md) (Suite 7: two zero-`scipy`, cross-platform Python scripts passing under `python3 -W error`).

---

## Executive Summary & Epistemic Notice

> **Epistemic Status:** This report does **not** prove or disprove the Clay Mathematics Institute Millennium Prize Hodge Conjecture (`ClayMillenniumHodgeConjecture`). It closes two concrete open problems left by [Report 61](61_G162_ENRIQUES_FIBRATION_MOTIVE_AND_UNIVERSAL_CORE_OBSTRUCTIONS_REPORT.md) on the symmetry-free Clay core:
>
> 1. **Negative Direction — Replacing the Collapsed $`G_{162}`$ Benchmark with Unconditionally Fibration-Immune General-Type ($\kappa = 4$) Benchmarks:** Report 61 proved that the order-54 quotient $`X_{t_1,t_2}^4 / \langle D_{27}, \tau \rangle`$ has $\kappa = -\infty$ and carries an explicit Enriques surface fibration placing every Hodge class in $`V_{12}`$ (including $`C_{\mathrm{hidden}}, C_{18}, \mathrm{HIT\#36}`$) in coniveau 1. Here we construct and certify from first principles the **first two general-type ($\kappa = 4$, Reid–Tai canonical `minAge = 1.0000`, zero quasireflections) non-Shimura polarized weight-4 VHS benchmarks** unconditionally immune to *all* Enriques, K3, abelian, elliptic, and rational surface fibrations by Viehweg (1977) / Kawamata (1981) $`C_{4,2}`$:
>    - **Rank-10 $`SO(4,6)`$ $`V_{10} = (3', z=+1)^{C_4} \subset H^4(X_8^4/H_{512}, \mathbb{Q})`$** (`|G| = 512`, `dim Lie(MT) = 45/45`, smooth isolated 0D Hodge point `V_10 HIT#1` with unconditional Gershgorin certificate $\rho = 0.6216 < 1$), and
>    - **Rank-12 $`SO(4,8)`$ $`V_{12}^{(A)} = [Z_\Pi]^\perp \subset H^4(X_7^4/G_{882}, \mathbb{Q})`$** (`|G| = 882`, `dim Lie(MT) = 66/66`, 21-plane fixed orbit $[Z_\Pi]$, smooth isolated 0D Hodge point `HIT_A#1` with $\rho = 0.1839 < 1$).
>    We simultaneously prove that even on these minimal general-type benchmarks, Bottleneck 1C persists: exact Legendre $p$-adic Pochhammer growth at the single Fermat bad prime already beats the Euclidean 2D Griffiths–Schmid Ahlfors–Schwarz curvature ceiling ($`4\log 2 = 2.7726 > 2.3340`$ on $`V_{10}`$ and $`\frac{7}{6}\log 7 = 2.2702 > 1.8175`$ on $`V_{12}^{(A)}`$).
> 2. **Positive Direction — All-Even-Degree Pole-Order-1 $`K_1^{\mathrm{alg}}(U_{2k})`$ Non-Vanishing & Sharpened Analytic/Gauge Obstructions:** Resolving Gap #2 of Report 61, we prove symbolically and numerically for **every even degree $`d = 2k \in \{2, 4, 6, 8\}`$** (in particular CY4 $`X_6^4`$ and general-type $`X_8^4`$) that $`A_{2k} = \mathrm{Sym}^2(X(L, G))/F_{2k} \in \mathrm{SL}_{10}(\mathcal{O}_{\mathrm{alg}}(U_{2k}))`$ produces a strict pole-order-1 flat Maurer–Cartan form $`\theta_{2k} = A_{2k}^{-1} dA_{2k}`$ with **nonzero cohomology class** $`[\mathrm{Tr}(\theta_{2k}^{\wedge 5})] = \frac{480}{k}\det J(L,G;x)\,\Omega_{\mathbb{P}^5}/F_{2k}^3 \neq 0 \in H^5_{\mathrm{dR}}(U_{2k})`$, governed by a universal 3-line associative-algebra pole-order drop ($5 \to 3$, $`R^{\wedge 3} \equiv 0`$). We further certify Higher-Gerbe GAGA failure, Kuranishi rigidity, the 15D RM-Bogomolov–Lübke spectrum and $\mathfrak{su}(r)$ Jacobi witness, an **exact topologically integral $SU(3)$** bundle witnessing $`O(1/m^2)`$ / $`O(1/m^4)`$ non-Hodge $(3,1)$ Yang–Mills excess-energy decay, and Sheridan's CY4 mirror Hodge accounting.

---

## 1. General-Type ($\kappa = 4$) Non-Shimura Benchmarks: $SO(4,6)$ and $SO(4,8)$

### 1.1 Why $\kappa = 4$ Unconditionally Blocks Surface-Fibration Collapse ($C_{4,2}$)

In [Report 61](61_G162_ENRIQUES_FIBRATION_MOTIVE_AND_UNIVERSAL_CORE_OBSTRUCTIONS_REPORT.md), the $`G_{162}`$-sextic quotient $`X_{t_1,t_2}^4 / \langle D_{27}, \tau \rangle`$ had $`h^{4,0} = 0`$ and Kodaira dimension $\kappa = -\infty$, permitting a dominant Enriques surface fibration $`Y \to \mathbb{P}^2`$ whose fibers carry $\kappa(F) = 0$ and force all Hodge classes into coniveau 1. To prevent *any* birational reduction via Enriques, K3, abelian, elliptic, or rational surface fibrations, we require a smooth projective resolution $\widetilde{Y} \to Y = X_d^4 / G$ of **general type** ($\kappa(\widetilde{Y}) = 4$):

> **Proposition 1.1 (Fibration Immunity via Iitaka $`C_{4,2}`$).** Let $\widetilde{Y}$ be a smooth projective fourfold with $\kappa(\widetilde{Y}) = 4$. Then $\widetilde{Y}$ admits no dominant rational map $`f : \widetilde{Y} \dashrightarrow B`$ onto a surface $B$ whose general fiber $F$ has $\kappa(F) \le 0$ (rational, ruled, Enriques, K3, abelian, or bielliptic).

*Proof.* By Viehweg (1977) and Kawamata (1981), the Iitaka subadditivity conjecture $`C_{n, m}`$ holds unconditionally whenever the general fiber has dimension $2$ (a surface). Resolving indeterminacies of $f$, we obtain $`\kappa(\widetilde{Y}) \le \kappa(F) + \dim B \le 0 + 2 = 2 < 4`$, a contradiction. $\square$

To certify $\kappa(\widetilde{Y}) = 4$ for a quotient $`Y = X_d^4 / G`$ ($d \ge 7$, where $`K_{X_d^4} \cong \mathcal{O}(d - 6)`$ is ample), it suffices by the **Reid–Tai criterion** to verify directly on the 4-dimensional tangent spaces $`T_p X_d^4 = (\ker dF_p)/\mathbb{C}p`$ that:
1. Every fixed stratum $`E_\lambda \cap X_d^4`$ of every non-scalar $`g \in G`$ is smooth inside $`X_d^4`$ (`sing = 0`),
2. $G$ contains **zero quasireflections** on $`T_p X_d^4`$ (`qrefl = 0`), and
3. Every non-trivial $`d g_p |_{T_p X_d^4}`$ has Reid–Tai age $`\sum_{j=1}^4 \{a_j\} \ge 1`$ (`bad_age = 0`).

Under (1)–(3), $Y$ has strictly **canonical singularities**, so $\pi_* \omega_{\widetilde{Y}}^{\otimes m} = (\omega_{X_d^4}^{\otimes m})^G$ for every $m \ge 1$. Taking $m$ divisible by $`L := \mathrm{lcm}\{\mathrm{ord}(\det g) : g \in G\}`$ annihilates the determinant character on $\Omega_{\mathbb{P}^5}(6)$, yielding $\dim H^0(\widetilde{Y}, K_{\widetilde{Y}}^{\otimes m}) \sim \frac{d(d-6)^4}{24 \lvert G\rvert} m^4 = \Theta(m^4)$ and therefore $\kappa(\widetilde{Y}) = 4$ unconditionally.

### 1.2 Benchmark I: Rank-10 $SO(4,6)$ Motive $V_{10}$ on $X_8^4 / H_{512}$

Let $`P_{48} = \langle (3,1,2,0,4,5),\ (1,2,0,4,5,3),\ (1,0,2,4,3,5)\rangle \le S_6`$ ($`\lvert P_{48}\rvert = 48`$), let $`O_0, O_1, O_2, O_3`$ be the $`P_{48}`$-monomial orbits of $(8,0,0,0,0,0)$, $(0,0,4,0,0,4)$, $(0,1,1,4,1,1)$, and $(0,2,2,0,2,2)$ (sizes $`6, 3, 6, 3`$), and let $`D_{128} \le (\mathbb{Z}/8\mathbb{Z})^6 / \Delta`$ be the order-128 diagonal stabilizer of all four orbits. Define the cyclic order-4 subgroup $`C_4 = \langle g_4 \rangle \le P_{48}`$ generated by $`g_4 = (1, 3, 5, 4, 0, 2)`$, and set $`H_{512} := D_{128} \rtimes C_4`$ ($`\lvert H_{512}\rvert = 512`$).

On the 2-parameter slice $`t_3 = 0`$ ($`F_8(t_1, t_2) = O_0 + t_1 O_1 + t_2 O_2`$), the entire group $`D_{128} \rtimes P_{48}`$ acts by automorphisms. The rational projector
$$e_{V_{10}} := \sum_{p \in P_{48}} \left(\sum_{k=0}^3 \chi_{3',+}(g_4^{-k} p)\right) p \in \mathbb{Q}[P_{48}]$$
is verified directly in [`verify_kappa4_so46_so48_benchmarks.py`](../scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_kappa4_so46_so48_benchmarks.py) to be **$C_4$-bi-invariant** and an **exact $\mathbb{Q}$-idempotent** ($`e_{V_{10}}^2 = 64\,e_{V_{10}}`$), so it descends as a Chow-motive correspondence cutting out an irreducible rank-10 polarized $\mathbb{Q}$-VHS $`V_{10} \subset H^4(X_8^4 / H_{512}, \mathbb{Q})`$ with Hodge numbers `(0, 2, 6, 2, 0)` and exact integer pairing $`Q_{\mathbb{Z}}`$ of signature `(6, 4)`.

### 1.3 Benchmark II: Rank-12 $SO(4,8)$ Motive $V_{12}^{(A)}$ on $X_7^4 / G_{882}$

Let $`P_{18} = \langle (1,2,0,3,4,5),\ (3,4,5,0,1,2)\rangle \le S_6`$ ($`\lvert P_{18}\rvert = 18`$), and let $`O_0, O_1, O_2`$ be the $`P_{18}`$-orbits of $(7,0,0,0,0,0)$, $(0,0,0,1,2,4)$, and $(0,1,3,1,1,1)$ defining the exact 2-parameter septic family $`F_7(t_1, t_2) = O_0 + t_1 O_1 + t_2 O_2`$. Its diagonal stabilizer $`D_{49}`$ has order $49$, giving $`G_{882} := D_{49} \rtimes P_{18}`$ ($`\lvert G_{882}\rvert = 882`$).

Direct symbolic evaluation in SymPy proves that the linear $\mathbb{P}^2$ subspace
$$\Pi := \{x_0 + x_3 = x_1 + x_4 = x_2 + x_5 = 0\} \subset \mathbb{P}^5$$
satisfies $`O_0|_\Pi = O_1|_\Pi = O_2|_\Pi \equiv 0`$ identically for all $`(t_1, t_2) \in \mathbb{C}^2`$. Its $`G_{882}`$-orbit consists of **exactly 21 linear 2-planes** inside $`X_7^4(t_1, t_2)`$, whose orbit sum $[Z_\Pi]$ accounts for the unique constant $(2,2)$ class inside the 13-dimensional space $`H^4(X_7^4)^{G_{882}}`$ (`h = (0, 2, 9, 2, 0)`). Its $Q$-orthogonal complement $`V_{12}^{(A)} := [Z_\Pi]^\perp`$ is an irreducible rank-12 polarized $\mathbb{Q}$-VHS with Hodge numbers `(0, 2, 8, 2, 0)` and exact signature `(8, 4)`.

### 1.4 Complete Certified Benchmark Comparison & Rigidity Census

All invariants below are certified from first principles in [`verify_kappa4_so46_so48_benchmarks.py`](../scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_kappa4_so46_so48_benchmarks.py):

| Metric | Benchmark I: $`V_{10}`$ ($`X_8^4/H_{512}`$) | Benchmark II: $`V_{12}^{(A)}`$ ($`X_7^4/G_{882}`$) |
| :--- | :--- | :--- |
| Group order / `lcm(ord(det))` | `512` / `4` | `882` / `14` |
| Fixed strata checked (`sing`/`qrefl`/`bad_age`) | `612` (`0` / `0` / `0`) on $`t_3=0`$ & $`t_3\neq 0`$ | `2964` (`0` / `0` / `0`) |
| Reid–Tai `minAge` / Kodaira $\kappa(\widetilde{Y})$ | `1.000000` / **$\kappa = 4$ (General Type)** | `1.000000` / **$\kappa = 4$ (General Type)** |
| Polarized $\mathbb{Q}$-VHS rank & Hodge vector | `10`, `(0, 2, 6, 2, 0)`, sig `(6, 4)` | `12` (`+[Z_Pi]=13`), `(0, 2, 8, 2, 0)`, sig `(8, 4)` |
| Relative 1st Hodge–Riemann error | `4.25e-16` | `5.61e-15` |
| Exact $\dim_{\mathbb{C}} \mathrm{Lie}(\mathrm{MT})$ | **`45 / 45` = $`\mathfrak{so}(4, 6)`$** | **`66 / 66` = $`\mathfrak{so}(4, 8)`$** |
| Certified isolated real 0D Hodge point | `V_10 HIT#1`: `(-0.142932797979, +0.550098753618)` | `HIT_A#1`: `(+0.065739337515, +0.118209240894)` |
| Cycle block, norm $`Q_{\mathbb{Z}}`$, Jacobian | $`V_+`$, $`Q_{\mathbb{Z}} = 34`$, $\lvert\det J\rvert = 2.40\times 10^9$ | $`V_-`$, $`Q_{\mathbb{Z}} = 69`$, $\lvert\det J\rvert = 1.63\times 10^9$ |
| Unconditional Gershgorin smoothness $\rho$ | **`0.621565 < 1`** (smooth over $\mathbb{C}$) | **`0.183949 < 1`** (smooth over $\mathbb{C}$) |
| 2D Ahlfors–Schwarz ceiling $\log\rho_{\mathrm{AS}}^{\mathrm{Eucl}}$ | `+2.3340` | `+1.8175` |
| Single Fermat bad-prime Pochhammer rate | $`p=2: 4\log 2 = +2.7726`$ (**beats AS!**) | $`p=7: \frac{7}{6}\log 7 = +2.2702`$ (**beats AS!**) |

**Exact Gershgorin Smoothness Proof.** For any $`F(x) = \sum_{i=0}^5 x_i^d + \sum_{k=1}^2 t_k O_k(x)`$, if $\nabla F(x) = 0$ with $`\max_i \lvert x_i\rvert = \lvert x_{i_0}\rvert = 1`$, then the triangle inequality forces $`d = \lvert d x_{i_0}^{d-1}\rvert \le \sum_{k=1}^2 \lvert t_k\rvert \sum_{e \in O_k} e_{i_0}`$. Hence $`\rho(t_1, t_2) := \max_i \frac{1}{d}\sum_{k=1}^2 \lvert t_k\rvert \sum_{e\in O_k} e_i < 1`$ unconditionally certifies global smoothness of $`X_d^4(t_1, t_2)`$ over $\mathbb{C}$ with zero numerical ambiguity.

**Exact Legendre Bad-Prime Pochhammer Lock.** At the Fermat basepoint, the period Taylor expansions carry hypergeometric Pochhammer factors $`(1/d)_n / n!`$. By Legendre's formula (verified bit-exactly over $\mathbb{Q}$ for $`n = 1 \dots 120`$):
- For $`d = 8, p = 2`$: $`-v_2((1/8)_n / n!) = 4n - s_2(n) \implies \tau_2 = 4\log 2 \approx 2.7726 > 2.3340`$.
- For $`d = 7, p = 7`$: $`-v_7((1/7)_n / n!) = n + \frac{n - s_7(n)}{6} \implies \tau_7 = \frac{7}{6}\log 7 \approx 2.2702 > 1.8175`$.

Thus on *both* general-type benchmarks—even before adding the Prime Number Theorem $+1.0$ global denominator term—the single Fermat bad prime already exceeds the Euclidean 2D Griffiths–Schmid Ahlfors–Schwarz curvature ceiling, confirming that **Bottleneck 1C survives intact in $\kappa = 4$** (the same $G$-function wall is not an artifact of $`G_{162}`$'s Enriques fibration).

**Rank 6–9 General-Type Rigidity Census (`Check 5`).** Searching complete intersections for still smaller $\kappa = 4$ non-Shimura ranks (`6`–`9`) reveals sharp deformation rigidity:
- $`\mathrm{CI}(4,4) \subset \mathbb{P}^6 / (D_{64} \rtimes \mathbb{Z}_7)`$ (`minAge = 1.25`, strictly terminal) admits only `7` invariant quartic monomials (`1` $\mathbb{Z}_7$-orbit of $`x_i^4`$) $\implies$ **0 moduli (rigid)**;
- $`\mathrm{CI}(3,3,3) \subset \mathbb{P}^7 / (D_{81} \rtimes D_{16})`$ (`minAge = 1.00`, canonical) admits only `8` invariant cubic monomials (`1` $\mathbb{Z}_8$-orbit of $`x_i^3`$) $\implies$ **0 moduli (rigid)**.

Thus $`V_{10}`$ ($`SO(4,6)`$) and $`V_{12}^{(A)}`$ ($`SO(4,8)`$) are the minimal positive-moduli general-type benchmarks found across hypersurfaces and complete intersections.

---

## 2. All-Even-Degree Pole-Order-1 Flat $K_1^{\mathrm{alg}}(U_{2k})$ Non-Vanishing Theorem

In [Report 61](61_G162_ENRIQUES_FIBRATION_MOTIVE_AND_UNIVERSAL_CORE_OBSTRUCTIONS_REPORT.md), Section 5 established a Bass–Vaserstein $N = 6$ pole-order-1 flat counterexample $A_d$ whose 5th Chern–Simons form vanished identically ($\mathrm{Tr}(\theta_d^{\wedge 5}) \equiv 0$), leaving open **Gap #2**: whether *every* algebraic pole-order-1 flat Maurer–Cartan form $\theta = A^{-1} dA$ on $`U_d = \mathbb{P}^5 \setminus X_d^4`$ must have trivial cohomology class $`[\mathrm{Tr}(\theta^{\wedge 5})] = 0 \in H^5_{\mathrm{dR}}(U_d)`$. We now settle Gap #2 negatively for **all even degrees $`d = 2k \ge 2`$**.

### 2.1 Universal 3-Line Associative-Algebra Pole-Order Drop ($5 \to 3$)

> **Theorem 2.1 (Universal Pole-Order Drop).** Let $`\theta = z_1^{-1} \sum_{a=1}^5 R_a\,dz_a + \eta`$ be any flat $`\mathfrak{gl}_N`$-valued meromorphic 1-form with at most a simple pole along a smooth hypersurface $`\{z_1 = 0\}`$ ($`R_a, \eta`$ holomorphic). Then $`\mathrm{ord}_{z_1 = 0}(\mathrm{Tr}(\theta^{\wedge 5})) \le 3`$ automatically.

*Proof.* Expanding the flatness condition $d\theta + \theta \wedge \theta = 0$ at pole order $z_1^{-2}$ gives $`[R_i, R_j] = 0`$ for all $`2 \le i, j \le 5`$ and $`[R_1, R_j] = R_j`$ for all $`2 \le j \le 5`$. In *any* associative algebra, every triple product antisymmetrization $`R^{\wedge 3}`$ vanishes identically:
- For $`2 \le i < j < k \le 5`$, mutual commutativity implies $`\sum_{\sigma \in S_3} \mathrm{sgn}(\sigma) R_{\sigma(i)} R_{\sigma(j)} R_{\sigma(k)} = 0`$.
- For $`1 < i < j \le 5`$, pairing $`(R_1 R_i - R_i R_1) R_j + R_j(R_1 R_i - R_i R_1) - (i \leftrightarrow j)`$ simplifies via $`[R_1, R_m] = R_m`$ and $`[R_i, R_j] = 0`$ to $`R_i R_j + R_j R_i - R_j R_i - R_i R_j = 0`$.

Therefore $`R^{\wedge 3} \equiv 0`$, hence $`R^{\wedge 4} \equiv 0`$ and $`R^{\wedge 5} \equiv 0`$. By cyclicity of the matrix trace, both the $z_1^{-5}$ term $`\mathrm{Tr}(R^{\wedge 5})`$ and the $z_1^{-4}$ term $`5\,\mathrm{Tr}(\eta \wedge R^{\wedge 4})`$ vanish identically, dropping the pole order from $5$ to at most $3$. $\square$

### 2.2 Explicit Nonzero Pole-Order-1 Realization in $`\mathrm{SL}_{10}(\mathcal{O}_{\mathrm{alg}}(U_{2k}))`$

> **Theorem 2.2 (All-Even-Degree Pole-Order-1 Non-Vanishing).** For every integer $k \ge 1$ and smooth even-degree hypersurface $`X_{2k}^4 = \{F_{2k} = 0\} \subset \mathbb{P}^5`$ with $`F_{2k} = \sum_{i=0}^2 L_i G_i = x_0^{2k} + x_1^{2k} + x_2^{2k} - x_3^{2k} - x_4^{2k} - x_5^{2k}`$ ($`L_i = x_i^k - x_{i+3}^k`$, $`G_i = x_i^k + x_{i+3}^k`$), let $X(L, G)$ and $Y(L, G)$ be the skew-symmetric $`4 \times 4`$ Pfaffian matrix factorization satisfying $`X Y = F_{2k} I_4`$ and $`\det X = F_{2k}^2`$. Define $`A_{2k} := \mathrm{Sym}^2(X(L, G)) / F_{2k} \in \mathrm{SL}_{10}(\mathcal{O}_{\mathrm{alg}}(U_{2k}))`$. Then:

1. $A_{2k}$ is homogeneous of degree $0$, globally single-valued on $`U_{2k} = \mathbb{P}^5 \setminus X_{2k}^4`$, and satisfies $\det A_{2k} \equiv 1$ with inverse $`A_{2k}^{-1} = \mathrm{Sym}^2(Y(L,G))/F_{2k}`$.
2. Its flat Maurer–Cartan 1-form $`\theta_{2k} = A_{2k}^{-1} dA_{2k} = d(\mathrm{Sym}^2)\!\left(\frac{Y dX - dY \cdot X}{2 F_{2k}}\right)`$ has **strict pole order 1** along $`X_{2k}^4`$, vanishes identically on the Euler vector field ($\iota_E \theta_{2k} \equiv 0$), is traceless, and has semisimple normal-residue spectrum $`R_1 = \{-1^3, 0^4, +1^3\}`$.
3. Its 5th Chern–Simons form realizes the **nonzero primitive $(2,2)$ Griffiths residue class** $`[\mathrm{Tr}(\theta_{2k}^{\wedge 5})] = \frac{480}{k}\,\det J(L, G; x)\,\Omega_{\mathbb{P}^5} / F_{2k}^3 \neq 0 \in H^5_{\mathrm{dR}}(U_{2k}) \cong H^4_{\mathrm{prim}}(X_{2k}^4)`$, where symbolically $`\det J(L, G; x) = \pm 8 k^6 (x_0 x_1 x_2 x_3 x_4 x_5)^{k-1}`$ is a strictly nonzero element of the Jacobian ring $`R^{6(k-1)}(F_{2k}) = \mathbb{C}[x_0,\dots,x_5]/(x_i^{2k-1})`$ since $`k - 1 < 2k - 1`$ for every $k \ge 1$.

Verified symbolically and numerically in [`verify_pole1_k1_and_ym_gerbe_walls.py`](../scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_pole1_k1_and_ym_gerbe_walls.py) across $`d \in \{2, 4, 6, 8\}`$ (`480/k` = `480.0`, `240.0`, `160.0`, `120.0`, exact `det J` = `8`, `512 x_0..x_5`, `5832 (x_0..x_5)^2`, `32768 (x_0..x_5)^3`, and `R_1 = {-1^3, 0^4, +1^3}`). This completely disproves any pole-order-1 cohomological vanishing barrier on CY4 $`X_6^4`$ and general-type $`X_8^4`$, showing that the true $`K_1^{\mathrm{alg}}(U_d)`$ difficulty is the *matrix-size / pole-order Dual Complexity Divergence* on general non-Pfaffian classes, not a pole-order-1 topological obstruction.

---

## 3. Sharpened Positive-Direction Obstructions: Gerbes, Integral $SU(3)$ Yang–Mills & CY4 Mirrors

Verified in Checks 2–4 of [`verify_pole1_k1_and_ym_gerbe_walls.py`](../scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_pole1_k1_and_ym_gerbe_walls.py):

1. **Higher-Gerbe GAGA Failure, Kuranishi Rigidity & Foliation Bounds (`Check 2`):**
   From the analytic exponential sequence on smooth $`X_d^4 \subset \mathbb{P}^5`$ ($`H^3(\mathcal{O}_X) = 0`$), rational analytic 2-gerbes have exact dimension $`\dim_{\mathbb{Q}} H^3(X_{\mathrm{an}}, \mathcal{O}^*) \otimes \mathbb{Q} = b_4 - 2h^{4,0} \in \{2604, 6655, 14666\}`$ for $`d \in \{6, 7, 8\}`$, whereas both Zariski and étale rational cohomology vanish identically ($`H^3(X_{\mathrm{Zar}}, \mathcal{O}^*) = H^3(X_{\text{ét}}, \mathbb{G}_m)_{\mathbb{Q}} = 0`$). Simultaneously, every Kähler deformation remains a hypersurface ($`\dim H^1(X_d^4, T) = (426, 756, 1251) \le h^{3,1} = (426, 1161, 2667)`$), and any rank-2 foliation $\mathcal{F}$ requires $`K_{\mathcal{F}} \ge \lfloor(d-4)/2\rfloor H`$ ($`1H, 1H, 2H`$).
2. **8D Yang–Mills / HYM Instanton Wall & Exact Integral $SU(3)$ $O(1/m^2)$ Non-Hodge Decay (`Check 3`):**
   - On $`\Lambda^{1,1}_{\mathrm{prim}}(\mathbb{C}^4)`$, the RM-Bogomolov–Lübke quadratic form $`-(\Phi \wedge \Phi \wedge \omega_+ \wedge \omega_-)`$ has exact 15D spectrum $`\{0^6, 1^8, 2^1\} \ge 0`$.
   - Across $\mathfrak{su}(2), \mathfrak{su}(3), \mathfrak{su}(4)$, the explicit Jacobi witness $`G = L_{F_0}(i[C_2, C_3] + j[C_3, C_1] + k[C_1, C_2])`$ satisfies $`\langle G, F_0\rangle = 4\sum \lvert[C_a, C_b]\rvert^2`$, $`\langle G, dA\rangle = 0`$ (`< 1.1e-14`), and $`\langle F_0, A \wedge A\rangle = 0`$ (`< 8.5e-17`).
   - **Exact Topologically Integral $`SU(3)`$ Non-Hodge $(3,1)$ Decay:** Let $`\beta \in H^{1,1}_{\mathrm{prim}}(X, \mathbb{Z})`$ and $`\alpha \in (H^{2,0} \oplus H^{0,2}) \cap H^2(X, \mathbb{Z})`$ be integral classes, and form the **exact integral $`SU(3)`$ split bundle** $`E_m = L_1 \oplus L_2 \oplus L_3`$ with $`c_1(L_1) = m^2 \beta`$, $`c_1(L_2) = -m^2 \beta + \alpha`$, and $`c_1(L_3) = -\alpha`$. Then $`c_1(E_m) = 0`$, $`\Lambda_\omega F = 0`$, and symbolically $`c_2(E_m) = -m^4 \beta^2 + m^2 \beta \wedge \alpha - \alpha^2`$. Thus the non-Hodge $(3,1)+(1,3)$ component $`c_2(E_m)^{(3,1)+(1,3)} = m^2 \beta \wedge \alpha`$ grows as $\Theta(m^2)$ while the Yang–Mills $(0,2)$-curvature excess remains $`\|F^{0,2}\|^2 = 2\|\alpha^{0,2}\|^2 = O(1)`$, forcing the normalized Yang–Mills excess to vanish as $`\|F^{0,2}\|^2 / \|c_2^{(3,1)}\| = O(1/m^2) \to 0`$ (and $`\|F^{0,2}\|^2 / (c_2 \cdot \omega^2) = O(1/m^4) \to 0`$). Consequently, asymptotic Yang–Mills energy minimization cannot separate Hodge $(2,2)$ classes from non-Hodge $(3,1)+(1,3)$ obstructions.
3. **Sheridan (2015) CY4 Mirror Symmetry Hodge Accounting (`Check 4`):**
   On the mirror pair $`(X_6^4, X_6^{4,\vee})`$, $`\dim H^{\mathrm{even}}(X_6^4) = 2610 = \dim H^{\mathrm{even}}(X_6^{4,\vee})`$, while $`\dim H^4(X_6^4) = 2606`$ maps to $`\dim H^4(X_6^{4,\vee}) = 1756`$ (with $`H^{2,2}(X_6^4) \leftrightarrow H^{2,2}(X_6^{4,\vee})`$ of dimension `1752`), placing the 426+426 complex-structure modes into mirror Kähler $H^{1,1} \oplus H^{3,3}$ and leaving middle-dimensional special Lagrangian realization subject to Wall K2.

---

## 4. Reproducibility

Run Suite 7 directly or via the cross-platform repository driver:

```bash
python3 -W error scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_pole1_k1_and_ym_gerbe_walls.py
python3 -W error scripts/verification/kappa4_benchmarks_and_pole1_k1/src/verify_kappa4_so46_so48_benchmarks.py
python3 scripts/verify_all.py --mode verify
```
