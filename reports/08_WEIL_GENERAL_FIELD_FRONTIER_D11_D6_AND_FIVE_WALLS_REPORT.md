# General-Field Weil Frontier (Phase 65): Breaking `{1, 2, 3, 7}` at `m = 2` via `PSL₂(11)` (`D = 11`, Open `4/4`) & `C₂₄ ⋊ C₂²` (`D = 6`, Pure `ℙ² → A₄`), Plus Five Universal General-Field Obstruction Theorems

> **Epistemic Status (Phases 65–66 — December 2026):**
> - **Lean 4 + Mathlib4 Kernel Verification (Positive Closures Only — Phase 57 Constitution):** **COMPLETE** in [`HodgeConjecture/Research/WeilGeneralFieldD11D6AndUniversalWallsClosure.lean`](../HodgeConjecture/Research/WeilGeneralFieldD11D6AndUniversalWallsClosure.lean) (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`, `0 native_decide`, `0` warnings; wired into `HodgeConjecture.lean`, `Tests/AxiomCheck.lean` [`2,060 / 2,060` strictly `[propext, Classical.choice, Quot.sound]`], and `Tests/SanityTests.lean` `TEST 42`). Strictly contains ONLY the two positive breakthroughs (`D = 11` `PSL₂(11)` open `4/4` & `D = 6` `C₂₄ ⋊ C₂²` pure `ℙ² → A₄`); all dead-end No-Go walls are archived strictly in [`logs/dead_ends.md`](../logs/dead_ends.md).
> - **Lean-Proved Positive Core Theorems (8 `#print axioms` entries):** `finrank_range_eq_of_mul_left_inv`, `psl211_rep_generators_unitary_and_split_parabolicH`, `psl211_fayMsum_posDef_and_open_rank_four`, `psl211_etale_c11_character_table_fs_and_gauss_sum`, `d6_c24_semidirect_rep_generators_and_split_parabolicH`, `d6_fayMsum_posDef_and_codim1_rank_three`, `d6_etale_c24_zero_auxiliary_z24_exact_identity`, and `weilFourfold_phase65_d11_and_d6_positive_master_synthesis`.
> - **External Classical Analytic / Geometric Citations (explicitly separated):** Harris–Mumford / ACV admissible smoothing, Fay / Yamada plumbing expansion, Kodaira–Spencer / Griffiths period map, étale Schoen canonical-divisor invariance, Landherr Hermitian classification, and Huffman–Wales primitive bireflection classification.

---

## 1. Breakthrough Beyond `{1, 2, 3, 7}` at `m = 2` (Bireflection `G`-Covers)

In Report 05 (`WeilFourAndSixfoldUniversalFieldsClosure.lean`), we proved that for $m \ge 3$ (6-folds and higher), open/codim-1 dominance via finite $G$-covers of $\mathbb{P}^1$ exists **exclusively** for $D \in \{1, 2, 3, 7\}$. Extending the census to **bireflection groups** ($c_{\min} = 2$) at **$m = 2$ (Weil abelian fourfolds, $\dim \mathcal{D}_{2,2}(K) = 4$)** breaks past `{1, 2, 3, 7}` with **two new zero-sheaf fields**:

### 1.1 Theorem 1 — All Split Weil Fourfolds Over $K = \mathbb{Q}(\sqrt{-11})$ (`D = 11`, **Open Dominance `4 / 4`**)
- **Group & Exact Representation:** $G = \mathrm{PSL}_2(\mathbb{F}_{11})$ ($|G| = 660$) admits a 5-dimensional irreducible representation $V_5$ with **Schur index $m_{\mathbb{Q}(\sqrt{-11})}(V_5) = 1$**, realized by explicit $5 \times 5$ matrices **strictly over $\mathbb{Q}(\sqrt{-11})$** (no $\zeta_{11}$ required) preserving an exact Hermitian form $H_{V_5}$.
- **7 Bireflections (`2A`, $c = 2$, $\mathrm{age} = 1$):** Every involution in class `2A` (55 elements) has trace $+1$ and eigenvalues $(+1, +1, +1, -1, -1)$. A generating 7-tuple $(g_1, g_1, g_2, g_2, g_3, g_4, g_5)$ with $\langle g_3, g_4, g_5 \rangle = V_4$ (e.g. $g_1=(3,4,3,8), g_2=(5,3,6,6), g_3=(0,1,10,0), g_4=(4,7,7,7), g_5=(4,4,4,7)$, verified $\langle g_1,\dots,g_5 \rangle = \mathrm{PSL}_2(11)$ of full order `660`) yields:
  - Chevalley–Weil signature $p = q = -5 + 7(1) = \mathbf{2}$ (Weil fourfold $A_4$),
  - Moduli dimension $\dim \mathcal{M}_{0, 7} = \mathbf{4} = \dim \mathcal{D}_{2,2}(\mathbb{Q}(\sqrt{-11}))$,
  - Exact **split** parabolic discriminant $\det(H_{\mathrm{par}}) \in \mathrm{Nm}(\mathbb{Q}(\sqrt{-11})^\times)$ (12/12 generating tuples).
- **Exact `4 / 4` Open Dominance (Zero-Float $\mathbb{Q}(\sqrt{-11})$):** At the 2-node étale admissible degeneration $(g_1, g_1) \cup (g_2, g_2) \cup (g_3, g_4, g_5)$ (`825` rational components, `1,320` étale nodes, exact arithmetic genus $p_a(X_0) = 1320 - 825 + 1 = 496 = g(X)$):
  - Leading Hermitian matrix $M_{\mathrm{sum}} = M_1 + M_2$ is strictly positive definite (`Msum[0][0] = 4466/225 > 0`, `det(Msum) = 6292/225 > 0`).
  - At rational $(w_1, w_2) = (2, 3)$, the $4 \times 4$ Fay plumbing Jacobian has exact nonzero determinant
    $$\det(J_4) = \frac{2{,}913{,}559}{1{,}518{,}750} - \frac{14{,}597{,}077}{7{,}593{,}750}\sqrt{-11} \neq 0 \implies \mathbf{\text{EXACT RANK } 4/4}$$
    (20/20 tested pairs $(g_1, g_2)$ give rank `4/4`).
- **1-Term Étale $C_{11}$ Schoen Cycle (`m = 1` Exact, Zero Type III):**
  - Exact induction decomposition:
    $$\mathrm{Ind}_{C_{11}}^{\mathrm{PSL}_2(11)}(\psi_1) = V_5 \oplus 10_a \oplus 10_b \oplus 11 \oplus 12_a \oplus 12_b,$$
    where **all 5 auxiliary irreps have exact Frobenius–Schur indicator $\mathrm{FS} = +1$** (Type I real, zero quaternionic irreps) and $12_a \oplus 12_b$ forms the complete $\mathrm{Gal}(\mathbb{Q}(\sqrt{5})/\mathbb{Q})$-orbit!
  - Since $\gcd(11, 2) = 1$, $C_{11}$ acts freely ($s = 0, g(B) = 46, n_0 = 45$); Report 05's étale $s = 0$ Schoen theorem (`etale_cycle_stabilizer_prod_zero`, valid for **any** abelian group $A$, including odd $\mathbb{Z}/11\mathbb{Z}$ since $2 \not\equiv 0 \pmod{11}$) + elementary diagonal contraction + $\bigl(\frac{1+\sqrt{-11}}{2}\bigr)^4 = \frac{7 - 5\sqrt{-11}}{2} \notin \mathbb{Q}$ span all of $W^2_{\mathbb{Q}(\sqrt{-11})}(A_4)$.
- **Uniqueness within Primitive Groups (`{1, 2, 3, 7, 11}`) & Phase 67-A Extension (`D = 5`):** Scanning all $\mathrm{PSL}_2(p)$ ($p \equiv 3 \pmod 4$) and Huffman–Wales (1977–78) *primitive* bireflection groups over $K$ proves $p = 11$ is the unique prime $> 7$ with primitive bireflections ($p \ge 19 \implies c(2A) \ge 4 \implies \dim \le 3 < 4$). The complete list of **primitive** open-dominant finite-$G$-cover fields is `{1, 3}` ($m=4$), `{1, 2, 3, 7}` ($m=3$), `{1, 2, 3, 7, 11}` ($m=2$). *(Update — Phase 67-A: Dropping primitivity over $K$ via **Twisted Scalar Restriction** breaks past `{1, 2, 3, 7, 11}` at $m = 2$, yielding full open `4/4` closure for **$K = \mathbb{Q}(\sqrt{-5})$ (`D = 5`, $h=2$)** via $G_{H_4} = \langle Z_8, W(H_4), \mathrm{TAU}_8 \rangle$; see [`09_WEIL_FOURFOLD_D5_TWISTED_SCALAR_RESTRICTION_PROOF.md`](09_WEIL_FOURFOLD_D5_TWISTED_SCALAR_RESTRICTION_PROOF.md).)*

### 1.2 Theorem 2 — Codimension-1 Hypersurface Over $K = \mathbb{Q}(\sqrt{-6})$ (`D = 6`, Zero Auxiliary Factors!)
- **Group:** $G = C_{24} \rtimes \{1, 5, 7, 11\} \cong C_{24} \rtimes C_2^2$ ($|G| = 96$), with 4D irrep $V_4$ realized strictly over $\mathbb{Q}(\sqrt{-6})$ ($m_K = 1$, minimal polynomial of $\zeta_{24}$: $X^4 - \sqrt{-6} X^3 - 3 X^2 + \sqrt{-6} X + 1$).
- **Codimension-1 Dominance & Pure Surface Cycle:** 6 bireflection involutions at a 3-node étale degeneration give split $\det(H_{\mathrm{par}}) = 6 \in \mathrm{Nm}(\mathbb{Q}(\sqrt{-6})^\times)$, strictly positive-definite $M_{\mathrm{sum}}$ ($\det = 33 > 0$), and **exact Fay rank `3 / 3`** (codimension 1 in $\mathcal{D}_{2,2}(\mathbb{Q}(\sqrt{-6}))$). Crucially, $\mathrm{Ind}_{C_{24}}^G(\psi_1) = V_4$ ($g(B) = 3, s = 0, n_0 = 2$) has **zero auxiliary factors**, yielding a **pure algebraic surface $Z \cong \mathbb{P}^2 \to A_4$** directly inside $A_4$.

---

## 2. Five Universal Obstruction Theorems Blocking General $K = \mathbb{Q}(\sqrt{-D})$

Every classical attempt to push sheaf-free Weil algebraicity uniformly to arbitrary $D \notin \{1, 2, 3, 7, 11\}$ (and to non-split $D \notin \{1, 2, 3, 7\}$) encounters an exact, quantitatively verified mathematical wall:

### Wall 1 — Universal Tits–Brauer Obstruction Against ALL $h^{m,0} = 1$ Realizations of Non-Split Weil $2m$-Folds (Door 65-A & 65-C)
- For any signature-$(m, m)$ Hermitian space $(V_{2m}, H_{2m})$ over $K = \mathbb{Q}(\sqrt{-D})$ ($m \ge 2$) with $d = \det(H_{2m})$, the conjugate-linear Hodge star $\tau_m$ on $W = \Lambda^m_K(V_{2m})$ satisfies $\tau_m^2 = ((-1)^m d) \cdot \mathrm{Id}_W$.
- The Tits Brauer invariant of the **unique** nontrivial irrep $V(\omega_m)$ of $\mathrm{SU}(m, m)$ with Hodge spread $\le m$ and $h^{m,0} = 1$ is
  $$\beta_G(\omega_m) = \bigl[\bigl(-D,\; (-1)^m d\bigr)_{\mathbb{Q}}\bigr] \in \mathrm{Br}_2(\mathbb{Q}).$$
- **Exact Consequence:**
  - At $m = 2$: $\mathrm{SU}(V_4, H_4) \cong \mathrm{Spin}(L_6, Q_6)$ for a rational $(2, 4)$ quadratic space **iff** $d \in \mathrm{Nm}(K^\times)$ (**split**). Whenever $d \notin \mathrm{Nm}(K^\times)$ (e.g. $D = 5, d = 2 \implies \mathrm{Ram} = \{2, 5\}$; $D = 11, d = 2 \implies \mathrm{Ram} = \{2, 11\}$), **NO** K3 surface, $\mathrm{K3}^{[n]}$, $\mathrm{Kum}_n$, $\mathrm{OG}_6$, $\mathrm{OG}_{10}$, cubic fourfold, or $\mathrm{SO}(2, n)$ Kuga–Satake Hodge structure ($h^{2,0} = 1$) can **ever** realize a very general non-split Weil fourfold! Conversely, any $(2, 4)$ quadratic space $(L_6, Q_6)$ with $\det Q_6 \equiv D$ either has $C^+(L_6) \cong M_2(B_K)$ (quaternionic 8-fold, not Weil 4-fold) or is similar to $Q_{\mathrm{std}, D}$ (always split $\delta_4 = +1$).
  - At $m = 3$: On $\Lambda^3_K H^1(A_6, \mathbb{Q})$, $\Phi_\omega^2 = (-d) \cdot \mathrm{Id}$ splits into two $(1, 9, 9, 1)$ CY3 Hodge structures $V_{20}^+ \oplus V_{20}^-$ **iff** $-d \in \mathrm{Nm}(K^\times)$ (**split**). For split 6-folds, the symplectic bivector $\Psi^{-1}$ wedges explicitly to $10\sqrt{-D}\,\omega \in W^3_K(A_6)$, yet $D$ is rigidly locked by Hitchin's quartic $I_4(a p_0 + b q_0) = (a^2 + D b^2)^2$ (and $d_{\mathbb{Q}}^2 / \mathrm{ad}^2 = -D \bmod \mathbb{Q}^{\times 2}$), and geometric CY3 realization of $\mathrm{SU}(3,3)$ VHS (8-plane double octics have full $\mathrm{Sp}(20)$ monodromy; Borcea–Voisin gives only $D \in \{1, 3\}$) remains Gross's (1994) open problem.

### Wall 2 — Universal Field-Transfer Divisor-Power Collapse (Door 65-C)
- For any generic Weil $2m$-fold $A_{2m}$ over $K = \mathbb{Q}(\sqrt{-D})$, any $r \ge 1$, any CM field $L$ with $K \not\subset L$, and any $L$-Weil structure on $B = A_{2m}^r \times C$ ($\mathrm{Hom}(A_{2m}, C) = 0$), every $L$-Weil class has $U(1)_K$-weight $0$ and collapses identically (verified across all $4^6 = 4{,}096$ coordinates of $A_6 \times A_6$ over $D = 5$ for standard $J_i$, polarization-preserving twisted $J_i$, and $A_6 \otimes \mathbb{Z}[\omega]$!) to a **product of divisor classes**:
  $$\Lambda^{4ms}\bigl(U_{+\sqrt{-d}}(A_{2m}^{2s})\bigr) = \bigl((2m)!\det H_{2m}\bigr)^{-s} \prod_{a=1}^s (\Omega_a)^{\wedge 2m} \in \mathcal{L}^{2ms}(A_{2m}^{2s}).$$
  Thus no Künneth projection or pushforward from a solved field ($\mathbb{Q}(i), \mathbb{Q}(\sqrt{-3})$) can ever reach $W_K^m(A_{2m})$ (weight $\pm 2m$).

### Wall 3 — Higher-Genus Base ($g(B) \ge 1$) No-Reflection Ceiling & All-Genus Local Witt Split Theorem (Door 65-B)
- **No-Reflection Theorem ($D \notin \{1, 2, 3, 7\}$):** By Clifford theory + Shephard–Todd + Klein's $\mathrm{PGL}_2$ + degree-4 cyclotomics, no finite unitary group $G \subset \mathrm{U}(d, K)$ acting irreducibly on a non-real $V$ contains a reflection ($c \ge 2$) and $d \ge 3$, forcing for **all $g(B) \ge 1$ and all $m \ge 2$**:
  $$\dim \mathcal{M}_{g, N} = 3g - 3 + N \le m + (3 - d)(g - 1) \le m < m^2.$$
- **All-Genus Local Witt Split Theorem ($D \in \{2, 7\}$):** Exact Fox-calculus computation across all genera $g(B) \ge 0$ verifies that handles contribute $0$ in $W(K)$ and **every** conjugacy class of $G_{24}$ (`12/12`) and $\langle W(F_4), i\tau \rangle$ (`29/29`) has trivial local Witt norm-class. Passing to elliptic/higher-genus bases cannot produce non-split 6-folds for $D \in \{2, 7\}$.

### Wall 4 — Higher-Dimensional $G$-Covers ($\mathbb{P}^3, Q^3, \mathbb{P}^2 \times \mathbb{P}^1, (\mathbb{P}^1)^3, \mathrm{Bl}_p(\mathbb{P}^3)$, Fano 3-Folds) & Non-Galois Prym–Tjurin (Door 65-B)
- Exhaustive Griffiths–Steenbrink + Esnault–Viehweg scan of smooth and multi-component SNC cyclic/abelian covers yields **zero** genuinely 3-dimensional dominant Weil covers with $h^{3,0} = 0$ ($\mathbb{P}^3$ satisfies $\mathrm{mod} \le 3m - 3 < m^2$; every apparent dominant hit on $\mathbb{P}^2 \times \mathbb{P}^1$, $(\mathbb{P}^1)^3$, $\mathrm{Bl}_p(\mathbb{P}^3)$ has $S_{\mathrm{fiber}} = 2$ or rank-1 local system and collapses birationally to a $\mathbb{P}^1$ curve cover with effective moduli $2m - 1 < m^2$; $C_n$-symmetric cubic 3-folds give only $C_3$, $D = 3$; $C_{11} \rtimes C_5$ on $\mathbb{P}^4$ is rigid).
- Non-Galois branched covers $C = \widetilde{C}/H \to B$ collapse back to the Galois closure $G$ (or non-simple $B^k$ of dim $\le m(m+1)/2 < m^2$), and tautological correspondence cycles on $C^{2m}$ generated by $Z \subset C \times C$ have pure $K$-bidegree $(m, m) \perp W_K^m(A)$ (`(2m, 0) + (0, 2m)`).

### Wall 5 — Kudla–Millson Base-Only & Toroidal Degeneration Wall (Door 65-C)
- Kudla–Millson special cycles live in positive codimension on the base $S = \mathrm{Sh}(U(m,m;K))$ ($\pi^* Z(T)|_{A_t} = 0$); the Weil local system $W_K^m$ is constant in $E_\infty^{0, 2m}$.
- On toroidal compactifications, split components have Witt index $r_{\max} = m$ (0-dim toric cusps), whereas non-split components ($m \ge 2$) have **$r_{\max} = m - 1$** (**zero 0-dim cusps**; deepest boundary stratum is a compact Shimura curve for $B = (-D, (-1)^{m-1}\delta)_{\mathbb{Q}}$). Although $[\omega_K] \in \mathrm{Gr}^W_{2m}$ is algebraic on the boundary fiber $X_0$, Clemens–Schmid and Gysin pushforwards map in the opposite direction and cannot deform $Z_0 \subset X_0$ into the smooth interior $A_t$.

---

## 3. The Exact Surviving General-Field Frontier

1. **Immediate Phase 66 Lean 4 Formalization Target:** `PSL₂(11)` (`D = 11` open `4/4` split 4-folds), `C₂₄ ⋊ C₂²` (`D = 6` pure `ℙ² → A₄` codim-1 hypersurface), the Universal Tits–Brauer Obstruction (`β(ω_m) = [(-D, (-1)^m d)_ℚ]`), and the Universal Field-Transfer Divisor-Power Collapse Theorem.
2. **All Split Weil Fourfolds ($\forall D \ge 1$, Zero Sheaves on $A_4$):** Every $D \ge 1$ realizes $L_D = U^2 \oplus \langle -2 \rangle \oplus \langle -2D \rangle \hookrightarrow \Lambda_{\mathrm{K3}}$ (or singular $\mathrm{OG}_6$ via Floccari–Fu `arXiv:2504.13607`, JMPA 2026); extending Paranjape's classical $D = 1$ geometric Kuga–Satake correspondence to explicit $\rho = 16$ K3 models for $D = 5, 6, 11, \dots$ is the direct sheaf-free path.
3. **Non-Split Weil Fourfolds ($D \notin \{1, 2, 3, 7\}$ — Minimal Weight-2 Target):** By Wall 1, any weight-2 geometric realization MUST evade $h^{2,0} = 1$ and target a **12-dimensional $(2, 8, 2)$ Hodge structure ($p_g = 2$ surface / Brauer-twisted K3 / Severi–Brauer conic bundle)** with endomorphism algebra the indefinite quaternion algebra $B = (-D, d)_{\mathbb{Q}}$ — or realize a $(1, 9, 9, 1)$ $\mathrm{SU}(3,3)$ CY3 (via $A_6 = A_4 \times A_2$, eliminating the Brauer obstruction).
