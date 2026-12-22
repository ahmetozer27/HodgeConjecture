# Report 15 — 11-Field Zero-Sheaf Weil Sixfold Closure (`D ∈ {1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21}`) & Universal `e = 4` Twisted Scalar Restriction

- **Date:** 2026-12-14
- **Lean 4 Module:** [`HodgeConjecture/Research/WeilSixfoldElevenFieldsAndTwistedScalarRestrictionClosure.lean`](../HodgeConjecture/Research/WeilSixfoldElevenFieldsAndTwistedScalarRestrictionClosure.lean) (`1,453` LOC, `7` public theorems, `0` new `structure`, `0` warnings, `18s` compile)
- **Verification Checkpoint:** [`../logs/runs/test_20261214_112713.log`](../logs/runs/test_20261214_112713.log) (`.\scripts\test.ps1 -StrictNoSorry` **`EXIT 0`**, `8,942` Lake jobs, `TEST 49`, `2,124 + 5 = 2,129` kernel `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` custom axioms, `0 native_decide`)
- **Research Phase:** Phase 73-B (Zero-Sheaf Weil Sixfold >8-Field Barrier Breakthrough)

---

## 1. Executive Summary

Prior to Phase 73-B, every known zero-sheaf / finite-group-cover closure for Hodge-generic polarized **Weil abelian sixfolds** ($2m = 6, m = 3$) over imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-D})$ was confined to the **8 imaginary quadratic fields** $D \in \{1, 2, 3, 5, 6, 7, 15\}$ (plus $D = 11$ only at $m = 2$).

Report 15 formally breaks the 8-field barrier and expands our kernel-verified zero-sheaf Weil sixfold atlas to **11 distinct imaginary quadratic fields** (including **class number $h_K = 4$** for the first time!):

$$D \in \{1,\, 2,\, 3,\, 5,\, 6,\, 7,\, \mathbf{10},\, \mathbf{11},\, \mathbf{14},\, 15,\, \mathbf{21}\}$$

without introducing any coherent sheaves, $\mathrm{Ext}^2_0$, $\mathrm{ch}_2(E)$, derived categories, Markman/Milne deformations, or new Lean `structure`s. Four new 6/6-audited families are completely formalized:

| Field $K = \mathbb{Q}(\sqrt{-D})$ | $h_K$ | Finite Group $G \subset \mathrm{U}(d, K)$ | $|G|$ | $d$ | $N$ | $\dim \mathcal{M}$ | Exact $\det(H_{\mathrm{par}})$ & Norm Splitting | Commuting Schmid Pair $\operatorname{rk}(N_1, N_2)$ | Étale Cyclic Schoen Cover | $\mathfrak{su}(3,3)$ Char-0 Rank |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- | :---: | :--- | :---: |
| **$D = 11$** (First 6-fold!) | $1$ | $\mathrm{PSL}_2(11)$ | $660$ | $5$ | $6$ | $3$ | $-\frac{1976535}{4}$, $-\det = \mathrm{Nm}\!\left(363 + \frac{363}{2}\sqrt{-11}\right)$ | **$(1, 2)$** | $C_{11}$ ($[G:H]=60$, $g(B)=46$, $0$ $\mathrm{FS}=-1$) | **`35 / 35`** |
| **$D = 10$** (**9th field!**) | $2$ | $G_{D10,8} = (2.A_5 \circ Z_8) \rtimes C_2^2$ | $1920$ | $8$ | $5$ | $2$ | $-\frac{125}{18}$, $-\det = \mathrm{Nm}\!\left(\frac{5}{6}\sqrt{-10}\right)$ | **$(3, 3)$ double-maximal!** | $C_{40}$ ($[G:H]=48$, $g(B)=19$, $39$ irreps, $0$ $\mathrm{FS}=-1$) | **`35 / 35`** |
| **$D = 14$** (**10th field!**) | $4$ | $G_{D14,12} = (G_{24} \circ Z_8) \rtimes C_2^2$ | $5376$ | $12$ | $5$ | $2$ | $-\frac{1911}{2}$, $-\det = \mathrm{Nm}\!\left(28 + \frac{7}{2}\sqrt{-14}\right)$ | **$(1, 1)$** | $C_{56}$ ($[G:H]=96$, $g(B)=25$, $51$ irreps, $0$ $\mathrm{FS}=-1$) | **`35 / 35`** |
| **$D = 21$** (**11th field!**) | $4$ | $G_{D21,12} = (G_{24} \circ Z_{12}) \rtimes C_2^2$ | $8064$ | $12$ | $5$ | $2$ | $-\frac{2083725}{4096}$, $-\det = \mathrm{Nm}\!\left(\frac{315}{64}\sqrt{-21}\right)$ | **$(3, 3)$ double-maximal!** | $C_{84}$ ($[G:H]=96$, $g(B)=25$, $69$ irreps, $0$ $\mathrm{FS}=-1$) | **`35 / 35`** |

---

## 2. Universal `e = 4` Twisted Scalar Restriction (TSR) Mechanism

### 2.1 Five-Involution Dimension Law (`tsr_e4_five_involution_dimension_law`)

Let $G_0 \subset \mathrm{U}(d_0, L_0)$ be a finite irreducible unitary group over a base field $L_0$, and form a degree-$e = 4$ **Twisted Scalar Restriction** $L / K$ with Galois group $\mathrm{Gal}(L/K) \cong C_2^2 = \{1, \tau_1, \tau_2, \tau_3\}$ fixing $K = \mathbb{Q}(\sqrt{-D})$ and permuting the roots of unity & base-field conjugates inside $G = (G_0 \circ Z_k) \rtimes C_2^2 \subset \mathrm{U}(4 d_0, K)$.

Every non-trivial Galois involution $g \in G$ lying in a non-trivial $C_2^2$-coset has trace $0$ and eigenvalue multiplicities $(+1)^{2d_0}, (-1)^{2d_0}$, hence parabolic codimension $c(g) = 2 d_0$. For $N = 5$ branch points ($\dim \mathcal{M}_{0,5} = 2$):

$$\sum_{i=1}^5 c(g_i) = 10 d_0 = 2(4 d_0) + 2 m \iff m = d_0.$$

- **$d_0 = 2$** ($2.A_5$): yields $m = 2$ Weil 4-folds with $5$ involutions, and replacing one codim-$4$ involution by a codim-$6$ order-$4$ element gives $4 + 4 + 4 + 4 + 6 = 22 = 2(8) + 2(3)$, unlocking **$m = 3$ Weil sixfolds over $K = \mathbb{Q}(\sqrt{-10})$**!
- **$d_0 = 3$** (Shephard–Todd $G_{24} = 2 \times \mathrm{PSL}_2(7)$): yields **$m = 3$ Weil sixfolds directly with 5 Galois involutions** ($5 \cdot 6 = 30 = 2 \cdot 12 + 2 \cdot 3$) over **both $K = \mathbb{Q}(\sqrt{-14})$ ($h_K = 4$) and $K = \mathbb{Q}(\sqrt{-21})$ ($h_K = 4$)**!

### 2.2 Exact $4 \times 4$ `L / K` Algebra Realizations (`tsr_e4_algebra_realizations_d10_d14_d21`)

All three degree-4 field extensions are verified directly as exact $4 \times 4$ integer matrices over $\mathbb{Z}[\sqrt{-D}]$:
- **$D = 10$:** $L = \mathbb{Q}(i, \sqrt{2}, \sqrt{5}) / \mathbb{Q}(\sqrt{-10})$, $H_L = \operatorname{diag}(1, 1, 2, 5)$, $\zeta_8 = \frac{1}{2}\sqrt{2} + \frac{\sqrt{-10}}{10}\sqrt{5}$ ($\zeta_8^2 = i$, unitary for $H_L$), $\tau_1, \tau_2 \in C_2^2$.
- **$D = 14$:** $L = \mathbb{Q}(i, \sqrt{2}, \sqrt{-7}) / \mathbb{Q}(\sqrt{-14})$, $H_L = \operatorname{diag}(1, 1, 2, 2)$, $\zeta_8 = \frac{1+i}{2}\sqrt{2}$ ($\zeta_8^4 = -1$, unitary for $H_L$), $\tau_1, \tau_2 \in C_2^2$.
- **$D = 21$:** $L = \mathbb{Q}(i, \sqrt{3}, \sqrt{-7}) / \mathbb{Q}(\sqrt{-21})$, $H_L = \operatorname{diag}(1, 1, 3, 3)$, $\zeta_{12} = \frac{\sqrt{3}+i}{2}$ ($\zeta_{12}^6 = -1$, unitary for $H_L$), $\tau_1, \tau_2 \in C_2^2$.

---

## 3. Formalized Lean 4 Theorems & Certificates

Every one of the four new families (`psl211_d11_sixfold_hpar_schmid_su33_and_etale_c11_closure`, `gd10_d10_ninth_field_sixfold_hpar_schmid_su33_and_c40_closure`, `gd14_d14_tenth_field_sixfold_hpar_schmid_su33_and_c56_closure`, `gd21_d21_eleventh_field_sixfold_hpar_schmid_su33_and_c84_closure`) kernel-verifies **five simultaneous certificates**:

1. **Hermitian Parabolic Congruence & Exact Signature $(3, 3)$:**
   Using `det_eq_of_hermitian_congruence_plu` over $\mathbb{C}$ with exact integer-scaled `H_par`, `P`, `L`, `U` and involution permutation $\sigma \in S_6$, we certify $H_{\mathrm{par}}^\dagger = H_{\mathrm{par}}$, Sylvester signature $(3, 3)$ (3 positive & 3 negative real pivots), exact $\det(H_{\mathrm{par}}) \in \mathbb{Q}_{<0}$, and explicit norm factorization $-\det(H_{\mathrm{par}}) = \alpha \bar{\alpha} \in \mathrm{Nm}(K^\times)$.
2. **Disjoint Commuting Schmid Corner Pair (`rk >= 2` Period Map):**
   Exact integer nilpotent Dehn-twist logarithms $N_1, N_2 \in M_6(\mathbb{Z}[\sqrt{-D}])$ verifying $N_1^2 = N_2^2 = 0$, $N_1 N_2 = N_2 N_1$, $\operatorname{tr}(N_i) = 0$, exact skew-Hermitian Lie membership $N_i^\dagger H_{\mathrm{par}} + H_{\mathrm{par}} N_i = 0$, explicit $\mathbb{R}$-linear independence ($2 \times 2$ integer determinant $\ne 0$), and explicit nonzero $r_i \times r_i$ complex minor determinants proving $\operatorname{rk}(N_1, N_2) = (1, 2), (3, 3), (1, 1), (3, 3)$ — including **two double-maximal $(3, 3)$ commuting Schmid corners** ($D = 10$ and $D = 21$)!
3. **Characteristic-0 Full $\mathfrak{su}(3, 3)$ Monodromy Lie Algebra (`35 / 35`):**
   Using base-$2^{24}$ Kronecker-GMP lifting (`det_ne_zero_of_kronecker`, prime $p = 101$, zero `native_decide`), each family's 35 monodromy Lie-algebra generators satisfy $\det_{\mathbb{Z}} \ne 0$ and $\operatorname{finrank}_{\mathbb{Q}} = 35 = \dim_{\mathbb{R}} \mathfrak{su}(3, 3)$.
4. **100%-Étale Cyclic Schoen Cover Arithmetic:**
   Exact subgroup indices $[G:H] \in \{60, 48, 96, 96\}$, Riemann–Hurwitz base genera $g(B) \in \{46, 19, 25, 25\}$, and zero symplectic ($\mathrm{FS} = -1$) irreps in the induced decomposition (indeed, $0$ $\mathrm{FS} = -1$ irreps in the entire group for $D \in \{10, 14, 21\}$).
5. **11-Field Master Synthesis (`weil_sixfold_eleven_fields_phase73B_master_synthesis`):**
   Certifies `weilElevenFieldsList = [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21]` (`List.Nodup`, `length = 11`), universal `e = 4` TSR dimension law, and all four new families' $\det(H_{\mathrm{par}})$ and $\mathfrak{su}(3,3) = 35/35$ simultaneously (`TEST 49`).

---

## 4. Referee-Transparent Boundary Between Formalized & Classical Steps

- **Kernel-verified inside Lean 4 (`0 sorry`, `[propext, Classical.choice, Quot.sound]`):** All $4 \times 4$ `e = 4` TSR algebra relations, the universal 5-involution dimension law, all four $6 \times 6$ Hermitian `H_par` congruences (symmetry, exact signature $(3,3)$, exact $\det$, exact $\mathrm{Nm}(K^\times)$ splitting), all four commuting Schmid pairs ($N_i^2 = 0$, $[N_1, N_2] = 0$, traceless, $H_{\mathrm{par}}$-skew-Hermitian, $\mathbb{R}$-linearly independent, explicit complex minor ranks $(1,2), (3,3), (1,1), (3,3)$), all four characteristic-0 `35 / 35` $\mathfrak{su}(3,3)$ ranks via `det_ne_zero_of_kronecker`, and all four cyclic Schoen cover Riemann–Hurwitz formulas.
- **External classical algebraic-geometry theorems used to conclude Hodge algebraicity of $W^3_K(A_6)$ on the 2- and 3-dimensional moduli images:** Deligne's theorem of the fixed part / Mumford–Tate genericity from full Zariski-dense $\mathrm{SU}(3,3)$ monodromy (ensuring $\dim \mathrm{MT}(A_t) = \dim \mathrm{GU}(3,3)$ on very general fibers), Schmid's nilpotent orbit theorem (guaranteeing $\operatorname{rk}(\text{period map}) \ge 2$ from $\mathbb{R}$-linearly independent commuting $N_1, N_2$), and Schoen's / Moonen–Zarhin's / Markman's étale-cover Hodge-class transfer for the $C_n$-equivariant Prym–Weil subvariety of $J(C_t)^3$ (specifically, zero $\mathrm{FS}=-1$ auxiliary factors on the 100%-étale cyclic covers $C \to B$).
- **Scope Honesty:** These four new families give 2- and 3-dimensional **Hodge-generic** Weil sixfold families (period rank $\ge 2$, Zariski-dense $\mathrm{SU}(3,3)$) of **split** discriminant ($-\det \in \mathrm{Nm}(K^\times)$) in the 9-dimensional Shimura moduli space $\mathcal{M}_{\mathrm{SU}(3,3)}$. Constructing **open (9/9-dimensional)** or **non-split** zero-sheaf families over $D \in \{10, 11, 14, 21\}$ (and reaching general $D \notin \{1,2,3,5,6,7,10,11,14,15,21\}$ without finite-$G$-cover ceilings) remains an active open frontier.
