# Report 17 — 15-Field Zero-Sheaf Weil Sixfold Closure (`D ∈ {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 19, 21, 35, 39}`) & `PSL₂(p)` / Double-Reflection Tensor `e = 2` TSR Engines

- **Date:** 2026-12-14
- **Lean 4 Module:** [`HodgeConjecture/Research/WeilSixfoldFifteenFieldsAndTensorTSRClosure.lean`](../HodgeConjecture/Research/WeilSixfoldFifteenFieldsAndTensorTSRClosure.lean) (`1,400` LOC, `12` thms/lemmas, `7` public theorems, `0` new `structure`, `0` warnings, `17s` compile)
- **Verification Checkpoint:** [`../logs/runs/test_20261214_131638.log`](../logs/runs/test_20261214_131638.log) (`.\scripts\test.ps1 -StrictNoSorry` **`EXIT 0`**, `8,937` library / `8,946` full Lake jobs, `TEST 51`, `2,142 + 5 = 2,147` kernel `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` custom axioms, `0 native_decide`)
- **Research Phase:** Phase 78-W (Zero-Sheaf Weil Sixfold 11-Field Barrier Breakthrough)

---

## 1. Executive Summary

Prior to Phase 78-W, our Report 15 atlas covered **11 imaginary quadratic fields** $D \in \{1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21\}$ for Hodge-generic polarized **Weil abelian sixfolds** ($2m = 6, m = 3$) without coherent sheaves, $\mathrm{Ext}^2_0$, $\mathrm{ch}_2(E)$, derived categories, or Markman/Milne deformations.

Report 17 shatters the 11-field ceiling and expands the kernel-verified zero-sheaf Weil sixfold atlas to **15 distinct imaginary quadratic fields** ($h_K \in \{1, 2, 4\}$):

$$D \in \{1,\, 2,\, 3,\, 5,\, 6,\, 7,\, 10,\, 11,\, \mathbf{13},\, 14,\, 15,\, \mathbf{19},\, 21,\, \mathbf{35},\, \mathbf{39}\}$$

introducing **three brand-new zero-sheaf algebraic engines** and kernel-verifying **four new 6/6-audited Weil sixfold families** (`0` new `structure`, `0 sorry`, `0 native_decide`, `0` warnings):

| Field $K = \mathbb{Q}(\sqrt{-D})$ | $h_K$ | Finite Group $G \subset \mathrm{U}(d, K)$ | $|G|$ | $d$ | $N$ | $\dim \mathcal{M}$ | Exact $\det(H_{\mathrm{par}})$ & Pure-Integer Norm Splitting | Commuting Schmid Corner(s) $\operatorname{rk}$ | Étale Cyclic Schoen Cover | $\mathfrak{su}(3,3)$ Char-0 Rank |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- | :---: | :--- | :---: |
| **$D = 19$** (**12th field!**) | $1$ | $\mathrm{PSL}_2(19)$ (odd Weil rep) | $3420$ | $9$ | $6$ | $3$ | $-1{,}236{,}622{,}828$, $-\det = \mathrm{Nm}(-35017 + 741\sqrt{-19})$ | **TRIPLE $(3, 3, 3)$ maximal cone!** | $C_{19}$ ($[G:H]=180$, $g(B)=91$, $V_9^{C_{19}}=0$) | **`35 / 35`** |
| **$D = 13$** (**13th field!**) | $2$ | $(\mathrm{PSL}_2(13) \times Z_4) \rtimes C_2$ (even Weil TSR) | $8736$ | $14$ | $5$ | $2$ | $-8.1176 \times 10^{45}$ (exact 46-digit $\mathbb{Z}$), $\mathrm{Nm}(\alpha_{13}) \in \mathrm{Nm}(\mathbb{Z}[\sqrt{-13}])$ | **$(2, 1)$** | $C_{13}$ ($[G:H]=672$, $g(B)=169$) | **`35 / 35`** |
| **$D = 39$** (**14th field!**) | $4$ | $(\mathrm{PSL}_2(13) \times Z_6) \rtimes C_2$ (even Weil TSR) | $13104$ | $14$ | $5$ | $2$ | $-1.5308 \times 10^{47}$ (exact 48-digit $\mathbb{Z}$), $\mathrm{Nm}(\alpha_{39}) \in \mathrm{Nm}(\mathbb{Z}[\sqrt{-39}])$ | **$(3, 1)$** | $C_{39}$ ($[G:H]=336$, $g(B)=85$, $V_{14}^{C_{39}}=0$) | **`35 / 35`** |
| **$D = 35$** (**15th field!**) | $2$ | $(\mathrm{PSL}_2(7) \times A_5) \rtimes C_2 < (W(H_3) \circ G_{24}) \rtimes C_2$ | $20160$ | $18$ | $5$ | $2$ | **$-765{,}625 = -875^2$** (pure rational square, $\mathrm{sf} = 1$!) | **$(2, 1)$** | $C_{35}$ ($[G:H]=576$, $g(B)=145$, $V_{18}^{C_{35}}=0$) | **`35 / 35`** |

*(Exact 46/48-digit norm witnesses: $\alpha_{13} = -86820501339145150267392 + 6678500103011165405184\sqrt{-13}$ and $\alpha_{39} = -260461504017435450802176 + 46749500721078157836288\sqrt{-39}$, both verified algebraically inside the Lean 4 kernel.)*

---

## 2. Three New Zero-Sheaf Algebraic Engines

### 2.1 Direct Simple-Group Odd Weil Representation (`PSL₂(p)`, $p = 8k+3$)
For primes $p = 8k + 3$, the simple group $\mathrm{PSL}_2(p)$ carries a faithful absolutely irreducible odd Weil representation $V_d$ of dimension $d = (p-1)/2 = 4k + 1$ defined over $K = \mathbb{Q}(\sqrt{-p})$, on which every class-$2A$ involution has parabolic codimension $c(2A) = 2k$. Six involutions ($N = 6, \dim \mathcal{M}_{0,6} = 3$) satisfy the exact dimension law (`psl2_p_and_e2_tensor_tsr_dimension_laws`):

$$6 \cdot (2k) = 2(4k + 1) + 2m \iff m = 2k - 1.$$

- $k = 1 \implies p = 11$: recovers $m = 1$ (and non-involution lifts give $m = 2, 3$ in Reports 08 & 15).
- **$k = 2 \implies p = 19$ ($d = 9, |G| = 3420$):** gives **$m = 3$ Weil sixfolds over $K = \mathbb{Q}(\sqrt{-19})$ directly with 6 involutions**, using three equal pairs $[g_0, g_0, g_2, g_2, g_4, g_4]$ whose three disjoint coalescing boundaries $D_{0,1}, D_{2,3}, D_{4,5}$ produce a **triple pairwise-commuting maximal rank-$(3, 3, 3)$ Schmid cone** ($N_1, N_2, N_3 \in \mathfrak{su}(3,3)$, all pairwise commuting, all rank $3$)!

### 2.2 Even-Weil-Rep `e = 2` Real-Quadratic TSR (`(PSL₂(13) × Z_{4,6}) ⋊ C₂`)
Unlike odd Weil representations (which carry non-trivial Schur-index/$\mathrm{FS}$ constraints when $p \equiv 1 \pmod 4$), the **even** $d_0 = 7$-dimensional Weil representation of $\mathrm{PSL}_2(13)$ has Frobenius–Schur indicator $\mathrm{FS} = +1$ and lives directly over the real quadratic field $\mathbb{Q}(\sqrt{13})$. Its outer automorphism realizes an exact order-2 intertwiner $S_F$ satisfying $S_F^T H S_F = 24336\,\mathrm{gal}(H)$ and $S_F\,\mathrm{gal}(S_F) = -24336\,I_7$. Scaling by $u = \sqrt{13}$ ($\mathrm{Nm}(u) = -13$) flips the sign to $+316368 = 468^2 + 1\cdot 312^2 = 156^2 + 3\cdot 312^2$, producing an exact order-2 unitary Galois involution $T_{14}$ over **both** $L_{13} = \mathbb{Q}(i, \sqrt{13})/\mathbb{Q}(\sqrt{-13})$ ($Z_4$) and $L_{39} = \mathbb{Q}(\sqrt{-3}, \sqrt{13})/\mathbb{Q}(\sqrt{-39})$ ($Z_6, h_K = 4$).

With $4$ coset-1 Galois involutions (each codim $d_0$) and $1$ coset-0 involution of codim $2c_0$, the universal `e = 2` TSR dimension law gives:

$$4 d_0 + 2 c_0 = 2(2 d_0) + 2m \iff m = c_0.$$

Taking $d_0 = 7, c_0 = 3$ ($[7^4, 6]$) yields **$m = 3$ Weil sixfolds over both $D = 13$ ($h_K = 2$) and $D = 39$ ($h_K = 4$)**!

### 2.3 Double-Reflection Tensor `e = 2` TSR (`(PSL₂(7) × A₅) ⋊ C₂ < (W(H₃) ∘ G₂₄) ⋊ C₂`)
Both Shephard–Todd $G_{24} = 2 \times \mathrm{PSL}_2(7) \subset \mathrm{U}(3, \mathbb{Q}(\sqrt{-7}))$ and Coxeter $W(H_3) = 2 \times A_5 \subset \mathrm{O}(3, \mathbb{Q}(\sqrt{5}))$ preserve $I_3$ and admit order-2 outer intertwiners with $S\bar{S} = +I_3$. Their tensor product gives a $9$-dimensional representation over $L = \mathbb{Q}(\sqrt{-7}, \sqrt{5})$, whose `e = 2` TSR over $K = \mathbb{Q}(\sqrt{-35})$ ($h_K = 2$) has $d = 18$. Single-factor reflections hit Hurwitz's 1891 tree obstruction / dihedral collapse, but **paired reflections** $r_{G_{24}} \otimes r_{H_3}$ have eigenvalues $(+1)^5, (-1)^4$ on $V_9 \implies$ codim $8$ on $V_{18}$, so the 5-tuple $[9^2, 8^3]$ hits:

$$2 \cdot 9 + 3 \cdot 8 = 42 = 2 \cdot 18 + 2 \cdot 3 \implies m = 3$$

yielding the **15th field $D = 35$** with a **pure rational square negative determinant $-\det(H_{\mathrm{par}}) = 765{,}625 = 875^2$** ($\mathrm{sf} = 1$)!

---

## 3. Formalized Lean 4 Theorems & Certificates

All seven public theorems in [`WeilSixfoldFifteenFieldsAndTensorTSRClosure.lean`](../HodgeConjecture/Research/WeilSixfoldFifteenFieldsAndTensorTSRClosure.lean) are verified in `17s` with `0` warnings and `TEST 51` (`[propext, Classical.choice, Quot.sound]` only):

1. `psl2_p_and_e2_tensor_tsr_dimension_laws`: All three universal dimension identities (`PSL₂(p)`, even-Weil `e = 2` TSR, and double-reflection tensor `e = 2` TSR).
2. `tsr_e2_algebra_realizations_d13_d39_d35`: Exact $2 \times 2$ $\mathbb{Z}[\sqrt{-D}]$ matrix realizations of $L / K$ ($M_{\sqrt{13}}, M_i, M_{\zeta_6}, M_{\sqrt{5}}, M_{\sqrt{-7}}$, positive-definite $H_L$, unitarity, and Galois conjugation $\tau$) for $D \in \{13, 39, 35\}$.
3. `psl219_d19_twelfth_field_sixfold_triple_schmid_su33_and_c19_closure`: $D = 19$ (`PSL₂(19)`), exact $6\times 6$ `H_par` signature $(3,3)$, $\det = -1{,}236{,}622{,}828 = -\mathrm{Nm}(-35017 + 741\sqrt{-19})$, **both** commuting maximal rank-$(3,3)$ Schmid pairs $(N_1, N_2)$ and $(N_1, N_3)$ (certifying the triple $(3,3,3)$ Schmid cone!), 100%-étale $C_{19}$ ($g(B) = 91$), and char-0 `35 / 35` $\mathfrak{su}(3,3)$ via `det_ne_zero_of_kronecker`.
4. `psl213_z4_d13_thirteenth_field_sixfold_hpar_schmid_su33_and_c13_closure`: $D = 13$ ($h_K = 2$), signature $(3,3)$, exact 46-digit $\mathrm{Nm}(\mathbb{Z}[\sqrt{-13}])$ splitting, commuting Schmid pair $\operatorname{rk}(2, 1)$, 100%-étale $C_{13}$ ($g(B) = 169$), char-0 `35 / 35` $\mathfrak{su}(3,3)$.
5. `psl213_z6_d39_fourteenth_field_sixfold_hpar_schmid_su33_and_c39_closure`: $D = 39$ ($h_K = 4$), signature $(3,3)$, exact 48-digit $\mathrm{Nm}(\mathbb{Z}[\sqrt{-39}])$ splitting, commuting Schmid pair $\operatorname{rk}(3, 1)$, 100%-étale $C_{39}$ ($g(B) = 85$), char-0 `35 / 35` $\mathfrak{su}(3,3)$.
6. `wh3_g24_d35_fifteenth_field_sixfold_hpar_schmid_su33_and_c35_closure`: $D = 35$ ($h_K = 2$), signature $(3,3)$, exact $-\det = 765{,}625 = 875^2$, commuting Schmid pair $\operatorname{rk}(2, 1)$, 100%-étale $C_{35}$ ($g(B) = 145$), char-0 `35 / 35` $\mathfrak{su}(3,3)$.
7. `weil_sixfold_fifteen_fields_phase78W_master_synthesis`: Master synthesis uniting Report 15's 11 fields with all 4 new 6/6 families into the 15-field zero-sheaf Weil sixfold closure (`TEST 51`).

---

## 4. Bonus Discovery (Python Zero-Float Verified, Ready for Future Formalization): 9th Field for Weil 4-Folds (`D = 19`)

Inside the same $\mathrm{PSL}_2(19)$ 9-dimensional odd Weil representation, the 5-tuple $[3A, 2A^4]$ ($N = 5, \dim \mathcal{M}_{0,5} = 2$, codimensions $6 + 4 + 4 + 4 + 4 = 22 = 2(9) + 2(2) \implies m = 2$) independently breaks the 8-field **Weil 4-fold ($m = 2$)** barrier ($D \in \{1, 2, 3, 5, 6, 7, 11, 15\}$) to a **9th imaginary quadratic field ($D = 19$)**!
- Exact zero-float verification (`6/6`): signature $(2, 2)$, split norm (`sf = 3752903`), **double-maximal commuting Schmid pair $\operatorname{rk}(2, 2)$** ($D_{0,1} + D_{3,4}$), full char-0 **`15 / 15` $\mathfrak{su}(2,2)$** (`p = 101`), and **100%-étale cyclic $C_{19}$ Schoen cover** ($[G:C_{19}] = 180, g(B) = 61$, $V_9^{C_{19}} = 0$, $0$ auxiliary curves).

---

## 5. Referee-Transparent Boundary Between Formalized & Classical Steps

- **Kernel-verified inside Lean 4 (`0 sorry`, `[propext, Classical.choice, Quot.sound]`):** All three universal dimension laws, all $2 \times 2$ `e = 2` TSR algebra realizations ($D \in \{13, 39, 35\}$), all four $6 \times 6$ Hermitian `H_par` congruences (Hermiticity, exact signature $(3,3)$, exact $\det$, exact pure-integer $\mathrm{Nm}(K^\times)$ norm witness), all commuting Schmid nilpotent pairs (including the triple rank-$(3,3,3)$ cone on $D = 19$, with $N_i^2 = 0$, $[N_i, N_j] = 0$, $\operatorname{tr}(N_i) = 0$, $N_i^\dagger H_{\mathrm{par}} + H_{\mathrm{par}} N_i = 0$, $\mathbb{R}$-linear independence, and explicit complex minor determinants), all four char-0 `35 / 35` $\mathfrak{su}(3,3)$ ranks via `det_ne_zero_of_kronecker`, and all four cyclic Schoen Riemann–Hurwitz formulas.
- **Exact zero-float Python pre-audits (not re-enumerated over full group orders inside Lean):** Exact character absolute irreducibility $\sum_{g \in G} |\operatorname{tr}(g)|^2 = |G|$, exact non-real trace field $\mathbb{Q}(\sqrt{-D})$, full group generation $\langle g_i \rangle = G$, and zero $\mathrm{FS} = -1$ auxiliary obstruction in $\operatorname{Ind}_{C_n}^G(\chi)$ (for $D = 19, 39, 35$, $V_d^{C_n} = 0$).
- **External classical algebraic-geometry theorems:** Deligne's theorem of the fixed part / Mumford–Tate genericity from Zariski-dense $\mathrm{SU}(3,3)$ monodromy, Schmid's nilpotent orbit theorem (period map rank $\ge 2$ on $D = 13, 39, 35$ and rank $3$ on $D = 19$), and Schoen's / Moonen–Zarhin's étale-cover Hodge-class transfer for the $C_n$-equivariant Prym–Weil subvariety of $J(C_t)^3$.
- **Scope Honesty:** These four new families give 2- and 3-dimensional **Hodge-generic** Weil sixfold families of **split** discriminant ($-\det \in \mathrm{Nm}(K^\times)$) inside the 9-dimensional Shimura space $\mathcal{M}_{\mathrm{SU}(3,3)}$. Constructing **open (9/9-dimensional)** or **non-split** zero-sheaf families over $D \in \{10, 11, 13, 14, 19, 21, 35, 39\}$ — and breaking past finite-$G$-cover ceilings for arbitrary imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-D})$ — remains an active open frontier.
