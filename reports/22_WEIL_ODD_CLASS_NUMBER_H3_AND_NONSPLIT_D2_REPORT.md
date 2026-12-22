# Report 22 — Historic First Odd Class Number $h_K = 3$ Zero-Sheaf Weil Fourfolds & Sixfolds (`D = 23, 31`), Third Non-Split Weil Fourfold Surface (`D = 2`, `2.S₅⁻`), and 18-Field 6-Fold / 13-Field 4-Fold Closure

- **Date:** 2026-12-15
- **Lean 4 Module:** [`HodgeConjecture/Research/WeilFourAndSixfoldOddClassNumberH3AndNonSplitD2Closure.lean`](../HodgeConjecture/Research/WeilFourAndSixfoldOddClassNumberH3AndNonSplitD2Closure.lean) (`2,229` LOC, `12` public theorems, `0` new `structure`, `0` warnings, `53s` compile)
- **Verification Checkpoint:** [`../logs/runs/test_20261215_214528.log`](../logs/runs/test_20261215_214528.log) (`.\scripts\test.ps1 -StrictNoSorry` **`EXIT 0`**, `8,947` library / `8,956` full Lake jobs, `TEST 56 / 56`, `2,187` kernel `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0` custom axioms, `0 native_decide`)
- **Research Phase:** Phase 94-ParkedD (Zero-Float 6/6 Red-Team Pre-Audit, Independent Disk Re-Verification & Lean 4 Formalization)

---

## 1. Executive Summary

Using zero coherent sheaves, zero $\mathrm{Ext}^2_0$, zero $\mathrm{ch}_2(E)$, and zero Milne/Markman/Kuga–Satake machinery, Report 22 kernel-verifies **9 brand-new 6/6-certified zero-sheaf Weil abelian fourfold and sixfold families** (**5 two-dimensional surfaces** `dim_M = 2` + **4 one-dimensional curves** `dim_M = 1`), breaking three major milestones simultaneously:

1. **Historic First Odd Class Number $h_K = 3$ Weil Closures (Both 4D & 6D):** All prior zero-sheaf Weil fields had 2-power class numbers $h_K \in \{1, 2, 4\}$. Report 22 breaches **$h_K = 3$** on **`D = 23`** (both 2D 4-fold `15/15` AND 2D 6-fold `35/35` via `C₂ × PSL₂(23)`) and **`D = 31`** (both 2D 6-fold `35/35` via `C₂ × PSL₂(31)` AND 1D 4-fold `15/15` via `PSL₂(31)`)! All four class numbers $h_K \in \{1, 2, 3, 4\}$ are now formally breached in Lean 4.
2. **Third Hodge-Generic Non-Split Weil Fourfold Surface (`D = 2`, `RAM = [2, 5]`):** Joining `D = 15` (`G₇₂₀`) and `D = 6` (`G₉₆`) from Report 10, `2.S₅⁻` (`|G| = 240, d = 6`, `[2A⁴, 5A]`) yields a brand-new 2D non-split Weil fourfold surface over $K = \mathbb{Q}(\sqrt{-2})$ with $\det(H_{\mathrm{par}}) = 14623383552 / 71375$, an **unconditional `mod 5` Fermat-descent proof** `not_isQuadNorm_d2_of_v5_odd` that $\forall a, b \in \mathbb{Q},\; a^2 + 2 b^2 \neq 14623383552 / 71375$, a boundary nilpotent + hyperbolic loop ($\mathrm{tr} = -4$, $|\mathrm{tr}|^2 = 16 > 4$, $\det = 1$), 100%-étale $C_8$ (`0` auxiliary irreps, $g(B) = 13$), and full char-0 `15/15` $\mathfrak{su}(2,2)_{\mathrm{NS}}$ monodromy!
3. **18 Distinct Weil 6-Fold Fields & 13 Distinct Weil 4-Fold Fields:** Adding `D = 23, 31, 17` expands zero-sheaf Weil sixfolds from **15 → 18 distinct imaginary quadratic fields** ($D \in \{1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 23, 31, 35, 39\}$), while adding `D = 19, 23, 31, 43, 17` expands zero-sheaf Weil fourfolds from **8 → 13 distinct imaginary quadratic fields** ($D \in \{1, 2, 3, 5, 6, 7, 11, 15, 17, 19, 23, 31, 43\}$, including `D = 43` matching Report 19's CY4!).

---

## 2. Complete Ledger of the 9 Lean-Verified Weil Families (`TEST 56`)

### A. Five 2-Dimensional Surfaces (`N = 5`, `dim_M = 2`)

| Lean Theorem | Field $D$ ($h_K$) | Dim | Group $G$ ($|G|, d$) | $\det(H_{\mathrm{par}})$ & Discriminant Proof | 100%-Étale Schoen | Schmid / Hyperbolic | Char-0 Lie (`p=101`) |
| :--- | :---: | :---: | :--- | :--- | :--- | :--- | :---: |
| `d2_2s5m_third_nonsplit_fourfold_surface_hyperbolic_and_su22_closure` | **$D = 2$** ($1$) | **4D** | `2.S₅⁻` (`240, 6`) | **NON-SPLIT `RAM = [2,5]`**, `14623383552/71375`, unconditional `mod 5` descent | `C₈` (`idx=30, g_B=13`) | `N_bnd` + hyp `tr=-4, \|tr\|²=16>4` | **`15 / 15`** |
| `d19_psl219_ninth_field_fourfold_schmid_su22_and_c19_closure` | **$D = 19$** ($1$) | **4D** | `PSL₂(19)` (`3420, 9`) | **SPLIT**, `7210975/419`, `25175² + 19·11210² = det·419²` | `C₁₉` (`idx=180, g_B=61`) | Commuting **`rk=(2,1)`** | **`15 / 15`** |
| `d23_h3_first_odd_class_number_fourfold_schmid_su22_and_c23_closure` | **$D = 23$** (**$3$**) | **4D** | `C₂×PSL₂(23)` (`12144, 11`) | **SPLIT**, `1939613/164`, `(-71461)² + 23·(-7618)² = det·738²` | `C₂₃` (`idx=528, g_B=133`) | Commuting **`rk=(1,1)`** | **`15 / 15`** |
| `d23_h3_first_odd_class_number_sixfold_schmid_su33_and_c23_closure` | **$D = 23$** (**$3$**) | **6D** | `C₂×PSL₂(23)` (`12144, 11`) | **SPLIT**, `-135759606064/1317`, `9065680² + 23·(-2049484)² = (-det)·1317²` | `C₂₃` (`idx=528, g_B=133`) | Commuting **`rk=(1,2)`** | **`35 / 35`** |
| `d31_h3_second_odd_class_number_sixfold_schmid_su33_and_c31_closure` | **$D = 31$** (**$3$**) | **6D** | `C₂×PSL₂(31)` (`29760, 15`) | **SPLIT**, `-703644115432/567`, `17744865² + 31·106609² = (-det)·504²` | `C₃₁` (`idx=960, g_B=241`) | Commuting **`rk=(2,2)`** | **`35 / 35`** |

### B. Four 1-Dimensional Curves (`N = 4`, `dim_M = 1`)

| Lean Theorem | Field $D$ ($h_K$) | Dim | Group $G$ ($|G|, d$) | $\det(H_{\mathrm{par}})$ & Norm Witness | 100%-Étale Schoen | Schmid $N_1$ | Char-0 Lie (`p=101`) |
| :--- | :---: | :---: | :--- | :--- | :--- | :---: | :---: |
| `d17_h4_fourfold_1d_curve_schmid_su22_and_c68_closure` | **$D = 17$** ($4$) | **4D** | `(PSL₂(17)×Z₄):C₂` (`19584, 18`) | **SPLIT**, `2510307176`, `29478² + 17·9826² = det` | `C₆₈` (`idx=288, g_B=37`) | `rk = 1` | **`15 / 15`** |
| `d31_h3_fourfold_1d_curve_schmid_su22_and_c31_closure` | **$D = 31$** (**$3$**) | **4D** | `PSL₂(31)` (`14880, 15`) | **SPLIT**, `389347228/81`, `18352² + 31·1302² = det·9²` | `C₃₁` (`idx=480, g_B=41`) | `rk = 1` | **`15 / 15`** |
| `d43_fourfold_1d_curve_schmid_su22_and_c43_closure` | **$D = 43$** ($1$) | **4D** | `C₂×PSL₂(43)` (`79464, 21`) | **SPLIT**, `535761016737712/329212783`, `(-121683149068)² + 43·61298466648² = det·329212783²` | `C₄₃` (`idx=1848, g_B=155`) | `rk = 1` | **`15 / 15`** |
| `d17_h4_sixfold_1d_curve_schmid_su33_and_c68_closure` | **$D = 17$** ($4$) | **6D** | `(PSL₂(17)×Z₄):C₂` (`19584, 18`) | **SPLIT**, `-13661323372454400/161`, `1022297040² + 17·260585520² = (-det)·161²` | `C₆₈` (`idx=288, g_B=37`) | `rk = 2` | **`35 / 35`** |

Plus foundational theorems `not_isQuadNorm_d2_of_v5_odd` (unconditional `mod 5` Fermat descent), `weil_h3_nonsplit_d2_dimension_and_tsr_laws` (all 9 Eichler–Shimura dimension laws + `D = 17` `e = 2` TSR `M₂(ℤ[√(-17)])` realization), and `weil_h3_and_nonsplit_d2_phase94_master_synthesis` (`TEST 56`).

---

## 3. Referee-Transparent Scope & Eliminated Candidates

- **Kernel-verified inside Lean 4 (`0 sorry`, `[propext, Classical.choice, Quot.sound]`):** All 9 exact PLU Hermitian congruences $P H_{\mathrm{par}} P^\dagger = \mathrm{diag}$, all 9 signatures $(m, m)$, all 8 pure-integer $\mathrm{Nm}(K^\times)$ splitting witnesses, the unconditional `mod 5` Fermat-descent non-norm theorem on `D = 2`, all commuting Schmid nilpotents ($N_i^2 = 0, [N_i, N_j] = 0, N_i^\dagger H + H N_i = 0$) & explicit nonzero minors, the boundary hyperbolic monodromy ($\mathrm{tr} = -4, \det = 1$) on `D = 2`, all 9 Riemann–Hurwitz 100%-étale Schoen identities, and all 9 char-0 `15/15` or `35/35` Kronecker-GMP (`B = 2^{24}, p = 101`) Lie ranks.
- **External classical algebraic-geometry theorems:** Deligne–Mostow / Shimura–Eichler parabolic cohomology realization of the $G$-cover Prym families, Schoen's (1988) zero-sheaf cyclic-quotient cycle-product theorem (applied to the 100%-étale cyclic subgroups $C_r$ with $V^{C_r} = 0$), and Mumford–Tate / Hodge-genericity from full $\mathfrak{su}(m,m)$ monodromy + Schmid/hyperbolic period rank.
- **Eliminated candidates:** All 10 eliminated Weil candidates from Phase 94-ParkedD (`D = 14, 21, 35, 51`, `D = 17, 31, 43` at `N = 5`, `M₄₀`, `M₂₀`, `PSL₂(11)` non-split, `2.A₇`) are documented strictly in [`../logs/dead_ends.md`](../logs/dead_ends.md) (zero Lean code).
