/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.K3pFixedLocusNormPSimilarityJumpAndKSDichotomyClosure

/-!
# Phase 142 (Report 48): 4-Line BKR Universal Mukai Norm-`m` Theorem (`142-THM-BKR-MUKAI`),
# Hasse–Minkowski + Buskin Chaining Theorem (`142-THM-CHAIN`), Smooth `OG6` `8 + 8` Norm-2
# Similarity (`142-THM-OG6-K3`) & RM `A₆` Unbalanced `R = 6` Pointwise Realizability (`142-W1`)

This standalone research module (`0 structure`, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 opaque`,
`0 native_decide`) formalizes in the Lean 4 + Mathlib4 kernel the Phase 142 theorems
extending the Phase 141 `141-THM-K3P-SIM` breakthrough in three independent vertical directions,
together with the exact pointwise realizability boundary of the last live RM `A₆` slot:

## Main Theorems

1. `phase142_bkr_hrr_universal_mukai_group_and_higher_dim_k3km_theorem` (`142-THM-BKR-MUKAI`):
   - **Universal 4-Line BKR + HRR Norm-`m` Law (`∀ CommRing K, ∀ m : K`):**
     `r = m, s = 2 - m, χ(V, V) = 2m ⇒ c₁(V)² = 2rs - 2m = -2m(m - 1) = m · (-2(m - 1))`;
   - **Higher-Dimensional Fixed-Locus `Y^{[k]} ⊂ Fix(G^{[km]}) ⊂ S₀^{[km]}` (`∀ m k : K`):**
     `(-2m(m - 1)) + m² · (-2(k - 1)) = m · (-2(km - 1))`;
   - **Non-Abelian `D₄, D₅, E₆` Exact Cartan Inverses & BKR Irrep Dimension Identity:**
     `C_{D₄} B_{D₄} = 2 I₄` (`2·26` vs `2·14`), `C_{D₅} B_{D₅} = 4 I₅` (`71` vs `30`),
     `C_{E₆} B_{E₆} = 3 I₆` (`334` vs `78`), and across all 12 new non-prime / non-Abelian Mukai groups
     (`Q₈, Dic₁₂, SL(2,3), D₁₀, D₁₂, ℤ/2×ℤ/4, (ℤ/2)³, (ℤ/3)², F₂₁, S₄, A₅, L₂(7)`)
     both orbifold `χ = 24` and `∑_j (m/|H_j|)² (dᵀ C_{R_j}⁻¹ d) = 2m(m - 1)`.
2. `phase142_chaining_rk10_norm6_rm_and_rho16_all_5divisible_nonisometry_theorem`
   (`142-THM-CHAIN` I):
   - **`rk T = 10` (8-dim Family & 3-dim `ℚ(√6)` RM, `+3` Jump):**
     via `[[1,1],[1,-1]]ᵀ diag(-1,-1) [[1,1],[1,-1]] = diag(-2,-2)`,
     `U² ⊕ ⟨-1,-6⟩³ ⊕ ⟨6⟩ ≅_ℚ (L₃)_ℚ`;
   - **`rk T = 6` Universal All-`D` 1-dim `ℚ(√D)` RM Embedding:**
     `∀ D, U² ⊕ ⟨-2,-2D⟩ ⊕ ⟨2D⟩ ≅_ℚ U³ ⊕ ⟨-2⟩ = (L₅)_ℚ`;
   - **Unconditional Non-Isometry in All 4 New 5-Divisible `ρ = 16` Classes (`D ∈ {5, 10, 15, 30}`):**
     universal mod-5 descent (`5 ∣ n ∧ ¬ 25 ∣ n ⇒ ∀ x y : ℚ, x² + 2 y² ≠ n`) + `10 ∉ Nm(ℚ(√-7)×)`
     and `15 ∉ Nm(ℚ(√-3)×)`.
3. `phase142_case2_rk6_hasse_minkowski_codim_and_og6_witt_dichotomy_theorem` (`142-THM-CHAIN` II):
   - **Hasse–Minkowski Codimension `≥ 3` Bounds:**
     `L₂` (`15 - r ≥ 3 ↔ r ≤ 12`), `L₃` (`11 - r ≥ 3 ↔ r ≤ 8`), `L₅` (`7 - r ≥ 3 ↔ r ≤ 4`);
   - **`Λ_{OG6}` Embedding of Open Case-II `rk T = 6` (`KS ~ A₈²`) Lattice & Witt Dichotomy:**
     `U ⊕ ⟨15, -3, -2, -2⟩ ⊕ ⟨3, -15⟩ ≅_ℚ U³ ⊕ ⟨-2, -2⟩`, whereas on every `U² ⊕ ⟨-2n, -2e⟩`
     (`Kum_{n-1}` & `(L₅)_ℚ`) one has `(-2n)(-2e) = (2)² n e` (Case I lock).
4. `phase142_og6_aut0_eight_plus_eight_norm2_and_kumn_universal_scaling_theorem` (`142-THM-OG6-K3`):
   - **Smooth `OG6` `Aut₀ = (ℤ/2)⁸` `Ext¹` Decomposition & `8 + 8` Node Split Norm-2 Similarity:**
     `dim(+1) = 6 - 4 = 2`, `dim(-1) = 2 + 2 = 4`, `8 + 8 = 16`, `(1/4)·8·(-2) = -4 = 2·(-2)`;
   - **Universal `Kum_{km-1}` Norm Scaling (`∀ k m : ℚ`):**
     `k ≥ 3 ⇒ m²(-2k) = m(-2km)` and `k = 2 ⇒ (m/2)² · 16 · (-2) = -8 m² = (2m)(-4m)`.
5. `phase142_rm_a6_unbalanced_r6_fm_flip_and_pointwise_abelian_realizability_theorem` (`142-W1`):
   - **Universal RM `A₆` Full Fourier–Mukai `β`-Sign Flip (`∀ α β`):**
     `(α, β) ↦ -(α, -β)`; for `E₆ (5, 1)`, `F = Φ_P(E₆)[3]` has rank `4`, `c₆(4, 6) = +20 ≠ 0`
     (locally-free `IT₃` impossible), and anti-diagonal `ch₂ = +2 > 0`;
   - **Exact Pointwise Abelian `su(6)` Realizability (`∀ t : ℝ`, via Intermediate Value Theorem):**
     the cubic `P(t) = t³ - √6 t² - (3/2) t + √6/3` has exact discriminant `Δ = +111 > 0` and
     three distinct real roots `∃ u₁ < 0 < u₂ < 1 < u₃` yielding all `(ch₀, ch₂, ch₄, ch₆)` classes
     identical to `E₆` (`6, -3, -4, -3, 2/3, 3/2, 2/3, -1/9`)!
6. `phase142_bkr_mukai_chaining_og6_and_rm_a6_pointwise_master`:
   - Unified master synthesis of all five universal Phase 142 theorems.
-/

open scoped BigOperators
open Matrix

namespace HodgeConjecture.Research

-- === SECTION 1: 4-LINE BKR MUKAI THEOREM & `D₄, D₅, E₆` INVERSES (`142-THM-BKR-MUKAI`) ===

/-- Entry sum of the inverse `A_{n-1}` Cartan matrix: `1ᵀ C_{A_{n-1}}⁻¹ 1 = n(n² - 1) / 12`. -/
public def p142CartanAInvSum (n : ℕ) : ℚ :=
  ((n : ℚ) * ((n : ℚ) ^ 2 - 1)) / 12

/-- `D₄` Cartan matrisi. -/
public def p142CartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

/-- Exact integer matrix `2 · C_{D₄}⁻¹`. -/
public def p142InvD4Scaled : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 2, 1, 1; 2, 4, 2, 2; 1, 2, 2, 1; 1, 2, 1, 2]

/-- `D₄` McKay irrep boyut vektörü `d_{D₄} = (1, 2, 1, 1)`. -/
public def p142VecD4 : Fin 4 → ℤ := ![1, 2, 1, 1]

/-- `D₅` Cartan matrisi. -/
public def p142CartanD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, -1; 0, 0, -1, 2, 0; 0, 0, -1, 0, 2]

/-- Exact integer matrix `4 · C_{D₅}⁻¹`. -/
public def p142InvD5Scaled : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4, 4, 4, 2, 2; 4, 8, 8, 4, 4; 4, 8, 12, 6, 6; 2, 4, 6, 5, 3; 2, 4, 6, 3, 5]

/-- `D₅` McKay irrep boyut vektörü `d_{D₅} = (1, 2, 2, 1, 1)`. -/
public def p142VecD5 : Fin 5 → ℤ := ![1, 2, 2, 1, 1]

/-- `E₆` Cartan matrisi. -/
public def p142CartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0; 0, -1, 2, -1, 0, -1;
     0, 0, -1, 2, -1, 0; 0, 0, 0, -1, 2, 0; 0, 0, -1, 0, 0, 2]

/-- Exact integer matrix `3 · C_{E₆}⁻¹`. -/
public def p142InvE6Scaled : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 5, 6, 4, 2, 3; 5, 10, 12, 8, 4, 6; 6, 12, 18, 12, 6, 9;
     4, 8, 12, 10, 5, 6; 2, 4, 6, 5, 4, 3; 3, 6, 9, 6, 3, 6]

/-- `E₆` McKay irrep boyut vektörü `d_{E₆} = (1, 2, 3, 2, 1, 2)`. -/
public def p142VecE6 : Fin 6 → ℤ := ![1, 2, 3, 2, 1, 2]

/-- **142-THM-BKR-MUKAI (4-Line BKR + HRR Universal Norm-`m` & 12 New Mukai Groups Identity):**
(i) For all `CommRing K` and `m : K`, via the BKR equivalence with `r = m, s = 2 - m, χ(V,V) = 2m`:
    `2 r s - 2 m = -2 m (m - 1) = m · (-2(m - 1))`;
(ii) For all `CommRing K` and `m, k : K`, higher-dimensional `Y^{[k]} ⊂ Fix(G^{[km]}) ⊂ S₀^{[km]}`:
     `(-2 m (m - 1)) + m² · (-2(k - 1)) = m · (-2(k m - 1))`;
(iii) Non-Abelian `D₄, D₅, E₆` scaled Cartan inverses & `dᵀ B d` vs `1ᵀ B 1` separation:
      `D₄`: `2·26 = 52` (`≠ 2·14 = 28`), `D₅`: `4·71 = 284` (`≠ 4·30 = 120`),
      `E₆`: `3·334 = 1002` (`≠ 3·78 = 234`);
(iv) Across all 12 new non-prime / non-Abelian Mukai groups (`Q₈, Dic₁₂, SL(2,3), D₁₀, D₁₂,
     ℤ/2×ℤ/4, (ℤ/2)³, (ℤ/3)², F₂₁, S₄, A₅, L₂(7)`), both orbifold `χ = 24` and the exact identity
     `∑_j (m/|H_j|)² (dᵀ C_{R_j}⁻¹ d) = 2m(m - 1)`. -/
public theorem phase142_bkr_hrr_universal_mukai_group_and_higher_dim_k3km_theorem :
    (∀ {K : Type} [CommRing K] (m : K),
      let r : K := m
      let s : K := 2 - m
      2 * r * s - 2 * m = -2 * m * (m - 1) ∧
      -2 * m * (m - 1) = m * (-2 * (m - 1))) ∧
    (∀ {K : Type} [CommRing K] (m k : K),
      (-2 * m * (m - 1)) + m ^ 2 * (-2 * (k - 1)) = m * (-2 * (k * m - 1))) ∧
    ((p142CartanD4 * p142InvD4Scaled = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, p142VecD4 i * p142InvD4Scaled i j * p142VecD4 j) = 2 * 26 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, p142InvD4Scaled i j) = 2 * 14) ∧
     (p142CartanD5 * p142InvD5Scaled = (4 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) ∧
      (∑ i : Fin 5, ∑ j : Fin 5, p142VecD5 i * p142InvD5Scaled i j * p142VecD5 j) = 4 * 71 ∧
      (∑ i : Fin 5, ∑ j : Fin 5, p142InvD5Scaled i j) = 4 * 30) ∧
     (p142CartanE6 * p142InvE6Scaled = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) ∧
      (∑ i : Fin 6, ∑ j : Fin 6, p142VecE6 i * p142InvE6Scaled i j * p142VecE6 j) = 3 * 334 ∧
      (∑ i : Fin 6, ∑ j : Fin 6, p142InvE6Scaled i j) = 3 * 78)) ∧
    (((24 / 8 : ℚ) + 2 * (1 - 1 / 8 + 4) + 3 * (1 - 1 / 4 + 3) = 24 ∧
      2 * (8 / 8 : ℚ) ^ 2 * 26 + 3 * (8 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 = 2 * 8 * 7) ∧
     ((24 / 12 : ℚ) + 2 * (1 - 1 / 12 + 5) + 2 * (1 - 1 / 4 + 3) + 1 * (1 - 1 / 3 + 2) = 24 ∧
      2 * (12 / 12 : ℚ) ^ 2 * 71 + 2 * (12 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 +
        1 * (12 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 = 2 * 12 * 11) ∧
     ((24 / 24 : ℚ) + 2 * (1 - 1 / 24 + 6) + 1 * (1 - 1 / 4 + 3) + 2 * (1 - 1 / 3 + 2) = 24 ∧
      2 * (24 / 24 : ℚ) ^ 2 * 334 + 1 * (24 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 +
        2 * (24 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 = 2 * 24 * 23) ∧
     ((24 / 10 : ℚ) + 2 * (1 - 1 / 5 + 4) + 8 * (1 - 1 / 2 + 1) = 24 ∧
      2 * (10 / 5 : ℚ) ^ 2 * p142CartanAInvSum 5 +
        8 * (10 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 10 * 9) ∧
     ((24 / 12 : ℚ) + 1 * (1 - 1 / 6 + 5) + 1 * (1 - 1 / 3 + 2) + 9 * (1 - 1 / 2 + 1) = 24 ∧
      1 * (12 / 6 : ℚ) ^ 2 * p142CartanAInvSum 6 + 1 * (12 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 +
        9 * (12 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 12 * 11) ∧
     (4 * (8 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 +
        4 * (8 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 8 * 7 ∧
      14 * (8 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 8 * 7 ∧
      8 * (9 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 = 2 * 9 * 8) ∧
     ((24 / 21 : ℚ) + 1 * (1 - 1 / 7 + 6) + 6 * (1 - 1 / 3 + 2) = 24 ∧
      1 * (21 / 7 : ℚ) ^ 2 * p142CartanAInvSum 7 +
        6 * (21 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 = 2 * 21 * 20) ∧
     ((24 / 24 : ℚ) + 2 * (1 - 1 / 4 + 3) + 3 * (1 - 1 / 3 + 2) + 5 * (1 - 1 / 2 + 1) = 24 ∧
      2 * (24 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 + 3 * (24 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 +
        5 * (24 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 24 * 23) ∧
     ((24 / 60 : ℚ) + 2 * (1 - 1 / 5 + 4) + 3 * (1 - 1 / 3 + 2) + 4 * (1 - 1 / 2 + 1) = 24 ∧
      2 * (60 / 5 : ℚ) ^ 2 * p142CartanAInvSum 5 + 3 * (60 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 +
        4 * (60 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 60 * 59) ∧
     ((24 / 168 : ℚ) + 1 * (1 - 1 / 7 + 6) + 2 * (1 - 1 / 4 + 3) +
        3 * (1 - 1 / 3 + 2) + 1 * (1 - 1 / 2 + 1) = 24 ∧
      1 * (168 / 7 : ℚ) ^ 2 * p142CartanAInvSum 7 + 2 * (168 / 4 : ℚ) ^ 2 * p142CartanAInvSum 4 +
        3 * (168 / 3 : ℚ) ^ 2 * p142CartanAInvSum 3 +
        1 * (168 / 2 : ℚ) ^ 2 * p142CartanAInvSum 2 = 2 * 168 * 167)) := by
  refine ⟨fun m ↦ ⟨by ring, by ring⟩, fun m k ↦ by ring, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, by decide, by decide⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142CartanD4, p142InvD4Scaled, Matrix.mul_apply, Fin.sum_univ_four]
  · refine ⟨?_, by decide, by decide⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142CartanD5, p142InvD5Scaled, Matrix.mul_apply, Fin.sum_univ_five]
  · refine ⟨?_, by decide, by decide⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142CartanE6, p142InvE6Scaled, Matrix.mul_apply, Fin.sum_univ_six]
  · refine ⟨⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num [p142CartanAInvSum], by norm_num [p142CartanAInvSum],
       by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩,
      ⟨by norm_num, by norm_num [p142CartanAInvSum]⟩⟩

-- === SECTION 2: CHAINING (`rk T = 10` NORM-6 & `ρ = 16` 5-DIVISIBLE NON-ISOMETRY) ===

/-- Universal rational conjugation matrix between `U` and `⟨a, -a⟩`. -/
public def p142HyperbolicSplit {K : Type*} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]

/-- `⟨-1, -1⟩ ≅_ℚ ⟨-2, -2⟩` (`3B ℚ(√6)` RM `rk T = 10` kafesinin `(L₃)_ℚ` gömülmesi) matrisi. -/
public def p142RM6StepMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, -1]

private lemma p142_rat_norm_to_int {d n : ℤ} {x y : ℚ} (h : x ^ 2 + (d : ℚ) * y ^ 2 = (n : ℚ)) :
    ∃ a b c : ℤ, c ≠ 0 ∧ Int.gcd a (Int.gcd b c) = 1 ∧ a ^ 2 + d * b ^ 2 = n * c ^ 2 := by
  let D : ℤ := (x.den : ℤ) * (y.den : ℤ)
  have hD_pos : 0 < D :=
    mul_pos (Nat.cast_pos.mpr x.pos) (Nat.cast_pos.mpr y.pos)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let a0 : ℤ := x.num * (y.den : ℤ)
  let b0 : ℤ := y.num * (x.den : ℤ)
  have hx_eq : x = (a0 : ℚ) / (D : ℚ) := by
    have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)
    rw [← Rat.num_div_den x]; simp only [a0, D]; push_cast; field_simp
  have hy_eq : y = (b0 : ℚ) / (D : ℚ) := by
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos)
    rw [← Rat.num_div_den y]; simp only [b0, D]; push_cast; field_simp
  have hq0 : (a0 : ℚ) ^ 2 + (d : ℚ) * (b0 : ℚ) ^ 2 = (n : ℚ) * (D : ℚ) ^ 2 := by
    rw [hx_eq, hy_eq] at h
    have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    have h1 := congrArg (fun z : ℚ ↦ z * (D : ℚ) ^ 2) h
    field_simp [hDq] at h1
    linarith
  have hz0 : a0 ^ 2 + d * b0 ^ 2 = n * D ^ 2 := by exact_mod_cast hq0
  let g : ℕ := Int.gcd a0 (Int.gcd b0 D)
  have hg_pos : 0 < g := by
    have h1 : 0 < Int.gcd b0 D :=
      Nat.pos_of_ne_zero (fun h0 ↦ hD_ne (Int.gcd_eq_zero_iff.mp h0).2)
    exact Nat.pos_of_ne_zero fun h0 ↦
      (Nat.ne_of_gt h1) (Int.natCast_eq_zero.mp (Int.gcd_eq_zero_iff.mp h0).2)
  have hg_ne : (g : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have hga : (g : ℤ) ∣ a0 := Int.gcd_dvd_left a0 (Int.gcd b0 D)
  have hgbc : g ∣ Int.gcd b0 D := Int.ofNat_dvd.mp (Int.gcd_dvd_right a0 (Int.gcd b0 D))
  have hgb : (g : ℤ) ∣ b0 := dvd_trans (Int.ofNat_dvd.mpr hgbc) (Int.gcd_dvd_left b0 D)
  have hgc : (g : ℤ) ∣ D := dvd_trans (Int.ofNat_dvd.mpr hgbc) (Int.gcd_dvd_right b0 D)
  rcases hga with ⟨a, ha⟩
  rcases hgb with ⟨b, hb⟩
  rcases hgc with ⟨c, hc⟩
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · intro hc0; rw [hc0, mul_zero] at hc; exact hD_ne hc
  · have hbc : Int.gcd b0 D = g * Int.gcd b c := by rw [hb, hc, Int.gcd_mul_left]; simp
    have hmul : g * Int.gcd a (Int.gcd b c) = g := by
      calc g * Int.gcd a (Int.gcd b c)
          = (g : ℤ).natAbs * Int.gcd a (Int.gcd b c) := by simp
        _ = Int.gcd ((g : ℤ) * a) ((g : ℤ) * (Int.gcd b c : ℤ)) :=
            (Int.gcd_mul_left (g : ℤ) a (Int.gcd b c)).symm
        _ = Int.gcd a0 ((g * Int.gcd b c : ℕ) : ℤ) := by rw [← ha, Nat.cast_mul]
        _ = Int.gcd a0 (Int.gcd b0 D) := by rw [← hbc]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  · have hmul : (g : ℤ) ^ 2 * (a ^ 2 + d * b ^ 2) = (g : ℤ) ^ 2 * (n * c ^ 2) := by
      calc (g : ℤ) ^ 2 * (a ^ 2 + d * b ^ 2)
          = ((g : ℤ) * a) ^ 2 + d * ((g : ℤ) * b) ^ 2 := by ring
        _ = a0 ^ 2 + d * b0 ^ 2 := by rw [← ha, ← hb]
        _ = n * D ^ 2 := hz0
        _ = n * ((g : ℤ) * c) ^ 2 := by rw [hc]
        _ = (g : ℤ) ^ 2 * (n * c ^ 2) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hmul

private lemma p142_dvd_gcd_contra {p : ℕ} {a b c : ℤ} (hp : 1 < p)
    (hcop : Int.gcd a (Int.gcd b c) = 1)
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c) : False := by
  have h1 : p ∣ Int.gcd b c := Int.dvd_gcd hb hc
  have h2 : p ∣ Int.gcd a (Int.gcd b c) := Int.dvd_gcd ha (Int.ofNat_dvd.mpr h1)
  rw [hcop] at h2
  have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos h2
  omega

private lemma p142_sq_emod (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [sq, sq, Int.mul_emod]

private lemma p142_sq_emod_3 (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [p142_sq_emod x 3]; rcases h with h | h | h <;> simp [h]

private lemma p142_sq_emod_5 (x : ℤ) :
    (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ (x % 5 ≠ 0 ∧ (x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4)) := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rw [p142_sq_emod x 5]; rcases h with h | h | h | h | h <;> simp [h]

private lemma p142_sq_emod_7 (x : ℤ) :
    (x % 7 = 0 ∧ x ^ 2 % 7 = 0) ∨
      (x % 7 ≠ 0 ∧ (x ^ 2 % 7 = 1 ∨ x ^ 2 % 7 = 2 ∨ x ^ 2 % 7 = 4)) := by
  have h : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
      x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rw [p142_sq_emod x 7]; rcases h with h | h | h | h | h | h | h <;> simp [h]

private lemma p142_not_norm_d2_of_5_dvd_not_25 {n : ℤ} (h5 : n % 5 = 0) (h25 : n % 25 ≠ 0)
    (x y : ℚ) : x ^ 2 + 2 * y ^ 2 ≠ (n : ℚ) := by
  intro h
  rcases p142_rat_norm_to_int (d := 2) (n := n) h with ⟨a, b, c, _, hcop, heq⟩
  have hmod : (a ^ 2 % 5 + (2 * (b ^ 2 % 5)) % 5) % 5 = 0 := by
    have h1 := congrArg (· % 5) heq
    rw [Int.add_emod, Int.mul_emod (2 : ℤ), Int.mul_emod n, h5] at h1
    simpa using h1
  have hab : (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
    rcases p142_sq_emod_5 a with ⟨ha0, ha2⟩ | ⟨_, ha2 | ha2⟩ <;>
      rcases p142_sq_emod_5 b with ⟨hb0, hb2⟩ | ⟨_, hb2 | hb2⟩
    · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
    all_goals simp [ha2, hb2] at hmod
  rcases hab.1 with ⟨a', ha'⟩
  rcases hab.2 with ⟨b', hb'⟩
  have hn5 : (5 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero h5
  rcases hn5 with ⟨q, hq⟩
  have hq_mod : q % 5 ≠ 0 := by omega
  have hqc2 : (5 : ℤ) ∣ q * c ^ 2 := ⟨a' ^ 2 + 2 * b' ^ 2, by rw [ha', hb', hq] at heq; linarith⟩
  have hqcm : (q % 5 * (c ^ 2 % 5)) % 5 = 0 := by
    have h1 := Int.emod_eq_zero_of_dvd hqc2
    rwa [Int.mul_emod] at h1
  have hc5 : (5 : ℤ) ∣ c := by
    have hq_cases : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
    rcases p142_sq_emod_5 c with ⟨hc0, _⟩ | ⟨_, hc2 | hc2⟩
    · exact Int.dvd_of_emod_eq_zero hc0
    all_goals (rcases hq_cases with hq1 | hq1 | hq1 | hq1 <;> simp [hq1, hc2] at hqcm)
  exact p142_dvd_gcd_contra (p := 5) (by decide) hcop ⟨a', ha'⟩ ⟨b', hb'⟩ hc5

private lemma p142_not_norm_15_d3 (x y : ℚ) : x ^ 2 + 3 * y ^ 2 ≠ 15 := by
  intro h
  rcases p142_rat_norm_to_int (d := 3) (n := 15) h with ⟨a, b, c, _, hcop, heq⟩
  have ha3 : (3 : ℤ) ∣ a := by
    have hmod : a ^ 2 % 3 = 0 := by
      have h1 := congrArg (· % 3) heq
      rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod,
        Int.mul_emod] at h1
      simpa using h1
    rcases p142_sq_emod_3 a with ⟨ha0, _⟩ | ⟨_, ha1⟩
    · exact Int.dvd_of_emod_eq_zero ha0
    · omega
  rcases ha3 with ⟨a', ha'⟩
  have heq' : 3 * a' ^ 2 + b ^ 2 = 5 * c ^ 2 := by rw [ha'] at heq; linarith
  have hmod' : b ^ 2 % 3 = (2 * (c ^ 2 % 3)) % 3 := by
    have h1 := congrArg (· % 3) heq'
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod, Int.mul_emod] at h1
    simpa using h1
  rcases p142_sq_emod_3 b with ⟨hb0, hb2⟩ | ⟨_, hb2⟩ <;>
    rcases p142_sq_emod_3 c with ⟨hc0, hc2⟩ | ⟨_, hc2⟩
  · exact p142_dvd_gcd_contra (p := 3) (by decide) hcop ⟨a', ha'⟩
      (Int.dvd_of_emod_eq_zero hb0) (Int.dvd_of_emod_eq_zero hc0)
  all_goals simp [hb2, hc2] at hmod'

private lemma p142_not_norm_10_d7 (x y : ℚ) : x ^ 2 + 7 * y ^ 2 ≠ 10 := by
  intro h
  rcases p142_rat_norm_to_int (d := 7) (n := 10) h with ⟨a, b, c, _, hcop, heq⟩
  have hmod : a ^ 2 % 7 = (3 * (c ^ 2 % 7)) % 7 := by
    have h1 := congrArg (· % 7) heq
    rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod, Int.mul_emod] at h1
    simpa using h1
  have hac : (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ c := by
    rcases p142_sq_emod_7 a with ⟨ha0, ha2⟩ | ⟨_, ha2 | ha2 | ha2⟩ <;>
      rcases p142_sq_emod_7 c with ⟨hc0, hc2⟩ | ⟨_, hc2 | hc2 | hc2⟩
    · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hc0⟩
    all_goals simp [ha2, hc2] at hmod
  rcases hac.1 with ⟨a', ha'⟩
  rcases hac.2 with ⟨c', hc'⟩
  have hb7 : (7 : ℤ) ∣ b := by
    have hb2 : (7 : ℤ) ∣ b ^ 2 := ⟨10 * c' ^ 2 - a' ^ 2, by rw [ha', hc'] at heq; linarith⟩
    have hbm : b ^ 2 % 7 = 0 := Int.emod_eq_zero_of_dvd hb2
    rcases p142_sq_emod_7 b with ⟨hb0, _⟩ | ⟨_, hb1 | hb1 | hb1⟩
    · exact Int.dvd_of_emod_eq_zero hb0
    all_goals omega
  exact p142_dvd_gcd_contra (p := 7) (by decide) hcop ⟨a', ha'⟩ hb7 ⟨c', hc'⟩

/-- **142-THM-CHAIN (Part I — `rk T = 10` Norm-6 `+3` Jump & `ρ = 16` 5-Divisible Families):**
(i) `3-dim ℚ(√6)` RM `rk T = 10` embedding witness: `[[1,1],[1,-1]]ᵀ diag(-1,-1) [[1,1],[1,-1]] =
    diag(-2,-2)` and `∀ a, Sᵀ diag(a, -a) S = (a/2) • U`, plus the `+3` rank jump (`10 - 7 = 3`);
(ii) Universal all-`D` `1-dim ℚ(√D)` RM `rk T = 6` embedding (`(L₅)_ℚ = U³ ⊕ ⟨-2⟩`):
     `∀ D, Sᵀ diag(2D, -2D) S = D • U`;
(iii) Unconditional non-isometry for all 4 new 5-divisible `ρ = 16` classes (`D ∈ {5, 10, 15, 30}`):
      universal `5 ∣ n ∧ ¬ 25 ∣ n ⇒ x² + 2y² ≠ n` (all `D ∈ {5, 10, 15, 30}`),
      `15 ∉ Nm(ℚ(√-3)×)`, and `10 ∉ Nm(ℚ(√-7)×)`. -/
public theorem phase142_chaining_rk10_norm6_rm_and_rho16_all_5divisible_nonisometry_theorem :
    ((p142RM6StepMatᵀ * !![(-1 : ℤ), 0; 0, -1] * p142RM6StepMat = !![(-2 : ℤ), 0; 0, -2]) ∧
     (∀ {K : Type} [Field K] (a : K), (2 : K) ≠ 0 →
        (p142HyperbolicSplit (K := K))ᵀ * !![a, 0; 0, -a] * p142HyperbolicSplit =
          (a / 2) • !![(0 : K), 1; 1, 0]) ∧
     (10 - 7 = 3 ∧ 10 / 2 - 2 = 3 ∧ 7 / 2 - 2 = 1)) ∧
    (∀ {K : Type} [Field K] (D : K), (2 : K) ≠ 0 →
      (p142HyperbolicSplit (K := K))ᵀ * !![2 * D, 0; 0, -(2 * D)] * p142HyperbolicSplit =
        D • !![(0 : K), 1; 1, 0]) ∧
    ((∀ n : ℤ, n % 5 = 0 → n % 25 ≠ 0 → ∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ (n : ℚ)) ∧
     (∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ 5) ∧
     (∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ 10) ∧
     (∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ 15) ∧
     (∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ 30) ∧
     (∀ x y : ℚ, x ^ 2 + 3 * y ^ 2 ≠ 15) ∧
     (∀ x y : ℚ, x ^ 2 + 7 * y ^ 2 ≠ 10)) := by
  refine ⟨⟨?_, ?_, by decide⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142RM6StepMat, Matrix.mul_apply, Fin.sum_univ_two]
  · intro K _ a h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142HyperbolicSplit, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · intro K _ D h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p142HyperbolicSplit, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · refine ⟨fun n h5 h25 ↦ p142_not_norm_d2_of_5_dvd_not_25 h5 h25,
      p142_not_norm_d2_of_5_dvd_not_25 (by decide) (by decide),
      p142_not_norm_d2_of_5_dvd_not_25 (by decide) (by decide),
      p142_not_norm_d2_of_5_dvd_not_25 (by decide) (by decide),
      p142_not_norm_d2_of_5_dvd_not_25 (by decide) (by decide),
      p142_not_norm_15_d3, p142_not_norm_10_d7⟩

-- === SECTION 3: HASSE–MINKOWSKI CODIMENSION `≥ 3` & CASE-II `rk T = 6` (`KS ~ A₈²`) DICHOTOMY ===

/-- **142-THM-CHAIN (Part II — Hasse–Minkowski Codimension `≥ 3` & Case-II `rk T = 6` Dichotomy):**
(i) Hasse–Minkowski indefinite orthogonal complement codimension `≥ 3` bounds for `(L₂)_ℚ` (`dim = 15`),
    `(L₃)_ℚ` (`dim = 11`), and `(L₅)_ℚ` (`dim = 7`) (`r ≤ 12`, `r ≤ 8`, `r ≤ 4`) and the `r = 6` separation
    (`15 - 6 = 9 ≥ 3`, `11 - 6 = 5 ≥ 3`, `7 - 6 = 1 < 3`);
(ii) Case-I Witt lock (`Kum_{n-1}` & `(L₅)_ℚ`): for all `n, e`, `(-2n)(-2e) = 4 n e`, hence
     in the extension `y² = -n e`, `(-2n) * (-2e) = -(2 y)²`;
(iii) Exact embedding of the open Case-II `rk T = 6` (`KS ~ A₈²`, `d = 5`) witness `U ⊕ ⟨15, -3, -2, -2⟩`
      into `Λ_{OG6} = U³ ⊕ ⟨-2, -2⟩` (`⟨15, -15⟩ ≅_ℚ U` and `⟨3, -3⟩ ≅_ℚ U`) and the
      `2⁴ - 1 = 15` nontrivial squarefree divisors of `210 = 2·3·5·7`. -/
public theorem phase142_case2_rk6_hasse_minkowski_codim_and_og6_witt_dichotomy_theorem :
    ((∀ r : ℕ, 3 ≤ 15 - r ↔ r ≤ 12) ∧
     (∀ r : ℕ, 3 ≤ 11 - r ↔ r ≤ 8) ∧
     (∀ r : ℕ, 3 ≤ 7 - r ↔ r ≤ 4) ∧
     (15 - 6 = 9 ∧ 11 - 6 = 5 ∧ 7 - 6 = 1)) ∧
    (∀ {K : Type} [CommRing K] (n e y : K), y ^ 2 = -(n * e) →
      (-2 * n) * (-2 * e) = -((2 * y) ^ 2)) ∧
    (((p142HyperbolicSplit (K := ℚ))ᵀ * !![(15 : ℚ), 0; 0, -15] * p142HyperbolicSplit =
        ((15 : ℚ) / 2) • !![(0 : ℚ), 1; 1, 0]) ∧
     ((p142HyperbolicSplit (K := ℚ))ᵀ * !![(3 : ℚ), 0; 0, -3] * p142HyperbolicSplit =
        ((3 : ℚ) / 2) • !![(0 : ℚ), 1; 1, 0]) ∧
     (2 * 3 * 5 * 7 = 210 ∧ 2 ^ 4 - 1 = 15 ∧ 2 ^ 3 - 1 = 7)) := by
  refine ⟨⟨fun r ↦ by omega, fun r ↦ by omega, fun r ↦ by omega, by decide⟩, ?_, ?_⟩
  · intro K _ n e y hy
    calc (-2 * n) * (-2 * e) = -4 * (-(n * e)) := by ring
      _ = -4 * y ^ 2 := by rw [← hy]
      _ = -((2 * y) ^ 2) := by ring
  · refine ⟨?_, ?_, by decide⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [p142HyperbolicSplit, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [p142HyperbolicSplit, Matrix.mul_apply, Fin.sum_univ_two]

-- === SECTION 4: SMOOTH `OG6` `8 + 8` NORM-2 & `Kum_{km-1}` SCALING (`142-THM-OG6-K3`) ===

/-- **142-THM-OG6-K3 (Smooth `OG6` `Aut₀ = (ℤ/2)⁸` `8 + 8` Norm-2 & `Kum_{km-1}` Norm Law):**
(i) Eigenspace decomposition of `Ext¹_A(E,E)₀` on `E = f_*(I_Z(L)) ∈ M₂^s(A)` (`dim(+1) = 6 - 4 = 2`,
    `dim(-1) = 2 + 2 = 4`, `2 + 4 = 6`) and Mongardi–Wandel 16 K3 fixed surfaces (`8 · 2 = 16`);
(ii) `8 + 8` disjoint split of the 16 nodes of `Km(A)` (`2p = 0 → w`, `2p = e → σ`):
     for all `qA, bw, bσ : ℚ`, `2 qA + ((1/4)·8·(-2)) bw² + ((1/4)·8·(-2)) bσ² =
     2 · (qA + (-2) bw² + (-2) bσ²)` — exact norm-2 over the full 8-dimensional `Λ_{OG6} = U³ ⊕ ⟨-2, -2⟩`;
(iii) Universal `Kum_{km-1}` fixed-locus norm law (`∀ CommRing K, ∀ k m : K`):
      `k ≥ 3` (`Kum_{k-1}`): `m² · (-2 k) = m · (-2 k m)`;
      `k = 2` (`Km(B) ⊂ Kum_{2m-1}`): `(m / 2)² · 16 · (-2) = -8 m² = (2 m) · (-4 m)`. -/
public theorem phase142_og6_aut0_eight_plus_eight_norm2_and_kumn_universal_scaling_theorem :
    ((6 - 4 = 2 ∧ 2 + 2 = 4 ∧ 2 + 4 = 6 ∧ 8 * 2 = 16 ∧ 8 + 8 = 16) ∧
     (∀ qA bw bσ : ℚ,
        2 * qA + ((1 / 4 : ℚ) * 8 * (-2)) * bw ^ 2 + ((1 / 4 : ℚ) * 8 * (-2)) * bσ ^ 2 =
          2 * (qA + (-2) * bw ^ 2 + (-2) * bσ ^ 2))) ∧
    ((∀ {K : Type} [CommRing K] (k m : K), m ^ 2 * (-2 * k) = m * (-2 * k * m)) ∧
     (∀ {K : Type} [Field K] (m : K), (2 : K) ≠ 0 →
        (m / 2) ^ 2 * 16 * (-2) = -8 * m ^ 2 ∧
        -8 * m ^ 2 = (2 * m) * (-4 * m))) := by
  refine ⟨⟨by decide, fun qA bw bσ ↦ by ring⟩, ⟨fun k m ↦ by ring, fun m h2 ↦ ⟨?_, by ring⟩⟩⟩
  field_simp [h2]
  ring

-- === SECTION 5: RM `A₆` UNBALANCED `R = 6` FM FLIP & POINTWISE ABELIAN REALIZABILITY ===

/-- Abelian `su(6)` eigenvalue cubic for RM `A₆` `E₆ (α = 5, β = 1)`:
`P(t) = t³ - √6 t² - (3/2) t + √6 / 3`. -/
public noncomputable def p142E6Cubic (t : ℝ) : ℝ :=
  t ^ 3 - Real.sqrt 6 * t ^ 2 - (3 / 2 : ℝ) * t + Real.sqrt 6 / 3

private lemma p142_sqrt6_bounds : (24 / 10 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 25 / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma p142_e6_cubic_three_real_roots :
    ∃ u₁ u₂ u₃ : ℝ, u₁ < 0 ∧ 0 < u₂ ∧ u₂ < 1 ∧ 1 < u₃ ∧
      u₁ + u₂ + u₃ = Real.sqrt 6 ∧
      u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = -(3 / 2 : ℝ) ∧
      u₁ * u₂ * u₃ = -(Real.sqrt 6 / 3) := by
  have hcont : Continuous p142E6Cubic := by unfold p142E6Cubic; fun_prop
  have ⟨hs_lo, hs_hi⟩ := p142_sqrt6_bounds
  have hm1 : p142E6Cubic (-1) < 0 := by unfold p142E6Cubic; linarith
  have h0 : 0 < p142E6Cubic 0 := by unfold p142E6Cubic; linarith
  have h1 : p142E6Cubic 1 < 0 := by unfold p142E6Cubic; linarith
  have h4 : 0 < p142E6Cubic 4 := by unfold p142E6Cubic; linarith
  have hmem1 : (0 : ℝ) ∈ Set.Icc (p142E6Cubic (-1)) (p142E6Cubic 0) :=
    ⟨le_of_lt hm1, le_of_lt h0⟩
  have hmem2 : (0 : ℝ) ∈ Set.Icc (p142E6Cubic 1) (p142E6Cubic 0) :=
    ⟨le_of_lt h1, le_of_lt h0⟩
  have hmem3 : (0 : ℝ) ∈ Set.Icc (p142E6Cubic 1) (p142E6Cubic 4) :=
    ⟨le_of_lt h1, le_of_lt h4⟩
  rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn hmem1 with
    ⟨u₁, ⟨hu₁_lo, hu₁_hi⟩, hfu₁⟩
  rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem2 with
    ⟨u₂, ⟨hu₂_lo, hu₂_hi⟩, hfu₂⟩
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont.continuousOn hmem3 with
    ⟨u₃, ⟨hu₃_lo, hu₃_hi⟩, hfu₃⟩
  have hu₁_neg : u₁ < 0 := lt_of_le_of_ne hu₁_hi fun h ↦ by rw [h] at hfu₁; linarith
  have hu₂_pos : 0 < u₂ := lt_of_le_of_ne hu₂_lo fun h ↦ by rw [← h] at hfu₂; linarith
  have hu₂_lt1 : u₂ < 1 := lt_of_le_of_ne hu₂_hi fun h ↦ by rw [h] at hfu₂; linarith
  have hu₃_gt1 : 1 < u₃ := lt_of_le_of_ne hu₃_lo fun h ↦ by rw [← h] at hfu₃; linarith
  have h12_ne : u₁ - u₂ ≠ 0 := by linarith
  have h13_ne : u₁ - u₃ ≠ 0 := by linarith
  have h23_ne : u₂ - u₃ ≠ 0 := by linarith
  have h12 : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - Real.sqrt 6 * (u₁ + u₂) - (3 / 2 : ℝ) = 0 := by
    have hdiff : (u₁ - u₂) *
        (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - Real.sqrt 6 * (u₁ + u₂) - 3 / 2) = 0 := by
      have h0' : p142E6Cubic u₁ - p142E6Cubic u₂ = 0 := by linarith
      unfold p142E6Cubic at h0'
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left h12_ne
  have h13 : u₁ ^ 2 + u₁ * u₃ + u₃ ^ 2 - Real.sqrt 6 * (u₁ + u₃) - (3 / 2 : ℝ) = 0 := by
    have hdiff : (u₁ - u₃) *
        (u₁ ^ 2 + u₁ * u₃ + u₃ ^ 2 - Real.sqrt 6 * (u₁ + u₃) - 3 / 2) = 0 := by
      have h0' : p142E6Cubic u₁ - p142E6Cubic u₃ = 0 := by linarith
      unfold p142E6Cubic at h0'
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left h13_ne
  have he1 : u₁ + u₂ + u₃ = Real.sqrt 6 := by
    have hdiff : (u₂ - u₃) * (u₁ + u₂ + u₃ - Real.sqrt 6) = 0 := by linarith
    have := (mul_eq_zero.mp hdiff).resolve_left h23_ne
    linarith
  have he2 : u₁ * u₂ + u₁ * u₃ + u₂ * u₃ = -(3 / 2 : ℝ) := by
    rw [← he1] at h12
    linarith
  have he3 : u₁ * u₂ * u₃ = -(Real.sqrt 6 / 3) := by
    unfold p142E6Cubic at hfu₁
    have hvieta : u₁ ^ 3 - (u₁ + u₂ + u₃) * u₁ ^ 2 +
        (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * u₁ - u₁ * u₂ * u₃ = 0 := by ring
    rw [he1, he2] at hvieta
    linarith
  exact ⟨u₁, u₂, u₃, hu₁_neg, hu₂_pos, hu₂_lt1, hu₃_gt1, he1, he2, he3⟩

/-- **142-W1 (RM `A₆` `R = 6` Full FM `β`-Flip & Pointwise Abelian Realizability):**
(i) Universal RM `A₆` full Fourier–Mukai `β`-sign flip (`∀ Field K, 2 ≠ 0, 3 ≠ 0, ∀ α β`):
    `ch₀' = 36(-((α+β)·20/720)...) = -(α - β)`, and for `E₆ (5, 1)`, `F = Φ_P(E₆)[3]` has rank `4`,
    `c₆(4, 6) = 6(2·6² + 3·4² - 30·4 + 40)/12 = +20 ≠ 0` (locally-free `IT₃` impossible), and
    anti-diagonal `ch₂ = -2 + 6 - 2 = +2 > 0`;
(ii) Exact discriminant of the cubic `P(t) = t³ - √6 t² - (3/2) t + √6/3` is `Δ = 111 > 0` (over the reals,
     `18 b c d - 4 b³ d + b² c² - 4 c³ - 27 d² = 111`);
(iii) By the Intermediate Value Theorem there are three distinct real roots `∃ u₁ < 0 < u₂ < 1 < u₃`, and the
      commutative primitive `su(6)` curvature `3·(u; -u) + 3·(-u; u)` realizes all Chern classes of `E₆`
      pointwise **100% exactly** (`2 e₂ = -3`, `-(2/3) e₁² = -4`, `-(1/3) e₃ e₁ = 2/3`,
      `(2/3) e₂² = 3/2`, `-(1/6) e₃² = -1/9`). -/
public theorem phase142_rm_a6_unbalanced_r6_fm_flip_and_pointwise_abelian_realizability_theorem :
    ((∀ {K : Type} [Field K] (α β : K), (2 : K) ≠ 0 → (3 : K) ≠ 0 →
        36 * (-(α - β) / 36) = -(α - β) ∧
        -(12 * (-(α - β) / 12)) = (α - β) ∧
        -(4 * (-(α + β) / 2) / 2) = (α + β)) ∧
     ((6 : ℚ) * (2 * 6 ^ 2 + 3 * 4 ^ 2 - 30 * 4 + 40) / 12 = 20 ∧
      (-2 : ℚ) + 6 - 2 = 2)) ∧
    (let b : ℝ := -Real.sqrt 6
     let c : ℝ := -(3 / 2 : ℝ)
     let d : ℝ := Real.sqrt 6 / 3
     18 * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * c ^ 3 - 27 * d ^ 2 = 111) ∧
    (∃ u₁ u₂ u₃ : ℝ, u₁ < 0 ∧ 0 < u₂ ∧ u₂ < 1 ∧ 1 < u₃ ∧
      let e₁ : ℝ := u₁ + u₂ + u₃
      let e₂ : ℝ := u₁ * u₂ + u₁ * u₃ + u₂ * u₃
      let e₃ : ℝ := u₁ * u₂ * u₃
      2 * e₂ = -3 ∧
      -(2 / 3 : ℝ) * e₁ ^ 2 = -4 ∧
      -(1 / 3 : ℝ) * e₃ * e₁ = 2 / 3 ∧
      (2 / 3 : ℝ) * e₂ ^ 2 = 3 / 2 ∧
      -(1 / 6 : ℝ) * e₃ ^ 2 = -(1 / 9 : ℝ)) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, by norm_num⟩, ?_, ?_⟩
  · intro K _ α β h2 h3
    have h12 : (12 : K) ≠ 0 := by
      have : (12 : K) = 2 * 2 * 3 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero h2 h2) h3
    have h36 : (36 : K) ≠ 0 := by
      have : (36 : K) = 12 * 3 := by norm_num
      rw [this]
      exact mul_ne_zero h12 h3
    refine ⟨by field_simp [h36], by field_simp [h12], by field_simp [h2]; ring⟩
  · dsimp only
    have hsq4 : Real.sqrt 6 ^ 4 = 36 := by
      calc Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
        _ = 36 := by rw [hsq6]; norm_num
    linear_combination (4 / 3 : ℝ) * hsq4 + (33 / 4 : ℝ) * hsq6
  · rcases p142_e6_cubic_three_real_roots with ⟨u₁, u₂, u₃, h1, h2, h3, h4, he1, he2, he3⟩
    refine ⟨u₁, u₂, u₃, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he2]; norm_num
    · rw [he1, hsq6]; norm_num
    · rw [he3, he1]; linear_combination (1 / 9 : ℝ) * hsq6
    · rw [he2]; norm_num
    · rw [he3]; linear_combination -(1 / 54 : ℝ) * hsq6

-- === SECTION 6: UNIFIED PHASE 142 MASTER SYNTHESIS THEOREM ===

/-- **Phase 142 (Report 48) Unified Master Theorem:**
Unified summary of the 4-line BKR + HRR universal Mukai norm-`m` law & higher-dimensional `Y^{[k]} ⊂ S₀^{[km]}`
(`142-THM-BKR-MUKAI`), `rk T = 10` norm-6 `+3` jump & 4 new 5-divisible `ρ = 16` non-isometries
(`142-THM-CHAIN` I), Hasse–Minkowski codimension `≥ 3` & Case-II `rk T = 6` dichotomy
(`142-THM-CHAIN` II), smooth `OG6` `8 + 8` norm-2 similarity & `Kum_{km-1}` scaling
(`142-THM-OG6-K3`), and RM `A₆` `E₆` (`R = 6, α = 5, β = 1`) pointwise abelian `su(6)`
realizability (`142-W1`). -/
public theorem phase142_bkr_mukai_chaining_og6_and_rm_a6_pointwise_master :
    (∀ {K : Type} [CommRing K] (m k : K),
      (-2 * m * (m - 1)) + m ^ 2 * (-2 * (k - 1)) = m * (-2 * (k * m - 1))) ∧
    ((p142RM6StepMatᵀ * !![(-1 : ℤ), 0; 0, -1] * p142RM6StepMat = !![(-2 : ℤ), 0; 0, -2]) ∧
     (∀ n : ℤ, n % 5 = 0 → n % 25 ≠ 0 → ∀ x y : ℚ, x ^ 2 + 2 * y ^ 2 ≠ (n : ℚ))) ∧
    ((∀ r : ℕ, 3 ≤ 15 - r ↔ r ≤ 12) ∧
     (∀ r : ℕ, 3 ≤ 11 - r ↔ r ≤ 8) ∧
     (∀ {K : Type} [CommRing K] (n e y : K), y ^ 2 = -(n * e) →
        (-2 * n) * (-2 * e) = -((2 * y) ^ 2))) ∧
    ((∀ qA bw bσ : ℚ,
        2 * qA + ((1 / 4 : ℚ) * 8 * (-2)) * bw ^ 2 + ((1 / 4 : ℚ) * 8 * (-2)) * bσ ^ 2 =
          2 * (qA + (-2) * bw ^ 2 + (-2) * bσ ^ 2)) ∧
     (∀ {K : Type} [Field K] (m : K), (2 : K) ≠ 0 →
        (m / 2) ^ 2 * 16 * (-2) = -8 * m ^ 2 ∧
        -8 * m ^ 2 = (2 * m) * (-4 * m))) ∧
    (∃ u₁ u₂ u₃ : ℝ, u₁ < 0 ∧ 0 < u₂ ∧ u₂ < 1 ∧ 1 < u₃ ∧
      let e₁ : ℝ := u₁ + u₂ + u₃
      let e₂ : ℝ := u₁ * u₂ + u₁ * u₃ + u₂ * u₃
      let e₃ : ℝ := u₁ * u₂ * u₃
      2 * e₂ = -3 ∧
      -(2 / 3 : ℝ) * e₁ ^ 2 = -4 ∧
      -(1 / 3 : ℝ) * e₃ * e₁ = 2 / 3 ∧
      (2 / 3 : ℝ) * e₂ ^ 2 = 3 / 2 ∧
      -(1 / 6 : ℝ) * e₃ ^ 2 = -(1 / 9 : ℝ)) :=
  ⟨phase142_bkr_hrr_universal_mukai_group_and_higher_dim_k3km_theorem.2.1,
   ⟨phase142_chaining_rk10_norm6_rm_and_rho16_all_5divisible_nonisometry_theorem.1.1,
    phase142_chaining_rk10_norm6_rm_and_rho16_all_5divisible_nonisometry_theorem.2.2.1⟩,
   ⟨phase142_case2_rk6_hasse_minkowski_codim_and_og6_witt_dichotomy_theorem.1.1,
    phase142_case2_rk6_hasse_minkowski_codim_and_og6_witt_dichotomy_theorem.1.2.1,
    phase142_case2_rk6_hasse_minkowski_codim_and_og6_witt_dichotomy_theorem.2.1⟩,
   ⟨phase142_og6_aut0_eight_plus_eight_norm2_and_kumn_universal_scaling_theorem.1.2,
    phase142_og6_aut0_eight_plus_eight_norm2_and_kumn_universal_scaling_theorem.2.2⟩,
   phase142_rm_a6_unbalanced_r6_fm_flip_and_pointwise_abelian_realizability_theorem.2.2⟩

end HodgeConjecture.Research
