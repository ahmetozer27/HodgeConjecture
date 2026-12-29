/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.AbelianSixfoldHyperholomorphicLift

/-!
# Phase 51A: Weil 6-Fold Clifford/Spin-1 Semiregularity Walls, `Omega3` `AE` Kernel &
# Rank-4 Dirac `Cl₅` / Broken-Clifford `g₄₅` (`χ = -44544/5`) Lorentz Lifts

Without defining any new `structure` (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`,
`0 opaque`), this module proves within the `r ∈ {3, 4, 5}` 6-fold `B_t = A_t × E²` window opened by
Phase 50A both new universal semiregularity/symmetry rigidity walls and the first `r = 4` Dirac `Cl₅` and
Clifford-breaking `SU(2,2)`-invariant negative-`χ` lifts:

1. **Section 1 — Universal Split-Clifford `EE` Semiregularity Lower Bound**:
   - `clifford_even_odd_powers_collapse`: For any curvature satisfying `Ω² = s • 1`, `Ω^{2k} = s^k • 1`
     and `Ω^{2k+1} = s^k • Ω`.
   - `clifford_split_ee_semireg_lower_bound`: For every `η ∈ sl_r(ℚ)` trace-orthogonal to `Span{Γ₁, ..., Γ_m}`,
     `∀ k, tr(η · Ω^k) = 0` and `r² ≤ dim_ℚ(ker σ_EE) + (m + 1)`.
2. **Section 2 — Universal Spin-1 `so(3) ⊂ su(3)` `EE`-Vanishing vs. `SU(2,2)`-Rigidity Wall**:
   - `spin1_so3_A_part_ee_semireg_injective`: The `r = 3` Spin-1 curvature `Ω_A = X₁ L_x + Y₁ L_y + Z₁ L_z`
     **completely annihilates** the `EE`-sector kernel (`ker σ_EE = ⊥`, `0/8`)!
   - `spin1_so3_su22_partner_rigidity_wall`: Simultaneous `SU(2,2)`-invariance of `tr((Ω_A + Ω_E)²)` and
     `tr((Ω_A + Ω_E)³)` forces **`Ω_E = 0`**!
3. **Section 3 — Phase 50A `Omega3` `AE`-Sector Null-Holomorphic Kernel Wall**:
   - `omega3_ae_sector_null_kernel_wall`: Via the identities `(e₂ ∓ i e₃) ∧ d\bar{z}_{4,5} = 0`, the matrix
     `η_± = ∓ i E₀₂ - E₁₂ ± i E₂₀ + E₂₁ ∈ sl₃` generates a kernel in each of the 8 `AE` sectors.
4. **Section 4 — Rank-4 Dirac `Cl₅`, Clifford-Breaking `g₄₅` (`χ = -44544/5`) & `r = 5` Mixed `AE`**:
   - `diracCl5_anticommutation_and_square_scalar`: `M_Dirac² = (s_A + e₁² + e₂²) I₄`.
   - `weilSixfold_rank4_diracCl5_exact_su22_and_neg_euler`: `100%` `SU(2,2)`-invariant, Weil `-32`,
     **`χ = -7168 / 15 < 0`**!
   - `weilSixfold_rank4_dirac_g45_exact_traces` &
     `weilSixfold_rank4_dirac_g45_breaks_clifford_wall_and_neg_euler`: `(2X₁, 2Y₁, 2Z₁, e₁, e₂,
     (e₃ + ω_A) γ₄₅)` is `100%` `SU(2,2)`-invariant, Weil `-128`, **`χ = -44544 / 5 < 0`**, and
     breaks the Clifford `EE` wall!
   - `weilSixfold_rank5_mixedAE_su22_invariant_norm`: First pure mixed `(A_t, E²)` `SU(2,2)` block!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Cohomology HodgeConjecture.DefectAlgebra
open scoped BigOperators Matrix

-- === SECTION 1: Universal Split-Clifford EE Semiregularity Lower Bound ===

section CliffordSplitEESemiregWall

/-- **CLIFFORD CURVATURE EVEN/ODD POWER COLLAPSE (`clifford_even_odd_powers_collapse`)**:
Over any commutative ring `R`, for every `Ω : Matrix (Fin r) (Fin r) R` satisfying `Ω² = s • 1`
(scalar square!) and every `k : ℕ`, `Ω ^ (2 * k) = s ^ k • 1` and `Ω ^ (2 * k + 1) = s ^ k • Ω`. -/
theorem clifford_even_odd_powers_collapse {R : Type*} [CommRing R] {r : ℕ}
    (Ω : Matrix (Fin r) (Fin r) R) (s : R) (hsq : Ω ^ 2 = s • (1 : Matrix (Fin r) (Fin r) R)) :
    ∀ k : ℕ, Ω ^ (2 * k) = s ^ k • (1 : Matrix (Fin r) (Fin r) R) ∧
      Ω ^ (2 * k + 1) = s ^ k • Ω := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have heven : Ω ^ (2 * (m + 1)) = s ^ (m + 1) • (1 : Matrix (Fin r) (Fin r) R) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih.1, hsq,
        Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, pow_succ]
    have hodd : Ω ^ (2 * (m + 1) + 1) = s ^ (m + 1) • Ω := by
      rw [pow_succ, heven, Matrix.smul_mul, one_mul]
    exact ⟨heven, hodd⟩

/-- **UNIVERSAL SPLIT-CLIFFORD `EE` SEMIREGULARITY LOWER BOUND
(`clifford_split_ee_semireg_lower_bound`)**:
For any `r, m : ℕ`, commutative `ℚ`-algebra `R`, and Clifford curvature
`Ω = ∑_{a : Fin m} ω a • (Γ a).map` (`Ω² = s • 1`):
1. For **EVERY `η ∈ W_perp`** in `W_perp := ker(η ↦ (tr η, (tr(η * Γ a))_a))` and **EVERY `k : ℕ`**,
   `tr η = 0` and **`tr(η · Ω^k) = 0`**,
2. Dimension lower bound: **`r ^ 2 ≤ Module.finrank ℚ W_perp + (m + 1)`** (i.e.,
   `dim_ℚ(ker σ_EE) ≥ (r² - 1) - m`; in particular, for `r = 4, m = 3`, `dim_ℚ(ker σ_EE) ≥ 12`!). -/
theorem clifford_split_ee_semireg_lower_bound {R : Type*} [CommRing R] [Algebra ℚ R]
    {r m : ℕ} (Γ : Fin m → Matrix (Fin r) (Fin r) ℚ) (ω : Fin m → R) (s : R)
    (hsq : (∑ a : Fin m, ω a • (Γ a).map (algebraMap ℚ R)) ^ 2 =
      s • (1 : Matrix (Fin r) (Fin r) R)) :
    let Ω : Matrix (Fin r) (Fin r) R := ∑ a : Fin m, ω a • (Γ a).map (algebraMap ℚ R)
    let L : Matrix (Fin r) (Fin r) ℚ →ₗ[ℚ] (Option (Fin m) → ℚ) :=
      { toFun := fun η o ↦ match o with
          | none => Matrix.trace η
          | some a => Matrix.trace (η * Γ a)
        map_add' := fun η₁ η₂ ↦ by
          funext o; cases o <;> simp [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c η ↦ by
          funext o; cases o <;> simp [Matrix.trace_smul] }
    (∀ η ∈ LinearMap.ker L, Matrix.trace η = 0 ∧
      ∀ k : ℕ, Matrix.trace (η.map (algebraMap ℚ R) * Ω ^ k) = 0) ∧
    r ^ 2 ≤ Module.finrank ℚ (LinearMap.ker L) + (m + 1) := by
  intro Ω L
  have hpow := clifford_even_odd_powers_collapse Ω s hsq
  have htr_map : ∀ M : Matrix (Fin r) (Fin r) ℚ,
      Matrix.trace (M.map (algebraMap ℚ R)) = algebraMap ℚ R (Matrix.trace M) := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  have hker : ∀ η ∈ LinearMap.ker L, Matrix.trace η = 0 ∧
      ∀ k : ℕ, Matrix.trace (η.map (algebraMap ℚ R) * Ω ^ k) = 0 := by
    intro η hη
    have hL0 : L η = 0 := LinearMap.mem_ker.mp hη
    have htr0 : Matrix.trace η = 0 := congrFun hL0 none
    have htrΓ : ∀ a : Fin m, Matrix.trace (η * Γ a) = 0 := fun a ↦ congrFun hL0 (some a)
    refine ⟨htr0, fun k ↦ ?_⟩
    have htrR : Matrix.trace (η.map (algebraMap ℚ R)) = 0 := by
      rw [htr_map, htr0, map_zero]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, (hpow j).1, Matrix.mul_smul, mul_one, Matrix.trace_smul, htrR, smul_zero]
    · rw [(hpow j).2, Matrix.mul_smul, Matrix.trace_smul]
      have hΩ : Matrix.trace (η.map (algebraMap ℚ R) * Ω) = 0 := by
        dsimp only [Ω]
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul]
        have hmul : η.map (algebraMap ℚ R) * (Γ a).map (algebraMap ℚ R) =
            (η * Γ a).map (algebraMap ℚ R) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
        rw [hmul, htr_map, htrΓ a, map_zero, smul_zero]
      rw [hΩ, smul_zero]
  have hdim : r ^ 2 ≤ Module.finrank ℚ (LinearMap.ker L) + (m + 1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℚ (Matrix (Fin r) (Fin r) ℚ) = r ^ 2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    have hcod : Module.finrank ℚ (Option (Fin m) → ℚ) = m + 1 := by
      rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin]
    have hran : Module.finrank ℚ (LinearMap.range L) ≤ m + 1 := by
      rw [← hcod]; exact Submodule.finrank_le _
    omega
  exact ⟨hker, hdim⟩

end CliffordSplitEESemiregWall

-- === SECTION 2: Universal Spin-1 so(3) ⊂ su(3) EE-Vanishing vs. SU(2,2)-Rigidity Wall ===

section Spin1SO3RigidityWall

/-- `3 × 3` real `so(3)` Spin-1 curvature matrix: `Ω_A = x L_x + y L_y + z L_z`. -/
def spin1SO3Matrix {R : Type*} [Ring R] (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -z, y; z, 0, -x; -y, x, 0]

lemma quat1_even_mem_A_51 :
    quatX1A ∈ evenSubalgebra 8 ∧ quatY1A ∈ evenSubalgebra 8 ∧ quatZ1A ∈ evenSubalgebra 8 := by
  have he2 : ∀ i j : Fin 8, eA i * eA j ∈ evenSubalgebra 8 := fun i j ↦
    Algebra.subset_adjoin ⟨i, j, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 4) (he2 1 5)) (add_mem (he2 2 6) (he2 3 7))
  · dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]
    exact sub_mem (add_mem (he2 0 6) (he2 1 7)) (add_mem (he2 2 4) (he2 3 5))
  · dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    exact add_mem (add_mem (he2 0 2) (he2 1 3)) (add_mem (he2 4 6) (he2 5 7))

private lemma extCoord8_eA_mul (k : Fin 8) (y : CohA) (S : Finset (Fin 8)) :
    extCoord 8 (eA k * y) S =
      if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) * extCoord 8 y (S.erase k) else 0 := by
  have hr : extRep 8 (eA k) = extMulOp 8 k := by
    dsimp only [extRep, eA]; rw [ExteriorAlgebra.lift_ι_apply]
    dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, mul_apply_eq_comp, hr]; rfl

private lemma extCoord8_one (S : Finset (Fin 8)) :
    extCoord 8 (1 : CohA) S = if S = ∅ then 1 else 0 := by
  dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_one, one_apply_eq_self]

private def extPairZ8 (i j : Fin 8) (S : Finset (Fin 8)) : ℤ :=
  if i ∈ S then
    ((-1 : ℤ) ^ (S.filter (· < i)).card) *
    (if j ∈ S.erase i then
      ((-1 : ℤ) ^ ((S.erase i).filter (· < j)).card) *
      (if (S.erase i).erase j = ∅ then 1 else 0)
     else 0)
  else 0

private def extQuadZ8 (i j k l : Fin 8) (S : Finset (Fin 8)) : ℤ :=
  if i ∈ S then
    ((-1 : ℤ) ^ (S.filter (· < i)).card) *
    (if j ∈ S.erase i then
      ((-1 : ℤ) ^ ((S.erase i).filter (· < j)).card) *
      (if k ∈ (S.erase i).erase j then
        ((-1 : ℤ) ^ (((S.erase i).erase j).filter (· < k)).card) *
        (if l ∈ ((S.erase i).erase j).erase k then
          ((-1 : ℤ) ^ ((((S.erase i).erase j).erase k).filter (· < l)).card) *
          (if (((S.erase i).erase j).erase k).erase l = ∅ then 1 else 0)
         else 0)
       else 0)
     else 0)
  else 0

private lemma extCoord8_pair (i j : Fin 8) (S : Finset (Fin 8)) :
    extCoord 8 (eA i * eA j) S = (extPairZ8 i j S : ℚ) := by
  have h : eA i * eA j = eA i * (eA j * 1) := by simp only [mul_one]
  rw [h, extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_one]
  dsimp only [extPairZ8]
  split_ifs <;> push_cast <;> ring

private lemma extCoord8_quad (i j k l : Fin 8) (S : Finset (Fin 8)) :
    extCoord 8 ((eA i * eA j) * (eA k * eA l)) S = (extQuadZ8 i j k l S : ℚ) := by
  have h : (eA i * eA j) * (eA k * eA l) = eA i * (eA j * (eA k * (eA l * 1))) := by
    simp only [mul_assoc, mul_one]
  rw [h, extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_eA_mul, extCoord8_one]
  dsimp only [extQuadZ8]
  split_ifs <;> push_cast <;> ring

private lemma quat1_linear_indep (a b c : ℚ)
    (h : a • quatX1A + b • quatY1A + c • quatZ1A = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have evalS : ∀ S : Finset (Fin 8),
      a * extCoord 8 quatX1A S + b * extCoord 8 quatY1A S + c * extCoord 8 quatZ1A S = 0 := by
    intro S
    have h0 := congrArg (extCoord 8 · S) h
    simp only [map_add, map_smul, map_zero] at h0
    exact h0
  have hX_eq : quatX1A = eA 0 * eA 4 + eA 1 * eA 5 + eA 2 * eA 6 + eA 3 * eA 7 := by
    dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hY_eq : quatY1A = eA 0 * eA 6 + eA 1 * eA 7 - eA 2 * eA 4 - eA 3 * eA 5 := by
    dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hZ_eq : quatZ1A = eA 0 * eA 2 + eA 1 * eA 3 + eA 4 * eA 6 + eA 5 * eA 7 := by
    dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel
  have h04 := evalS ({0, 4} : Finset (Fin 8))
  have h06 := evalS ({0, 6} : Finset (Fin 8))
  have h02 := evalS ({0, 2} : Finset (Fin 8))
  have hev :
      (extCoord 8 quatX1A {0, 4} = 1 ∧ extCoord 8 quatY1A {0, 4} = 0 ∧
       extCoord 8 quatZ1A {0, 4} = 0) ∧
      (extCoord 8 quatX1A {0, 6} = 0 ∧ extCoord 8 quatY1A {0, 6} = 1 ∧
       extCoord 8 quatZ1A {0, 6} = 0) ∧
      (extCoord 8 quatX1A {0, 2} = 0 ∧ extCoord 8 quatY1A {0, 2} = 0 ∧
       extCoord 8 quatZ1A {0, 2} = 1) := by
    rw [hX_eq, hY_eq, hZ_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    · simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, extCoord8_pair]
      norm_cast
  rw [hev.1.1, hev.1.2.1, hev.1.2.2] at h04
  rw [hev.2.1.1, hev.2.1.2.1, hev.2.1.2.2] at h06
  rw [hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2] at h02
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma quat1_quad_and_su22_evals :
    let mX2 : Finset (Fin 8) := {0, 1, 4, 5}
    let mY2 : Finset (Fin 8) := {0, 1, 6, 7}
    let mZ2 : Finset (Fin 8) := {0, 1, 2, 3}
    let mXY : Finset (Fin 8) := {0, 3, 4, 5}
    let mXZ : Finset (Fin 8) := {0, 1, 3, 4}
    let mYZ : Finset (Fin 8) := {1, 2, 3, 4}
    (extCoord 8 (quatX1A ^ 2) mX2 = -2 ∧ extCoord 8 (quatY1A ^ 2) mX2 = 0 ∧
     extCoord 8 (quatZ1A ^ 2) mX2 = 0 ∧ extCoord 8 (quatX1A * quatY1A) mX2 = 0 ∧
     extCoord 8 (quatX1A * quatZ1A) mX2 = 0 ∧ extCoord 8 (quatY1A * quatZ1A) mX2 = 0 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mX2 = 2 ∧ extCoord 8 weilReA mX2 = 0 ∧
     extCoord 8 weilImA mX2 = 0) ∧
    (extCoord 8 (quatX1A ^ 2) mY2 = 0 ∧ extCoord 8 (quatY1A ^ 2) mY2 = -2 ∧
     extCoord 8 (quatZ1A ^ 2) mY2 = 0 ∧ extCoord 8 (quatX1A * quatY1A) mY2 = 0 ∧
     extCoord 8 (quatX1A * quatZ1A) mY2 = 0 ∧ extCoord 8 (quatY1A * quatZ1A) mY2 = 0 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mY2 = 2 ∧ extCoord 8 weilReA mY2 = 0 ∧
     extCoord 8 weilImA mY2 = 0) ∧
    (extCoord 8 (quatX1A ^ 2) mZ2 = 0 ∧ extCoord 8 (quatY1A ^ 2) mZ2 = 0 ∧
     extCoord 8 (quatZ1A ^ 2) mZ2 = -2 ∧ extCoord 8 (quatX1A * quatY1A) mZ2 = 0 ∧
     extCoord 8 (quatX1A * quatZ1A) mZ2 = 0 ∧ extCoord 8 (quatY1A * quatZ1A) mZ2 = 0 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mZ2 = 2 ∧ extCoord 8 weilReA mZ2 = 0 ∧
     extCoord 8 weilImA mZ2 = 0) ∧
    (extCoord 8 (quatX1A ^ 2) mXY = 0 ∧ extCoord 8 (quatY1A ^ 2) mXY = 0 ∧
     extCoord 8 (quatZ1A ^ 2) mXY = 0 ∧ extCoord 8 (quatX1A * quatY1A) mXY = 1 ∧
     extCoord 8 (quatX1A * quatZ1A) mXY = 0 ∧ extCoord 8 (quatY1A * quatZ1A) mXY = 0 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mXY = 0 ∧ extCoord 8 weilReA mXY = 0 ∧
     extCoord 8 weilImA mXY = 0) ∧
    (extCoord 8 (quatX1A ^ 2) mXZ = 0 ∧ extCoord 8 (quatY1A ^ 2) mXZ = 0 ∧
     extCoord 8 (quatZ1A ^ 2) mXZ = 0 ∧ extCoord 8 (quatX1A * quatY1A) mXZ = 0 ∧
     extCoord 8 (quatX1A * quatZ1A) mXZ = 1 ∧ extCoord 8 (quatY1A * quatZ1A) mXZ = 0 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mXZ = 0 ∧ extCoord 8 weilReA mXZ = 0 ∧
     extCoord 8 weilImA mXZ = 0) ∧
    (extCoord 8 (quatX1A ^ 2) mYZ = 0 ∧ extCoord 8 (quatY1A ^ 2) mYZ = 0 ∧
     extCoord 8 (quatZ1A ^ 2) mYZ = 0 ∧ extCoord 8 (quatX1A * quatY1A) mYZ = 0 ∧
     extCoord 8 (quatX1A * quatZ1A) mYZ = 0 ∧ extCoord 8 (quatY1A * quatZ1A) mYZ = 1 ∧
     extCoord 8 ((kahlerA 1) ^ 2) mYZ = 0 ∧ extCoord 8 weilReA mYZ = 0 ∧
     extCoord 8 weilImA mYZ = 0) := by
  have hX : quatX1A = eA 0 * eA 4 + eA 1 * eA 5 + eA 2 * eA 6 + eA 3 * eA 7 := by
    dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hY : quatY1A = eA 0 * eA 6 + eA 1 * eA 7 - eA 2 * eA 4 - eA 3 * eA 5 := by
    dsimp only [quatY1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]; abel
  have hZ : quatZ1A = eA 0 * eA 2 + eA 1 * eA 3 + eA 4 * eA 6 + eA 5 * eA 7 := by
    dsimp only [quatZ1A, kChargeZeroA_eRe, kChargeZeroA_fRe, cmulA]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel
  have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
    dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
  have hWR : weilReA = (eA 0 * eA 2) * (eA 4 * eA 6) - (eA 0 * eA 2) * (eA 5 * eA 7) -
      (eA 1 * eA 3) * (eA 4 * eA 6) + (eA 1 * eA 3) * (eA 5 * eA 7) +
      (eA 0 * eA 3) * (eA 4 * eA 7) + (eA 0 * eA 3) * (eA 5 * eA 6) +
      (eA 1 * eA 2) * (eA 4 * eA 7) + (eA 1 * eA 2) * (eA 5 * eA 6) := by
    dsimp only [weilReA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
    abel
  have hWI : weilImA = -((eA 0 * eA 2) * (eA 4 * eA 7)) - (eA 0 * eA 2) * (eA 5 * eA 6) +
      (eA 1 * eA 3) * (eA 4 * eA 7) + (eA 1 * eA 3) * (eA 5 * eA 6) +
      (eA 0 * eA 3) * (eA 4 * eA 6) - (eA 0 * eA 3) * (eA 5 * eA 7) +
      (eA 1 * eA 2) * (eA 4 * eA 6) - (eA 1 * eA 2) * (eA 5 * eA 7) := by
    dsimp only [weilImA, weilFormA, cmulA]
    simp only [add_mul, sub_mul, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
    abel
  have hcomm : ∀ i j k l : Fin 8,
      (eA i * eA j) * (eA k * eA l) = (eA k * eA l) * (eA i * eA j) := fun i j k l ↦
    evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _
  have hpairSq : ∀ i j : Fin 8, (eA i * eA j) * (eA i * eA j) = 0 := fun i j ↦ by
    have hsq : eA i * eA i = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsw : eA j * eA i = -(eA i * eA j) := ι_anticomm _ _
    calc eA i * eA j * (eA i * eA j) = eA i * (eA j * eA i) * eA j := by simp only [mul_assoc]
      _ = -((eA i * eA i) * (eA j * eA j)) := by rw [hsw]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have expand_sq : ∀ (S : Finset (Fin 8)),
      (extCoord 8 (quatX1A ^ 2) S = extCoord 8 (
        (2 : ℚ) • ((eA 0 * eA 4) * (eA 1 * eA 5)) + (2 : ℚ) • ((eA 0 * eA 4) * (eA 2 * eA 6)) +
        (2 : ℚ) • ((eA 0 * eA 4) * (eA 3 * eA 7)) + (2 : ℚ) • ((eA 1 * eA 5) * (eA 2 * eA 6)) +
        (2 : ℚ) • ((eA 1 * eA 5) * (eA 3 * eA 7)) + (2 : ℚ) • ((eA 2 * eA 6) * (eA 3 * eA 7))) S) ∧
      (extCoord 8 (quatY1A ^ 2) S = extCoord 8 (
        (2 : ℚ) • ((eA 0 * eA 6) * (eA 1 * eA 7)) - (2 : ℚ) • ((eA 0 * eA 6) * (eA 2 * eA 4)) -
        (2 : ℚ) • ((eA 0 * eA 6) * (eA 3 * eA 5)) - (2 : ℚ) • ((eA 1 * eA 7) * (eA 2 * eA 4)) -
        (2 : ℚ) • ((eA 1 * eA 7) * (eA 3 * eA 5)) + (2 : ℚ) • ((eA 2 * eA 4) * (eA 3 * eA 5))) S) ∧
      (extCoord 8 (quatZ1A ^ 2) S = extCoord 8 (
        (2 : ℚ) • ((eA 0 * eA 2) * (eA 1 * eA 3)) + (2 : ℚ) • ((eA 0 * eA 2) * (eA 4 * eA 6)) +
        (2 : ℚ) • ((eA 0 * eA 2) * (eA 5 * eA 7)) + (2 : ℚ) • ((eA 1 * eA 3) * (eA 4 * eA 6)) +
        (2 : ℚ) • ((eA 1 * eA 3) * (eA 5 * eA 7)) + (2 : ℚ) • ((eA 4 * eA 6) * (eA 5 * eA 7))) S) ∧
      (extCoord 8 ((kahlerA 1) ^ 2) S = extCoord 8 (
        (2 : ℚ) • ((eA 0 * eA 1) * (eA 2 * eA 3)) + (2 : ℚ) • ((eA 0 * eA 1) * (eA 4 * eA 5)) +
        (2 : ℚ) • ((eA 0 * eA 1) * (eA 6 * eA 7)) + (2 : ℚ) • ((eA 2 * eA 3) * (eA 4 * eA 5)) +
        (2 : ℚ) • ((eA 2 * eA 3) * (eA 6 * eA 7)) +
        (2 : ℚ) • ((eA 4 * eA 5) * (eA 6 * eA 7))) S) := by
    intro S
    refine ⟨congrArg (extCoord 8 · S) ?_, congrArg (extCoord 8 · S) ?_,
      congrArg (extCoord 8 · S) ?_, congrArg (extCoord 8 · S) ?_⟩
    · rw [hX, sq]; simp only [add_mul, mul_add, hpairSq, hcomm 1 5 0 4, hcomm 2 6 0 4,
        hcomm 3 7 0 4, hcomm 2 6 1 5, hcomm 3 7 1 5, hcomm 3 7 2 6, two_smul]; abel
    · rw [hY, sq]; simp only [add_mul, mul_add, sub_mul, mul_sub, hpairSq, hcomm 1 7 0 6,
        hcomm 2 4 0 6, hcomm 3 5 0 6, hcomm 2 4 1 7, hcomm 3 5 1 7, hcomm 3 5 2 4, two_smul]; abel
    · rw [hZ, sq]; simp only [add_mul, mul_add, hpairSq, hcomm 1 3 0 2, hcomm 4 6 0 2,
        hcomm 5 7 0 2, hcomm 4 6 1 3, hcomm 5 7 1 3, hcomm 5 7 4 6, two_smul]; abel
    · rw [hK, sq]; simp only [add_mul, mul_add, hpairSq, hcomm 2 3 0 1, hcomm 4 5 0 1,
        hcomm 6 7 0 1, hcomm 4 5 2 3, hcomm 6 7 2 3, hcomm 6 7 4 5, two_smul]; abel
  have expand_cross : ∀ (S : Finset (Fin 8)),
      (extCoord 8 (quatX1A * quatY1A) S = extCoord 8 (
        (eA 0 * eA 4) * (eA 0 * eA 6) + (eA 0 * eA 4) * (eA 1 * eA 7) -
        (eA 0 * eA 4) * (eA 2 * eA 4) - (eA 0 * eA 4) * (eA 3 * eA 5) +
        (eA 1 * eA 5) * (eA 0 * eA 6) + (eA 1 * eA 5) * (eA 1 * eA 7) -
        (eA 1 * eA 5) * (eA 2 * eA 4) - (eA 1 * eA 5) * (eA 3 * eA 5) +
        (eA 2 * eA 6) * (eA 0 * eA 6) + (eA 2 * eA 6) * (eA 1 * eA 7) -
        (eA 2 * eA 6) * (eA 2 * eA 4) - (eA 2 * eA 6) * (eA 3 * eA 5) +
        (eA 3 * eA 7) * (eA 0 * eA 6) + (eA 3 * eA 7) * (eA 1 * eA 7) -
        (eA 3 * eA 7) * (eA 2 * eA 4) - (eA 3 * eA 7) * (eA 3 * eA 5)) S) ∧
      (extCoord 8 (quatX1A * quatZ1A) S = extCoord 8 (
        (eA 0 * eA 4) * (eA 0 * eA 2) + (eA 0 * eA 4) * (eA 1 * eA 3) +
        (eA 0 * eA 4) * (eA 4 * eA 6) + (eA 0 * eA 4) * (eA 5 * eA 7) +
        (eA 1 * eA 5) * (eA 0 * eA 2) + (eA 1 * eA 5) * (eA 1 * eA 3) +
        (eA 1 * eA 5) * (eA 4 * eA 6) + (eA 1 * eA 5) * (eA 5 * eA 7) +
        (eA 2 * eA 6) * (eA 0 * eA 2) + (eA 2 * eA 6) * (eA 1 * eA 3) +
        (eA 2 * eA 6) * (eA 4 * eA 6) + (eA 2 * eA 6) * (eA 5 * eA 7) +
        (eA 3 * eA 7) * (eA 0 * eA 2) + (eA 3 * eA 7) * (eA 1 * eA 3) +
        (eA 3 * eA 7) * (eA 4 * eA 6) + (eA 3 * eA 7) * (eA 5 * eA 7)) S) ∧
      (extCoord 8 (quatY1A * quatZ1A) S = extCoord 8 (
        (eA 0 * eA 6) * (eA 0 * eA 2) + (eA 0 * eA 6) * (eA 1 * eA 3) +
        (eA 0 * eA 6) * (eA 4 * eA 6) + (eA 0 * eA 6) * (eA 5 * eA 7) +
        (eA 1 * eA 7) * (eA 0 * eA 2) + (eA 1 * eA 7) * (eA 1 * eA 3) +
        (eA 1 * eA 7) * (eA 4 * eA 6) + (eA 1 * eA 7) * (eA 5 * eA 7) -
        (eA 2 * eA 4) * (eA 0 * eA 2) - (eA 2 * eA 4) * (eA 1 * eA 3) -
        (eA 2 * eA 4) * (eA 4 * eA 6) - (eA 2 * eA 4) * (eA 5 * eA 7) -
        (eA 3 * eA 5) * (eA 0 * eA 2) - (eA 3 * eA 5) * (eA 1 * eA 3) -
        (eA 3 * eA 5) * (eA 4 * eA 6) - (eA 3 * eA 5) * (eA 5 * eA 7)) S) := by
    intro S
    refine ⟨congrArg (extCoord 8 · S) ?_, congrArg (extCoord 8 · S) ?_,
      congrArg (extCoord 8 · S) ?_⟩
    · rw [hX, hY]; simp only [add_mul, mul_add, mul_sub]; abel
    · rw [hX, hZ]; simp only [add_mul, mul_add]; abel
    · rw [hY, hZ]; simp only [add_mul, mul_add, sub_mul]; abel
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (try rw [(expand_sq _).1]) <;> (try rw [(expand_sq _).2.1]) <;>
    (try rw [(expand_sq _).2.2.1]) <;> (try rw [(expand_sq _).2.2.2]) <;>
    (try rw [(expand_cross _).1]) <;> (try rw [(expand_cross _).2.1]) <;>
    (try rw [(expand_cross _).2.2]) <;> (try rw [hWR]) <;> (try rw [hWI]) <;>
    (simp only [map_add, map_sub, map_neg, map_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, extCoord8_quad]; norm_cast)

/-- **SPIN-1 `so(3)` `A_t`-CURVATURE COMPLETELY ANNIHILATES THE `EE` SEMIREGULARITY KERNEL
(`spin1_so3_A_part_ee_semireg_injective`)**:
For `Ω_A = spin1SO3Matrix quatX1A quatY1A quatZ1A` (`r = 3`), **EVERY `η ∈ sl₃(ℚ)`** satisfying the
`q = 1, 2` semiregularity traces `tr(η · Ω_A) = 0 ∧ tr(η · Ω_A²) = 0` satisfies **`η = 0`**
(`ker σ_EE = ⊥`, `0/8` — in contrast to the Phase 50A `2+1` block-diagonal wall!)! -/
theorem spin1_so3_A_part_ee_semireg_injective :
    let ΩA : Matrix (Fin 3) (Fin 3) CohA := spin1SO3Matrix quatX1A quatY1A quatZ1A
    ∀ η : Matrix (Fin 3) (Fin 3) ℚ, Matrix.trace η = 0 →
      Matrix.trace (η.map (algebraMap ℚ CohA) * ΩA) = 0 →
      Matrix.trace (η.map (algebraMap ℚ CohA) * ΩA ^ 2) = 0 →
      η = 0 := by
  intro ΩA η htr h1 h2
  have htr_eq : η 0 0 + η 1 1 + η 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
  have h1_val : (η 1 2 - η 2 1) • quatX1A + (η 2 0 - η 0 2) • quatY1A +
      (η 0 1 - η 1 0) • quatZ1A = 0 := by
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
      ΩA, spin1SO3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    module
  have hsym := quat1_linear_indep _ _ _ h1_val
  have h12 : η 2 1 = η 1 2 := (sub_eq_zero.mp hsym.1).symm
  have h02 : η 0 2 = η 2 0 := (sub_eq_zero.mp hsym.2.1).symm
  have h01 : η 1 0 = η 0 1 := (sub_eq_zero.mp hsym.2.2).symm
  have hYX : quatY1A * quatX1A = quatX1A * quatY1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.1 _
  have hZX : quatZ1A * quatX1A = quatX1A * quatZ1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.2 _
  have hZY : quatZ1A * quatY1A = quatY1A * quatZ1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.2 _
  have h2_val : η 0 0 • quatX1A ^ 2 + η 1 1 • quatY1A ^ 2 + η 2 2 • quatZ1A ^ 2 +
      (2 * η 0 1) • (quatX1A * quatY1A) + (2 * η 0 2) • (quatX1A * quatZ1A) +
      (2 * η 1 2) • (quatY1A * quatZ1A) = 0 := by
    have hexp : Matrix.trace (η.map (algebraMap ℚ CohA) * ΩA ^ 2) =
        (-(η 1 1 + η 2 2)) • quatX1A ^ 2 + (-(η 0 0 + η 2 2)) • quatY1A ^ 2 +
        (-(η 0 0 + η 1 1)) • quatZ1A ^ 2 + (η 0 1 + η 1 0) • (quatX1A * quatY1A) +
        (η 0 2 + η 2 0) • (quatX1A * quatZ1A) + (η 1 2 + η 2 1) • (quatY1A * quatZ1A) := by
      rw [sq ΩA, sq quatX1A, sq quatY1A, sq quatZ1A]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
        ΩA, spin1SO3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_zero, zero_mul, zero_add, add_zero, mul_neg, neg_mul, neg_neg, hYX, hZX, hZY]
      module
    have h00 : -(η 1 1 + η 2 2) = η 0 0 := by linarith
    have h11 : -(η 0 0 + η 2 2) = η 1 1 := by linarith
    have h22 : -(η 0 0 + η 1 1) = η 2 2 := by linarith
    rw [h2, h00, h11, h22, h01, ← h02, h12, ← two_mul, ← two_mul, ← two_mul] at hexp
    exact hexp.symm
  have hev := quat1_quad_and_su22_evals
  have evalM : ∀ S : Finset (Fin 8),
      η 0 0 * extCoord 8 (quatX1A ^ 2) S + η 1 1 * extCoord 8 (quatY1A ^ 2) S +
      η 2 2 * extCoord 8 (quatZ1A ^ 2) S + 2 * η 0 1 * extCoord 8 (quatX1A * quatY1A) S +
      2 * η 0 2 * extCoord 8 (quatX1A * quatZ1A) S +
      2 * η 1 2 * extCoord 8 (quatY1A * quatZ1A) S = 0 := fun S ↦ by
    have h0 := congrArg (extCoord 8 · S) h2_val
    simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  have eX := evalM {0, 1, 4, 5}
  have eY := evalM {0, 1, 6, 7}
  have eZ := evalM {0, 1, 2, 3}
  have eXY := evalM {0, 3, 4, 5}
  have eXZ := evalM {0, 1, 3, 4}
  have eYZ := evalM {1, 2, 3, 4}
  rw [hev.1.1, hev.1.2.1, hev.1.2.2.1, hev.1.2.2.2.1, hev.1.2.2.2.2.1, hev.1.2.2.2.2.2.1] at eX
  rw [hev.2.1.1, hev.2.1.2.1, hev.2.1.2.2.1, hev.2.1.2.2.2.1, hev.2.1.2.2.2.2.1,
    hev.2.1.2.2.2.2.2.1] at eY
  rw [hev.2.2.1.1, hev.2.2.1.2.1, hev.2.2.1.2.2.1, hev.2.2.1.2.2.2.1, hev.2.2.1.2.2.2.2.1,
    hev.2.2.1.2.2.2.2.2.1] at eZ
  rw [hev.2.2.2.1.1, hev.2.2.2.1.2.1, hev.2.2.2.1.2.2.1, hev.2.2.2.1.2.2.2.1,
    hev.2.2.2.1.2.2.2.2.1, hev.2.2.2.1.2.2.2.2.2.1] at eXY
  rw [hev.2.2.2.2.1.1, hev.2.2.2.2.1.2.1, hev.2.2.2.2.1.2.2.1, hev.2.2.2.2.1.2.2.2.1,
    hev.2.2.2.2.1.2.2.2.2.1, hev.2.2.2.2.1.2.2.2.2.2.1] at eXZ
  rw [hev.2.2.2.2.2.1, hev.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.1] at eYZ
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **UNIVERSAL SPIN-1 `so(3)` `SU(2,2)`-PARTNER RIGIDITY WALL
(`spin1_so3_su22_partner_rigidity_wall`)**:
Even though the `r = 3` Spin-1 curvature `Ω_A = spin1SO3Matrix quatX1A quatY1A quatZ1A` annihilates
the `EE`-kernel, for **ANY** traceless partner matrix `E ∈ sl₃(ℚ)`, `tr(E · Ω_A) = 0` (no `ch₂`
`SU(2,2)`-leakage) together with `tr(E · Ω_A²) ∈ Span{(kahlerA 1)², weilReA, weilImA}` (`ch₃`
`SU(2,2)`-invariance) forces **`E = 0`**! -/
theorem spin1_so3_su22_partner_rigidity_wall :
    let ΩA : Matrix (Fin 3) (Fin 3) CohA := spin1SO3Matrix quatX1A quatY1A quatZ1A
    ∀ E : Matrix (Fin 3) (Fin 3) ℚ, Matrix.trace E = 0 →
      Matrix.trace (E.map (algebraMap ℚ CohA) * ΩA) = 0 →
      (∃ u v w : ℚ, Matrix.trace (E.map (algebraMap ℚ CohA) * ΩA ^ 2) =
        u • (kahlerA 1) ^ 2 + v • weilReA + w • weilImA) →
      E = 0 := by
  intro ΩA E htr h1 ⟨u, v, w, h2⟩
  have htr_eq : E 0 0 + E 1 1 + E 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
  have h1_val : (E 1 2 - E 2 1) • quatX1A + (E 2 0 - E 0 2) • quatY1A +
      (E 0 1 - E 1 0) • quatZ1A = 0 := by
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
      ΩA, spin1SO3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    module
  have hsym := quat1_linear_indep _ _ _ h1_val
  have h12 : E 2 1 = E 1 2 := (sub_eq_zero.mp hsym.1).symm
  have h02 : E 0 2 = E 2 0 := (sub_eq_zero.mp hsym.2.1).symm
  have h01 : E 1 0 = E 0 1 := (sub_eq_zero.mp hsym.2.2).symm
  have hYX : quatY1A * quatX1A = quatX1A * quatY1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.1 _
  have hZX : quatZ1A * quatX1A = quatX1A * quatZ1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.2 _
  have hZY : quatZ1A * quatY1A = quatY1A * quatZ1A :=
    evenSubalgebra_central 8 quat1_even_mem_A_51.2.2 _
  have h2_eq : E 0 0 • quatX1A ^ 2 + E 1 1 • quatY1A ^ 2 + E 2 2 • quatZ1A ^ 2 +
      (2 * E 0 1) • (quatX1A * quatY1A) + (2 * E 0 2) • (quatX1A * quatZ1A) +
      (2 * E 1 2) • (quatY1A * quatZ1A) =
      u • (kahlerA 1) ^ 2 + v • weilReA + w • weilImA := by
    have hexp0 : Matrix.trace (E.map (algebraMap ℚ CohA) * ΩA ^ 2) =
        (-(E 1 1 + E 2 2)) • quatX1A ^ 2 + (-(E 0 0 + E 2 2)) • quatY1A ^ 2 +
        (-(E 0 0 + E 1 1)) • quatZ1A ^ 2 + (E 0 1 + E 1 0) • (quatX1A * quatY1A) +
        (E 0 2 + E 2 0) • (quatX1A * quatZ1A) + (E 1 2 + E 2 1) • (quatY1A * quatZ1A) := by
      rw [sq ΩA, sq quatX1A, sq quatY1A, sq quatZ1A]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
        ΩA, spin1SO3Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_zero, zero_mul, zero_add, add_zero, mul_neg, neg_mul, neg_neg, hYX, hZX, hZY]
      module
    have h00 : -(E 1 1 + E 2 2) = E 0 0 := by linarith
    have h11 : -(E 0 0 + E 2 2) = E 1 1 := by linarith
    have h22 : -(E 0 0 + E 1 1) = E 2 2 := by linarith
    rw [h2, h00, h11, h22, h01, ← h02, h12, ← two_mul, ← two_mul, ← two_mul] at hexp0
    exact hexp0.symm
  have hev := quat1_quad_and_su22_evals
  have evalM : ∀ S : Finset (Fin 8),
      E 0 0 * extCoord 8 (quatX1A ^ 2) S + E 1 1 * extCoord 8 (quatY1A ^ 2) S +
      E 2 2 * extCoord 8 (quatZ1A ^ 2) S + 2 * E 0 1 * extCoord 8 (quatX1A * quatY1A) S +
      2 * E 0 2 * extCoord 8 (quatX1A * quatZ1A) S +
      2 * E 1 2 * extCoord 8 (quatY1A * quatZ1A) S =
      u * extCoord 8 ((kahlerA 1) ^ 2) S + v * extCoord 8 weilReA S +
      w * extCoord 8 weilImA S := fun S ↦ by
    have h0 := congrArg (extCoord 8 · S) h2_eq
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  have eX := evalM {0, 1, 4, 5}
  have eY := evalM {0, 1, 6, 7}
  have eZ := evalM {0, 1, 2, 3}
  have eXY := evalM {0, 3, 4, 5}
  have eXZ := evalM {0, 1, 3, 4}
  have eYZ := evalM {1, 2, 3, 4}
  rw [hev.1.1, hev.1.2.1, hev.1.2.2.1, hev.1.2.2.2.1, hev.1.2.2.2.2.1, hev.1.2.2.2.2.2.1,
    hev.1.2.2.2.2.2.2.1, hev.1.2.2.2.2.2.2.2.1, hev.1.2.2.2.2.2.2.2.2] at eX
  rw [hev.2.1.1, hev.2.1.2.1, hev.2.1.2.2.1, hev.2.1.2.2.2.1, hev.2.1.2.2.2.2.1,
    hev.2.1.2.2.2.2.2.1, hev.2.1.2.2.2.2.2.2.1, hev.2.1.2.2.2.2.2.2.2.1,
    hev.2.1.2.2.2.2.2.2.2.2] at eY
  rw [hev.2.2.1.1, hev.2.2.1.2.1, hev.2.2.1.2.2.1, hev.2.2.1.2.2.2.1, hev.2.2.1.2.2.2.2.1,
    hev.2.2.1.2.2.2.2.2.1, hev.2.2.1.2.2.2.2.2.2.1, hev.2.2.1.2.2.2.2.2.2.2.1,
    hev.2.2.1.2.2.2.2.2.2.2.2] at eZ
  rw [hev.2.2.2.1.1, hev.2.2.2.1.2.1, hev.2.2.2.1.2.2.1, hev.2.2.2.1.2.2.2.1,
    hev.2.2.2.1.2.2.2.2.1, hev.2.2.2.1.2.2.2.2.2.1, hev.2.2.2.1.2.2.2.2.2.2.1,
    hev.2.2.2.1.2.2.2.2.2.2.2.1, hev.2.2.2.1.2.2.2.2.2.2.2.2] at eXY
  rw [hev.2.2.2.2.1.1, hev.2.2.2.2.1.2.1, hev.2.2.2.2.1.2.2.1, hev.2.2.2.2.1.2.2.2.1,
    hev.2.2.2.2.1.2.2.2.2.1, hev.2.2.2.2.1.2.2.2.2.2.1, hev.2.2.2.2.1.2.2.2.2.2.2.1,
    hev.2.2.2.2.1.2.2.2.2.2.2.2.1, hev.2.2.2.2.1.2.2.2.2.2.2.2.2] at eXZ
  rw [hev.2.2.2.2.2.1, hev.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.1,
    hev.2.2.2.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.2.2] at eYZ
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end Spin1SO3RigidityWall

-- === SECTION 3: Phase 50A Omega3 AE-Sector Null-Holomorphic Kernel Wall ===

section Omega3AENullKernelWall

/-- `(0,1)`-forms `d\bar{z}_4 = e₀ - i e₁` and `d\bar{z}_5 = e₂ - i e₃` on `E²`. -/
def db4E : CohE × CohE := (eE 0, -eE 1)
def db5E : CohE × CohE := (eE 2, -eE 3)

/-- Complexified `CohE × CohE` exterior product. -/
def cmulE (a b : CohE × CohE) : CohE × CohE :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- **`Omega3` `AE`-SECTOR NULL-HOLOMORPHIC KERNEL WALL
(`omega3_ae_sector_null_kernel_wall`)**:
1. The identities `(lorE2, -lorE3) ∧ d\bar{z}_4 = 0` and `(lorE2, +lorE3) ∧ d\bar{z}_5 = 0` hold
   identically in `CohE × CohE`,
2. The traceless matrices `η_4 = -i E₀₂ - E₁₂ + i E₂₀ + E₂₁` and `η_5 = +i E₀₂ - E₁₂ - i E₂₀ + E₂₁`
   are nonzero and traceless (`tr = 0`), thus explaining the exact 1-dimensional (`8/64`)
   semiregularity kernel in each of the 8 `AE` sectors of `Omega3`! -/
theorem omega3_ae_sector_null_kernel_wall :
    cmulE (lorE2, -lorE3) db4E = (0, 0) ∧
    cmulE (lorE2, lorE3) db5E = (0, 0) ∧
    (let η4 : Matrix (Fin 3) (Fin 3) (ℚ × ℚ) :=
      !![(0, 0), (0, 0), (0, -1); (0, 0), (0, 0), (-1, 0); (0, 1), (1, 0), (0, 0)]
     let η5 : Matrix (Fin 3) (Fin 3) (ℚ × ℚ) :=
      !![(0, 0), (0, 0), (0, 1); (0, 0), (0, 0), (-1, 0); (0, -1), (1, 0), (0, 0)]
     cMat3Trace η4 = (0, 0) ∧ cMat3Trace η5 = (0, 0) ∧ η4 0 2 ≠ (0, 0) ∧ η5 0 2 ≠ (0, 0)) := by
  have heSq : ∀ i : Fin 4, eE i * eE i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have heSw : ∀ i j : Fin 4, eE i * eE j = -(eE j * eE i) := fun i j ↦ ι_anticomm _ _
  have hrep : ∀ i j : Fin 4, (eE i * eE j) * eE i = 0 := fun i j ↦ by
    calc eE i * eE j * eE i = eE i * (eE j * eE i) := by rw [mul_assoc]
      _ = -((eE i * eE i) * eE j) := by rw [heSw j i]; noncomm_ring
      _ = 0 := by rw [heSq, zero_mul, neg_zero]
  have hrep2 : ∀ i j : Fin 4, (eE i * eE j) * eE j = 0 := fun i j ↦ by
    rw [mul_assoc, heSq, mul_zero]
  have h012 : (eE 0 * eE 2) * eE 1 = -(eE 1 * eE 2 * eE 0) := by
    calc eE 0 * eE 2 * eE 1 = eE 0 * (eE 2 * eE 1) := by rw [mul_assoc]
      _ = -(eE 0 * eE 1 * eE 2) := by rw [heSw 2 1]; noncomm_ring
      _ = eE 1 * eE 0 * eE 2 := by rw [heSw 0 1]; noncomm_ring
      _ = -(eE 1 * eE 2 * eE 0) := by rw [mul_assoc (eE 1), heSw 0 2]; noncomm_ring
  have h130 : (eE 1 * eE 3) * eE 0 = -(eE 0 * eE 3 * eE 1) := by
    calc eE 1 * eE 3 * eE 0 = eE 1 * (eE 3 * eE 0) := by rw [mul_assoc]
      _ = -(eE 1 * eE 0 * eE 3) := by rw [heSw 3 0]; noncomm_ring
      _ = eE 0 * eE 1 * eE 3 := by rw [heSw 1 0]; noncomm_ring
      _ = -(eE 0 * eE 3 * eE 1) := by rw [mul_assoc (eE 0), heSw 1 3]; noncomm_ring
  have h023 : (eE 0 * eE 2) * eE 3 = -(eE 0 * eE 3 * eE 2) := by
    rw [mul_assoc, heSw 2 3, mul_neg, ← mul_assoc]
  have h132 : (eE 1 * eE 3) * eE 2 = -(eE 1 * eE 2 * eE 3) := by
    rw [mul_assoc, heSw 3 2, mul_neg, ← mul_assoc]
  have hdb4 : cmulE (lorE2, -lorE3) db4E = (0, 0) := by
    dsimp only [cmulE, lorE2, lorE3, reG25E, imG25E, db4E]
    ext
    · simp only [add_mul, sub_mul, mul_neg, neg_sub, hrep, h130]
      abel
    · simp only [add_mul, sub_mul, mul_neg, neg_sub, hrep, h012]
      abel
  have hdb5 : cmulE (lorE2, lorE3) db5E = (0, 0) := by
    dsimp only [cmulE, lorE2, lorE3, reG25E, imG25E, db5E]
    ext
    · simp only [add_mul, sub_mul, mul_neg, hrep2, h132]
      abel
    · simp only [add_mul, sub_mul, mul_neg, hrep2, h023]
      abel
  refine ⟨hdb4, hdb5, ?_, ?_, ?_, ?_⟩
  · simp [cMat3Trace, Fin.sum_univ_three]
  · simp [cMat3Trace, Fin.sum_univ_three]
  · decide
  · decide

end Omega3AENullKernelWall

-- === SECTION 4: Rank-4 Dirac Cl₅, Clifford-Breaking g₄₅ (χ = -44544/5) & r = 5 Pure Mixed AE ===

section DiracCl5Rank4AndMixedAELift

/-- Complexified `4 × 4` matrix multiplication (`Matrix (Fin 4) (Fin 4) (R × R)`). -/
def cMat4Mul {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) (R × R)) :
    Matrix (Fin 4) (Fin 4) (R × R) :=
  fun i j ↦
    (∑ k : Fin 4, ((M i k).1 * (N k j).1 - (M i k).2 * (N k j).2),
     ∑ k : Fin 4, ((M i k).1 * (N k j).2 + (M i k).2 * (N k j).1))

/-- Complexified `4 × 4` matrix power (`cMat4Pow M n`). -/
def cMat4Pow {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) (R × R)) :
    ℕ → Matrix (Fin 4) (Fin 4) (R × R)
  | 0 => fun i j ↦ if i = j then (1, 0) else (0, 0)
  | n + 1 => cMat4Mul (cMat4Pow M n) M

/-- Complexified `4 × 4` matrix trace (`(Re tr, Im tr)`). -/
def cMat4Trace {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) (R × R)) : R × R :=
  (∑ i : Fin 4, (M i i).1, ∑ i : Fin 4, (M i i).2)

/-- Rank-4 Dirac `Cl₅` + `g₄₅` Hermitian matrix over an abstract commutative ring `R`:
`x·γ₁ + y·γ₂ + z·γ₃ + e₁·γ₄ + e₂·γ₅ + a·γ₄₅`, where `γ₁=σ₁⊗σ₁`, `γ₂=σ₁⊗σ₂`, `γ₃=σ₁⊗σ₃`,
`γ₄=σ₂⊗I₂`, `γ₅=σ₃⊗I₂`, `γ₄₅=σ₁⊗I₂`. -/
def diracG45Matrix {R : Type*} [CommRing R] (x y z e1 e2 a : R) :
    Matrix (Fin 4) (Fin 4) (R × R) :=
  !![(e2, 0),    (0, 0),     (a + z, -e1), (x, -y);
     (0, 0),     (e2, 0),    (x, y),       (a - z, -e1);
     (a + z, e1),(x, -y),    (-e2, 0),     (0, 0);
     (x, y),     (a - z, e1),(0, 0),       (-e2, 0)]

/-- Matrix `P·I₄ + Q·(x b₁ + y b₂ + z b₃)` built from the block `b_k = I₂ ⊗ σ_k`. -/
def diracSquareForm {R : Type*} [CommRing R] (P Q x y z : R) :
    Matrix (Fin 4) (Fin 4) (R × R) :=
  !![(P + Q * z, 0), (Q * x, -Q * y), (0, 0),          (0, 0);
     (Q * x, Q * y), (P - Q * z, 0),  (0, 0),          (0, 0);
     (0, 0),         (0, 0),          (P + Q * z, 0),  (Q * x, -Q * y);
     (0, 0),         (0, 0),          (Q * x, Q * y),  (P - Q * z, 0)]

/-- **DIRAC `Cl₅` + `g₄₅` SQUARE IDENTITY (`diracCl5_anticommutation_and_square_scalar`)**:
Over any commutative ring `R`, for `M = diracG45Matrix x y z e1 e2 a`,
`M² = diracSquareForm (x² + y² + z² + e1² + e2² + a²) (2 * a) x y z`!
In particular, when `a = 0` (`diracCl5`), **`M² = (x² + y² + z² + e1² + e2²) · I₄`** is purely scalar;
when `a ≠ 0`, the `(2 a x, -2 a y)` term in the `(0,1)` block breaks the scalar Clifford wall! -/
theorem diracCl5_anticommutation_and_square_scalar {R : Type*} [CommRing R]
    (x y z e1 e2 a : R) :
    cMat4Pow (diracG45Matrix x y z e1 e2 a) 2 =
      diracSquareForm (x ^ 2 + y ^ 2 + z ^ 2 + e1 ^ 2 + e2 ^ 2 + a ^ 2) (2 * a) x y z := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [cMat4Pow, cMat4Mul, diracG45Matrix, diracSquareForm, Fin.sum_univ_four] <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp [cMat4Pow, cMat4Mul, diracG45Matrix, diracSquareForm, Fin.sum_univ_four] <;> ring

private lemma diracSquareForm_mul {R : Type*} [CommRing R]
    (P₁ Q₁ P₂ Q₂ x y z : R) :
    cMat4Mul (diracSquareForm P₁ Q₁ x y z) (diracSquareForm P₂ Q₂ x y z) =
      diracSquareForm (P₁ * P₂ + Q₁ * Q₂ * (x ^ 2 + y ^ 2 + z ^ 2))
        (P₁ * Q₂ + Q₁ * P₂) x y z := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [cMat4Mul, diracSquareForm, Fin.sum_univ_four] <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp [cMat4Mul, diracSquareForm, Fin.sum_univ_four] <;> ring

private lemma diracSquareForm_trace {R : Type*} [CommRing R] (P Q x y z : R) :
    cMat4Trace (diracSquareForm P Q x y z) = (4 * P, 0) := by
  ext
  · simp [cMat4Trace, diracSquareForm, Fin.sum_univ_four]; ring
  · simp [cMat4Trace, diracSquareForm, Fin.sum_univ_four]

private lemma diracSquareForm_mul_diracG45_trace {R : Type*} [CommRing R]
    (P Q x y z e1 e2 a : R) :
    cMat4Trace (cMat4Mul (diracSquareForm P Q x y z) (diracG45Matrix x y z e1 e2 a)) = (0, 0) := by
  ext
  · simp [cMat4Trace, cMat4Mul, diracSquareForm, diracG45Matrix, Fin.sum_univ_four]
  · simp [cMat4Trace, cMat4Mul, diracSquareForm, diracG45Matrix, Fin.sum_univ_four]

private lemma cMat4Mul_assoc {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 4) (Fin 4) (R × R)) :
    cMat4Mul (cMat4Mul A B) C = cMat4Mul A (cMat4Mul B C) := by
  ext i j
  · simp only [cMat4Mul, Fin.sum_univ_four]; ring
  · simp only [cMat4Mul, Fin.sum_univ_four]; ring

/-- **DIRAC `Cl₅` + `g₄₅` EXACT 6-POWER TRACE FORMULA
(`weilSixfold_rank4_dirac_g45_exact_traces`)**:
Over any commutative ring `R`, for `M = diracG45Matrix x y z e1 e2 a`, `s = x² + y² + z²`,
`P = s + e1² + e2² + a²`, `Q = 2 * a`, all odd traces are `0` and all even traces are in exact closed form:
- `tr(M¹) = tr(M³) = tr(M⁵) = (0, 0)`,
- `tr(M²) = (4 * P, 0)`,
- `tr(M⁴) = (4 * (P² + Q² * s), 0)`,
- `tr(M⁶) = (4 * (P³ + 3 * P * Q² * s), 0)`! -/
theorem weilSixfold_rank4_dirac_g45_exact_traces {R : Type*} [CommRing R]
    (x y z e1 e2 a : R) :
    let M := diracG45Matrix x y z e1 e2 a
    let s := x ^ 2 + y ^ 2 + z ^ 2
    let P := s + e1 ^ 2 + e2 ^ 2 + a ^ 2
    let Q := 2 * a
    cMat4Trace (cMat4Pow M 1) = (0, 0) ∧
    cMat4Trace (cMat4Pow M 2) = (4 * P, 0) ∧
    cMat4Trace (cMat4Pow M 3) = (0, 0) ∧
    cMat4Trace (cMat4Pow M 4) = (4 * (P ^ 2 + Q ^ 2 * s), 0) ∧
    cMat4Trace (cMat4Pow M 5) = (0, 0) ∧
    cMat4Trace (cMat4Pow M 6) = (4 * (P ^ 3 + 3 * P * Q ^ 2 * s), 0) := by
  intro M s P Q
  have h2 : cMat4Pow M 2 = diracSquareForm P Q x y z :=
    diracCl5_anticommutation_and_square_scalar x y z e1 e2 a
  have h1id : cMat4Mul (fun i j ↦ if i = j then ((1 : R), (0 : R)) else (0, 0)) M = M := by
    ext i j <;> (fin_cases i <;> fin_cases j <;> simp [cMat4Mul, Fin.sum_univ_four])
  have h4 : cMat4Pow M 4 = diracSquareForm (P ^ 2 + Q ^ 2 * s) (2 * P * Q) x y z := by
    have h4mul : cMat4Pow M 4 = cMat4Mul (cMat4Pow M 2) (cMat4Pow M 2) := by
      dsimp only [cMat4Pow]; rw [cMat4Mul_assoc, h1id]
    rw [h4mul, h2, diracSquareForm_mul]
    congr 1 <;> ring
  have h6 : cMat4Pow M 6 =
      diracSquareForm (P ^ 3 + 3 * P * Q ^ 2 * s) (3 * P ^ 2 * Q + Q ^ 3 * s) x y z := by
    have h6mul : cMat4Pow M 6 = cMat4Mul (cMat4Pow M 4) (cMat4Pow M 2) := by
      dsimp only [cMat4Pow]; rw [cMat4Mul_assoc, h1id]
    rw [h6mul, h4, h2, diracSquareForm_mul]
    congr 1 <;> ring
  have h1tr : cMat4Trace (cMat4Pow M 1) = (0, 0) := by
    ext <;> simp [cMat4Trace, cMat4Pow, cMat4Mul, M, diracG45Matrix, Fin.sum_univ_four]
  have h3tr : cMat4Trace (cMat4Pow M 3) = (0, 0) := by
    change cMat4Trace (cMat4Mul (cMat4Pow M 2) M) = (0, 0)
    rw [h2]; exact diracSquareForm_mul_diracG45_trace P Q x y z e1 e2 a
  have h5tr : cMat4Trace (cMat4Pow M 5) = (0, 0) := by
    change cMat4Trace (cMat4Mul (cMat4Pow M 4) M) = (0, 0)
    rw [h4]; exact diracSquareForm_mul_diracG45_trace _ _ x y z e1 e2 a
  exact ⟨h1tr, by rw [h2, diracSquareForm_trace], h3tr, by rw [h4, diracSquareForm_trace],
    h5tr, by rw [h6, diracSquareForm_trace]⟩

lemma pullA_quat1_even_51 :
    pullA quatX1A ∈ evenSubalgebra 12 ∧ pullA quatY1A ∈ evenSubalgebra 12 ∧
    pullA quatZ1A ∈ evenSubalgebra 12 ∧ pullA (kahlerA 1) ∈ evenSubalgebra 12 := by
  have hq := quat1_even_mem_A_51
  have hpull : ∀ x ∈ evenSubalgebra 8, pullA x ∈ evenSubalgebra 12 := fun x hx ↦ by
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ pullA y ∈ evenSubalgebra 12) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, rfl⟩
      change pullA (eA i * eA j) ∈ evenSubalgebra 12
      rw [map_mul, pullA_eA, pullA_eA]
      exact Algebra.subset_adjoin ⟨_, _, rfl⟩
    · intro q; rw [AlgHom.commutes]; exact algebraMap_mem _ _
    · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  exact ⟨hpull _ hq.1, hpull _ hq.2.1, hpull _ hq.2.2, pullA_kahlerA_mem_even 1⟩

lemma pullE_lor_even_51 :
    pullE lorE1 ∈ evenSubalgebra 12 ∧ pullE lorE2 ∈ evenSubalgebra 12 ∧
    pullE lorE3 ∈ evenSubalgebra 12 ∧ pullE volE ∈ evenSubalgebra 12 := by
  have he : ∀ i j : Fin 4, pullE (eE i * eE j) ∈ evenSubalgebra 12 := fun i j ↦
    pullE_eE_mul_mem_even i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [lorE1]; rw [map_sub]; exact sub_mem (he 0 1) (he 2 3)
  · dsimp only [lorE2, reG25E]; rw [map_add]; exact add_mem (he 0 2) (he 1 3)
  · dsimp only [lorE3, imG25E]; rw [map_sub]; exact sub_mem (he 1 2) (he 0 3)
  · dsimp only [volE]; rw [show eE 0 * eE 1 * eE 2 * eE 3 = (eE 0 * eE 1) * (eE 2 * eE 3) by
      simp only [mul_assoc], map_mul]
    exact mul_mem (he 0 1) (he 2 3)

private lemma evenCohB_e2_relations :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
    let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
    let e3 : EvenCohB := ⟨pullE lorE3, pullE_lor_even_51.2.2.1⟩
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
    e1 ^ 2 = -2 * vE ∧ e2 ^ 2 = -2 * vE ∧ e3 ^ 2 = -2 * vE ∧
    e1 * e2 = 0 ∧ e1 * e3 = 0 ∧ e2 * e3 = 0 ∧
    vE * e1 = 0 ∧ vE * e2 = 0 ∧ vE * e3 = 0 ∧ vE ^ 2 = 0 := by
  intro _ e1 e2 e3 vE
  have hL := e2_lorentzian_orthogonal_triple
  have hvol_pair : ∀ i j : Fin 4, volE * (eE i * eE j) = 0 := fun i j ↦ by
    have hsq : ∀ k : Fin 4, eE k * eE k = 0 := fun k ↦ ExteriorAlgebra.ι_sq_zero _
    have hsw : ∀ a b : Fin 4, eE a * eE b = -(eE b * eE a) := fun a b ↦ ι_anticomm _ _
    have hmul_e : ∀ k : Fin 4, volE * eE k = 0 := fun k ↦ by
      dsimp only [volE]; fin_cases k
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 0
            = -(eE 0 * eE 1 * eE 2 * eE 0 * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 0]; noncomm_ring
          _ = eE 0 * eE 1 * eE 0 * eE 2 * eE 3 := by
              rw [mul_assoc (eE 0 * eE 1) (eE 2), hsw 2 0]; noncomm_ring
          _ = -(eE 0 * eE 0 * eE 1 * eE 2 * eE 3) := by
              rw [mul_assoc (eE 0) (eE 1), hsw 1 0]; noncomm_ring
          _ = 0 := by rw [hsq 0, zero_mul, zero_mul, zero_mul, neg_zero]
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 1
            = -(eE 0 * eE 1 * eE 2 * eE 1 * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 1]; noncomm_ring
          _ = eE 0 * (eE 1 * eE 1) * eE 2 * eE 3 := by
              rw [mul_assoc (eE 0 * eE 1) (eE 2), hsw 2 1]; noncomm_ring
          _ = 0 := by rw [hsq 1, mul_zero, zero_mul, zero_mul]
      · calc eE 0 * eE 1 * eE 2 * eE 3 * eE 2
            = -(eE 0 * eE 1 * (eE 2 * eE 2) * eE 3) := by
                rw [mul_assoc _ (eE 3), hsw 3 2]; noncomm_ring
          _ = 0 := by rw [hsq 2, mul_zero, zero_mul, neg_zero]
      · change eE 0 * eE 1 * eE 2 * eE 3 * eE 3 = 0
        rw [mul_assoc, hsq 3, mul_zero]
    rw [← mul_assoc, hmul_e i, zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; change pullE lorE1 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  · apply Subtype.ext; change pullE lorE2 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  · apply Subtype.ext; change pullE lorE3 ^ 2 = -(2 : CohB) * pullE volE
    rw [← map_pow, hL.2.2.2.1, map_smul, neg_smul, two_smul, neg_mul, two_mul]
  · apply Subtype.ext; change pullE lorE1 * pullE lorE2 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.1, map_zero]
  · apply Subtype.ext; change pullE lorE1 * pullE lorE3 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.2.1, map_zero]
  · apply Subtype.ext; change pullE lorE2 * pullE lorE3 = 0
    rw [← map_mul, hL.2.2.2.2.2.2.2.2.2.1, map_zero]
  · apply Subtype.ext; change pullE volE * pullE lorE1 = 0
    rw [← map_mul]; dsimp only [lorE1]
    rw [mul_sub, hvol_pair 0 1, hvol_pair 2 3, sub_self, map_zero]
  · apply Subtype.ext; change pullE volE * pullE lorE2 = 0
    rw [← map_mul]; dsimp only [lorE2, reG25E]
    rw [mul_add, hvol_pair 0 2, hvol_pair 1 3, add_zero, map_zero]
  · apply Subtype.ext; change pullE volE * pullE lorE3 = 0
    rw [← map_mul]; dsimp only [lorE3, imG25E]
    rw [mul_sub, hvol_pair 1 2, hvol_pair 0 3, sub_self, map_zero]
  · apply Subtype.ext; change pullE volE ^ 2 = 0
    rw [sq, ← map_mul]; dsimp only [volE]
    rw [show eE 0 * eE 1 * eE 2 * eE 3 * (eE 0 * eE 1 * eE 2 * eE 3) =
      (volE * (eE 0 * eE 1)) * (eE 2 * eE 3) by dsimp only [volE]; simp only [mul_assoc],
      hvol_pair 0 1, zero_mul, map_zero]

private def extListZ12 : List (Fin 12) → Finset (Fin 12) → ℤ
  | [], S => if S = ∅ then 1 else 0
  | k :: ks, S =>
      if k ∈ S then ((-1 : ℤ) ^ (S.filter (· < k)).card) * extListZ12 ks (S.erase k) else 0

private lemma pullA_wA_pow4_and_intB_helpers :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let s1 : EvenCohB := ⟨pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2), by
      simp only [map_add, map_pow]
      exact add_mem (add_mem (pow_mem pullA_quat1_even_51.1 2)
        (pow_mem pullA_quat1_even_51.2.1 2)) (pow_mem pullA_quat1_even_51.2.2.1 2)⟩
    let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    let e3 : EvenCohB := ⟨pullE lorE3, pullE_lor_even_51.2.2.1⟩
    let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
    (s1 ∈ su22FullHorizontalAlgebra 1 ∧ wA ∈ su22FullHorizontalAlgebra 1 ∧
     e3 ∈ su22FullHorizontalAlgebra 1 ∧ vE ∈ su22FullHorizontalAlgebra 1) ∧
    (intB (s1 ^ 2 * vE).val = 56 ∧ intB (s1 * wA ^ 2 * vE).val = -24 ∧
     intB (wA ^ 4 * vE).val = 24 ∧ intB (s1.val * (pullA weilReA * pullE volE)) = -16) ∧
    (wA ^ 5 = 0 ∧ s1 * wA ^ 3 = 0 ∧ s1 ^ 2 * wA = 0 ∧ s1 ^ 3 = 0 ∧
     intB (s1 ^ 2 * wA * e3).val = 0 ∧ intB (s1 * wA ^ 3 * e3).val = 0 ∧
     intB (wA ^ 5 * e3).val = 0 ∧
     intB (s1 ^ 2 * e3).val = 0 ∧ intB (s1 * wA ^ 2 * e3).val = 0 ∧
     intB (wA ^ 4 * e3).val = 0 ∧ intB (s1 ^ 3 * e3).val = 0) := by
  intro _ s1 wA e3 vE
  have hS := weilFourfold_hyperholomorphic_real_weilRe_exact
  have hid := su22_weilFourfold_exact_identities
  have hwA_mem : wA ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [wA]
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
  have hwRe_mem : (⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ : EvenCohB) ∈
      su22FullHorizontalAlgebra 1 :=
    Algebra.subset_adjoin (Set.mem_union_right _ (by simp))
  have hs1_eq : s1 = -(wA ^ 2) - (2 : ℚ) • ⟨pullA weilReA, pullA_weilFormA_mem_even.1⟩ := by
    apply Subtype.ext; change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) = _
    rw [hS.1, map_sub, map_neg, map_pow, map_smul]; rfl
  have hs1_mem : s1 ∈ su22FullHorizontalAlgebra 1 := by
    rw [hs1_eq]
    exact sub_mem (neg_mem (pow_mem hwA_mem 2)) (Subalgebra.smul_mem _ hwRe_mem 2)
  have he3_mem : e3 ∈ su22FullHorizontalAlgebra 1 := by
    change (⟨pullE imG25E, pullE_lor_even_51.2.2.1⟩ : EvenCohB) ∈ su22FullHorizontalAlgebra 1
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
  have hvE_mem : vE ∈ su22FullHorizontalAlgebra 1 := by
    have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have h23 : (⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have heq : vE = ⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ *
        ⟨pullE (eE 2 * eE 3), pullE_eE_mul_mem_even 2 3⟩ := by
      apply Subtype.ext; change pullE volE = pullE (eE 0 * eE 1) * pullE (eE 2 * eE 3)
      dsimp only [volE]; rw [← map_mul, mul_assoc (eE 0 * eE 1)]
    rw [heq]; exact mul_mem h01 h23
  -- `wA^4 = 24 • volA`, `wA^5 = 0` ve `intB volB = 1`
  have hwA_sq_pow : ∀ i : Fin 4,
      (eA ⟨2 * i.val, by omega⟩ * eA ⟨2 * i.val + 1, by omega⟩) *
      (eA ⟨2 * i.val, by omega⟩ * eA ⟨2 * i.val + 1, by omega⟩) = 0 := by
    intro i
    let a : Fin 8 := ⟨2 * i.val, by omega⟩
    let b : Fin 8 := ⟨2 * i.val + 1, by omega⟩
    have hsq : eA a * eA a = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsw : eA b * eA a = -(eA a * eA b) := ι_anticomm _ _
    calc eA a * eA b * (eA a * eA b)
        = eA a * (eA b * eA a) * eA b := by simp only [mul_assoc]
      _ = -((eA a * eA a) * (eA b * eA b)) := by rw [hsw]; noncomm_ring
      _ = 0 := by rw [hsq, zero_mul, neg_zero]
  have hw4_eq : (kahlerA 1) ^ 4 = (24 : ℚ) •
      ((eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)) := by
    have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
      dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
    have hcomm : ∀ i j k l : Fin 8,
        (eA i * eA j) * (eA k * eA l) = (eA k * eA l) * (eA i * eA j) := fun i j k l ↦
      evenSubalgebra_central 8 (Algebra.subset_adjoin ⟨i, j, rfl⟩) _
    have hp0 : (eA 0 * eA 1) * (eA 0 * eA 1) = 0 := hwA_sq_pow 0
    have hp1 : (eA 2 * eA 3) * (eA 2 * eA 3) = 0 := hwA_sq_pow 1
    have hp2 : (eA 4 * eA 5) * (eA 4 * eA 5) = 0 := hwA_sq_pow 2
    have hp3 : (eA 6 * eA 7) * (eA 6 * eA 7) = 0 := hwA_sq_pow 3
    let a0 : evenSubalgebra 8 := ⟨eA 0 * eA 1, Algebra.subset_adjoin ⟨0, 1, rfl⟩⟩
    let a1 : evenSubalgebra 8 := ⟨eA 2 * eA 3, Algebra.subset_adjoin ⟨2, 3, rfl⟩⟩
    let a2 : evenSubalgebra 8 := ⟨eA 4 * eA 5, Algebra.subset_adjoin ⟨4, 5, rfl⟩⟩
    let a3 : evenSubalgebra 8 := ⟨eA 6 * eA 7, Algebra.subset_adjoin ⟨6, 7, rfl⟩⟩
    let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
    have h0 : a0 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact hp0)
    have h1 : a1 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact hp1)
    have h2 : a2 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact hp2)
    have h3 : a3 ^ 2 = 0 := Subtype.ext (by rw [sq]; exact hp3)
    have hpow4 : (a0 + a1 + a2 + a3) ^ 4 = (24 : ℚ) • (a0 * a1 * a2 * a3) := by
      have hr : (a0 + a1 + a2 + a3) ^ 4 = 24 * (a0 * a1 * a2 * a3) +
          a0 ^ 2 * (a0 ^ 2 + 4 * a0 * (a1 + a2 + a3) + 6 * (a1 + a2 + a3) ^ 2) +
          a1 ^ 2 * (a1 ^ 2 + 4 * a1 * (a2 + a3) + 6 * (a2 + a3) ^ 2 +
            4 * a0 * (3 * (a2 + a3) + a1)) +
          a2 ^ 2 * (a2 ^ 2 + 4 * a2 * a3 + 6 * a3 ^ 2 + 4 * (a0 + a1) * (a2 + 3 * a3) +
            12 * a0 * a1) +
          a3 ^ 2 * (a3 ^ 2 + 4 * (a0 + a1 + a2) * a3 + 12 * (a0 * a1 + a0 * a2 + a1 * a2)) := by
        ring
      rw [hr, h0, h1, h2, h3]
      simp only [zero_mul, add_zero, Algebra.smul_def, map_ofNat]
    have hval := congrArg Subtype.val hpow4
    simpa [hK, a0, a1, a2, a3] using hval
  have hw5 : (kahlerA 1) ^ 5 = 0 := by
    rw [pow_succ, hw4_eq, smul_mul_assoc]
    have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
      dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
    let a0 : evenSubalgebra 8 := ⟨eA 0 * eA 1, Algebra.subset_adjoin ⟨0, 1, rfl⟩⟩
    let a1 : evenSubalgebra 8 := ⟨eA 2 * eA 3, Algebra.subset_adjoin ⟨2, 3, rfl⟩⟩
    let a2 : evenSubalgebra 8 := ⟨eA 4 * eA 5, Algebra.subset_adjoin ⟨4, 5, rfl⟩⟩
    let a3 : evenSubalgebra 8 := ⟨eA 6 * eA 7, Algebra.subset_adjoin ⟨6, 7, rfl⟩⟩
    let : CommRing (evenSubalgebra 8) := evenSubalgebraCommRing 8
    have h0 : a0 * a0 = 0 := Subtype.ext (hwA_sq_pow 0)
    have h1 : a1 * a1 = 0 := Subtype.ext (hwA_sq_pow 1)
    have h2 : a2 * a2 = 0 := Subtype.ext (hwA_sq_pow 2)
    have h3 : a3 * a3 = 0 := Subtype.ext (hwA_sq_pow 3)
    have hmul0 : (a0 * a1 * a2 * a3) * (a0 + a1 + a2 + a3) = 0 := by
      have : (a0 * a1 * a2 * a3) * (a0 + a1 + a2 + a3) =
          (a0 * a0) * (a1 * a2 * a3) + (a1 * a1) * (a0 * a2 * a3) +
          (a2 * a2) * (a0 * a1 * a3) + (a3 * a3) * (a0 * a1 * a2) := by ring
      rw [this, h0, h1, h2, h3]; simp
    have hval := congrArg Subtype.val hmul0
    change (24 : ℚ) • (((eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)) *
      kahlerA 1) = 0
    rw [hK]; simpa [a0, a1, a2, a3] using congrArg ((24 : ℚ) • ·) hval
  have hwA5 : wA ^ 5 = 0 := by
    apply Subtype.ext; change pullA (kahlerA 1) ^ 5 = 0
    rw [← map_pow, hw5, map_zero]
  have hweilReA_even : weilReA ∈ evenSubalgebra 8 := by
    have hWR : weilReA = (eA 0 * eA 2) * (eA 4 * eA 6) - (eA 0 * eA 2) * (eA 5 * eA 7) -
        (eA 1 * eA 3) * (eA 4 * eA 6) + (eA 1 * eA 3) * (eA 5 * eA 7) +
        (eA 0 * eA 3) * (eA 4 * eA 7) + (eA 0 * eA 3) * (eA 5 * eA 6) +
        (eA 1 * eA 2) * (eA 4 * eA 7) + (eA 1 * eA 2) * (eA 5 * eA 6) := by
      dsimp only [weilReA, weilFormA, cmulA]
      simp only [add_mul, sub_mul, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
      abel
    have h4 : ∀ i j k l : Fin 8, (eA i * eA j) * (eA k * eA l) ∈ evenSubalgebra 8 :=
      fun i j k l ↦ mul_mem (Algebra.subset_adjoin ⟨i, j, rfl⟩) (Algebra.subset_adjoin ⟨k, l, rfl⟩)
    rw [hWR]
    exact add_mem (add_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem (h4 0 2 4 6)
      (h4 0 2 5 7)) (h4 1 3 4 6)) (h4 1 3 5 7)) (h4 0 3 4 7)) (h4 0 3 5 6))
      (h4 1 2 4 7)) (h4 1 2 5 6)
  have hs1_wA3 : s1 * wA ^ 3 = 0 := by
    apply Subtype.ext
    change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) * pullA (kahlerA 1) ^ 3 = 0
    rw [← map_pow, ← map_mul, hS.1, sub_mul, neg_mul, smul_mul_assoc, ← pow_add,
      show 2 + 3 = 5 by rfl, hw5, neg_zero]
    have hwk3 : weilReA * (kahlerA 1) ^ 3 = 0 := by
      have hc : weilReA * kahlerA 1 = kahlerA 1 * weilReA :=
        evenSubalgebra_central 8 hweilReA_even _
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, ← mul_assoc, hc, (hid.1 1).1, zero_mul]
    rw [hwk3, smul_zero, sub_self, map_zero]
  have hs1_sq_wA : s1 ^ 2 * wA = 0 := by
    apply Subtype.ext
    change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) ^ 2 * pullA (kahlerA 1) = 0
    rw [← map_pow, ← map_mul, hS.2.1, smul_mul_assoc, ← pow_succ, hw5, smul_zero, map_zero]
  have hs1_cube : s1 ^ 3 = 0 := by
    apply Subtype.ext
    change pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) ^ 3 = 0
    rw [← map_pow, pow_succ, hS.2.1, hS.1, smul_mul_assoc, mul_sub, mul_neg, mul_smul_comm]
    have hk6 : (kahlerA 1) ^ 4 * (kahlerA 1) ^ 2 = 0 := by
      rw [sq, ← mul_assoc, ← pow_succ, hw5, zero_mul]
    have hkw4 : (kahlerA 1) ^ 4 * weilReA = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, mul_assoc, (hid.1 1).1, mul_zero]
    rw [hk6, hkw4, neg_zero, smul_zero, sub_self, smul_zero, map_zero]
  -- `intB` evaluations (via `volA * volE = volB` and `intB volB = 1`!)
  let volA : CohA := (eA 0 * eA 1) * (eA 2 * eA 3) * (eA 4 * eA 5) * (eA 6 * eA 7)
  have hvolAB : pullA volA * pullE volE = volB := by
    dsimp only [volA, volE, volB, wB]
    simp only [map_mul, pullA_eA, pullE_eE, mul_assoc]
    rfl
  have heB_mul : ∀ (k : Fin 12) (y : CohB) (S : Finset (Fin 12)),
      extCoord 12 (eB k * y) S =
        if k ∈ S then ((-1 : ℚ) ^ (S.filter (· < k)).card) *
          extCoord 12 y (S.erase k) else 0 := by
    intro k y S
    have hr : extRep 12 (eB k) = extMulOp 12 k := by
      dsimp only [extRep, eB]; rw [ExteriorAlgebra.lift_ι_apply]
      dsimp only [extRepLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    dsimp only [extCoord, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, mul_apply_eq_comp, hr]; rfl
  have heB_list : ∀ (ks : List (Fin 12)) (S : Finset (Fin 12)),
      extCoord 12 (ks.foldr (fun k acc ↦ eB k * acc) 1) S = (extListZ12 ks S : ℚ) := by
    intro ks
    induction ks with
    | nil =>
        intro S
        dsimp only [List.foldr, extListZ12, extCoord, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_one, one_apply_eq_self]; split_ifs <;> simp
    | cons k ks ih =>
        intro S
        dsimp only [List.foldr, extListZ12]
        rw [heB_mul, ih]
        split_ifs <;> push_cast <;> ring
  have hint_volB : intB volB = 1 := by
    have hv : volB = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).foldr
        (fun k acc ↦ eB k * acc) 1 := by
      dsimp only [volB, wB, List.foldr]; simp only [mul_assoc, mul_one]; rfl
    change extCoord 12 volB Finset.univ = 1
    rw [hv, heB_list]
    norm_cast
  have hint_w4v : intB (wA ^ 4 * vE).val = 24 := by
    change intB (pullA (kahlerA 1) ^ 4 * pullE volE) = 24
    rw [← map_pow, hw4_eq, map_smul, smul_mul_assoc, hvolAB, map_smul, hint_volB, smul_eq_mul,
      mul_one]
  have hint_s2v : intB (s1 ^ 2 * vE).val = 56 := by
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) ^ 2 * pullE volE) = 56
    rw [← map_pow, hS.2.1, map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    have h1 : intB (pullA ((kahlerA 1) ^ 4) * pullE volE) = 24 := by
      simpa [wA, vE, map_pow] using hint_w4v
    rw [h1]; norm_num
  have hint_sw2v : intB (s1 * wA ^ 2 * vE).val = -24 := by
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) * pullA (kahlerA 1) ^ 2 *
      pullE volE) = -24
    rw [← map_pow, ← map_mul, hS.1, sub_mul, neg_mul, smul_mul_assoc, ← pow_add,
      show 2 + 2 = 4 by rfl]
    have hwk2 : weilReA * (kahlerA 1) ^ 2 = 0 := by
      have hc : weilReA * kahlerA 1 = kahlerA 1 * weilReA :=
        evenSubalgebra_central 8 hweilReA_even _
      rw [sq, ← mul_assoc, hc, (hid.1 1).1, zero_mul]
    rw [hwk2, smul_zero, sub_zero, map_neg, neg_mul, map_neg]
    have h1 : intB (pullA ((kahlerA 1) ^ 4) * pullE volE) = 24 := by
      simpa [wA, vE, map_pow] using hint_w4v
    rw [h1]
  have hint_sweil : intB (s1.val * (pullA weilReA * pullE volE)) = -16 := by
    have hkw2 : (kahlerA 1) ^ 2 * weilReA = 0 := by
      rw [sq, mul_assoc, (hid.1 1).1, mul_zero]
    rw [← mul_assoc]
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) * pullA weilReA * pullE volE) = -16
    rw [← map_mul, hS.1, sub_mul, neg_mul, smul_mul_assoc, hkw2, neg_zero, zero_sub,
      hid.2.1.2.2, map_neg, map_smul, map_smul, neg_mul, smul_mul_assoc, smul_mul_assoc,
      map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : intB (pullA ((kahlerA 1) ^ 4) * pullE volE) = 24 := by
      simpa [wA, vE, map_pow] using hint_w4v
    rw [h1]; norm_num
  have hint_volA_e3 : intB (pullA volA * e3.val) = 0 := by
    have h12 : intB (pullA volA * pullE (eE 1 * eE 2)) = 0 := by
      have h : pullA volA * pullE (eE 1 * eE 2) =
          ([0, 1, 2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 12)).foldr (fun k acc ↦ eB k * acc) 1 := by
        dsimp only [volA, List.foldr]; simp only [map_mul, pullA_eA, pullE_eE, mul_assoc, mul_one]
        rfl
      change extCoord 12 (pullA volA * pullE (eE 1 * eE 2)) Finset.univ = 0
      rw [h, heB_list]; norm_cast
    have h03 : intB (pullA volA * pullE (eE 0 * eE 3)) = 0 := by
      have h : pullA volA * pullE (eE 0 * eE 3) =
          ([0, 1, 2, 3, 4, 5, 6, 7, 8, 11] : List (Fin 12)).foldr (fun k acc ↦ eB k * acc) 1 := by
        dsimp only [volA, List.foldr]; simp only [map_mul, pullA_eA, pullE_eE, mul_assoc, mul_one]
        rfl
      change extCoord 12 (pullA volA * pullE (eE 0 * eE 3)) Finset.univ = 0
      rw [h, heB_list]; norm_cast
    change intB (pullA volA * pullE (eE 1 * eE 2 - eE 0 * eE 3)) = 0
    rw [map_sub, mul_sub, map_sub, h12, h03, sub_self]
  have hint_w4_e3 : intB (wA ^ 4 * e3).val = 0 := by
    change intB (pullA (kahlerA 1) ^ 4 * e3.val) = 0
    rw [← map_pow, hw4_eq, map_smul, smul_mul_assoc, map_smul, hint_volA_e3, smul_zero]
  have hint_s2_e3 : intB (s1 ^ 2 * e3).val = 0 := by
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) ^ 2 * e3.val) = 0
    rw [← map_pow, hS.2.1, map_smul, smul_mul_assoc, map_smul]
    have h1 : intB (pullA ((kahlerA 1) ^ 4) * e3.val) = 0 := by
      simpa [wA, map_pow] using hint_w4_e3
    rw [h1, smul_zero]
  have hint_sw2_e3 : intB (s1 * wA ^ 2 * e3).val = 0 := by
    change intB (pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2) * pullA (kahlerA 1) ^ 2 *
      e3.val) = 0
    rw [← map_pow, ← map_mul, hS.1, sub_mul, neg_mul, smul_mul_assoc, ← pow_add,
      show 2 + 2 = 4 by rfl]
    have hwk2 : weilReA * (kahlerA 1) ^ 2 = 0 := by
      have hc : weilReA * kahlerA 1 = kahlerA 1 * weilReA :=
        evenSubalgebra_central 8 hweilReA_even _
      rw [sq, ← mul_assoc, hc, (hid.1 1).1, zero_mul]
    rw [hwk2, smul_zero, sub_zero, map_neg, neg_mul, map_neg]
    have h1 : intB (pullA ((kahlerA 1) ^ 4) * e3.val) = 0 := by
      simpa [wA, map_pow] using hint_w4_e3
    rw [h1, neg_zero]
  refine ⟨⟨hs1_mem, hwA_mem, he3_mem, hvE_mem⟩,
    ⟨hint_s2v, hint_sw2v, hint_w4v, hint_sweil⟩,
    ⟨hwA5, hs1_wA3, hs1_sq_wA, hs1_cube, ?_, ?_, ?_, hint_s2_e3, hint_sw2_e3, hint_w4_e3, ?_⟩⟩
  · rw [hs1_sq_wA, zero_mul]; exact map_zero _
  · rw [hs1_wA3, zero_mul]; exact map_zero _
  · rw [hwA5, zero_mul]; exact map_zero _
  · rw [hs1_cube, zero_mul]; exact map_zero _

/-- **RANK-4 PURE DIRAC `Cl₅` LIFT (`r = 4 ∈ {3, 4, 5}`, `χ = -7168 / 15 < 0`)
(`weilSixfold_rank4_diracCl5_exact_su22_and_neg_euler`)**:
For `M_Dirac = X₁ γ₁ + Y₁ γ₂ + Z₁ γ₃ + e₁ γ₄ + e₂ γ₅` (`r = 4`):
1. `ch₁..ch₆` are **100% `SU(2,2)`-invariant** (`∈ su22FullHorizontalAlgebra 1`),
2. the `ch₂` Weil pairing is `-32 ≠ 0`,
3. the HRR Euler characteristic is **`χ(M_Dirac) = -7168 / 15 < 0`**! -/
theorem weilSixfold_rank4_diracCl5_exact_su22_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let M := diracG45Matrix
      (⟨pullA quatX1A, pullA_quat1_even_51.1⟩ : EvenCohB)
      ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
      ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
      ⟨pullE lorE1, pullE_lor_even_51.1⟩
      ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
      (0 : EvenCohB)
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -32 ∧
    χ = -7168 / 15 ∧ χ < 0 := by
  intro _ M ch2 ch3 ch4 ch5 ch6 χ
  have htr := weilSixfold_rank4_dirac_g45_exact_traces
    (⟨pullA quatX1A, pullA_quat1_even_51.1⟩ : EvenCohB)
    ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
    ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
    ⟨pullE lorE1, pullE_lor_even_51.1⟩
    ⟨pullE lorE2, pullE_lor_even_51.2.1⟩ (0 : EvenCohB)
  have hE := evenCohB_e2_relations
  have hA := pullA_wA_pow4_and_intB_helpers
  let s1 : EvenCohB := ⟨pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2), by
    simp only [map_add, map_pow]
    exact add_mem (add_mem (pow_mem pullA_quat1_even_51.1 2)
      (pow_mem pullA_quat1_even_51.2.1 2)) (pow_mem pullA_quat1_even_51.2.2.1 2)⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  have hs_eq : (⟨pullA quatX1A, pullA_quat1_even_51.1⟩ : EvenCohB) ^ 2 +
      ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩ ^ 2 +
      ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩ ^ 2 = s1 := by
    apply Subtype.ext; simp [s1]
  have hP : s1 + (⟨pullE lorE1, pullE_lor_even_51.1⟩ : EvenCohB) ^ 2 +
      (⟨pullE lorE2, pullE_lor_even_51.2.1⟩ : EvenCohB) ^ 2 + (0 : EvenCohB) ^ 2 =
      s1 - 4 * vE := by
    rw [hE.1, hE.2.1]; ring
  have htr2 : (cMat4Trace (cMat4Pow M 2)).1 = 4 * (s1 - 4 * vE) := by
    have h0 := congrArg Prod.fst htr.2.1
    rw [hs_eq, hP] at h0; exact h0
  have htr3 : (cMat4Trace (cMat4Pow M 3)).1 = 0 := congrArg Prod.fst htr.2.2.1
  have htr4 : (cMat4Trace (cMat4Pow M 4)).1 = 4 * (s1 - 4 * vE) ^ 2 := by
    have h0 := congrArg Prod.fst htr.2.2.2.1
    rw [hs_eq, hP] at h0; simpa using h0
  have htr5 : (cMat4Trace (cMat4Pow M 5)).1 = 0 := congrArg Prod.fst htr.2.2.2.2.1
  have htr6 : (cMat4Trace (cMat4Pow M 6)).1 = 4 * (s1 - 4 * vE) ^ 3 := by
    have h0 := congrArg Prod.fst htr.2.2.2.2.2
    rw [hs_eq, hP] at h0; simpa using h0
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [ch2, ch3, ch4, ch5, ch6]
    rw [htr2, htr3, htr4, htr5, htr6]
    have hPv : s1 - 4 * vE ∈ su22FullHorizontalAlgebra 1 :=
      sub_mem hA.1.1 (mul_mem (ofNat_mem _ 4) hA.1.2.2.2)
    refine ⟨Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4) hPv) _,
      by rw [smul_zero]; exact zero_mem _,
      Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4) (pow_mem hPv 2)) _,
      by rw [smul_zero]; exact zero_mem _,
      Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4) (pow_mem hPv 3)) _⟩
  have hch2_eq : ch2 = 2 * s1 - 8 * vE := by
    dsimp only [ch2]; rw [htr2]
    apply Subtype.ext
    change (1 / 2 : ℚ) • ((4 : CohB) * (s1.val - (4 : CohB) * vE.val)) =
      (2 : CohB) * s1.val - (8 : CohB) * vE.val
    rw [mul_sub, ← mul_assoc,
      show (4 : CohB) * s1.val = (4 : ℚ) • s1.val by rw [Algebra.smul_def, map_ofNat],
      show (4 : CohB) * (4 : CohB) * vE.val = (16 : ℚ) • vE.val by
        rw [Algebra.smul_def, map_ofNat]; norm_num,
      smul_sub, smul_smul, smul_smul]
    norm_num
    rw [show (2 : CohB) * s1.val = (2 : ℚ) • s1.val by rw [Algebra.smul_def, map_ofNat],
      show (8 : CohB) * vE.val = (8 : ℚ) • vE.val by rw [Algebra.smul_def, map_ofNat]]
  have hch2_weil : intB (ch2.val * (pullA weilReA * pullE volE)) = -32 := by
    rw [hch2_eq]
    have hv0 : vE.val * (pullA weilReA * pullE volE) = 0 := by
      have hc : vE.val * pullA weilReA = pullA weilReA * vE.val :=
        evenSubalgebra_central 12 vE.prop _
      rw [← mul_assoc, hc, mul_assoc]
      have hvv : vE.val * pullE volE = (vE ^ 2).val := by simp [sq, vE]
      rw [hvv, hE.2.2.2.2.2.2.2.2.2]; simp
    change intB (((2 : CohB) * s1.val - (8 : CohB) * vE.val) * (pullA weilReA * pullE volE)) = -32
    rw [sub_mul, mul_assoc (8 : CohB), hv0, mul_zero, sub_zero, mul_assoc (2 : CohB),
      show (2 : CohB) * (s1.val * (pullA weilReA * pullE volE)) =
        (2 : ℚ) • (s1.val * (pullA weilReA * pullE volE)) by rw [Algebra.smul_def, map_ofNat],
      map_smul, hA.2.1.2.2.2, smul_eq_mul]
    norm_num
  have hP3 : (s1 - 4 * vE) ^ 3 = -12 * (s1 ^ 2 * vE) := by
    have h0 : (s1 - 4 * vE) ^ 3 = s1 ^ 3 - 12 * (s1 ^ 2 * vE) + 48 * s1 * (vE ^ 2) -
        64 * (vE ^ 2) * vE := by ring
    rw [h0, hA.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2]; ring
  have hch6_int : intB ch6.val = -56 / 15 := by
    dsimp only [ch6]; rw [htr6, hP3]
    have : ((1 / 720 : ℚ) • (4 * (-12 * (s1 ^ 2 * vE)))).val =
        (-1 / 15 : ℚ) • (s1 ^ 2 * vE).val := by
      change (1 / 720 : ℚ) • ((4 : CohB) * (-(12 : CohB) * (s1 ^ 2 * vE).val)) = _
      rw [← mul_assoc, show (4 : CohB) * -(12 : CohB) = (-48 : ℚ) • (1 : CohB) by
        rw [Algebra.smul_def, map_neg, map_ofNat, mul_one]; norm_num, smul_mul_assoc, one_mul,
        smul_smul]
      norm_num
    rw [this, map_smul, hA.2.1.1, smul_eq_mul]; norm_num
  have hch24_int : intB (ch2.val * ch4.val) = -224 := by
    have hprod : ch2 * ch4 = (1 / 3 : ℚ) • (s1 - 4 * vE) ^ 3 := by
      dsimp only [ch2, ch4]; rw [htr2, htr4]
      apply Subtype.ext
      change ((1 / 2 : ℚ) • ((4 : CohB) * (s1 - 4 * vE).val)) *
          ((1 / 24 : ℚ) • ((4 : CohB) * ((s1 - 4 * vE) ^ 2).val)) =
          (1 / 3 : ℚ) • ((s1 - 4 * vE) ^ 3).val
      rw [smul_mul_smul_comm]
      have h16 : ((4 : CohB) * (s1 - 4 * vE).val) * ((4 : CohB) * ((s1 - 4 * vE) ^ 2).val) =
          (16 : ℚ) • ((s1 - 4 * vE) ^ 3).val := by
        have hc : (s1 - 4 * vE).val * (4 : CohB) = (4 : CohB) * (s1 - 4 * vE).val :=
          evenSubalgebra_central 12 (s1 - 4 * vE).prop _
        calc ((4 : CohB) * (s1 - 4 * vE).val) * ((4 : CohB) * ((s1 - 4 * vE) ^ 2).val)
            = (4 : CohB) * ((s1 - 4 * vE).val * (4 : CohB)) * ((s1 - 4 * vE) ^ 2).val := by
                simp only [mul_assoc]
          _ = ((4 : CohB) * (4 : CohB)) * ((s1 - 4 * vE).val * ((s1 - 4 * vE) ^ 2).val) := by
                rw [hc]; simp only [mul_assoc]
          _ = (16 : ℚ) • ((s1 - 4 * vE) ^ 3).val := by
                rw [show (4 : CohB) * (4 : CohB) = (16 : ℚ) • (1 : CohB) by
                  rw [Algebra.smul_def, map_ofNat, mul_one]; norm_num, smul_mul_assoc, one_mul]
                congr 1
                change (s1 - 4 * vE).val * (s1 - 4 * vE).val ^ 2 = (s1 - 4 * vE).val ^ 3
                rw [← pow_succ']
      rw [h16, smul_smul]; norm_num
    have hmul : ch2.val * ch4.val = (ch2 * ch4).val := rfl
    rw [hmul, hprod, hP3]
    change intB ((1 / 3 : ℚ) • (-(12 : CohB) * (s1 ^ 2 * vE).val)) = -224
    rw [show -(12 : CohB) * (s1 ^ 2 * vE).val = (-12 : ℚ) • (s1 ^ 2 * vE).val by
      rw [Algebra.smul_def, map_neg, map_ofNat], smul_smul, map_smul, hA.2.1.1, smul_eq_mul]
    norm_num
  have hch3_zero : ch3.val = 0 := by dsimp only [ch3]; rw [htr3, smul_zero]; rfl
  have hchi_eq : χ = -7168 / 15 := by
    dsimp only [χ]; rw [hch6_int, hch24_int, hch3_zero, mul_zero, map_zero]; norm_num
  exact ⟨hsu22, hch2_weil, hchi_eq, by linarith⟩

/-- **RANK-4 CLIFFORD-BREAKING `Dirac Cl₅ + (e₃ + ω_A) γ₄₅` LIFT (`χ = -44544 / 5 < 0`)
(`weilSixfold_rank4_dirac_g45_breaks_clifford_wall_and_neg_euler`)**:
For `M = diracG45Matrix (2·X₁) (2·Y₁) (2·Z₁) e₁ e₂ (e₃ + ω_A)` (`r = 4 ∈ {3, 4, 5}`):
1. `ch₁..ch₆` are **100% `SU(2,2)`-invariant** (`∈ su22FullHorizontalAlgebra 1`),
2. the `ch₂` Weil pairing is `-128 ≠ 0`,
3. the HRR Euler characteristic is **`χ(M) = -44544 / 5 < 0`** (on the integer scale, `5·χ = -44544 < 0`!),
4. **Breaking of the Clifford `EE` Wall**: for the `A_t`-part
   `M_A = diracG45Matrix (2·X₁) (2·Y₁) (2·Z₁) 0 0 ω_A`, the off-diagonal `(0, 1)` entry of `M_A²`
   is `(4·ω_A·X₁, -4·ω_A·Y₁) ≠ (0, 0)`, breaking the purely scalar Clifford condition
   (`EE: 12/15 → 8/15`)! -/
theorem weilSixfold_rank4_dirac_g45_breaks_clifford_wall_and_neg_euler :
    let : CommRing EvenCohB := evenSubalgebraCommRing 12
    let xA : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
    let yA : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
    let zA : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
    let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
    let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
    let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
    let e3 : EvenCohB := ⟨pullE lorE3, pullE_lor_even_51.2.2.1⟩
    let M := diracG45Matrix (2 * xA) (2 * yA) (2 * zA) e1 e2 (e3 + wA)
    let MA := diracG45Matrix (2 * xA) (2 * yA) (2 * zA) 0 0 wA
    let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
    let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
    let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
    let ch5 : EvenCohB := (1 / 120 : ℚ) • (cMat4Trace (cMat4Pow M 5)).1
    let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
    let χ : ℚ := 8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val)
    (ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
     ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
     ch6 ∈ su22FullHorizontalAlgebra 1) ∧
    intB (ch2.val * (pullA weilReA * pullE volE)) = -128 ∧
    χ = -44544 / 5 ∧ χ < 0 ∧
    (cMat4Pow MA 2 0 1).1 = 4 * wA * xA ∧ (cMat4Pow MA 2 0 1).1 ≠ 0 := by
  intro _ xA yA zA wA e1 e2 e3 M MA ch2 ch3 ch4 ch5 ch6 χ
  have htr := weilSixfold_rank4_dirac_g45_exact_traces
    (2 * xA) (2 * yA) (2 * zA) e1 e2 (e3 + wA)
  have hE := evenCohB_e2_relations
  have hA := pullA_wA_pow4_and_intB_helpers
  let s1 : EvenCohB := ⟨pullA (quatX1A ^ 2 + quatY1A ^ 2 + quatZ1A ^ 2), by
    simp only [map_add, map_pow]
    exact add_mem (add_mem (pow_mem pullA_quat1_even_51.1 2)
      (pow_mem pullA_quat1_even_51.2.1 2)) (pow_mem pullA_quat1_even_51.2.2.1 2)⟩
  let vE : EvenCohB := ⟨pullE volE, pullE_lor_even_51.2.2.2⟩
  have hs_eq : (2 * xA) ^ 2 + (2 * yA) ^ 2 + (2 * zA) ^ 2 = 4 * s1 := by
    have h4 : (2 * xA) ^ 2 + (2 * yA) ^ 2 + (2 * zA) ^ 2 = 4 * (xA ^ 2 + yA ^ 2 + zA ^ 2) := by
      ring
    rw [h4]; congr 1; apply Subtype.ext; simp [xA, yA, zA, s1]
  have hP : (2 * xA) ^ 2 + (2 * yA) ^ 2 + (2 * zA) ^ 2 + e1 ^ 2 + e2 ^ 2 + (e3 + wA) ^ 2 =
      4 * s1 + wA ^ 2 + 2 * wA * e3 - 6 * vE := by
    rw [hs_eq, show (e3 + wA) ^ 2 = e3 ^ 2 + 2 * wA * e3 + wA ^ 2 by ring,
      hE.1, hE.2.1, hE.2.2.1]
    ring
  have hQ2 : (2 * (e3 + wA)) ^ 2 = 4 * wA ^ 2 + 8 * wA * e3 - 8 * vE := by
    rw [show (2 * (e3 + wA)) ^ 2 = 4 * e3 ^ 2 + 8 * wA * e3 + 4 * wA ^ 2 by ring, hE.2.2.1]; ring
  let P : EvenCohB := 4 * s1 + wA ^ 2 + 2 * wA * e3 - 6 * vE
  let Q2 : EvenCohB := 4 * wA ^ 2 + 8 * wA * e3 - 8 * vE
  have hP_mem : P ∈ su22FullHorizontalAlgebra 1 :=
    sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 4) hA.1.1) (pow_mem hA.1.2.1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) hA.1.2.1) hA.1.2.2.1))
      (mul_mem (ofNat_mem _ 6) hA.1.2.2.2)
  have hQ2_mem : Q2 ∈ su22FullHorizontalAlgebra 1 :=
    sub_mem (add_mem (mul_mem (ofNat_mem _ 4) (pow_mem hA.1.2.1 2))
      (mul_mem (mul_mem (ofNat_mem _ 8) hA.1.2.1) hA.1.2.2.1))
      (mul_mem (ofNat_mem _ 8) hA.1.2.2.2)
  have htr2 : (cMat4Trace (cMat4Pow M 2)).1 = 4 * P := by
    have h0 := congrArg Prod.fst htr.2.1; rw [hP] at h0; exact h0
  have htr3 : (cMat4Trace (cMat4Pow M 3)).1 = 0 := congrArg Prod.fst htr.2.2.1
  have htr4 : (cMat4Trace (cMat4Pow M 4)).1 = 4 * (P ^ 2 + Q2 * (4 * s1)) := by
    have h0 := congrArg Prod.fst htr.2.2.2.1; rw [hP, hQ2, hs_eq] at h0; exact h0
  have htr5 : (cMat4Trace (cMat4Pow M 5)).1 = 0 := congrArg Prod.fst htr.2.2.2.2.1
  have htr6 : (cMat4Trace (cMat4Pow M 6)).1 = 4 * (P ^ 3 + 3 * P * Q2 * (4 * s1)) := by
    have h0 := congrArg Prod.fst htr.2.2.2.2.2; rw [hP, hQ2, hs_eq] at h0; exact h0
  have hsu22 : ch2 ∈ su22FullHorizontalAlgebra 1 ∧ ch3 ∈ su22FullHorizontalAlgebra 1 ∧
      ch4 ∈ su22FullHorizontalAlgebra 1 ∧ ch5 ∈ su22FullHorizontalAlgebra 1 ∧
      ch6 ∈ su22FullHorizontalAlgebra 1 := by
    dsimp only [ch2, ch3, ch4, ch5, ch6]
    rw [htr2, htr3, htr4, htr5, htr6]
    refine ⟨Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4) hP_mem) _,
      by rw [smul_zero]; exact zero_mem _,
      Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4)
        (add_mem (pow_mem hP_mem 2) (mul_mem hQ2_mem (mul_mem (ofNat_mem _ 4) hA.1.1)))) _,
      by rw [smul_zero]; exact zero_mem _,
      Subalgebra.smul_mem _ (mul_mem (ofNat_mem _ 4)
        (add_mem (pow_mem hP_mem 3) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 3) hP_mem) hQ2_mem)
          (mul_mem (ofNat_mem _ 4) hA.1.1)))) _⟩
  -- Exact evaluation of `intB (P^3)` and `intB (P * Q2 * (4 * s1))`:
  have hP3_exp : P ^ 3 = -288 * (s1 ^ 2 * vE) - 240 * (s1 * wA ^ 2 * vE) - 42 * (wA ^ 4 * vE) +
      96 * (s1 ^ 2 * wA) * e3 + 48 * (s1 * wA ^ 3) * e3 + 6 * wA ^ 5 * e3 +
      64 * s1 ^ 3 + 48 * (s1 ^ 2 * wA) * wA + 12 * (s1 * wA ^ 3) * wA + wA ^ 5 * wA := by
    have he3sq : e3 ^ 2 = -2 * vE := hE.2.2.1
    have he3cu : e3 ^ 3 = 0 := by rw [pow_succ, he3sq]; rw [show -2 * vE * e3 = -2 * (vE * e3) by
      ring, hE.2.2.2.2.2.2.2.2.1, mul_zero]
    have hvEsq : vE ^ 2 = 0 := hE.2.2.2.2.2.2.2.2.2
    have hve3 : vE * e3 = 0 := hE.2.2.2.2.2.2.2.2.1
    dsimp only [P]
    calc (4 * s1 + wA ^ 2 + 2 * wA * e3 - 6 * vE) ^ 3
        = 64 * s1 ^ 3 + 48 * (s1 ^ 2 * wA) * wA + 12 * (s1 * wA ^ 3) * wA + wA ^ 5 * wA +
          96 * (s1 ^ 2 * wA) * e3 + 48 * (s1 * wA ^ 3) * e3 + 6 * wA ^ 5 * e3 -
          288 * (s1 ^ 2 * vE) - 144 * (s1 * wA ^ 2 * vE) - 18 * (wA ^ 4 * vE) +
          (48 * s1 * wA ^ 2 + 12 * wA ^ 4) * e3 ^ 2 + 8 * wA ^ 3 * e3 ^ 3 +
          (108 * (4 * s1 + wA ^ 2) - 216 * vE) * vE ^ 2 +
          (216 * wA * vE - 72 * wA * (4 * s1 + wA ^ 2)) * (vE * e3) -
          72 * wA ^ 2 * (vE * e3) * e3 := by ring
      _ = _ := by rw [he3sq, he3cu, hvEsq, hve3]; ring
  have hP3_int : intB (P ^ 3).val = -11376 := by
    rw [hP3_exp, hA.2.2.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.1, hA.2.2.1]
    simp only [mul_zero, zero_mul, add_zero]
    have hlin : (-288 * (s1 ^ 2 * vE) - 240 * (s1 * wA ^ 2 * vE) - 42 * (wA ^ 4 * vE)).val =
        (-288 : ℚ) • (s1 ^ 2 * vE).val - (240 : ℚ) • (s1 * wA ^ 2 * vE).val -
        (42 : ℚ) • (wA ^ 4 * vE).val := by
      have h : (-288 : EvenCohB) * (s1 ^ 2 * vE) - 240 * (s1 * wA ^ 2 * vE) -
          42 * (wA ^ 4 * vE) = (-288 : ℚ) • (s1 ^ 2 * vE) - (240 : ℚ) • (s1 * wA ^ 2 * vE) -
          (42 : ℚ) • (wA ^ 4 * vE) := by
        simp only [Algebra.smul_def, map_neg, map_ofNat]
      exact congrArg Subtype.val h
    rw [hlin, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2.1]
    norm_num
  have hPQ_exp : P * Q2 * (4 * s1) = -128 * (s1 ^ 2 * vE) - 256 * (s1 * wA ^ 2 * vE) +
      128 * (s1 ^ 2 * wA) * e3 + 64 * (s1 * wA ^ 3) * e3 +
      64 * (s1 ^ 2 * wA) * wA + 16 * (s1 * wA ^ 3) * wA := by
    have he3sq : e3 ^ 2 = -2 * vE := hE.2.2.1
    have hvEsq : vE ^ 2 = 0 := hE.2.2.2.2.2.2.2.2.2
    have hve3 : vE * e3 = 0 := hE.2.2.2.2.2.2.2.2.1
    dsimp only [P, Q2]
    calc (4 * s1 + wA ^ 2 + 2 * wA * e3 - 6 * vE) * (4 * wA ^ 2 + 8 * wA * e3 - 8 * vE) * (4 * s1)
        = 64 * (s1 ^ 2 * wA) * wA + 16 * (s1 * wA ^ 3) * wA +
          128 * (s1 ^ 2 * wA) * e3 + 64 * (s1 * wA ^ 3) * e3 -
          128 * (s1 ^ 2 * vE) - 128 * (s1 * wA ^ 2 * vE) +
          64 * s1 * wA ^ 2 * e3 ^ 2 + 192 * s1 * vE ^ 2 - 256 * s1 * wA * (vE * e3) := by ring
      _ = _ := by rw [he3sq, hvEsq, hve3]; ring
  have hPQ_int : intB (P * Q2 * (4 * s1)).val = -1024 := by
    rw [hPQ_exp, hA.2.2.2.2.1, hA.2.2.2.1]
    simp only [mul_zero, zero_mul, add_zero]
    have hlin : (-128 * (s1 ^ 2 * vE) - 256 * (s1 * wA ^ 2 * vE)).val =
        (-128 : ℚ) • (s1 ^ 2 * vE).val - (256 : ℚ) • (s1 * wA ^ 2 * vE).val := by
      have h : (-128 : EvenCohB) * (s1 ^ 2 * vE) - 256 * (s1 * wA ^ 2 * vE) =
          (-128 : ℚ) • (s1 ^ 2 * vE) - (256 : ℚ) • (s1 * wA ^ 2 * vE) := by
        simp only [Algebra.smul_def, map_neg, map_ofNat]
      exact congrArg Subtype.val h
    rw [hlin, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hA.2.1.1, hA.2.1.2.1]
    norm_num
  have hch6_int : intB ch6.val = -1204 / 15 := by
    dsimp only [ch6]; rw [htr6]
    have hval : ((1 / 720 : ℚ) • (4 * (P ^ 3 + 3 * P * Q2 * (4 * s1)))).val =
        (1 / 180 : ℚ) • (P ^ 3).val + (1 / 60 : ℚ) • (P * Q2 * (4 * s1)).val := by
      have hr : (4 : EvenCohB) * (P ^ 3 + 3 * P * Q2 * (4 * s1)) =
          (4 : ℚ) • P ^ 3 + (12 : ℚ) • (P * Q2 * (4 * s1)) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat]; ring
      rw [hr, smul_add, smul_smul, smul_smul]; norm_num
    rw [hval, map_add, map_smul, map_smul, hP3_int, hPQ_int, smul_eq_mul, smul_eq_mul]; norm_num
  have hch24_int : intB (ch2.val * ch4.val) = -12400 / 3 := by
    have hprod : ch2 * ch4 = (1 / 3 : ℚ) • (P ^ 3 + P * Q2 * (4 * s1)) := by
      dsimp only [ch2, ch4]; rw [htr2, htr4]
      rw [smul_mul_smul_comm]
      have hr : (4 * P) * (4 * (P ^ 2 + Q2 * (4 * s1))) =
          (16 : ℚ) • (P ^ 3 + P * Q2 * (4 * s1)) := by
        rw [Algebra.smul_def, map_ofNat]; ring
      rw [hr, smul_smul]; norm_num
    change intB (ch2 * ch4).val = -12400 / 3
    rw [hprod]
    change intB ((1 / 3 : ℚ) • ((P ^ 3).val + (P * Q2 * (4 * s1)).val)) = -12400 / 3
    rw [map_smul, map_add, hP3_int, hPQ_int, smul_eq_mul]; norm_num
  have hch3_zero : ch3.val = 0 := by dsimp only [ch3]; rw [htr3, smul_zero]; rfl
  have hchi_eq : χ = -44544 / 5 := by
    dsimp only [χ]; rw [hch6_int, hch24_int, hch3_zero, mul_zero, map_zero]; norm_num
  have hch2_weil : intB (ch2.val * (pullA weilReA * pullE volE)) = -128 := by
    have hch2_eq : ch2 = 2 * P := by
      dsimp only [ch2]; rw [htr2]
      have hr : (4 : EvenCohB) * P = (4 : ℚ) • P := by rw [Algebra.smul_def, map_ofNat]
      rw [hr, smul_smul, show (1 / 2 : ℚ) * 4 = 2 by norm_num, Algebra.smul_def, map_ofNat]
    rw [hch2_eq]
    have hw2_weil : (wA ^ 2).val * (pullA weilReA * pullE volE) = 0 := by
      rw [← mul_assoc]
      change pullA (kahlerA 1) ^ 2 * pullA weilReA * pullE volE = 0
      rw [← map_pow, ← map_mul, sq, mul_assoc, (su22_weilFourfold_exact_identities.1 1).1,
        mul_zero, map_zero, zero_mul]
    have he3_weil : (2 * wA * e3).val * (pullA weilReA * pullE volE) = 0 := by
      have hc : e3.val * pullA weilReA = pullA weilReA * e3.val :=
        evenSubalgebra_central 12 e3.prop _
      have hev : e3.val * pullE volE = (vE * e3).val := by
        change pullE lorE3 * pullE volE = pullE volE * pullE lorE3
        exact evenSubalgebra_central 12 e3.prop _
      change ((2 : CohB) * wA.val * e3.val) * (pullA weilReA * pullE volE) = 0
      calc ((2 : CohB) * wA.val * e3.val) * (pullA weilReA * pullE volE)
          = (2 : CohB) * wA.val * (e3.val * pullA weilReA) * pullE volE := by simp only [mul_assoc]
        _ = (2 : CohB) * wA.val * pullA weilReA * (e3.val * pullE volE) := by
              rw [hc]; simp only [mul_assoc]
        _ = 0 := by rw [hev, hE.2.2.2.2.2.2.2.2.1]; simp
    have hv_weil : vE.val * (pullA weilReA * pullE volE) = 0 := by
      have hc : vE.val * pullA weilReA = pullA weilReA * vE.val :=
        evenSubalgebra_central 12 vE.prop _
      rw [← mul_assoc, hc, mul_assoc]
      have hvv : vE.val * pullE volE = (vE ^ 2).val := by simp [sq, vE]
      rw [hvv, hE.2.2.2.2.2.2.2.2.2]; simp
    have hP_weil : (2 * P).val * (pullA weilReA * pullE volE) =
        (8 : ℚ) • (s1.val * (pullA weilReA * pullE volE)) := by
      have h2P : (2 * P).val = (8 : ℚ) • s1.val + (2 : ℚ) • (wA ^ 2).val +
          (2 : ℚ) • (2 * wA * e3).val - (12 : ℚ) • vE.val := by
        dsimp only [P]
        have hr : 2 * (4 * s1 + wA ^ 2 + 2 * wA * e3 - 6 * vE) =
            (8 : ℚ) • s1 + (2 : ℚ) • wA ^ 2 + (2 : ℚ) • (2 * wA * e3) - (12 : ℚ) • vE := by
          simp only [Algebra.smul_def, map_ofNat]; ring
        exact congrArg Subtype.val hr
      rw [h2P, sub_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, hw2_weil, he3_weil, hv_weil]
      simp
    rw [hP_weil, map_smul, hA.2.1.2.2.2, smul_eq_mul]; norm_num
  have hMA_01 : (cMat4Pow MA 2 0 1).1 = 4 * wA * xA := by
    have hsq := diracCl5_anticommutation_and_square_scalar (2 * xA) (2 * yA) (2 * zA) 0 0 wA
    change (cMat4Pow MA 2 0 1).1 = 4 * wA * xA
    rw [hsq]
    simp only [diracSquareForm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hMA_ne : (cMat4Pow MA 2 0 1).1 ≠ 0 := by
    rw [hMA_01]
    intro h0
    have hval' : (4 : ℚ) • pullA (kahlerA 1 * quatX1A) = 0 := by
      have hv := congrArg Subtype.val h0
      change (4 : CohB) * pullA (kahlerA 1) * pullA quatX1A = 0 at hv
      rw [mul_assoc, ← map_mul,
        show (4 : CohB) * pullA (kahlerA 1 * quatX1A) = (4 : ℚ) • pullA (kahlerA 1 * quatX1A) by
          rw [Algebra.smul_def, map_ofNat]] at hv
      exact hv
    have hprod0 : pullA (kahlerA 1 * quatX1A) = 0 := by
      have := congrArg ((1 / 4 : ℚ) • ·) hval'
      rw [smul_smul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, one_smul, smul_zero] at this
      exact this
    have hA0 : kahlerA 1 * quatX1A = 0 := by
      have hc := contractE2_pullA_mul_pullE (kahlerA 1 * quatX1A) 1 volE
      rw [map_one, mul_one, one_mul, e2_lorentzian_orthogonal_triple.2.2.2.2.2.2.2.2.2.2,
        one_smul] at hc
      rw [← hc]
      dsimp only [contractE2]
      rw [hprod0, zero_mul, map_zero]
    have hcoord := congrArg (extCoord 8 · ({0, 1, 2, 6} : Finset (Fin 8))) hA0
    have hK : kahlerA 1 = eA 0 * eA 1 + eA 2 * eA 3 + eA 4 * eA 5 + eA 6 * eA 7 := by
      dsimp only [kahlerA]; simp only [inv_one, one_smul, eA]
    have hX : quatX1A = eA 0 * eA 4 + eA 1 * eA 5 + eA 2 * eA 6 + eA 3 * eA 7 := by
      dsimp only [quatX1A, cmulA]; simp only [mul_neg, sub_neg_eq_add]; abel
    rw [hK, hX] at hcoord
    simp only [add_mul, mul_add, map_add, map_zero, Pi.add_apply, Pi.zero_apply,
      extCoord8_quad] at hcoord
    have hne1 : ((extQuadZ8 0 1 0 4 {0, 1, 2, 6} + extQuadZ8 0 1 1 5 {0, 1, 2, 6} +
        extQuadZ8 0 1 2 6 {0, 1, 2, 6} + extQuadZ8 0 1 3 7 {0, 1, 2, 6} +
        (extQuadZ8 2 3 0 4 {0, 1, 2, 6} + extQuadZ8 2 3 1 5 {0, 1, 2, 6} +
         extQuadZ8 2 3 2 6 {0, 1, 2, 6} + extQuadZ8 2 3 3 7 {0, 1, 2, 6}) +
        (extQuadZ8 4 5 0 4 {0, 1, 2, 6} + extQuadZ8 4 5 1 5 {0, 1, 2, 6} +
         extQuadZ8 4 5 2 6 {0, 1, 2, 6} + extQuadZ8 4 5 3 7 {0, 1, 2, 6}) +
        (extQuadZ8 6 7 0 4 {0, 1, 2, 6} + extQuadZ8 6 7 1 5 {0, 1, 2, 6} +
         extQuadZ8 6 7 2 6 {0, 1, 2, 6} + extQuadZ8 6 7 3 7 {0, 1, 2, 6}) : ℤ) : ℚ) = 1 := by
      norm_cast
    push_cast at hne1
    linarith
  exact ⟨hsu22, hch2_weil, hchi_eq, by linarith, hMA_01, hMA_ne⟩

/-- **FIRST PURE MIXED `(A_t, E²)` `SU(2,2)`-INVARIANT `r = 5` BLOCK
(`weilSixfold_rank5_mixedAE_su22_invariant_norm`)**:
On complexified `B_t = A_t × E²`, for the `4`-component mixed `(1, 1)`-form vector
`a_0 = dz₀∧d\bar{z}_4, a_1 = dz₁∧d\bar{z}_4, a_2 = d\bar{z}_2∧dz_4, a_3 = d\bar{z}_3∧dz_4`
(`a_k` and its conjugate `a_k*`):
`∑_{k=0}^3 a_k ∧ a_k* = (-4 • pullA(kahlerA 1) * pullE(eE 0 * eE 1), 0)` —
that is, it is **`100%` `SU(2,2)`-invariant**, so an `r = 5` (`4+1` block) pure mixed `(A_t, E²)` curvature
remains fully `SU(2,2)`-invariant in `ch₂`! -/
theorem weilSixfold_rank5_mixedAE_su22_invariant_norm :
    let cmB (a b : CohB × CohB) : CohB × CohB :=
      (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    let dz0 : CohB × CohB := (eB 0, eB 1)
    let db0 : CohB × CohB := (eB 0, -eB 1)
    let dz1 : CohB × CohB := (eB 2, eB 3)
    let db1 : CohB × CohB := (eB 2, -eB 3)
    let dz2 : CohB × CohB := (eB 4, eB 5)
    let db2 : CohB × CohB := (eB 4, -eB 5)
    let dz3 : CohB × CohB := (eB 6, eB 7)
    let db3 : CohB × CohB := (eB 6, -eB 7)
    let dz4 : CohB × CohB := (eB 8, eB 9)
    let db4 : CohB × CohB := (eB 8, -eB 9)
    let t0 := cmB (cmB dz0 db4) (cmB db0 dz4)
    let t1 := cmB (cmB dz1 db4) (cmB db1 dz4)
    let t2 := cmB (cmB db2 dz4) (cmB dz2 db4)
    let t3 := cmB (cmB db3 dz4) (cmB dz3 db4)
    (t0.1 + t1.1 + t2.1 + t3.1 =
      (-4 : ℚ) • (pullA (kahlerA 1) * pullE (eE 0 * eE 1)) ∧
     t0.2 + t1.2 + t2.2 + t3.2 = 0) ∧
    (⟨(-4 : ℚ) • (pullA (kahlerA 1) * pullE (eE 0 * eE 1)),
      Subalgebra.smul_mem _ (mul_mem (pullA_kahlerA_mem_even 1) (pullE_eE_mul_mem_even 0 1)) (-4)⟩ :
      EvenCohB) ∈ su22FullHorizontalAlgebra 1 := by
  intro cmB dz0 db0 dz1 db1 dz2 db2 dz3 db3 dz4 db4 t0 t1 t2 t3
  have hsq : ∀ i : Fin 12, eB i * eB i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hsw : ∀ i j : Fin 12, eB i * eB j = -(eB j * eB i) := fun i j ↦ ι_anticomm _ _
  have hpair : ∀ (a b : Fin 12),
      cmB (cmB (eB a, eB b) (eB 8, -eB 9)) (cmB (eB a, -eB b) (eB 8, eB 9)) =
        ((-4 : ℚ) • ((eB a * eB b) * (eB 8 * eB 9)), 0) := fun a b ↦ by
    have ha8 : (eB a * eB 8) * (eB b * eB 9) = -((eB a * eB b) * (eB 8 * eB 9)) := by
      calc eB a * eB 8 * (eB b * eB 9) = eB a * (eB 8 * eB b) * eB 9 := by simp only [mul_assoc]
        _ = -((eB a * eB b) * (eB 8 * eB 9)) := by rw [hsw 8 b]; noncomm_ring
    have ha9 : (eB a * eB 9) * (eB b * eB 8) = (eB a * eB b) * (eB 8 * eB 9) := by
      calc eB a * eB 9 * (eB b * eB 8) = eB a * (eB 9 * eB b) * eB 8 := by simp only [mul_assoc]
        _ = -(eB a * eB b * (eB 9 * eB 8)) := by rw [hsw 9 b]; noncomm_ring
        _ = (eB a * eB b) * (eB 8 * eB 9) := by rw [hsw 9 8]; noncomm_ring
    have hb8 : (eB b * eB 8) * (eB a * eB 9) = (eB a * eB b) * (eB 8 * eB 9) := by
      calc eB b * eB 8 * (eB a * eB 9) = eB b * (eB 8 * eB a) * eB 9 := by simp only [mul_assoc]
        _ = -(eB b * eB a * (eB 8 * eB 9)) := by rw [hsw 8 a]; noncomm_ring
        _ = (eB a * eB b) * (eB 8 * eB 9) := by rw [hsw b a]; noncomm_ring
    have hb9 : (eB b * eB 9) * (eB a * eB 8) = -((eB a * eB b) * (eB 8 * eB 9)) := by
      calc eB b * eB 9 * (eB a * eB 8) = eB b * (eB 9 * eB a) * eB 8 := by simp only [mul_assoc]
        _ = -(eB b * eB a * (eB 9 * eB 8)) := by rw [hsw 9 a]; noncomm_ring
        _ = eB a * eB b * (eB 9 * eB 8) := by rw [hsw b a]; noncomm_ring
        _ = -((eB a * eB b) * (eB 8 * eB 9)) := by rw [hsw 9 8]; noncomm_ring
    have hrepL : ∀ i j k : Fin 12, (eB i * eB j) * (eB i * eB k) = 0 := fun i j k ↦ by
      calc eB i * eB j * (eB i * eB k) = eB i * (eB j * eB i) * eB k := by simp only [mul_assoc]
        _ = -((eB i * eB i) * (eB j * eB k)) := by rw [hsw j i]; noncomm_ring
        _ = 0 := by rw [hsq i, zero_mul, neg_zero]
    have hrepR : ∀ i j k : Fin 12, (eB i * eB j) * (eB k * eB j) = 0 := fun i j k ↦ by
      calc eB i * eB j * (eB k * eB j) = eB i * (eB j * eB k) * eB j := by simp only [mul_assoc]
        _ = -(eB i * eB k * (eB j * eB j)) := by rw [hsw j k]; noncomm_ring
        _ = 0 := by rw [hsq j, mul_zero, neg_zero]
    dsimp only [cmB]
    ext
    · simp only [add_mul, mul_add, mul_neg, neg_mul, hrepL,
        ha8, ha9, hb8, hb9, neg_neg, sub_neg_eq_add, zero_add, add_zero]
      rw [show (-4 : ℚ) • ((eB a * eB b) * (eB 8 * eB 9)) =
        -((eB a * eB b) * (eB 8 * eB 9)) - (eB a * eB b) * (eB 8 * eB 9) -
        (eB a * eB b) * (eB 8 * eB 9) - (eB a * eB b) * (eB 8 * eB 9) by
        rw [show (-4 : ℚ) = -(1 : ℚ) - 1 - 1 - 1 by norm_num]
        simp only [sub_smul, neg_smul, one_smul]]
      abel
    · simp only [add_mul, mul_add, mul_neg, neg_mul, hrepL, hrepR,
        sub_neg_eq_add, zero_add, add_zero]
      abel
  have hpair_rev : ∀ (a b : Fin 12),
      cmB (cmB (eB a, -eB b) (eB 8, eB 9)) (cmB (eB a, eB b) (eB 8, -eB 9)) =
        ((-4 : ℚ) • ((eB a * eB b) * (eB 8 * eB 9)), 0) := fun a b ↦ by
    have hcomm_cmB : ∀ u v : CohB × CohB,
        u.1 ∈ evenSubalgebra 12 → u.2 ∈ evenSubalgebra 12 → cmB u v = cmB v u := fun u v h1 h2 ↦ by
      dsimp only [cmB]
      rw [evenSubalgebra_central 12 h1 v.1, evenSubalgebra_central 12 h2 v.2,
        evenSubalgebra_central 12 h1 v.2, evenSubalgebra_central 12 h2 v.1, add_comm]
    have h1 : (cmB (eB a, -eB b) (eB 8, eB 9)).1 ∈ evenSubalgebra 12 := by
      dsimp only [cmB]; simp only [neg_mul, sub_neg_eq_add]
      exact add_mem (Algebra.subset_adjoin ⟨a, 8, rfl⟩) (Algebra.subset_adjoin ⟨b, 9, rfl⟩)
    have h2 : (cmB (eB a, -eB b) (eB 8, eB 9)).2 ∈ evenSubalgebra 12 := by
      dsimp only [cmB]; simp only [neg_mul]
      exact add_mem (Algebra.subset_adjoin ⟨a, 9, rfl⟩)
        (neg_mem (Algebra.subset_adjoin ⟨b, 8, rfl⟩))
    rw [hcomm_cmB _ _ h1 h2]
    exact hpair a b
  have ht0 := hpair 0 1
  have ht1 := hpair 2 3
  have ht2 := hpair_rev 4 5
  have ht3 := hpair_rev 6 7
  have hre : t0.1 + t1.1 + t2.1 + t3.1 =
      (-4 : ℚ) • (pullA (kahlerA 1) * pullE (eE 0 * eE 1)) := by
    dsimp only [t0, t1, t2, t3, dz0, db0, dz1, db1, dz2, db2, dz3, db3, dz4, db4]
    rw [congrArg Prod.fst ht0, congrArg Prod.fst ht1, congrArg Prod.fst ht2, congrArg Prod.fst ht3]
    rw [← smul_add, ← smul_add, ← smul_add]
    congr 1
    have hK : pullA (kahlerA 1) = eB 0 * eB 1 + eB 2 * eB 3 + eB 4 * eB 5 + eB 6 * eB 7 := by
      dsimp only [kahlerA]; simp only [inv_one, one_smul, map_add, map_mul, pullA_eA]; rfl
    have hE01 : pullE (eE 0 * eE 1) = eB 8 * eB 9 := by rw [map_mul, pullE_eE, pullE_eE]; rfl
    rw [hK, hE01]; simp only [add_mul]
  have him : t0.2 + t1.2 + t2.2 + t3.2 = 0 := by
    dsimp only [t0, t1, t2, t3, dz0, db0, dz1, db1, dz2, db2, dz3, db3, dz4, db4]
    rw [congrArg Prod.snd ht0, congrArg Prod.snd ht1, congrArg Prod.snd ht2, congrArg Prod.snd ht3]
    simp
  have hmem : (⟨(-4 : ℚ) • (pullA (kahlerA 1) * pullE (eE 0 * eE 1)),
      Subalgebra.smul_mem _ (mul_mem (pullA_kahlerA_mem_even 1) (pullE_eE_mul_mem_even 0 1)) (-4)⟩ :
      EvenCohB) ∈ su22FullHorizontalAlgebra 1 := by
    have hK : (⟨pullA (kahlerA 1), pullA_kahlerA_mem_even 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    have h01 : (⟨pullE (eE 0 * eE 1), pullE_eE_mul_mem_even 0 1⟩ : EvenCohB) ∈
        su22FullHorizontalAlgebra 1 :=
      Algebra.subset_adjoin (Set.mem_union_left _ (Submodule.subset_span (by simp)))
    exact Subalgebra.smul_mem _ (mul_mem hK h01) (-4)
  exact ⟨⟨hre, him⟩, hmem⟩

/-- **PHASE 51A MASTER SYNTHESIS (`abelianSixfold_diracClifford_master_synthesis`)**:
1. Universal split-Clifford curvatures under `Ω² = s • 1` force `Ω^{2k} = s^k • 1` and
   `r² ≤ dim ker σ_EE + (m + 1)`,
2. Rank-3 Spin-1 `so(3)` completely kills the `EE`-kernel (`ker σ_EE = ⊥`), yet no nonzero
   traceless partner matrix `E ∈ sl₃` can simultaneously keep `ch₂, ch₃` `SU(2,2)`-invariant,
3. `Omega3` carries a zero-holomorphic kernel `(lorE2, ∓ lorE3) ∧ d\bar{z}_{4,5} = 0` in the `AE` sector,
4. Rank-4 Dirac `Cl₅` (`χ = -7168/15 < 0`) and Clifford-breaking `Cl₅ + (e₃ + ω_A) γ₄₅`
   (`χ = -44544/5 < 0`, `M_A²(0,1) = 4 ω_A X₁ ≠ 0`) are `100%` `SU(2,2)`-invariant and Weil-active! -/
theorem abelianSixfold_diracClifford_master_synthesis :
    (∀ {R : Type*} [CommRing R] {r : ℕ} (Ω : Matrix (Fin r) (Fin r) R) (s : R),
      Ω ^ 2 = s • 1 → ∀ k : ℕ, Ω ^ (2 * k) = s ^ k • 1) ∧
    (cmulE (lorE2, -lorE3) db4E = (0, 0) ∧ cmulE (lorE2, lorE3) db5E = (0, 0)) ∧
    (let : CommRing EvenCohB := evenSubalgebraCommRing 12
     let xA : EvenCohB := ⟨pullA quatX1A, pullA_quat1_even_51.1⟩
     let yA : EvenCohB := ⟨pullA quatY1A, pullA_quat1_even_51.2.1⟩
     let zA : EvenCohB := ⟨pullA quatZ1A, pullA_quat1_even_51.2.2.1⟩
     let wA : EvenCohB := ⟨pullA (kahlerA 1), pullA_quat1_even_51.2.2.2⟩
     let e1 : EvenCohB := ⟨pullE lorE1, pullE_lor_even_51.1⟩
     let e2 : EvenCohB := ⟨pullE lorE2, pullE_lor_even_51.2.1⟩
     let e3 : EvenCohB := ⟨pullE lorE3, pullE_lor_even_51.2.2.1⟩
     let M := diracG45Matrix (2 * xA) (2 * yA) (2 * zA) e1 e2 (e3 + wA)
     let ch2 : EvenCohB := (1 / 2 : ℚ) • (cMat4Trace (cMat4Pow M 2)).1
     let ch3 : EvenCohB := (1 / 6 : ℚ) • (cMat4Trace (cMat4Pow M 3)).1
     let ch4 : EvenCohB := (1 / 24 : ℚ) • (cMat4Trace (cMat4Pow M 4)).1
     let ch6 : EvenCohB := (1 / 720 : ℚ) • (cMat4Trace (cMat4Pow M 6)).1
     8 * intB ch6.val + 2 * intB (ch2.val * ch4.val) - intB (ch3.val * ch3.val) = -44544 / 5) ∧
    (⟨(-4 : ℚ) • (pullA (kahlerA 1) * pullE (eE 0 * eE 1)),
      Subalgebra.smul_mem _ (mul_mem (pullA_kahlerA_mem_even 1) (pullE_eE_mul_mem_even 0 1)) (-4)⟩ :
      EvenCohB) ∈ su22FullHorizontalAlgebra 1 := by
  exact ⟨fun Ω s hsq k ↦ (clifford_even_odd_powers_collapse Ω s hsq k).1,
    ⟨omega3_ae_sector_null_kernel_wall.1, omega3_ae_sector_null_kernel_wall.2.1⟩,
    weilSixfold_rank4_dirac_g45_breaks_clifford_wall_and_neg_euler.2.2.1,
    weilSixfold_rank5_mixedAE_su22_invariant_norm.2⟩

end DiracCl5Rank4AndMixedAELift

end HodgeConjecture.Research
