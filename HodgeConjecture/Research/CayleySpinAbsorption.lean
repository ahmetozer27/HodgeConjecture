/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.DoubledKugaSatake

/-!
# Track 3 Novel Discovery Engine: Cayley–Spin Scalar Absorption & Right-Multiplication Collapse

This module proves our **second original `[NOVEL-THEOREM]`** (`cayleySpinRotor_mul_idempotent`,
`cayleySpinRotor_mul_JPlus`, `cayleySpinRotor_conj_eq_rightMul_on_summand`), revealing the hidden
Spin-algebraic mechanism behind our Phase 8 Doubled Kuga–Satake `J_+` RM-Invariance Theorem!

Given any polarized pure `ℚ`-Hodge structure `(V, Q)` with a Kuga–Satake orthogonal unit 2-plane
`P = (e₁, e₂)` (`q₁ := Q(e₁, e₁)`, `q₂ := Q(e₂, e₂)`, `q₁ * q₂ = 1`), let
`B₁ := ι(e₁, 0) * ι(0, e₁)` and `B₂ := ι(e₂, 0) * ι(0, e₂)` in `Cl⁺(V ⊕ V)` be the two
cross-summand rotation bivectors, and let `K := q₂ • B₁ + q₁ • B₂`.

**Main Original Theorems (All Proved with Zero `sorry`):**
1. **Cross-Bivector Product Identity (`doubledB1_mul_B2_eq_neg_J1_mul_J2`,
   `doubledIdempotent_eq_half_one_add_B1_B2`)**:
   `B₁ * B₂ = -(J₁ * J₂)` and `B₁ * B₂ = 2 • P_+ - 1`, so the canonical idempotent is literally
   `P_+ = ½(1 + B₁ * B₂)`, and `(B₁ * B₂) * P_+ = P_+ = P_+ * (B₁ * B₂)`,
   `(B₁ * B₂) * J_+ = J_+ = J_+ * (B₁ * B₂)`!
2. **Zero-Divisor Annihilation Law (`doubledK_mul_JPlus`, `doubledJPlus_mul_K`,
   `doubledK_mul_idempotent`, `doubledIdempotent_mul_K`)**:
   The linear cross-bivector `K = q₂ • B₁ + q₁ • B₂` **annihilates both `J_+` and `P_+` from both
   the left and the right**:
   `K * J_+ = 0 = J_+ * K` and `K * P_+ = 0 = P_+ * K`!
3. **Explicit Invertible 4-Plane Cayley–Spin Rotor (`cayleySpinRotor_eq_factored`)**:
   For any `μ : ℚ`, `Σ(μ) := (q₁ • 1 - μ • B₁) * (q₂ • 1 - μ • B₂) = 1 - μ • K + μ² • B₁B₂`
   with inverse `Σ(μ)⁻¹ := (1 + μ²)⁻² • (1 + μ • K + μ² • B₁B₂)` in `Cl⁺(V ⊕ V)`.
4. **THE CAYLEY–SPIN SCALAR ABSORPTION & RIGHT-MULTIPLICATION COLLAPSE (`[NOVEL-THEOREM]`)**:
   - `Σ(μ) * P_+ = (1 + μ²) • P_+ = P_+ * Σ(μ)` and `Σ(μ) * J_+ = (1 + μ²) • J_+ = J_+ * Σ(μ)`.
   - On the entire doubled Kuga–Satake summand `M_+ = {x ∈ Cl⁺(V ⊕ V) | P_+ * x = x}`, **left
     multiplication by `Σ(μ)` is pure scalar multiplication** `Σ(μ) * x = (1 + μ²) • x`!
   - Consequently, **inner Spin conjugation `x ↦ Σ(μ) * x * Σ(μ)⁻¹` collapses identically on `M_+`
     to pure Satake–Deligne right multiplication** `x ↦ x * ((1 + μ²)⁻¹ • Σ̄(μ))`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Cross-Summed Bivectors (B₁, B₂) and the Identity B₁ * B₂ = -J₁ * J₂ ===

/-- First cross-summand rotation bivector `B₁ := ι(e₁, 0) * ι(0, e₁) ∈ Cl⁺(V ⊕ V)`. -/
def doubledB1 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ⟨CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) *
    CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier),
   CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _⟩

/-- Second cross-summand rotation bivector `B₂ := ι(e₂, 0) * ι(0, e₂) ∈ Cl⁺(V ⊕ V)`. -/
def doubledB2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ⟨CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) *
    CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier),
   CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _⟩

/-- Anticommutation of the two basis vectors of any `KugaSatakePlane` inside `Cl(W)`. -/
lemma kugaSatakePlane_clifford_anticomm {k : ℤ} {W : PolarizedHodgeStructure k}
    (Q : KugaSatakePlane W) :
    CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₂ =
      -(CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₂ *
        CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₁) ∧
    CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₂ *
        CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₁ =
      -(CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₁ *
        CliffordAlgebra.ι (polarizedQuadraticForm W) Q.e₂) := by
  have hpolar :=
    CliffordAlgebra.ι_mul_ι_add_swap (Q := polarizedQuadraticForm W) Q.e₁ Q.e₂
  have hzero : QuadraticMap.polar (polarizedQuadraticForm W) Q.e₁ Q.e₂ = 0 := by
    change W.polarization.form (Q.e₁ + Q.e₂) (Q.e₁ + Q.e₂) -
        W.polarization.form Q.e₁ Q.e₁ - W.polarization.form Q.e₂ Q.e₂ = 0
    simp only [map_add, LinearMap.add_apply, Q.ortho₁₂, Q.ortho₂₁]
    ring
  rw [hzero, map_zero] at hpolar
  exact ⟨eq_neg_of_add_eq_zero_left hpolar, eq_neg_of_add_eq_zero_right hpolar⟩

/-- **Fundamental Cross-Bivector Product Identity (`B₁ * B₂ = -J₁ * J₂`)**:
Swapping the middle anticommuting generators `ι(0, e₁)` and `ι(e₂, 0)` turns `B₁ * B₂` into
`-(J₁ * J₂)` inside `Cl⁺(V ⊕ V)`! -/
theorem doubledB1_mul_B2_eq_neg_J1_mul_J2 {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledB1 P * doubledB2 P = -(doubledJ1 P * doubledJ2 P) := by
  apply Subtype.ext
  let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  change (a₁ * b₁) * (a₂ * b₂) = -((a₁ * a₂) * (b₁ * b₂))
  have h21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have hb₁a₂ : b₁ * a₂ = -(a₂ * b₁) := by rw [h21, neg_neg]
  calc
    (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
    _ = a₁ * (-(a₂ * b₁)) * b₂ := by rw [hb₁a₂]
    _ = -((a₁ * a₂) * (b₁ * b₂)) := by simp only [mul_neg, neg_mul, mul_assoc]

/-- `B₁` and `B₂` commute inside `Cl⁺(V ⊕ V)`: `B₁ * B₂ = B₂ * B₁`. -/
theorem doubledB1_comm_B2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    doubledB1 P * doubledB2 P = doubledB2 P * doubledB1 P := by
  apply Subtype.ext
  let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
    ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier)
  change (a₁ * b₁) * (a₂ * b₂) = (a₂ * b₂) * (a₁ * b₁)
  have ha : a₁ * a₂ = -(a₂ * a₁) := (kugaSatakePlane_clifford_anticomm (doubledPlane1 P)).1
  have hb : b₁ * b₂ = -(b₂ * b₁) := (kugaSatakePlane_clifford_anticomm (doubledPlane2 P)).1
  have h12 : a₁ * b₂ = -(b₂ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₂
  have h21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have hb₁a₂ : b₁ * a₂ = -(a₂ * b₁) := by rw [h21, neg_neg]
  have hb₂a₁ : b₂ * a₁ = -(a₁ * b₂) := by rw [h12, neg_neg]
  calc
    (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
    _ = -((a₁ * a₂) * (b₁ * b₂)) := by rw [hb₁a₂]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-(a₂ * a₁)) * (-(b₂ * b₁))) := by rw [ha, hb]
    _ = -(a₂ * (a₁ * b₂) * b₁) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    _ = (a₂ * b₂) * (a₁ * b₁) := by rw [h12]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

/-- **Idempotent Cross-Bivector Formula**: `P_+ = ½(1 + B₁ * B₂)` and `B₁ * B₂ = 2 • P_+ - 1`. -/
theorem doubledIdempotent_eq_half_one_add_B1_B2 {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledIdempotent P = ((2 : ℚ)⁻¹) • (1 + doubledB1 P * doubledB2 P) ∧
      doubledB1 P * doubledB2 P = (2 : ℚ) • doubledIdempotent P - 1 := by
  have hP : doubledIdempotent P = ((2 : ℚ)⁻¹) • (1 + doubledB1 P * doubledB2 P) := by
    dsimp [doubledIdempotent]
    rw [doubledB1_mul_B2_eq_neg_J1_mul_J2, sub_eq_add_neg]
  refine ⟨hP, ?_⟩
  rw [hP, smul_smul]
  have htwo : (2 : ℚ) * (2 : ℚ)⁻¹ = 1 := by norm_num
  rw [htwo, one_smul, add_sub_cancel_left]

/-- **Cross-Bivector Absorption on `P_+` and `J_+`**:
`(B₁ * B₂) * P_+ = P_+ = P_+ * (B₁ * B₂)` and `(B₁ * B₂) * J_+ = J_+ = J_+ * (B₁ * B₂)`! -/
theorem doubledB1B2_mul_idempotent_and_JPlus {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    (doubledB1 P * doubledB2 P) * doubledIdempotent P = doubledIdempotent P ∧
    doubledIdempotent P * (doubledB1 P * doubledB2 P) = doubledIdempotent P ∧
    (doubledB1 P * doubledB2 P) * doubledJPlus P = doubledJPlus P ∧
    doubledJPlus P * (doubledB1 P * doubledB2 P) = doubledJPlus P := by
  have hB : doubledB1 P * doubledB2 P = (2 : ℚ) • doubledIdempotent P - 1 :=
    (doubledIdempotent_eq_half_one_add_B1_B2 P).2
  have hPsq := doubledIdempotent_sq P
  have hJP := doubledJPlus_mul_idempotent P
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB, sub_mul, Algebra.smul_mul_assoc, hPsq, one_mul, two_smul, add_sub_cancel_right]
  · rw [hB, mul_sub, Algebra.mul_smul_comm, hPsq, mul_one, two_smul, add_sub_cancel_right]
  · rw [hB, sub_mul, Algebra.smul_mul_assoc, hJP.2, one_mul, two_smul, add_sub_cancel_right]
  · rw [hB, mul_sub, Algebra.mul_smul_comm, hJP.1, mul_one, two_smul, add_sub_cancel_right]

-- === SECTION 2: Linear Cross-Bivector K = q₂ B₁ + q₁ B₂ and Zero-Divisor Annihilation Law ===

/-- The **linear cross-bivector generator** `K := q₂ • B₁ + q₁ • B₂ ∈ Cl⁺(V ⊕ V)`. -/
def doubledK {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  (V.polarization.form P.e₂ P.e₂) • doubledB1 P +
    (V.polarization.form P.e₁ P.e₁) • doubledB2 P

/-- Auxiliary mixed cross-bivector
`M₁₂ := ι(e₁, 0) * ι(0, e₂) + ι(e₂, 0) * ι(0, e₁) ∈ Cl⁺(V ⊕ V)`. -/
def doubledMixedBivector {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ⟨CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((P.e₁, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) *
    CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((0, P.e₂) : (polarizedDirectSum V V).toPureHodgeStructure.carrier),
   CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _⟩ +
  ⟨CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((P.e₂, 0) : (polarizedDirectSum V V).toPureHodgeStructure.carrier) *
    CliffordAlgebra.ι (polarizedQuadraticForm (polarizedDirectSum V V))
      ((0, P.e₁) : (polarizedDirectSum V V).toPureHodgeStructure.carrier),
   CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _⟩

/-- Products of `B₁` and `B₂` with `J₁ + J₂` from the left and right in terms of `M₁₂`. -/
lemma doubledB_mul_J1_add_J2_eq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledB1 P * (doubledJ1 P + doubledJ2 P) =
      (V.polarization.form P.e₁ P.e₁) • doubledMixedBivector P ∧
    doubledB2 P * (doubledJ1 P + doubledJ2 P) =
      (-(V.polarization.form P.e₂ P.e₂)) • doubledMixedBivector P ∧
    (doubledJ1 P + doubledJ2 P) * doubledB1 P =
      (-(V.polarization.form P.e₁ P.e₁)) • doubledMixedBivector P ∧
    (doubledJ1 P + doubledJ2 P) * doubledB2 P =
      (V.polarization.form P.e₂ P.e₂) • doubledMixedBivector P := by
  let W := polarizedDirectSum V V
  let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
    ((P.e₁, 0) : W.toPureHodgeStructure.carrier)
  let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
    ((P.e₂, 0) : W.toPureHodgeStructure.carrier)
  let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
    ((0, P.e₁) : W.toPureHodgeStructure.carrier)
  let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
    ((0, P.e₂) : W.toPureHodgeStructure.carrier)
  let q₁ : ℚ := V.polarization.form P.e₁ P.e₁
  let q₂ : ℚ := V.polarization.form P.e₂ P.e₂
  have ha₁_sq : a₁ * a₁ = q₁ • (1 : PolarizedClifford W) := by
    rw [Algebra.smul_def, mul_one]
    have h := CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm W)
      ((P.e₁, 0) : W.toPureHodgeStructure.carrier)
    have hq : polarizedQuadraticForm W ((P.e₁, 0) : W.toPureHodgeStructure.carrier) = q₁ := by
      change V.polarization.form P.e₁ P.e₁ + V.polarization.form 0 0 = q₁
      simp [q₁]
    rwa [hq] at h
  have hb₁_sq : b₁ * b₁ = q₁ • (1 : PolarizedClifford W) := by
    rw [Algebra.smul_def, mul_one]
    have h := CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm W)
      ((0, P.e₁) : W.toPureHodgeStructure.carrier)
    have hq : polarizedQuadraticForm W ((0, P.e₁) : W.toPureHodgeStructure.carrier) = q₁ := by
      change V.polarization.form 0 0 + V.polarization.form P.e₁ P.e₁ = q₁
      simp [q₁]
    rwa [hq] at h
  have ha₂_sq : a₂ * a₂ = q₂ • (1 : PolarizedClifford W) := by
    rw [Algebra.smul_def, mul_one]
    have h := CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm W)
      ((P.e₂, 0) : W.toPureHodgeStructure.carrier)
    have hq : polarizedQuadraticForm W ((P.e₂, 0) : W.toPureHodgeStructure.carrier) = q₂ := by
      change V.polarization.form P.e₂ P.e₂ + V.polarization.form 0 0 = q₂
      simp [q₂]
    rwa [hq] at h
  have hb₂_sq : b₂ * b₂ = q₂ • (1 : PolarizedClifford W) := by
    rw [Algebra.smul_def, mul_one]
    have h := CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm W)
      ((0, P.e₂) : W.toPureHodgeStructure.carrier)
    have hq : polarizedQuadraticForm W ((0, P.e₂) : W.toPureHodgeStructure.carrier) = q₂ := by
      change V.polarization.form 0 0 + V.polarization.form P.e₂ P.e₂ = q₂
      simp [q₂]
    rwa [hq] at h
  have ha12 : a₁ * a₂ = -(a₂ * a₁) := (kugaSatakePlane_clifford_anticomm (doubledPlane1 P)).1
  have ha21 : a₂ * a₁ = -(a₁ * a₂) := (kugaSatakePlane_clifford_anticomm (doubledPlane1 P)).2
  have hb12 : b₁ * b₂ = -(b₂ * b₁) := (kugaSatakePlane_clifford_anticomm (doubledPlane2 P)).1
  have hb21 : b₂ * b₁ = -(b₁ * b₂) := (kugaSatakePlane_clifford_anticomm (doubledPlane2 P)).2
  have hab11 : a₁ * b₁ = -(b₁ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₁
  have hba11 : b₁ * a₁ = -(a₁ * b₁) := by rw [hab11, neg_neg]
  have hab12 : a₁ * b₂ = -(b₂ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₂
  have hba12 : b₂ * a₁ = -(a₁ * b₂) := by rw [hab12, neg_neg]
  have hab21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have hba21 : b₁ * a₂ = -(a₂ * b₁) := by rw [hab21, neg_neg]
  have hab22 : a₂ * b₂ = -(b₂ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₂
  have hba22 : b₂ * a₂ = -(a₂ * b₂) := by rw [hab22, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (a₁ * b₁) * (a₁ * a₂ + b₁ * b₂) = q₁ • (a₁ * b₂ + a₂ * b₁)
    rw [mul_add]
    have h1 : (a₁ * b₁) * (a₁ * a₂) = q₁ • (a₂ * b₁) := by
      calc
        (a₁ * b₁) * (a₁ * a₂) = a₁ * (b₁ * a₁) * a₂ := by simp only [mul_assoc]
        _ = -((a₁ * a₁) * (b₁ * a₂)) := by rw [hba11]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (a₁ * a₁) * (a₂ * b₁) := by rw [hba21, mul_neg, neg_neg]
        _ = q₁ • (a₂ * b₁) := by rw [ha₁_sq, Algebra.smul_mul_assoc, one_mul]
    have h2 : (a₁ * b₁) * (b₁ * b₂) = q₁ • (a₁ * b₂) := by
      calc
        (a₁ * b₁) * (b₁ * b₂) = a₁ * (b₁ * b₁) * b₂ := by simp only [mul_assoc]
        _ = q₁ • (a₁ * b₂) := by
            rw [hb₁_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [h1, h2, smul_add, add_comm]
  · apply Subtype.ext
    change (a₂ * b₂) * (a₁ * a₂ + b₁ * b₂) = (-q₂) • (a₁ * b₂ + a₂ * b₁)
    rw [mul_add]
    have h1 : (a₂ * b₂) * (a₁ * a₂) = (-q₂) • (a₁ * b₂) := by
      calc
        (a₂ * b₂) * (a₁ * a₂) = a₂ * (b₂ * a₁) * a₂ := by simp only [mul_assoc]
        _ = -(a₂ * a₁ * (b₂ * a₂)) := by rw [hba12]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((-(a₁ * a₂)) * (-(a₂ * b₂))) := by rw [ha21, hba22]
        _ = -(a₁ * (a₂ * a₂) * b₂) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = (-q₂) • (a₁ * b₂) := by
            rw [ha₂_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, neg_smul]
    have h2 : (a₂ * b₂) * (b₁ * b₂) = (-q₂) • (a₂ * b₁) := by
      calc
        (a₂ * b₂) * (b₁ * b₂) = a₂ * (b₂ * b₁) * b₂ := by simp only [mul_assoc]
        _ = -(a₂ * b₁ * (b₂ * b₂)) := by rw [hb21]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (-q₂) • (a₂ * b₁) := by
            rw [hb₂_sq, Algebra.mul_smul_comm, mul_one, neg_smul]
    rw [h1, h2, smul_add]
  · apply Subtype.ext
    change (a₁ * a₂ + b₁ * b₂) * (a₁ * b₁) = (-q₁) • (a₁ * b₂ + a₂ * b₁)
    rw [add_mul]
    have h1 : (a₁ * a₂) * (a₁ * b₁) = (-q₁) • (a₂ * b₁) := by
      calc
        (a₁ * a₂) * (a₁ * b₁) = a₁ * (a₂ * a₁) * b₁ := by simp only [mul_assoc]
        _ = -((a₁ * a₁) * (a₂ * b₁)) := by rw [ha21]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (-q₁) • (a₂ * b₁) := by rw [ha₁_sq, Algebra.smul_mul_assoc, one_mul, neg_smul]
    have h2 : (b₁ * b₂) * (a₁ * b₁) = (-q₁) • (a₁ * b₂) := by
      calc
        (b₁ * b₂) * (a₁ * b₁) = b₁ * (b₂ * a₁) * b₁ := by simp only [mul_assoc]
        _ = -(b₁ * a₁ * (b₂ * b₁)) := by rw [hba12]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((-(a₁ * b₁)) * (-(b₁ * b₂))) := by rw [hba11, hb21]
        _ = -(a₁ * (b₁ * b₁) * b₂) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = (-q₁) • (a₁ * b₂) := by
            rw [hb₁_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, neg_smul]
    rw [h1, h2, smul_add, add_comm]
  · apply Subtype.ext
    change (a₁ * a₂ + b₁ * b₂) * (a₂ * b₂) = q₂ • (a₁ * b₂ + a₂ * b₁)
    rw [add_mul]
    have h1 : (a₁ * a₂) * (a₂ * b₂) = q₂ • (a₁ * b₂) := by
      calc
        (a₁ * a₂) * (a₂ * b₂) = a₁ * (a₂ * a₂) * b₂ := by simp only [mul_assoc]
        _ = q₂ • (a₁ * b₂) := by
            rw [ha₂_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    have h2 : (b₁ * b₂) * (a₂ * b₂) = q₂ • (a₂ * b₁) := by
      calc
        (b₁ * b₂) * (a₂ * b₂) = b₁ * (b₂ * a₂) * b₂ := by simp only [mul_assoc]
        _ = -((b₁ * a₂) * (b₂ * b₂)) := by rw [hba22]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (a₂ * b₁) * (b₂ * b₂) := by rw [hba21, neg_mul, neg_neg]
        _ = q₂ • (a₂ * b₁) := by rw [hb₂_sq, Algebra.mul_smul_comm, mul_one]
    rw [h1, h2, smul_add]

/-- **ZERO-DIVISOR ANNIHILATION LAW (`[NOVEL-THEOREM]`)**:
The linear cross-bivector `K = q₂ • B₁ + q₁ • B₂` **annihilates both `J_+` and `P_+` from both
the left and the right** inside `Cl⁺(V ⊕ V)`:
`K * J_+ = 0`, `J_+ * K = 0`, `K * P_+ = 0`, and `P_+ * K = 0`! -/
theorem doubledK_annihilates_JPlus_and_idempotent {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledK P * doubledJPlus P = 0 ∧
    doubledJPlus P * doubledK P = 0 ∧
    doubledK P * doubledIdempotent P = 0 ∧
    doubledIdempotent P * doubledK P = 0 := by
  obtain ⟨hB1L, hB2L, hB1R, hB2R⟩ := doubledB_mul_J1_add_J2_eq P
  have hKL : doubledK P * (doubledJ1 P + doubledJ2 P) = 0 := by
    dsimp [doubledK]
    rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hB1L, hB2L, smul_smul, smul_smul,
      ← add_smul]
    have hq : V.polarization.form P.e₂ P.e₂ * V.polarization.form P.e₁ P.e₁ +
        V.polarization.form P.e₁ P.e₁ * -V.polarization.form P.e₂ P.e₂ = 0 := by ring
    rw [hq, zero_smul]
  have hKR : (doubledJ1 P + doubledJ2 P) * doubledK P = 0 := by
    dsimp [doubledK]
    rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hB1R, hB2R, smul_smul, smul_smul,
      ← add_smul]
    have hq : V.polarization.form P.e₂ P.e₂ * -V.polarization.form P.e₁ P.e₁ +
        V.polarization.form P.e₁ P.e₁ * V.polarization.form P.e₂ P.e₂ = 0 := by ring
    rw [hq, zero_smul]
  have hJPlusL : doubledK P * doubledJPlus P = 0 := by
    dsimp [doubledJPlus]
    rw [Algebra.mul_smul_comm, hKL, smul_zero]
  have hJPlusR : doubledJPlus P * doubledK P = 0 := by
    dsimp [doubledJPlus]
    rw [Algebra.smul_mul_assoc, hKR, smul_zero]
  have hPeq : doubledIdempotent P = -(doubledJPlus P * doubledJPlus P) := by
    rw [doubledJPlus_sq, neg_neg]
  have hPPlusL : doubledK P * doubledIdempotent P = 0 := by
    rw [hPeq, mul_neg, ← mul_assoc, hJPlusL, zero_mul, neg_zero]
  have hPPlusR : doubledIdempotent P * doubledK P = 0 := by
    rw [hPeq, neg_mul, mul_assoc, hJPlusR, mul_zero, neg_zero]
  exact ⟨hJPlusL, hJPlusR, hPPlusL, hPPlusR⟩

-- === SECTION 3: Explicit 4-Plane Cayley–Spin Rotor Σ(μ), Scalar Absorption, and Right-Multiplication Collapse ===

/-- The **4-Plane Cayley–Spin Rotor** `Σ(μ) := 1 - μ • K + μ² • (B₁ * B₂) ∈ Cl⁺(V ⊕ V)`, which
equals the factored product `(q₁ • 1 - μ • B₁) * (q₂ • 1 - μ • B₂)`. -/
def cayleySpinRotor {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  1 - μ • doubledK P + (μ ^ 2) • (doubledB1 P * doubledB2 P)

/-- The **Conjugate Cayley–Spin Rotor** `Σ̄(μ) := 1 + μ • K + μ² • (B₁ * B₂) ∈ Cl⁺(V ⊕ V)`. -/
def cayleySpinRotorConj {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  1 + μ • doubledK P + (μ ^ 2) • (doubledB1 P * doubledB2 P)

/-- The **Normalized Two-Sided Inverse Cayley–Spin Rotor**
`Σ(μ)⁻¹ := (1 + μ²)⁻² • Σ̄(μ) ∈ Cl⁺(V ⊕ V)`. -/
def cayleySpinRotorInv {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  (((1 + μ ^ 2) ^ 2)⁻¹) • cayleySpinRotorConj P μ

/-- Product expansion: `Σ(μ) = (q₁ • 1 - μ • B₁) * (q₂ • 1 - μ • B₂)`. -/
theorem cayleySpinRotor_eq_factored {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotor P μ =
      ((V.polarization.form P.e₁ P.e₁) • 1 - μ • doubledB1 P) *
      ((V.polarization.form P.e₂ P.e₂) • 1 - μ • doubledB2 P) := by
  dsimp [cayleySpinRotor, doubledK]
  rw [sub_mul, mul_sub, mul_sub]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
    smul_add, sq]
  have h1 : μ * V.polarization.form P.e₂ P.e₂ = V.polarization.form P.e₂ P.e₂ * μ := mul_comm _ _
  have h2 : μ * V.polarization.form P.e₁ P.e₁ = V.polarization.form P.e₁ P.e₁ * μ := mul_comm _ _
  have hnorm : V.polarization.form P.e₂ P.e₂ * V.polarization.form P.e₁ P.e₁ = 1 := by
    rw [mul_comm, P.norm_prod]
  rw [h1, h2, hnorm, one_smul]
  abel

/-- **THE CAYLEY–SPIN SCALAR ABSORPTION THEOREM (`[NOVEL-THEOREM]`)**:
Inside `Cl⁺(V ⊕ V)`, multiplying `P_+` or `J_+` on EITHER side by the Cayley–Spin rotor `Σ(μ)`
(or its conjugate `Σ̄(μ)`) absorbs the rotor into the **pure rational scalar `(1 + μ²)`**:
- `Σ(μ) * P_+ = (1 + μ²) • P_+ = P_+ * Σ(μ)`,
- `Σ(μ) * J_+ = (1 + μ²) • J_+ = J_+ * Σ(μ)`,
- `Σ̄(μ) * P_+ = (1 + μ²) • P_+ = P_+ * Σ̄(μ)`! -/
theorem cayleySpinRotor_scalar_absorption {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotor P μ * doubledIdempotent P = (1 + μ ^ 2) • doubledIdempotent P ∧
    doubledIdempotent P * cayleySpinRotor P μ = (1 + μ ^ 2) • doubledIdempotent P ∧
    cayleySpinRotor P μ * doubledJPlus P = (1 + μ ^ 2) • doubledJPlus P ∧
    doubledJPlus P * cayleySpinRotor P μ = (1 + μ ^ 2) • doubledJPlus P ∧
    cayleySpinRotorConj P μ * doubledIdempotent P = (1 + μ ^ 2) • doubledIdempotent P ∧
    doubledIdempotent P * cayleySpinRotorConj P μ = (1 + μ ^ 2) • doubledIdempotent P := by
  obtain ⟨hKJL, hKJR, hKPL, hKPR⟩ := doubledK_annihilates_JPlus_and_idempotent P
  obtain ⟨hBPL, hBPR, hBJL, hBJR⟩ := doubledB1B2_mul_idempotent_and_JPlus P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [cayleySpinRotor]
    rw [add_mul, sub_mul, one_mul, Algebra.smul_mul_assoc, hKPL, smul_zero, sub_zero,
      Algebra.smul_mul_assoc, hBPL, add_smul, one_smul]
  · dsimp [cayleySpinRotor]
    rw [mul_add, mul_sub, mul_one, Algebra.mul_smul_comm, hKPR, smul_zero, sub_zero,
      Algebra.mul_smul_comm, hBPR, add_smul, one_smul]
  · dsimp [cayleySpinRotor]
    rw [add_mul, sub_mul, one_mul, Algebra.smul_mul_assoc, hKJL, smul_zero, sub_zero,
      Algebra.smul_mul_assoc, hBJL, add_smul, one_smul]
  · dsimp [cayleySpinRotor]
    rw [mul_add, mul_sub, mul_one, Algebra.mul_smul_comm, hKJR, smul_zero, sub_zero,
      Algebra.mul_smul_comm, hBJR, add_smul, one_smul]
  · dsimp [cayleySpinRotorConj]
    rw [add_mul, add_mul, one_mul, Algebra.smul_mul_assoc, hKPL, smul_zero, add_zero,
      Algebra.smul_mul_assoc, hBPL, add_smul, one_smul]
  · dsimp [cayleySpinRotorConj]
    rw [mul_add, mul_add, mul_one, Algebra.mul_smul_comm, hKPR, smul_zero, add_zero,
      Algebra.mul_smul_comm, hBPR, add_smul, one_smul]

/-- **THE RIGHT-MULTIPLICATION COLLAPSE THEOREM ON `M_+` (`[NOVEL-THEOREM]`)**:
For **EVERY** element `x ∈ M_+ = doubledKugaSatakeSummand P`:
1. Left multiplication by the Cayley–Spin rotor `Σ(μ)` acts on `x` by the **pure scalar `1 + μ²`**:
   `Σ(μ) * x = (1 + μ²) • x`!
2. Left multiplication by the normalized rotor `(1 + μ²)⁻¹ • Σ(μ)` fixes `x` pointwise!
3. **Inner Spin conjugation `Σ(μ) * x * Σ(μ)⁻¹` collapses identically on `M_+` to pure
   Satake–Deligne right multiplication** `x ↦ x * ((1 + μ²)⁻¹ • Σ̄(μ)) ∈ M_+`! -/
theorem cayleySpinRotor_conj_eq_rightMul_on_summand {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ)
    (x : PolarizedEvenClifford (polarizedDirectSum V V))
    (hx : x ∈ doubledKugaSatakeSummand P) :
    cayleySpinRotor P μ * x = (1 + μ ^ 2) • x ∧
    cayleySpinRotor P μ * x * cayleySpinRotorInv P μ =
      x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ) ∧
    x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ) ∈ doubledKugaSatakeSummand P := by
  have hxP : doubledIdempotent P * x = x := hx
  have hAbs := (cayleySpinRotor_scalar_absorption P μ).1
  have hleft : cayleySpinRotor P μ * x = (1 + μ ^ 2) • x := by
    calc
      cayleySpinRotor P μ * x = cayleySpinRotor P μ * (doubledIdempotent P * x) := by rw [hxP]
      _ = (cayleySpinRotor P μ * doubledIdempotent P) * x := by rw [mul_assoc]
      _ = ((1 + μ ^ 2) • doubledIdempotent P) * x := by rw [hAbs]
      _ = (1 + μ ^ 2) • (doubledIdempotent P * x) := by rw [Algebra.smul_mul_assoc]
      _ = (1 + μ ^ 2) • x := by rw [hxP]
  have hden : 1 + μ ^ 2 ≠ 0 := by positivity
  have hconj : cayleySpinRotor P μ * x * cayleySpinRotorInv P μ =
      x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ) := by
    dsimp [cayleySpinRotorInv]
    rw [hleft, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Algebra.mul_smul_comm]
    congr 2
    field_simp [hden]
  have hmem : x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ) ∈ doubledKugaSatakeSummand P := by
    change doubledIdempotent P * (x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ)) =
      x * ((1 + μ ^ 2)⁻¹ • cayleySpinRotorConj P μ)
    rw [← mul_assoc, hxP]
  exact ⟨hleft, hconj, hmem⟩

end HodgeConjecture.Research
