/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.CayleySpinAbsorption

/-!
# Track 3 Novel Discovery Engine: Chiral Kuga–Satake Splitting & Conjugate-Intertwining Dichotomy

This module proves our **third original `[NOVEL-THEOREM]`** (`isCompl_doubledChiralSummands`,
`doubledK_mem_minusSummand`, `doubledK_anticomm_JMinus`, `cayleySpinRotor_chiral_dichotomy`),
establishing the complete **chiral decomposition** `Cl⁺(V ⊕ V) = M_+ ⊕ M_-` and explaining
algebraically why single-copy Kuga–Satake (`J₁ = J_+ + J_-`) is twisted by RM Cayley rotations
while the plus-chirality summand `(M_+, J_+)` is completely RM-invariant!

Define the complementary (minus-chirality) operators in `Cl⁺(V ⊕ V)`:
`P_- := ½(1 + J₁ * J₂) = 1 - P_+` and `J_- := ½(J₁ - J₂) = J₁ - J_+`.

**Main Original Theorems (All Proved with Zero `sorry`):**
1. **Orthogonal Chiral Decomposition (`doubledIdempotent_add_minus_eq_one`,
   `doubledIdempotent_mul_minus_eq_zero`, `doubledMinusIdempotent_sq`,
   `isCompl_doubledChiralSummands`)**:
   `P_+ + P_- = 1`, `P_+ * P_- = 0 = P_- * P_+`, `P_-² = P_-`, and `Cl⁺(V ⊕ V) = M_+ ⊕ M_-`
   (`IsCompl (doubledKugaSatakeSummand P) (doubledMinusSummand P)`), with `J₁ = J_+ + J_-`,
   `J_-² = -P_-`, and `J_+ * J_- = 0 = J_- * J_+`!
2. **Minus-Chirality Localization of `K` (`doubledK_mem_minusSummand`,
   `doubledK_anticomm_JMinus`)**:
   Because `K * P_+ = 0 = P_+ * K` and `P_+ + P_- = 1`, the linear cross-bivector
   `K = q₂ • B₁ + q₁ • B₂` **lives entirely inside the minus-chirality summand `M_-`**
   (`K * P_- = K = P_- * K`, `K ∈ M_-`) and **anticommutes with `J_-`** (`K * J_- = -J_- * K`)!
3. **THE CHIRAL CAYLEY–SPIN DICHOTOMY THEOREM (`[NOVEL-THEOREM]`,
   `cayleySpinRotor_chiral_dichotomy`)**:
   - On `M_+`: `Σ(μ) * P_+ = (1 + μ²) • P_+ = P_+ * Σ(μ)` and
     **`Σ(μ)` commutes with `J_+`** (`Σ(μ) * J_+ = J_+ * Σ(μ) = (1 + μ²) • J_+`),
   - On `M_-`: `Σ(μ) * P_- = (1 - μ²) • P_- - μ • K = P_- * Σ(μ)` (non-scalar rotation!) and
     **`Σ(μ)` conjugate-intertwines with `J_-` by flipping `Σ(μ) ↔ Σ̄(μ)`**:
     `Σ(μ) * J_- = J_- * Σ̄(μ)` and `Σ̄(μ) * J_- = J_- * Σ(μ)`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Complementary Idempotent P_-, Complex Operator J_-, and Cl⁺(V ⊕ V) = M_+ ⊕ M_- ===

/-- The **minus-chirality (complementary) idempotent**
`P_- := (1/2) • (1 + J₁ * J₂) ∈ Cl⁺(V ⊕ V)`. -/
def doubledMinusIdempotent {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ((2 : ℚ)⁻¹) • (1 + doubledJ1 P * doubledJ2 P)

/-- The **minus-chirality (complementary) complex operator**
`J_- := (1/2) • (J₁ - J₂) ∈ Cl⁺(V ⊕ V)`. -/
def doubledJMinus {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ((2 : ℚ)⁻¹) • (doubledJ1 P - doubledJ2 P)

/-- Partition of unity and bivector splitting:
`P_+ + P_- = 1`, `P_- = 1 - P_+`, and `J_+ + J_- = J₁`. -/
theorem doubledIdempotent_add_minus_eq_one {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledIdempotent P + doubledMinusIdempotent P = 1 ∧
    doubledMinusIdempotent P = 1 - doubledIdempotent P ∧
    doubledJPlus P + doubledJMinus P = doubledJ1 P := by
  have hP : doubledIdempotent P + doubledMinusIdempotent P = 1 := by
    dsimp [doubledIdempotent, doubledMinusIdempotent]
    rw [← smul_add]
    have h1 : (1 - doubledJ1 P * doubledJ2 P) + (1 + doubledJ1 P * doubledJ2 P) = (2 : ℚ) • 1 := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hPsub : doubledMinusIdempotent P = 1 - doubledIdempotent P :=
    eq_sub_of_add_eq' hP
  have hJ : doubledJPlus P + doubledJMinus P = doubledJ1 P := by
    dsimp [doubledJPlus, doubledJMinus]
    rw [← smul_add]
    have h1 : (doubledJ1 P + doubledJ2 P) + (doubledJ1 P - doubledJ2 P) =
        (2 : ℚ) • doubledJ1 P := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  exact ⟨hP, hPsub, hJ⟩

/-- Orthogonality and idempotency of `(P_+, P_-)`:
`P_+ * P_- = 0`, `P_- * P_+ = 0`, and `P_- * P_- = P_-`! -/
theorem doubledMinusIdempotent_ortho_and_sq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledIdempotent P * doubledMinusIdempotent P = 0 ∧
    doubledMinusIdempotent P * doubledIdempotent P = 0 ∧
    doubledMinusIdempotent P * doubledMinusIdempotent P = doubledMinusIdempotent P := by
  have hsub := (doubledIdempotent_add_minus_eq_one P).2.1
  have hPsq := doubledIdempotent_sq P
  have h1 : doubledIdempotent P * doubledMinusIdempotent P = 0 := by
    rw [hsub, mul_sub, mul_one, hPsq, sub_self]
  have h2 : doubledMinusIdempotent P * doubledIdempotent P = 0 := by
    rw [hsub, sub_mul, one_mul, hPsq, sub_self]
  have h3 : doubledMinusIdempotent P * doubledMinusIdempotent P = doubledMinusIdempotent P := by
    calc
      doubledMinusIdempotent P * doubledMinusIdempotent P
          = (1 - doubledIdempotent P) * doubledMinusIdempotent P := by rw [← hsub]
      _ = doubledMinusIdempotent P - doubledIdempotent P * doubledMinusIdempotent P := by
          rw [sub_mul, one_mul]
      _ = doubledMinusIdempotent P := by rw [h1, sub_zero]
  exact ⟨h1, h2, h3⟩

/-- The **Minus-Chirality Kuga–Satake Summand** `M_- := {x ∈ Cl⁺(V ⊕ V) | P_- * x = x}`. -/
def doubledMinusSummand {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    Submodule ℚ (PolarizedEvenClifford (polarizedDirectSum V V)) where
  carrier := {x | doubledMinusIdempotent P * x = x}
  add_mem' {x y} hx hy := by
    change doubledMinusIdempotent P * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  smul_mem' q x hx := by
    change doubledMinusIdempotent P * (q • x) = q • x
    rw [Algebra.mul_smul_comm, hx]

/-- **Chiral Direct-Sum Decomposition (`Cl⁺(V ⊕ V) = M_+ ⊕ M_-`)**:
`doubledKugaSatakeSummand P` (`M_+`) and `doubledMinusSummand P` (`M_-`) are complementary
`ℚ`-submodules of `Cl⁺(V ⊕ V)`! -/
theorem isCompl_doubledChiralSummands {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    IsCompl (doubledKugaSatakeSummand P) (doubledMinusSummand P) := by
  obtain ⟨hP1, _, hP2⟩ := doubledMinusIdempotent_ortho_and_sq P
  refine ⟨Submodule.disjoint_def.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr ?_⟩
  · intro x hxPlus hxMinus
    have hplus : doubledIdempotent P * x = x := hxPlus
    have hminus : doubledMinusIdempotent P * x = x := hxMinus
    calc
      x = doubledIdempotent P * x := hplus.symm
      _ = doubledIdempotent P * (doubledMinusIdempotent P * x) := by rw [hminus]
      _ = (doubledIdempotent P * doubledMinusIdempotent P) * x := by rw [mul_assoc]
      _ = 0 * x := by rw [hP1]
      _ = 0 := zero_mul x
  · intro x
    refine ⟨doubledIdempotent P * x, doubledMinusIdempotent P * x, ?_, ?_, ?_⟩
    · change doubledIdempotent P * (doubledIdempotent P * x) = doubledIdempotent P * x
      rw [← mul_assoc, doubledIdempotent_sq P]
    · change doubledMinusIdempotent P * (doubledMinusIdempotent P * x) =
        doubledMinusIdempotent P * x
      rw [← mul_assoc, hP2]
    · rw [← add_mul, (doubledIdempotent_add_minus_eq_one P).1, one_mul]

/-- Complex structure and absorption laws for `J_-` on `P_-`:
`J_- * J_- = -P_-`, `J_- * P_- = J_- = P_- * J_-`, and `J_+ * J_- = 0 = J_- * J_+`! -/
theorem doubledJMinus_sq_and_absorption {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledJMinus P * doubledJMinus P = -(doubledMinusIdempotent P) ∧
    doubledJMinus P * doubledMinusIdempotent P = doubledJMinus P ∧
    doubledMinusIdempotent P * doubledJMinus P = doubledJMinus P ∧
    doubledJPlus P * doubledJMinus P = 0 ∧
    doubledJMinus P * doubledJPlus P = 0 := by
  have h1sq : doubledJ1 P * doubledJ1 P = -1 := kugaSatakeBivector_sq (doubledPlane1 P)
  have h2sq : doubledJ2 P * doubledJ2 P = -1 := kugaSatakeBivector_sq (doubledPlane2 P)
  have hcomm : doubledJ1 P * doubledJ2 P = doubledJ2 P * doubledJ1 P := doubledJ1_comm_J2 P
  have hsq : doubledJMinus P * doubledJMinus P = -(doubledMinusIdempotent P) := by
    dsimp [doubledJMinus, doubledMinusIdempotent]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
      h1sq, h2sq, ← hcomm]
    have htwo : (-1 - doubledJ1 P * doubledJ2 P) - (doubledJ1 P * doubledJ2 P - -1) =
        (-2 : ℚ) • (1 + doubledJ1 P * doubledJ2 P) := by
      rw [neg_smul, two_smul]
      abel
    rw [htwo, smul_smul, ← neg_smul]
    congr 1
    norm_num
  have hJP : doubledJMinus P = doubledJ1 P - doubledJPlus P :=
    eq_sub_of_add_eq' (doubledIdempotent_add_minus_eq_one P).2.2
  have hPsub := (doubledIdempotent_add_minus_eq_one P).2.1
  have hJ1P : doubledJ1 P * doubledIdempotent P = doubledJPlus P ∧
      doubledIdempotent P * doubledJ1 P = doubledJPlus P := by
    constructor
    · dsimp [doubledIdempotent, doubledJPlus]
      rw [Algebra.mul_smul_comm, mul_sub, mul_one, ← mul_assoc, h1sq, neg_one_mul, sub_neg_eq_add]
    · dsimp [doubledIdempotent, doubledJPlus]
      rw [Algebra.smul_mul_assoc, sub_mul, one_mul, hcomm, mul_assoc, h1sq, mul_neg_one,
        sub_neg_eq_add]
  have habs1 : doubledJMinus P * doubledMinusIdempotent P = doubledJMinus P := by
    rw [hJP, hPsub, sub_mul, mul_sub, mul_one, hJ1P.1, mul_sub, mul_one,
      (doubledJPlus_mul_idempotent P).1, sub_self, sub_zero]
  have habs2 : doubledMinusIdempotent P * doubledJMinus P = doubledJMinus P := by
    rw [hJP, hPsub, mul_sub, sub_mul, one_mul, hJ1P.2, sub_mul, one_mul,
      (doubledJPlus_mul_idempotent P).2, sub_self, sub_zero]
  have hortho1 : doubledJPlus P * doubledJMinus P = 0 := by
    rw [← habs2, ← (doubledJPlus_mul_idempotent P).1, mul_assoc,
      ← mul_assoc (doubledIdempotent P), (doubledMinusIdempotent_ortho_and_sq P).1,
      zero_mul, mul_zero]
  have hortho2 : doubledJMinus P * doubledJPlus P = 0 := by
    rw [← habs1, ← (doubledJPlus_mul_idempotent P).2, mul_assoc,
      ← mul_assoc (doubledMinusIdempotent P), (doubledMinusIdempotent_ortho_and_sq P).2.1,
      zero_mul, mul_zero]
  exact ⟨hsq, habs1, habs2, hortho1, hortho2⟩

-- === SECTION 2: Localization of K into M_- and the Anticommutation K * J_- = -J_- * K ===

/-- **Minus-Chirality Localization of `K`**:
Because `K * P_+ = 0 = P_+ * K` and `P_- = 1 - P_+`, the linear cross-bivector
`K = q₂ • B₁ + q₁ • B₂` satisfies `K * P_- = K = P_- * K` and **lives inside `M_-`**! -/
theorem doubledK_mem_minusSummand {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledK P * doubledMinusIdempotent P = doubledK P ∧
    doubledMinusIdempotent P * doubledK P = doubledK P ∧
    doubledK P ∈ doubledMinusSummand P := by
  have hsub := (doubledIdempotent_add_minus_eq_one P).2.1
  obtain ⟨_, _, hKPL, hKPR⟩ := doubledK_annihilates_JPlus_and_idempotent P
  have hR : doubledK P * doubledMinusIdempotent P = doubledK P := by
    rw [hsub, mul_sub, mul_one, hKPL, sub_zero]
  have hL : doubledMinusIdempotent P * doubledK P = doubledK P := by
    rw [hsub, sub_mul, one_mul, hKPR, sub_zero]
  exact ⟨hR, hL, hL⟩

/-- Each cross-summand bivector `B₁, B₂` anticommutes with `J₁`. -/
lemma doubledB_anticomm_doubledJ1 {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledB1 P * doubledJ1 P = -(doubledJ1 P * doubledB1 P) ∧
    doubledB2 P * doubledJ1 P = -(doubledJ1 P * doubledB2 P) := by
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
  have ha₂_sq : a₂ * a₂ = q₂ • (1 : PolarizedClifford W) := by
    rw [Algebra.smul_def, mul_one]
    have h := CliffordAlgebra.ι_sq_scalar (polarizedQuadraticForm W)
      ((P.e₂, 0) : W.toPureHodgeStructure.carrier)
    have hq : polarizedQuadraticForm W ((P.e₂, 0) : W.toPureHodgeStructure.carrier) = q₂ := by
      change V.polarization.form P.e₂ P.e₂ + V.polarization.form 0 0 = q₂
      simp [q₂]
    rwa [hq] at h
  have ha21 : a₂ * a₁ = -(a₁ * a₂) := (kugaSatakePlane_clifford_anticomm (doubledPlane1 P)).2
  have hab11 : a₁ * b₁ = -(b₁ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₁
  have hba11 : b₁ * a₁ = -(a₁ * b₁) := by rw [hab11, neg_neg]
  have hab12 : a₁ * b₂ = -(b₂ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₂
  have hba12 : b₂ * a₁ = -(a₁ * b₂) := by rw [hab12, neg_neg]
  have hab21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have hba21 : b₁ * a₂ = -(a₂ * b₁) := by rw [hab21, neg_neg]
  have hab22 : a₂ * b₂ = -(b₂ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₂
  have hba22 : b₂ * a₂ = -(a₂ * b₂) := by rw [hab22, neg_neg]
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    change (a₁ * b₁) * (a₁ * a₂) = -((a₁ * a₂) * (a₁ * b₁))
    have hL : (a₁ * b₁) * (a₁ * a₂) = q₁ • (a₂ * b₁) := by
      calc
        (a₁ * b₁) * (a₁ * a₂) = a₁ * (b₁ * a₁) * a₂ := by simp only [mul_assoc]
        _ = -((a₁ * a₁) * (b₁ * a₂)) := by rw [hba11]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = (a₁ * a₁) * (a₂ * b₁) := by rw [hba21, mul_neg, neg_neg]
        _ = q₁ • (a₂ * b₁) := by rw [ha₁_sq, Algebra.smul_mul_assoc, one_mul]
    have hR : (a₁ * a₂) * (a₁ * b₁) = -(q₁ • (a₂ * b₁)) := by
      calc
        (a₁ * a₂) * (a₁ * b₁) = a₁ * (a₂ * a₁) * b₁ := by simp only [mul_assoc]
        _ = -((a₁ * a₁) * (a₂ * b₁)) := by rw [ha21]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -(q₁ • (a₂ * b₁)) := by rw [ha₁_sq, Algebra.smul_mul_assoc, one_mul]
    rw [hL, hR, neg_neg]
  · apply Subtype.ext
    change (a₂ * b₂) * (a₁ * a₂) = -((a₁ * a₂) * (a₂ * b₂))
    have hL : (a₂ * b₂) * (a₁ * a₂) = -(q₂ • (a₁ * b₂)) := by
      calc
        (a₂ * b₂) * (a₁ * a₂) = a₂ * (b₂ * a₁) * a₂ := by simp only [mul_assoc]
        _ = -(a₂ * a₁ * (b₂ * a₂)) := by rw [hba12]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((-(a₁ * a₂)) * (-(a₂ * b₂))) := by rw [ha21, hba22]
        _ = -(a₁ * (a₂ * a₂) * b₂) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = -(q₂ • (a₁ * b₂)) := by
            rw [ha₂_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    have hR : (a₁ * a₂) * (a₂ * b₂) = q₂ • (a₁ * b₂) := by
      calc
        (a₁ * a₂) * (a₂ * b₂) = a₁ * (a₂ * a₂) * b₂ := by simp only [mul_assoc]
        _ = q₂ • (a₁ * b₂) := by
            rw [ha₂_sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [hL, hR]

/-- **Anticommutation of `K` and `J_-` (`K * J_- = -J_- * K`)**:
On the minus-chirality summand `M_-`, the linear cross-bivector `K` **anticommutes** with `J_-`! -/
theorem doubledK_anticomm_JMinus {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledK P * doubledJMinus P = -(doubledJMinus P * doubledK P) := by
  have hJMinus : doubledJMinus P = doubledJ1 P - doubledJPlus P :=
    eq_sub_of_add_eq' (doubledIdempotent_add_minus_eq_one P).2.2
  obtain ⟨hKJL, hKJR, _, _⟩ := doubledK_annihilates_JPlus_and_idempotent P
  obtain ⟨hB1J1, hB2J1⟩ := doubledB_anticomm_doubledJ1 P
  rw [hJMinus, mul_sub, sub_mul, hKJL, hKJR, sub_zero, sub_zero]
  dsimp [doubledK]
  rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hB1J1, hB2J1,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_neg, smul_neg, neg_add]

/-- On `M_-`, `(B₁ * B₂) * P_- = -P_- = P_- * (B₁ * B₂)` and
`(B₁ * B₂) * J_- = -J_- = J_- * (B₁ * B₂)`. -/
theorem doubledB1B2_mul_minusIdempotent_and_JMinus {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    (doubledB1 P * doubledB2 P) * doubledMinusIdempotent P = -(doubledMinusIdempotent P) ∧
    doubledMinusIdempotent P * (doubledB1 P * doubledB2 P) = -(doubledMinusIdempotent P) ∧
    (doubledB1 P * doubledB2 P) * doubledJMinus P = -(doubledJMinus P) ∧
    doubledJMinus P * (doubledB1 P * doubledB2 P) = -(doubledJMinus P) := by
  have hB : doubledB1 P * doubledB2 P = (2 : ℚ) • doubledIdempotent P - 1 :=
    (doubledIdempotent_eq_half_one_add_B1_B2 P).2
  obtain ⟨hortho1, hortho2, _⟩ := doubledMinusIdempotent_ortho_and_sq P
  obtain ⟨_, hJabs1, hJabs2, _, _⟩ := doubledJMinus_sq_and_absorption P
  have hPJ1 : doubledIdempotent P * doubledJMinus P = 0 := by
    rw [← hJabs2, ← mul_assoc, hortho1, zero_mul]
  have hPJ2 : doubledJMinus P * doubledIdempotent P = 0 := by
    rw [← hJabs1, mul_assoc, hortho2, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB, sub_mul, Algebra.smul_mul_assoc, hortho1, smul_zero, one_mul, zero_sub]
  · rw [hB, mul_sub, Algebra.mul_smul_comm, hortho2, smul_zero, mul_one, zero_sub]
  · rw [hB, sub_mul, Algebra.smul_mul_assoc, hPJ1, smul_zero, one_mul, zero_sub]
  · rw [hB, mul_sub, Algebra.mul_smul_comm, hPJ2, smul_zero, mul_one, zero_sub]

-- === SECTION 3: 3RD ORIGINAL THEOREM — Chiral Cayley–Spin Duality and Conjugate-Intertwining Theorem ===

/-- **THE CHIRAL CAYLEY–SPIN DICHOTOMY THEOREM (`[NOVEL-THEOREM]`)**:
Across the chiral direct-sum decomposition `Cl⁺(V ⊕ V) = M_+ ⊕ M_-`, the 4-plane Cayley–Spin rotor
`Σ(μ) = 1 - μ • K + μ² • B₁B₂` exhibits a sharp structural dichotomy:
1. **Plus-Chirality Commutation & Scalar Absorption (`M_+`)**:
   `Σ(μ) * P_+ = (1 + μ²) • P_+ = P_+ * Σ(μ)` and **`Σ(μ) * J_+ = J_+ * Σ(μ) = (1 + μ²) • J_+`**.
2. **Minus-Chirality Non-Scalar Rotation & Conjugate-Intertwining (`M_-`)**:
   - `Σ(μ) * P_- = (1 - μ²) • P_- - μ • K = P_- * Σ(μ)`,
   - **`Σ(μ) * J_- = J_- * Σ̄(μ)`** and **`Σ̄(μ) * J_- = J_- * Σ(μ)`**! -/
theorem cayleySpinRotor_chiral_dichotomy {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotor P μ * doubledJPlus P = doubledJPlus P * cayleySpinRotor P μ ∧
    cayleySpinRotor P μ * doubledMinusIdempotent P =
      (1 - μ ^ 2) • doubledMinusIdempotent P - μ • doubledK P ∧
    doubledMinusIdempotent P * cayleySpinRotor P μ =
      (1 - μ ^ 2) • doubledMinusIdempotent P - μ • doubledK P ∧
    cayleySpinRotor P μ * doubledJMinus P = doubledJMinus P * cayleySpinRotorConj P μ ∧
    cayleySpinRotorConj P μ * doubledJMinus P = doubledJMinus P * cayleySpinRotor P μ := by
  have hPlus := cayleySpinRotor_scalar_absorption P μ
  have hcommPlus : cayleySpinRotor P μ * doubledJPlus P = doubledJPlus P * cayleySpinRotor P μ := by
    rw [hPlus.2.2.1, hPlus.2.2.2.1]
  obtain ⟨hKPR, hKPL, _⟩ := doubledK_mem_minusSummand P
  obtain ⟨hBPR, hBPL, hBJR, hBJL⟩ := doubledB1B2_mul_minusIdempotent_and_JMinus P
  have hanti := doubledK_anticomm_JMinus P
  refine ⟨hcommPlus, ?_, ?_, ?_, ?_⟩
  · dsimp [cayleySpinRotor]
    rw [add_mul, sub_mul, one_mul, Algebra.smul_mul_assoc, hKPR,
      Algebra.smul_mul_assoc, hBPR, smul_neg, sub_smul, one_smul]
    abel
  · dsimp [cayleySpinRotor]
    rw [mul_add, mul_sub, mul_one, Algebra.mul_smul_comm, hKPL,
      Algebra.mul_smul_comm, hBPL, smul_neg, sub_smul, one_smul]
    abel
  · dsimp [cayleySpinRotor, cayleySpinRotorConj]
    rw [add_mul, sub_mul, one_mul, Algebra.smul_mul_assoc, hanti, smul_neg, sub_neg_eq_add,
      Algebra.smul_mul_assoc, hBJR, mul_add, mul_add, mul_one, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, hBJL]
  · dsimp [cayleySpinRotor, cayleySpinRotorConj]
    rw [add_mul, add_mul, one_mul, Algebra.smul_mul_assoc, hanti, smul_neg,
      Algebra.smul_mul_assoc, hBJR, mul_add, mul_sub, mul_one, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, hBJL, ← sub_eq_add_neg]

end HodgeConjecture.Research
