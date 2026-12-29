/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ChiralKugaSatakeDichotomy

/-!
# Track 3 Novel Discovery Engine: Minus-Chirality Quaternion Algebra `ℍ_-` & Exact Rotor Norm

This module proves our **fourth original `[NOVEL-THEOREM]`**
(`doubledK_sq_eq_neg_four_minusIdempotent`, `minusChirality_quaternion_relations`,
`cayleySpinRotor_mul_conj_eq`, `cayleySpinRotor_mul_inv`), uncovering the **Hamilton Quaternion
Algebra `ℍ_- = (-1, -1)_ℚ`** on the minus-chirality summand `M_-` of `Cl⁺(V ⊕ V) = M_+ ⊕ M_-`
and proving the exact global two-sided invertibility of the 4-plane Cayley–Spin rotor `Σ(μ)`!

**Main Original Theorems (All Proved with Zero `sorry`):**
1. **Cross-Bivector Square Laws (`doubledB1_sq_and_B2_sq`,
   `doubledMinusIdempotent_eq_half_one_sub_B1_B2`)**:
   Inside `Cl⁺(V ⊕ V)`, `B₁² = -(q₁² • 1)`, `B₂² = -(q₂² • 1)`, `(B₁ * B₂)² = 1`, and
   `P_- = ½(1 - B₁ * B₂)` (`2 • P_- = 1 - B₁ * B₂`).
2. **THE MINUS-CHIRALITY QUATERNION SQUARE IDENTITY (`[NOVEL-THEOREM]`,
   `doubledK_sq_eq_neg_four_minusIdempotent`)**:
   For ANY `P : KugaSatakePlane V` (`q₁ * q₂ = 1`), the linear cross-bivector
   `K = q₂ • B₁ + q₁ • B₂` satisfies the exact universal square law:
   **`K * K = (-4 : ℚ) • P_- = (-2 : ℚ) • (1 - B₁ * B₂)`**!
3. **THE HAMILTON QUATERNION ALGEBRA `ℍ_- = (-1, -1)_ℚ` ON `M_-` (`[NOVEL-THEOREM]`,
   `minusChirality_quaternion_relations`)**:
   Define `K_- := ½ K` and `IJ_- := J_- * K_-`. Then on `M_-` (with unit `P_-`):
   - `J_- * J_- = -P_-`,
   - `K_- * K_- = -P_-`,
   - `J_- * K_- = -(K_- * J_-)`,
   - `IJ_- * IJ_- = -P_-`!
4. **GLOBAL CAYLEY–SPIN NORM & TWO-SIDED INVERSE THEOREM (`[NOVEL-THEOREM]`,
   `cayleySpinRotor_mul_conj_eq`, `cayleySpinRotor_mul_inv`)**:
   In `Σ(μ) * Σ̄(μ) = (1 + μ² B₁B₂)² - μ² K²`, the cross term `+2μ² B₁B₂` cancels identically
   against `-μ² K² = +2μ² (1 - B₁B₂)`, proving across ALL of `Cl⁺(V ⊕ V)`:
   **`Σ(μ) * Σ̄(μ) = (1 + μ²)² • 1 = Σ̄(μ) * Σ(μ)`** and
   **`Σ(μ) * Σ(μ)⁻¹ = 1 = Σ(μ)⁻¹ * Σ(μ)`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: B₁², B₂², (B₁B₂)² = 1 and the Universal Square Identity K² = -4 P_- ===

/-- Square laws for the cross-summand bivectors `B₁`, `B₂`, and their product `B₁ * B₂` inside
`Cl⁺(V ⊕ V)`:
`B₁ * B₁ = -(q₁² • 1)`, `B₂ * B₂ = -(q₂² • 1)`, and `(B₁ * B₂) * (B₁ * B₂) = 1`! -/
theorem doubledB1_sq_and_B2_sq {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledB1 P * doubledB1 P = -((V.polarization.form P.e₁ P.e₁ ^ 2) • 1) ∧
    doubledB2 P * doubledB2 P = -((V.polarization.form P.e₂ P.e₂ ^ 2) • 1) ∧
    (doubledB1 P * doubledB2 P) * (doubledB1 P * doubledB2 P) = 1 := by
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
  have hab11 : a₁ * b₁ = -(b₁ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₁
  have hba11 : b₁ * a₁ = -(a₁ * b₁) := by rw [hab11, neg_neg]
  have hab22 : a₂ * b₂ = -(b₂ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₂
  have hba22 : b₂ * a₂ = -(a₂ * b₂) := by rw [hab22, neg_neg]
  have hB1 : doubledB1 P * doubledB1 P = -((q₁ ^ 2) • 1) := by
    apply Subtype.ext
    change (a₁ * b₁) * (a₁ * b₁) = -((q₁ ^ 2) • (1 : PolarizedClifford W))
    calc
      (a₁ * b₁) * (a₁ * b₁) = a₁ * (b₁ * a₁) * b₁ := by simp only [mul_assoc]
      _ = -((a₁ * a₁) * (b₁ * b₁)) := by rw [hba11]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((q₁ ^ 2) • (1 : PolarizedClifford W)) := by
          rw [ha₁_sq, hb₁_sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            mul_one, ← sq]
  have hB2 : doubledB2 P * doubledB2 P = -((q₂ ^ 2) • 1) := by
    apply Subtype.ext
    change (a₂ * b₂) * (a₂ * b₂) = -((q₂ ^ 2) • (1 : PolarizedClifford W))
    calc
      (a₂ * b₂) * (a₂ * b₂) = a₂ * (b₂ * a₂) * b₂ := by simp only [mul_assoc]
      _ = -((a₂ * a₂) * (b₂ * b₂)) := by rw [hba22]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((q₂ ^ 2) • (1 : PolarizedClifford W)) := by
          rw [ha₂_sq, hb₂_sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            mul_one, ← sq]
  have hB12 : (doubledB1 P * doubledB2 P) * (doubledB1 P * doubledB2 P) = 1 := by
    have hcomm := doubledB1_comm_B2 P
    calc
      (doubledB1 P * doubledB2 P) * (doubledB1 P * doubledB2 P)
          = doubledB1 P * (doubledB2 P * doubledB1 P) * doubledB2 P := by simp only [mul_assoc]
      _ = (doubledB1 P * doubledB1 P) * (doubledB2 P * doubledB2 P) := by
          rw [← hcomm]
          simp only [mul_assoc]
      _ = (-((q₁ ^ 2) • 1)) * (-((q₂ ^ 2) • 1)) := by rw [hB1, hB2]
      _ = ((q₁ * q₂) ^ 2) • 1 := by
          rw [neg_mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_one,
            mul_pow]
      _ = 1 := by rw [P.norm_prod, one_pow, one_smul]
  exact ⟨hB1, hB2, hB12⟩

/-- Formula for `P_-` in terms of `B₁ * B₂`:
`P_- = ½(1 - B₁ * B₂)` and `(2 : ℚ) • P_- = 1 - B₁ * B₂`. -/
theorem doubledMinusIdempotent_eq_half_one_sub_B1_B2 {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledMinusIdempotent P = ((2 : ℚ)⁻¹) • (1 - doubledB1 P * doubledB2 P) ∧
      (2 : ℚ) • doubledMinusIdempotent P = 1 - doubledB1 P * doubledB2 P := by
  have h1 : doubledMinusIdempotent P = ((2 : ℚ)⁻¹) • (1 - doubledB1 P * doubledB2 P) := by
    dsimp [doubledMinusIdempotent]
    rw [doubledB1_mul_B2_eq_neg_J1_mul_J2, sub_neg_eq_add]
  refine ⟨h1, ?_⟩
  rw [h1, smul_smul]
  have htwo : (2 : ℚ) * (2 : ℚ)⁻¹ = 1 := by norm_num
  rw [htwo, one_smul]

/-- **UNIVERSAL MINUS-CHIRALITY SQUARE IDENTITY (`[NOVEL-THEOREM]`, `K * K = -4 • P_-`)**:
For ANY Kuga–Satake 2-plane `P`, the linear cross-bivector `K = q₂ • B₁ + q₁ • B₂` satisfies:
`K * K = (-4 : ℚ) • P_- = (-2 : ℚ) • (1 - B₁ * B₂)`! -/
theorem doubledK_sq_eq_neg_four_minusIdempotent {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledK P * doubledK P = (-4 : ℚ) • doubledMinusIdempotent P ∧
      doubledK P * doubledK P = (-2 : ℚ) • (1 - doubledB1 P * doubledB2 P) := by
  obtain ⟨hB1sq, hB2sq, _⟩ := doubledB1_sq_and_B2_sq P
  have hcomm := doubledB1_comm_B2 P
  let q₁ : ℚ := V.polarization.form P.e₁ P.e₁
  let q₂ : ℚ := V.polarization.form P.e₂ P.e₂
  have hq21 : (q₂ ^ 2) * (q₁ ^ 2) = 1 := by
    rw [← mul_pow, mul_comm, P.norm_prod, one_pow]
  have hq12 : (q₁ ^ 2) * (q₂ ^ 2) = 1 := by
    rw [← mul_pow, P.norm_prod, one_pow]
  have hK2 : doubledK P * doubledK P = (-2 : ℚ) • (1 - doubledB1 P * doubledB2 P) := by
    dsimp [doubledK]
    rw [add_mul, mul_add, mul_add]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [hB1sq, hB2sq, ← hcomm, smul_neg, smul_neg, smul_smul, smul_smul, ← sq q₂, ← sq q₁,
      hq21, hq12, one_smul, P.norm_prod, mul_comm q₂ q₁, P.norm_prod, one_smul]
    rw [neg_smul, two_smul]
    abel
  have hP : (-4 : ℚ) • doubledMinusIdempotent P = (-2 : ℚ) • (1 - doubledB1 P * doubledB2 P) := by
    rw [(doubledMinusIdempotent_eq_half_one_sub_B1_B2 P).1, smul_smul]
    congr 1
    norm_num
  exact ⟨by rw [hK2, hP], hK2⟩

-- === SECTION 2: Hamilton Quaternion Algebra ℍ_- = (J_-, K_-, IJ_-) on M_- ===

/-- Second normalized quaternion generator `K_- := (1/2) • K ∈ M_-`. -/
def doubledKMinus {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  ((2 : ℚ)⁻¹) • doubledK P

/-- Third quaternion generator `IJ_- := J_- * K_- ∈ M_-`. -/
def doubledIJMinus {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    PolarizedEvenClifford (polarizedDirectSum V V) :=
  doubledJMinus P * doubledKMinus P

/-- **THE MINUS-CHIRALITY HAMILTON QUATERNION ALGEBRA THEOREM (`[NOVEL-THEOREM]`)**:
On the minus-chirality summand `M_-` (with unit idempotent `P_-`), the triple
`(J_-, K_-, IJ_-)` satisfies the **exact Hamilton quaternion relations `(-1, -1)_ℚ`**:
1. `J_- * J_- = -P_-`,
2. `K_- * K_- = -P_-`,
3. `J_- * K_- = -(K_- * J_-)`,
4. `IJ_- * IJ_- = -P_-`! -/
theorem minusChirality_quaternion_relations {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) :
    doubledJMinus P * doubledJMinus P = -(doubledMinusIdempotent P) ∧
    doubledKMinus P * doubledKMinus P = -(doubledMinusIdempotent P) ∧
    doubledJMinus P * doubledKMinus P = -(doubledKMinus P * doubledJMinus P) ∧
    doubledIJMinus P * doubledIJMinus P = -(doubledMinusIdempotent P) := by
  have hJsq := (doubledJMinus_sq_and_absorption P).1
  have hJabsR := (doubledJMinus_sq_and_absorption P).2.1
  have hKabsL := (doubledK_mem_minusSummand P).2.1
  have hKsq : doubledKMinus P * doubledKMinus P = -(doubledMinusIdempotent P) := by
    dsimp [doubledKMinus]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      (doubledK_sq_eq_neg_four_minusIdempotent P).1, smul_smul, ← neg_one_smul ℚ]
    norm_num
  have hanti : doubledJMinus P * doubledKMinus P = -(doubledKMinus P * doubledJMinus P) := by
    dsimp [doubledKMinus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, doubledK_anticomm_JMinus P,
      smul_neg, neg_neg]
  have hIJsq : doubledIJMinus P * doubledIJMinus P = -(doubledMinusIdempotent P) := by
    dsimp [doubledIJMinus]
    calc
      (doubledJMinus P * doubledKMinus P) * (doubledJMinus P * doubledKMinus P)
          = doubledJMinus P * (doubledKMinus P * doubledJMinus P) * doubledKMinus P := by
              simp only [mul_assoc]
      _ = -(doubledJMinus P * (doubledJMinus P * doubledKMinus P) * doubledKMinus P) := by
            rw [hanti]
            simp only [mul_neg, neg_mul, neg_neg]
      _ = -((doubledJMinus P * doubledJMinus P) * (doubledKMinus P * doubledKMinus P)) := by
            simp only [mul_assoc]
      _ = -((-(doubledMinusIdempotent P)) * (-(doubledMinusIdempotent P))) := by rw [hJsq, hKsq]
      _ = -(doubledMinusIdempotent P) := by
            rw [neg_mul_neg, (doubledMinusIdempotent_ortho_and_sq P).2.2]
  exact ⟨hJsq, hKsq, hanti, hIJsq⟩

-- === SECTION 3: Global Cayley–Spin Norm Σ(μ) * Σ̄(μ) = (1 + μ²)² and Two-Sided Invertibility ===

/-- `K` commutes with `B₁ * B₂` inside `Cl⁺(V ⊕ V)`. -/
lemma doubledK_comm_B1B2 {k : ℤ} {V : PolarizedHodgeStructure k} (P : KugaSatakePlane V) :
    doubledK P * (doubledB1 P * doubledB2 P) = (doubledB1 P * doubledB2 P) * doubledK P := by
  have hB : doubledB1 P * doubledB2 P = (2 : ℚ) • doubledIdempotent P - 1 :=
    (doubledIdempotent_eq_half_one_add_B1_B2 P).2
  obtain ⟨_, _, hKPL, hKPR⟩ := doubledK_annihilates_JPlus_and_idempotent P
  rw [hB, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hKPL, hKPR,
    mul_one, one_mul]

/-- **GLOBAL CAYLEY–SPIN NORM & TWO-SIDED INVERSE THEOREM (`[NOVEL-THEOREM]`)**:
Across the ENTIRE even Clifford algebra `Cl⁺(V ⊕ V)`, the product of the Cayley–Spin rotor `Σ(μ)`
and its conjugate `Σ̄(μ)` cancels `+2μ² B₁B₂` against `-μ² K² = +2μ² (1 - B₁B₂)` to equal the
**pure scalar `(1 + μ²)² • 1`**, proving that `Σ(μ)⁻¹ = (1 + μ²)⁻² • Σ̄(μ)` is the **exact
two-sided inverse** of `Σ(μ)` in `Cl⁺(V ⊕ V)`! -/
theorem cayleySpinRotor_mul_conj_and_inv {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotor P μ * cayleySpinRotorConj P μ = ((1 + μ ^ 2) ^ 2) • 1 ∧
    cayleySpinRotorConj P μ * cayleySpinRotor P μ = ((1 + μ ^ 2) ^ 2) • 1 ∧
    cayleySpinRotor P μ * cayleySpinRotorInv P μ = 1 ∧
    cayleySpinRotorInv P μ * cayleySpinRotor P μ = 1 := by
  have hBsq := (doubledB1_sq_and_B2_sq P).2.2
  have hKsq := (doubledK_sq_eq_neg_four_minusIdempotent P).2
  have hKB := doubledK_comm_B1B2 P
  let B := doubledB1 P * doubledB2 P
  let K := doubledK P
  let A := (1 : PolarizedEvenClifford (polarizedDirectSum V V)) + (μ ^ 2) • B
  let M := μ • K
  have hcomm : A * M = M * A := by
    dsimp [A, M]
    rw [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hKB, smul_smul, smul_smul, mul_comm]
  have hL : cayleySpinRotor P μ = A - M := by
    dsimp [cayleySpinRotor, A, M, B, K]
    abel
  have hR : cayleySpinRotorConj P μ = A + M := by
    dsimp [cayleySpinRotorConj, A, M, B, K]
    abel
  have hdiff : (A - M) * (A + M) = A * A - M * M := by
    rw [mul_add, sub_mul, sub_mul, hcomm]
    abel
  have hdiff2 : (A + M) * (A - M) = A * A - M * M := by
    rw [mul_sub, add_mul A M A, add_mul A M M, ← hcomm]
    abel
  have hnorm1 : cayleySpinRotor P μ * cayleySpinRotorConj P μ = ((1 + μ ^ 2) ^ 2) • 1 := by
    rw [hL, hR, hdiff]
    have h1 : A * A =
        (1 + μ ^ 4) • (1 : PolarizedEvenClifford (polarizedDirectSum V V)) +
          (2 * μ ^ 2) • B := by
      dsimp [A]
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, hBsq, add_smul, one_smul, two_mul, add_smul]
      have hp : μ ^ 2 * μ ^ 2 = μ ^ 4 := by ring
      rw [hp]
      abel
    have h2 : M * M =
        (-2 * μ ^ 2) • (1 : PolarizedEvenClifford (polarizedDirectSum V V)) +
          (2 * μ ^ 2) • B := by
      dsimp [M]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, hKsq, smul_smul,
        smul_sub]
      have hm : μ ^ 2 * -2 = -2 * μ ^ 2 := by ring
      rw [hm, sub_eq_add_neg, ← neg_smul]
      have hm2 : -(-2 * μ ^ 2) = 2 * μ ^ 2 := by ring
      rw [hm2]
    rw [h1, h2]
    have hcancel :
        ((1 + μ ^ 4) • (1 : PolarizedEvenClifford (polarizedDirectSum V V)) + (2 * μ ^ 2) • B) -
        ((-2 * μ ^ 2) • (1 : PolarizedEvenClifford (polarizedDirectSum V V)) + (2 * μ ^ 2) • B) =
        ((1 + μ ^ 4) - (-2 * μ ^ 2)) • (1 : PolarizedEvenClifford (polarizedDirectSum V V)) := by
      rw [sub_smul]
      abel
    rw [hcancel]
    congr 1
    ring
  have hnorm2 : cayleySpinRotorConj P μ * cayleySpinRotor P μ = ((1 + μ ^ 2) ^ 2) • 1 := by
    rw [hR, hL, hdiff2, ← hdiff, ← hL, ← hR, hnorm1]
  have hden : (1 + μ ^ 2) ^ 2 ≠ 0 := by positivity
  have hinv1 : cayleySpinRotor P μ * cayleySpinRotorInv P μ = 1 := by
    dsimp [cayleySpinRotorInv]
    rw [Algebra.mul_smul_comm, hnorm1, smul_smul, inv_mul_cancel₀ hden, one_smul]
  have hinv2 : cayleySpinRotorInv P μ * cayleySpinRotor P μ = 1 := by
    dsimp [cayleySpinRotorInv]
    rw [Algebra.smul_mul_assoc, hnorm2, smul_smul, inv_mul_cancel₀ hden, one_smul]
  exact ⟨hnorm1, hnorm2, hinv1, hinv2⟩

end HodgeConjecture.Research
