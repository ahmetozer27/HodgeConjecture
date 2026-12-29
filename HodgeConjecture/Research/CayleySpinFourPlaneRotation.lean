/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.MinusChiralityQuaternion

/-!
# Track 3 & Track 1: Four-Plane Cayley–Spin Untwisted Inner Conjugation Theorem in `Cl(V ⊕ V)`

This module proves our **sixth original `[NOVEL-THEOREM]`**
(`cayleySpinRotor_fourPlane_unnormalized_conj`, `cayleySpinRotor_fourPlane_vector_rotation`),
closing the loop between:
- our Phase 8 vector-level special orthogonal Cayley rotation `U(μ) ∈ SO_HS(V ⊕ V)`
  (`DoubledKugaSatake.lean`), and
- our Phase 9–11 explicit 4-plane Cayley–Spin rotor
  `Σ(μ) = 1 - μ • K + μ² • (B₁ * B₂) ∈ Cl⁺(V ⊕ V)` and its global inverse
  `Σ(μ)⁻¹ = (1 + μ²)⁻² • Σ̄(μ)` (`CayleySpinAbsorption.lean`, `MinusChiralityQuaternion.lean`).

**Main Original Theorems (All Proved with Zero `sorry`):**
1. **Universal Single-Plane & Two-Plane Clifford Conjugation Engine
   (`singlePlane_rotor_norm_and_conj`, `twoPlane_factored_rotor_conj`)**:
   In any `ℚ`-algebra `R`, if `u² = w² = q₁ • 1`, `u * w = -(w * u)`, `B² = -(q₂² • 1)` with
   `q₁ * q₂ = 1`, and `B` commutes with `u` and `w`, then the factored 2-plane rotor
   `Σ = (q₁ • 1 - μ • (u * w)) * (q₂ • 1 - μ • B)` and its conjugate
   `Σ̄ = (q₂ • 1 + μ • B) * (q₁ • 1 + μ • (u * w))` satisfy:
   - `Σ * u * Σ̄ = (1 + μ²) • ((1 - μ²) • u + (2 * μ) • w)`
   - `Σ * w * Σ̄ = (1 + μ²) • ((1 - μ²) • w - (2 * μ) • u)`.
2. **THE FOUR-PLANE CAYLEY–SPIN UNTWISTED INNER CONJUGATION THEOREM (`[NOVEL-THEOREM]`,
   `cayleySpinRotor_fourPlane_unnormalized_conj`, `cayleySpinRotor_fourPlane_vector_rotation`)**:
   Inside the **full Clifford algebra `Cl(V ⊕ V)`**, untwisted inner conjugation
   `z ↦ Σ(μ).val * z * (Σ(μ)⁻¹).val` by our explicit even Clifford rotor `Σ(μ) ∈ Cl⁺(V ⊕ V)` maps
   all four basis vectors `(e₁, 0), (0, e₁), (e₂, 0), (0, e₂)` of the 4-plane `P ⊕ P ⊂ V ⊕ V` to
   their **exact rational `SO_HS(V ⊕ V)` Cayley-rotated images** with coefficients
   `c(μ) = (1 - μ²)/(1 + μ²)` and `s(μ) = 2μ/(1 + μ²)`:
   - `Σ(μ) * ι(e₁, 0) * Σ(μ)⁻¹ = ι( c(μ) • (e₁, 0) + s(μ) • (0, e₁) )`
   - `Σ(μ) * ι(0, e₁) * Σ(μ)⁻¹ = ι( -s(μ) • (e₁, 0) + c(μ) • (0, e₁) )`
   - `Σ(μ) * ι(e₂, 0) * Σ(μ)⁻¹ = ι( c(μ) • (e₂, 0) + s(μ) • (0, e₂) )`
   - `Σ(μ) * ι(0, e₂) * Σ(μ)⁻¹ = ι( -s(μ) • (e₂, 0) + c(μ) • (0, e₂) )`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Single-Plane and Two-Plane Spin Conjugation Engine in Abstract ℚ-Algebras ===

/-- Product of two elements that both anticommute with `z` commutes with `z`. -/
lemma mul_comm_of_anticomm_both {R : Type*} [Ring R] (x y z : R)
    (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y)) :
    (x * y) * z = z * (x * y) := by
  calc
    (x * y) * z = x * (y * z) := by rw [mul_assoc]
    _ = -(x * (z * y)) := by rw [hyz, mul_neg]
    _ = -((x * z) * y) := by rw [mul_assoc]
    _ = z * (x * y) := by rw [hxz, neg_mul, neg_neg, mul_assoc]

/-- **Single-Plane Clifford Rotor Norm and Basis Conjugation Lemma**:
For any orthogonal anticommuting pair `u, w` in a `ℚ`-algebra `R` with `u² = w² = q • 1` and
`u * w = -(w * u)`:
1. `(q • 1 - μ • (u * w)) * (q • 1 + μ • (u * w)) = (q² * (1 + μ²)) • 1`,
2. `(q • 1 - μ • (u * w)) * u * (q • 1 + μ • (u * w)) = q² • ((1 - μ²) • u + (2 * μ) • w)`,
3. `(q • 1 - μ • (u * w)) * w * (q • 1 + μ • (u * w)) = q² • ((1 - μ²) • w - (2 * μ) • u)`. -/
lemma singlePlane_rotor_norm_and_conj {R : Type*} [Ring R] [Algebra ℚ R]
    (u w : R) (q μ : ℚ)
    (hu : u * u = q • (1 : R))
    (hw : w * w = q • (1 : R))
    (huw : u * w = -(w * u)) :
    (q • (1 : R) - μ • (u * w)) * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2 * (1 + μ ^ 2)) • (1 : R) ∧
    (q • (1 : R) - μ • (u * w)) * u * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2) • ((1 - μ ^ 2) • u + (2 * μ) • w) ∧
    (q • (1 : R) - μ • (u * w)) * w * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2) • ((1 - μ ^ 2) • w - (2 * μ) • u) := by
  have hwu : w * u = -(u * w) := by rw [huw, neg_neg]
  have hBu : (u * w) * u = (-q) • w := by
    calc
      (u * w) * u = u * (w * u) := by rw [mul_assoc]
      _ = -((u * u) * w) := by rw [hwu]; simp only [mul_neg, mul_assoc]
      _ = (-q) • w := by rw [hu, Algebra.smul_mul_assoc, one_mul, neg_smul]
  have huB : u * (u * w) = q • w := by
    rw [← mul_assoc, hu, Algebra.smul_mul_assoc, one_mul]
  have hBw : (u * w) * w = q • u := by
    rw [mul_assoc, hw, Algebra.mul_smul_comm, mul_one]
  have hwB : w * (u * w) = (-q) • u := by
    calc
      w * (u * w) = (w * u) * w := by rw [mul_assoc]
      _ = -(u * (w * w)) := by rw [hwu]; simp only [neg_mul, mul_assoc]
      _ = (-q) • u := by rw [hw, Algebra.mul_smul_comm, mul_one, neg_smul]
  have hBsq : (u * w) * (u * w) = -((q ^ 2) • (1 : R)) := by
    calc
      (u * w) * (u * w) = ((u * w) * u) * w := by rw [← mul_assoc]
      _ = ((-q) • w) * w := by rw [hBu]
      _ = (-q) • (w * w) := by rw [Algebra.smul_mul_assoc]
      _ = -((q ^ 2) • (1 : R)) := by rw [hw, smul_smul, neg_mul, ← sq, neg_smul]
  have hqq : q * q = q ^ 2 := (sq q).symm
  have hμq2 : μ * (μ * q ^ 2) = q ^ 2 * μ ^ 2 := by ring
  have hr_norm : q ^ 2 * (1 + μ ^ 2) = q ^ 2 + q ^ 2 * μ ^ 2 := by ring
  have hnorm : (q • (1 : R) - μ • (u * w)) * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2 * (1 + μ ^ 2)) • (1 : R) := by
    rw [mul_add, sub_mul, sub_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
      hBsq, smul_neg]
    have hcomm_qμ : q * μ = μ * q := mul_comm q μ
    rw [hcomm_qμ, sub_neg_eq_add, hqq, hμq2, hr_norm, add_smul]
    abel
  have hLu : (q • (1 : R) - μ • (u * w)) * u = q • u + (μ * q) • w := by
    rw [sub_mul, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, hBu, smul_smul,
      mul_neg, neg_smul, sub_neg_eq_add]
  have huR : u * (q • (1 : R) + μ • (u * w)) = q • u + (μ * q) • w := by
    rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, huB, smul_smul]
  have hwR : w * (q • (1 : R) + μ • (u * w)) = q • w - (μ * q) • u := by
    rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, hwB, smul_smul,
      mul_neg, neg_smul, ← sub_eq_add_neg]
  have hLw : (q • (1 : R) - μ • (u * w)) * w = q • w - (μ * q) • u := by
    rw [sub_mul, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, hBw, smul_smul]
  have hqμq : q * (μ * q) = q ^ 2 * μ := by ring
  have hμqq : (μ * q) * q = q ^ 2 * μ := by ring
  have hμqμq : (μ * q) * (μ * q) = q ^ 2 * μ ^ 2 := by ring
  have hr1 : q ^ 2 * (1 - μ ^ 2) = q ^ 2 - q ^ 2 * μ ^ 2 := by ring
  have hr2 : q ^ 2 * (2 * μ) = q ^ 2 * μ + q ^ 2 * μ := by ring
  have hconju : (q • (1 : R) - μ • (u * w)) * u * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2) • ((1 - μ ^ 2) • u + (2 * μ) • w) := by
    rw [hLu, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, huR, hwR,
      smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_add, smul_smul, smul_smul, hqq, hqμq, hμqq, hμqμq, hr1, hr2, sub_smul, add_smul]
    abel
  have hconjw : (q • (1 : R) - μ • (u * w)) * w * (q • (1 : R) + μ • (u * w)) =
      (q ^ 2) • ((1 - μ ^ 2) • w - (2 * μ) • u) := by
    rw [hLw, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hwR, huR,
      smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul, hqq, hqμq, hμqq, hμqμq, hr1, hr2, sub_smul, add_smul]
    abel
  exact ⟨hnorm, hconju, hconjw⟩

/-- **Commuting Plane Rotor Pass-Through Lemma**:
If `B * B = -((q ^ 2) • 1)` and `B` commutes with `z` (`B * z = z * B`), then conjugating `z` by
`q • 1 - μ • B` and `q • 1 + μ • B` multiplies `z` by the pure scalar `q ^ 2 * (1 + μ ^ 2)`. -/
lemma singlePlane_rotor_conj_of_comm {R : Type*} [Ring R] [Algebra ℚ R]
    (B z : R) (q μ : ℚ)
    (hBsq : B * B = -((q ^ 2) • (1 : R)))
    (hcomm : B * z = z * B) :
    (q • (1 : R) - μ • B) * z * (q • (1 : R) + μ • B) =
      (q ^ 2 * (1 + μ ^ 2)) • z := by
  have hLz : (q • (1 : R) - μ • B) * z = z * (q • (1 : R) - μ • B) := by
    rw [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm]
  have hqq : q * q = q ^ 2 := (sq q).symm
  have hμq2 : μ * (μ * q ^ 2) = q ^ 2 * μ ^ 2 := by ring
  have hr_norm : q ^ 2 * (1 + μ ^ 2) = q ^ 2 + q ^ 2 * μ ^ 2 := by ring
  have hnorm : (q • (1 : R) - μ • B) * (q • (1 : R) + μ • B) =
      (q ^ 2 * (1 + μ ^ 2)) • (1 : R) := by
    rw [mul_add, sub_mul, sub_mul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
      hBsq, smul_neg]
    have hcomm_qμ : q * μ = μ * q := mul_comm q μ
    rw [hcomm_qμ, sub_neg_eq_add, hqq, hμq2, hr_norm, add_smul]
    abel
  rw [hLz, mul_assoc, hnorm, Algebra.mul_smul_comm, mul_one]

/-- **Two-Plane Factored Rotor Conjugation Theorem**:
If `(u, w)` is an orthogonal plane of norm `q₁` and `B` is an independent commuting bivector with
`B² = -(q₂² • 1)` and `q₁ * q₂ = 1`, then the 2-plane rotor
`((q₁ • 1 - μ • (u * w)) * (q₂ • 1 - μ • B))` and its conjugate
`((q₂ • 1 + μ • B) * (q₁ • 1 + μ • (u * w)))` act on `u` and `w` by `(1 + μ²)` times the exact
rational Cayley rotation! -/
lemma twoPlane_factored_rotor_conj {R : Type*} [Ring R] [Algebra ℚ R]
    (u w B : R) (q₁ q₂ μ : ℚ)
    (hu : u * u = q₁ • (1 : R))
    (hw : w * w = q₁ • (1 : R))
    (huw : u * w = -(w * u))
    (hBsq : B * B = -((q₂ ^ 2) • (1 : R)))
    (hBu : B * u = u * B)
    (hBw : B * w = w * B)
    (hnorm : q₁ * q₂ = 1) :
    ((q₁ • (1 : R) - μ • (u * w)) * (q₂ • (1 : R) - μ • B)) * u *
      ((q₂ • (1 : R) + μ • B) * (q₁ • (1 : R) + μ • (u * w))) =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • u + (2 * μ) • w) ∧
    ((q₁ • (1 : R) - μ • (u * w)) * (q₂ • (1 : R) - μ • B)) * w *
      ((q₂ • (1 : R) + μ • B) * (q₁ • (1 : R) + μ • (u * w))) =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • w - (2 * μ) • u) := by
  let R₁m := q₁ • (1 : R) - μ • (u * w)
  let R₁p := q₁ • (1 : R) + μ • (u * w)
  let R₂m := q₂ • (1 : R) - μ • B
  let R₂p := q₂ • (1 : R) + μ • B
  obtain ⟨_, h1u, h1w⟩ := singlePlane_rotor_norm_and_conj u w q₁ μ hu hw huw
  have h2u : R₂m * u * R₂p = (q₂ ^ 2 * (1 + μ ^ 2)) • u :=
    singlePlane_rotor_conj_of_comm B u q₂ μ hBsq hBu
  have h2w : R₂m * w * R₂p = (q₂ ^ 2 * (1 + μ ^ 2)) • w :=
    singlePlane_rotor_conj_of_comm B w q₂ μ hBsq hBw
  have hq12 : (q₂ ^ 2 * (1 + μ ^ 2)) * q₁ ^ 2 = 1 + μ ^ 2 := by
    calc
      (q₂ ^ 2 * (1 + μ ^ 2)) * q₁ ^ 2 = ((q₁ * q₂) ^ 2) * (1 + μ ^ 2) := by ring
      _ = 1 + μ ^ 2 := by rw [hnorm, one_pow, one_mul]
  constructor
  · change (R₁m * R₂m) * u * (R₂p * R₁p) = (1 + μ ^ 2) • ((1 - μ ^ 2) • u + (2 * μ) • w)
    calc
      (R₁m * R₂m) * u * (R₂p * R₁p) = R₁m * (R₂m * u * R₂p) * R₁p := by
        simp only [mul_assoc]
      _ = (q₂ ^ 2 * (1 + μ ^ 2)) • (R₁m * u * R₁p) := by
        rw [h2u, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = (1 + μ ^ 2) • ((1 - μ ^ 2) • u + (2 * μ) • w) := by
        rw [h1u, smul_smul, hq12]
  · change (R₁m * R₂m) * w * (R₂p * R₁p) = (1 + μ ^ 2) • ((1 - μ ^ 2) • w - (2 * μ) • u)
    calc
      (R₁m * R₂m) * w * (R₂p * R₁p) = R₁m * (R₂m * w * R₂p) * R₁p := by
        simp only [mul_assoc]
      _ = (q₂ ^ 2 * (1 + μ ^ 2)) • (R₁m * w * R₁p) := by
        rw [h2w, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = (1 + μ ^ 2) • ((1 - μ ^ 2) • w - (2 * μ) • u) := by
        rw [h1w, smul_smul, hq12]

-- === SECTION 2: 6TH ORIGINAL THEOREM — 4-Plane Cayley–Spin Vector Rotation in Cl(V ⊕ V) ===

/-- Factored product expansion of the conjugate rotor `Σ̄(μ)` in both orders:
`Σ̄(μ) = (q₁ • 1 + μ • B₁) * (q₂ • 1 + μ • B₂) = (q₂ • 1 + μ • B₂) * (q₁ • 1 + μ • B₁)`. -/
theorem cayleySpinRotorConj_eq_factored {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotorConj P μ =
      ((V.polarization.form P.e₁ P.e₁) • 1 + μ • doubledB1 P) *
      ((V.polarization.form P.e₂ P.e₂) • 1 + μ • doubledB2 P) ∧
    cayleySpinRotorConj P μ =
      ((V.polarization.form P.e₂ P.e₂) • 1 + μ • doubledB2 P) *
      ((V.polarization.form P.e₁ P.e₁) • 1 + μ • doubledB1 P) := by
  have hneg : cayleySpinRotorConj P μ = cayleySpinRotor P (-μ) := by
    dsimp [cayleySpinRotorConj, cayleySpinRotor]
    rw [neg_sq, neg_smul, sub_neg_eq_add]
  have h1 : cayleySpinRotorConj P μ =
      ((V.polarization.form P.e₁ P.e₁) • 1 + μ • doubledB1 P) *
      ((V.polarization.form P.e₂ P.e₂) • 1 + μ • doubledB2 P) := by
    rw [hneg, cayleySpinRotor_eq_factored P (-μ), neg_smul, neg_smul, sub_neg_eq_add,
      sub_neg_eq_add]
  refine ⟨h1, ?_⟩
  rw [h1, mul_add, add_mul, add_mul, add_mul, mul_add, mul_add]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
    doubledB1_comm_B2 P]
  have hc1 : V.polarization.form P.e₁ P.e₁ * V.polarization.form P.e₂ P.e₂ =
      V.polarization.form P.e₂ P.e₂ * V.polarization.form P.e₁ P.e₁ := mul_comm _ _
  have hc2 : V.polarization.form P.e₁ P.e₁ * μ = μ * V.polarization.form P.e₁ P.e₁ := mul_comm _ _
  have hc3 : μ * V.polarization.form P.e₂ P.e₂ = V.polarization.form P.e₂ P.e₂ * μ := mul_comm _ _
  rw [hc1, hc2, hc3]

/-- Commutative factored expansion of `Σ(μ)` in reverse order:
`Σ(μ) = (q₂ • 1 - μ • B₂) * (q₁ • 1 - μ • B₁)`. -/
theorem cayleySpinRotor_eq_factored_swap {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    cayleySpinRotor P μ =
      ((V.polarization.form P.e₂ P.e₂) • 1 - μ • doubledB2 P) *
      ((V.polarization.form P.e₁ P.e₁) • 1 - μ • doubledB1 P) := by
  rw [cayleySpinRotor_eq_factored P μ, mul_sub, sub_mul, sub_mul, sub_mul, mul_sub, mul_sub]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one,
    doubledB1_comm_B2 P]
  have hc1 : V.polarization.form P.e₁ P.e₁ * V.polarization.form P.e₂ P.e₂ =
      V.polarization.form P.e₂ P.e₂ * V.polarization.form P.e₁ P.e₁ := mul_comm _ _
  have hc2 : V.polarization.form P.e₁ P.e₁ * μ = μ * V.polarization.form P.e₁ P.e₁ := mul_comm _ _
  have hc3 : μ * V.polarization.form P.e₂ P.e₂ = V.polarization.form P.e₂ P.e₂ * μ := mul_comm _ _
  rw [hc1, hc2, hc3]

/-- **UNNORMALIZED FOUR-PLANE CAYLEY–SPIN CONJUGATION THEOREM (`[NOVEL-THEOREM]`)**:
Inside the full Clifford algebra `Cl(V ⊕ V)`, multiplying any of the four basis generators
`a₁ = ι(e₁, 0)`, `b₁ = ι(0, e₁)`, `a₂ = ι(e₂, 0)`, `b₂ = ι(0, e₂)` on the left by `Σ(μ).val` and
on the right by `Σ̄(μ).val` produces `(1 + μ²)` times the exact Cayley-rotated linear combination:
- `Σ(μ) * a₁ * Σ̄(μ) = (1 + μ²) • ((1 - μ²) • a₁ + (2 * μ) • b₁)`
- `Σ(μ) * b₁ * Σ̄(μ) = (1 + μ²) • ((1 - μ²) • b₁ - (2 * μ) • a₁)`
- `Σ(μ) * a₂ * Σ̄(μ) = (1 + μ²) • ((1 - μ²) • a₂ + (2 * μ) • b₂)`
- `Σ(μ) * b₂ * Σ̄(μ) = (1 + μ²) • ((1 - μ²) • b₂ - (2 * μ) • a₂)`! -/
theorem cayleySpinRotor_fourPlane_unnormalized_conj {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    let W := polarizedDirectSum V V
    let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((P.e₁, 0) : W.toPureHodgeStructure.carrier)
    let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((P.e₂, 0) : W.toPureHodgeStructure.carrier)
    let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((0, P.e₁) : W.toPureHodgeStructure.carrier)
    let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((0, P.e₂) : W.toPureHodgeStructure.carrier)
    (cayleySpinRotor P μ).val * a₁ * (cayleySpinRotorConj P μ).val =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • a₁ + (2 * μ) • b₁) ∧
    (cayleySpinRotor P μ).val * b₁ * (cayleySpinRotorConj P μ).val =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • b₁ - (2 * μ) • a₁) ∧
    (cayleySpinRotor P μ).val * a₂ * (cayleySpinRotorConj P μ).val =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • a₂ + (2 * μ) • b₂) ∧
    (cayleySpinRotor P μ).val * b₂ * (cayleySpinRotorConj P μ).val =
      (1 + μ ^ 2) • ((1 - μ ^ 2) • b₂ - (2 * μ) • a₂) := by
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
  have hab12 : a₁ * b₂ = -(b₂ * a₁) := clifford_inl_inr_anticomm V P.e₁ P.e₂
  have hba12 : b₂ * a₁ = -(a₁ * b₂) := by rw [hab12, neg_neg]
  have hab21 : a₂ * b₁ = -(b₁ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₁
  have hba21 : b₁ * a₂ = -(a₂ * b₁) := by rw [hab21, neg_neg]
  have hab22 : a₂ * b₂ = -(b₂ * a₂) := clifford_inl_inr_anticomm V P.e₂ P.e₂
  have hB1_sq : (a₁ * b₁) * (a₁ * b₁) = -((q₁ ^ 2) • (1 : PolarizedClifford W)) :=
    congrArg Subtype.val (doubledB1_sq_and_B2_sq P).1
  have hB2_sq : (a₂ * b₂) * (a₂ * b₂) = -((q₂ ^ 2) • (1 : PolarizedClifford W)) :=
    congrArg Subtype.val (doubledB1_sq_and_B2_sq P).2.1
  have hB2_a1 : (a₂ * b₂) * a₁ = a₁ * (a₂ * b₂) :=
    mul_comm_of_anticomm_both a₂ b₂ a₁ ha21 hba12
  have hB2_b1 : (a₂ * b₂) * b₁ = b₁ * (a₂ * b₂) :=
    mul_comm_of_anticomm_both a₂ b₂ b₁ hab21 hb21
  have hB1_a2 : (a₁ * b₁) * a₂ = a₂ * (a₁ * b₁) :=
    mul_comm_of_anticomm_both a₁ b₁ a₂ ha12 hba21
  have hB1_b2 : (a₁ * b₁) * b₂ = b₂ * (a₁ * b₁) :=
    mul_comm_of_anticomm_both a₁ b₁ b₂ hab12 hb12
  have hPlane1 := twoPlane_factored_rotor_conj a₁ b₁ (a₂ * b₂) q₁ q₂ μ
    ha₁_sq hb₁_sq hab11 hB2_sq hB2_a1 hB2_b1 P.norm_prod
  have hnorm21 : q₂ * q₁ = 1 := by rw [mul_comm, P.norm_prod]
  have hPlane2 := twoPlane_factored_rotor_conj a₂ b₂ (a₁ * b₁) q₂ q₁ μ
    ha₂_sq hb₂_sq hab22 hB1_sq hB1_a2 hB1_b2 hnorm21
  have hRot1 : (cayleySpinRotor P μ).val =
      (q₁ • (1 : PolarizedClifford W) - μ • (a₁ * b₁)) *
      (q₂ • (1 : PolarizedClifford W) - μ • (a₂ * b₂)) :=
    congrArg Subtype.val (cayleySpinRotor_eq_factored P μ)
  have hConj1 : (cayleySpinRotorConj P μ).val =
      (q₂ • (1 : PolarizedClifford W) + μ • (a₂ * b₂)) *
      (q₁ • (1 : PolarizedClifford W) + μ • (a₁ * b₁)) :=
    congrArg Subtype.val (cayleySpinRotorConj_eq_factored P μ).2
  have hRot2 : (cayleySpinRotor P μ).val =
      (q₂ • (1 : PolarizedClifford W) - μ • (a₂ * b₂)) *
      (q₁ • (1 : PolarizedClifford W) - μ • (a₁ * b₁)) :=
    congrArg Subtype.val (cayleySpinRotor_eq_factored_swap P μ)
  have hConj2 : (cayleySpinRotorConj P μ).val =
      (q₁ • (1 : PolarizedClifford W) + μ • (a₁ * b₁)) *
      (q₂ • (1 : PolarizedClifford W) + μ • (a₂ * b₂)) :=
    congrArg Subtype.val (cayleySpinRotorConj_eq_factored P μ).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRot1, hConj1]
    exact hPlane1.1
  · rw [hRot1, hConj1]
    exact hPlane1.2
  · rw [hRot2, hConj2]
    exact hPlane2.1
  · rw [hRot2, hConj2]
    exact hPlane2.2

/-- **THE FOUR-PLANE CAYLEY–SPIN VECTOR ROTATION THEOREM (`[NOVEL-THEOREM]`)**:
Inside the full Clifford algebra `Cl(V ⊕ V)`, untwisted inner conjugation
`z ↦ Σ(μ).val * z * (Σ(μ)⁻¹).val` by our explicit invertible 4-plane Cayley–Spin rotor
`Σ(μ) = 1 - μ • K + μ² • (B₁ * B₂) ∈ Cl⁺(V ⊕ V)` acts on all four basis vectors
`(e₁, 0), (0, e₁), (e₂, 0), (0, e₂)` of `P ⊕ P ⊂ V ⊕ V` as the **exact rational Cayley rotation
`U(μ) ∈ SO_HS(V ⊕ V)`** with coefficients `c(μ) = (1 - μ²)/(1 + μ²)` and `s(μ) = (2 * μ)/(1 + μ²)`:
1. `Σ(μ) * ι(e₁, 0) * Σ(μ)⁻¹ = ((1 - μ²)/(1 + μ²)) • ι(e₁, 0) + ((2 * μ)/(1 + μ²)) • ι(0, e₁)`
2. `Σ(μ) * ι(0, e₁) * Σ(μ)⁻¹ = -((2 * μ)/(1 + μ²)) • ι(e₁, 0) + ((1 - μ²)/(1 + μ²)) • ι(0, e₁)`
3. `Σ(μ) * ι(e₂, 0) * Σ(μ)⁻¹ = ((1 - μ²)/(1 + μ²)) • ι(e₂, 0) + ((2 * μ)/(1 + μ²)) • ι(0, e₂)`
4. `Σ(μ) * ι(0, e₂) * Σ(μ)⁻¹ = -((2 * μ)/(1 + μ²)) • ι(e₂, 0) + ((1 - μ²)/(1 + μ²)) • ι(0, e₂)`! -/
theorem cayleySpinRotor_fourPlane_vector_rotation {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ) :
    let W := polarizedDirectSum V V
    let a₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((P.e₁, 0) : W.toPureHodgeStructure.carrier)
    let a₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((P.e₂, 0) : W.toPureHodgeStructure.carrier)
    let b₁ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((0, P.e₁) : W.toPureHodgeStructure.carrier)
    let b₂ := CliffordAlgebra.ι (polarizedQuadraticForm W)
      ((0, P.e₂) : W.toPureHodgeStructure.carrier)
    let c : ℚ := (1 - μ ^ 2) / (1 + μ ^ 2)
    let s : ℚ := (2 * μ) / (1 + μ ^ 2)
    (cayleySpinRotor P μ).val * a₁ * (cayleySpinRotorInv P μ).val = c • a₁ + s • b₁ ∧
    (cayleySpinRotor P μ).val * b₁ * (cayleySpinRotorInv P μ).val = c • b₁ - s • a₁ ∧
    (cayleySpinRotor P μ).val * a₂ * (cayleySpinRotorInv P μ).val = c • a₂ + s • b₂ ∧
    (cayleySpinRotor P μ).val * b₂ * (cayleySpinRotorInv P μ).val = c • b₂ - s • a₂ := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := cayleySpinRotor_fourPlane_unnormalized_conj P μ
  have hden : 1 + μ ^ 2 ≠ 0 := by positivity
  have hinv_val : (cayleySpinRotorInv P μ).val =
      (((1 + μ ^ 2) ^ 2)⁻¹) • (cayleySpinRotorConj P μ).val := rfl
  have hc : ((1 + μ ^ 2) ^ 2)⁻¹ * (1 + μ ^ 2) * (1 - μ ^ 2) =
      (1 - μ ^ 2) / (1 + μ ^ 2) := by
    field_simp [hden]
  have hs : ((1 + μ ^ 2) ^ 2)⁻¹ * (1 + μ ^ 2) * (2 * μ) =
      (2 * μ) / (1 + μ ^ 2) := by
    field_simp [hden]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv_val, Algebra.mul_smul_comm, ha1, smul_smul, smul_add, smul_smul, smul_smul, hc, hs]
  · rw [hinv_val, Algebra.mul_smul_comm, hb1, smul_smul, smul_sub, smul_smul, smul_smul, hc, hs]
  · rw [hinv_val, Algebra.mul_smul_comm, ha2, smul_smul, smul_add, smul_smul, smul_smul, hc, hs]
  · rw [hinv_val, Algebra.mul_smul_comm, hb2, smul_smul, smul_sub, smul_smul, smul_smul, hc, hs]

end HodgeConjecture.Research
