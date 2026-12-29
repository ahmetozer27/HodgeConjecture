/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ChiralKugaSatakeDichotomy

/-!
# Track 1: Orthogonal Complement Spin Factorization `S = Σ(μ) * S_⊥` on `M_+`

For a polarized pure `ℚ`-Hodge structure `(V, Q)` with Kuga–Satake 2-plane `P = (e₁, e₂)`, any
special orthogonal Cayley doubling isometry `U(φ) ∈ SO_HS(V ⊕ V)` of a self-adjoint RM endomorphism
`φ` (acting by scalar `μ` on `P` and preserving `P^⊥`) has a Spin representative factoring into
the 4-plane Cayley–Spin rotor `Σ(μ)` times an orthogonal-complement even Clifford element
`S_⊥ ∈ Cl⁺(P^⊥ ⊕ P^⊥) ⊆ Cl⁺(V ⊕ V)`.

Because every vector in `P^⊥ ⊕ P^⊥` is orthogonal to `(e₁, 0), (e₂, 0), (0, e₁), (0, e₂)`, every
even Clifford element `S_⊥ ∈ Cl⁺(P^⊥ ⊕ P^⊥)` **commutes** with both `J₁` and `J₂`.

This file proves (with zero `sorry`):
1. **Orthogonal-Complement Chiral Commutation (`orthogonalSpin_comm_chiralOperators`)**:
   Any `S_⊥ ∈ Cl⁺(V ⊕ V)` that commutes with `J₁` and `J₂` automatically commutes with ALL FOUR
   chiral operators `P_+`, `J_+`, `P_-`, and `J_-`, and left multiplication `L_{S_⊥}` preserves
   `M_+` and commutes with `L_{J_+}`!
2. **Full Factored Spin Conjugation Theorem on `M_+` (`factoredSpin_action_on_doubledSummand`)**:
   For the composite Spin element `S := Σ(μ) * S_⊥` and its inverse `S⁻¹ := S_⊥⁻¹ * Σ(μ)⁻¹`,
   its inner conjugation action on **every `x ∈ M_+ = doubledKugaSatakeSummand P`** collapses
   `Σ(μ)` on the left and factors into two weight-1 `J_+`-commuting operators:
   **`S * x * S⁻¹ = S_⊥ * x * ((1 + μ²)⁻¹ • (Σ̄(μ) * S_⊥⁻¹)) ∈ M_+`**!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture

-- === SECTION 1: Orthogonal Complement Spin Element S_⊥ and Commutation with Chiral Operators ===

/-- Any even Clifford element `s ∈ Cl⁺(V ⊕ V)` that commutes with `J₁` and `J₂` (such as any
element of `Cl⁺(P^⊥ ⊕ P^⊥)`) automatically commutes with `P_+`, `J_+`, `P_-`, and `J_-`! -/
theorem orthogonalSpin_comm_chiralOperators {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V)
    (s : PolarizedEvenClifford (polarizedDirectSum V V))
    (hJ1 : s * doubledJ1 P = doubledJ1 P * s)
    (hJ2 : s * doubledJ2 P = doubledJ2 P * s) :
    s * doubledIdempotent P = doubledIdempotent P * s ∧
    s * doubledJPlus P = doubledJPlus P * s ∧
    s * doubledMinusIdempotent P = doubledMinusIdempotent P * s ∧
    s * doubledJMinus P = doubledJMinus P * s := by
  have hJ12 : s * (doubledJ1 P * doubledJ2 P) = (doubledJ1 P * doubledJ2 P) * s := by
    rw [← mul_assoc, hJ1, mul_assoc, hJ2, ← mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [doubledIdempotent]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hJ12]
  · dsimp [doubledJPlus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, hJ1, hJ2]
  · dsimp [doubledMinusIdempotent]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hJ12]
  · dsimp [doubledJMinus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, hJ1, hJ2]

/-- Left multiplication by an orthogonal-complement Spin element `s` preserves the doubled
Kuga–Satake summand `M_+` and commutes with the weight-1 complex structure `L_{J_+}`! -/
theorem orthogonalSpin_preserves_summand_and_comm_JPlus {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V)
    (s : PolarizedEvenClifford (polarizedDirectSum V V))
    (hJ1 : s * doubledJ1 P = doubledJ1 P * s)
    (hJ2 : s * doubledJ2 P = doubledJ2 P * s)
    (x : PolarizedEvenClifford (polarizedDirectSum V V))
    (hx : x ∈ doubledKugaSatakeSummand P) :
    s * x ∈ doubledKugaSatakeSummand P ∧
      doubledJPlus P * (s * x) = s * (doubledJPlus P * x) := by
  obtain ⟨hP, hJ, _, _⟩ := orthogonalSpin_comm_chiralOperators P s hJ1 hJ2
  have hxP : doubledIdempotent P * x = x := hx
  refine ⟨?_, ?_⟩
  · change doubledIdempotent P * (s * x) = s * x
    rw [← mul_assoc, ← hP, mul_assoc, hxP]
  · rw [← mul_assoc, ← hJ, mul_assoc]

-- === SECTION 2: Weight-1 Decomposition on M_+ of the Factored Spin Lift S = Σ(μ) * S_⊥ ===

/-- **Factored Spin Action Theorem on the Doubled Kuga–Satake Summand `M_+`**:
Let `S := Σ(μ) * S_⊥` and `S⁻¹ := S_⊥⁻¹ * Σ(μ)⁻¹`, where `S_⊥` commutes with `J₁` and `J₂`.
Then for **every `x ∈ M_+ = doubledKugaSatakeSummand P`**:
1. Inner Spin conjugation `S * x * S⁻¹` absorbs `Σ(μ)` on the left and simplifies to:
   **`S * x * S⁻¹ = (S_⊥ * x) * ((1 + μ²)⁻¹ • (S_⊥⁻¹ * Σ̄(μ)))`**,
2. `S * x * S⁻¹ ∈ M_+`, AND
3. Both the left factor `y ↦ S_⊥ * y` and the right factor
   `y ↦ y * ((1 + μ²)⁻¹ • (S_⊥⁻¹ * Σ̄(μ)))` commute with `L_{J_+}`! -/
theorem factoredSpin_action_on_doubledSummand {k : ℤ} {V : PolarizedHodgeStructure k}
    (P : KugaSatakePlane V) (μ : ℚ)
    (s sInv : PolarizedEvenClifford (polarizedDirectSum V V))
    (hJ1 : s * doubledJ1 P = doubledJ1 P * s)
    (hJ2 : s * doubledJ2 P = doubledJ2 P * s)
    (x : PolarizedEvenClifford (polarizedDirectSum V V))
    (hx : x ∈ doubledKugaSatakeSummand P) :
    let S := cayleySpinRotor P μ * s
    let SInv := sInv * cayleySpinRotorInv P μ
    let R := (1 + μ ^ 2)⁻¹ • (sInv * cayleySpinRotorConj P μ)
    S * x * SInv = (s * x) * R ∧
    (s * x) * R ∈ doubledKugaSatakeSummand P ∧
    doubledJPlus P * ((s * x) * R) = (s * (doubledJPlus P * x)) * R := by
  intro S SInv R
  have hsx := orthogonalSpin_preserves_summand_and_comm_JPlus P s hJ1 hJ2 x hx
  have hcollapse := cayleySpinRotor_conj_eq_rightMul_on_summand P μ (s * x) hsx.1
  have hden : 1 + μ ^ 2 ≠ 0 := by positivity
  have h1 : S * x * SInv = (s * x) * R := by
    dsimp [S, SInv, R, cayleySpinRotorInv]
    rw [mul_assoc (cayleySpinRotor P μ) s x, hcollapse.1, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, ← Algebra.mul_smul_comm]
    congr 2
    field_simp [hden]
  have h2 : (s * x) * R ∈ doubledKugaSatakeSummand P := by
    have hsxP : doubledIdempotent P * (s * x) = s * x := hsx.1
    change doubledIdempotent P * ((s * x) * R) = (s * x) * R
    rw [← mul_assoc, hsxP]
  have h3 : doubledJPlus P * ((s * x) * R) = (s * (doubledJPlus P * x)) * R := by
    rw [← mul_assoc, hsx.2]
  exact ⟨h1, h2, h3⟩

end HodgeConjecture.Research
