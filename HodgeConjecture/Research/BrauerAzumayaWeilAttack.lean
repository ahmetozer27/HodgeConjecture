/-
Copyright (c) 2026 Milenyum Projeleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Research.ChernTwoHyperholomorphicAttack
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Phase 37: Brauer Class, Quaternion Algebra, and Projective Hyperholomorphic Azumaya Algebra

In Phase 36, we proved that when `δ(h) ∉ N_{K/ℚ}(K^×)` (`(ℚ(i), 3)` and `(ℚ(√-3), 2)`), an untwisted K3 descent
involution does not exist. This module investigates the same obstruction (without retreating to an artificial
`ℚ(√δ)` extension) via the quaternion algebra `(-d, δ)_ℚ`, the endomorphism Azumaya algebra `A = End(E)`, and its
`c_2(A)` class.

## Four Sections (`0 sorry`, `0 axiom`, `0 opaque`)

1. **Section 1 — Quaternion algebra bridge** (fully proved):
   - `QuatAlg.HasZeroDivisor (-d) δ ↔ IsQuadNorm d δ` (`hasZeroDivisor_iff_isQuadNorm`),
   - `a K3 descent involution exists ↔ (-d, δ)_ℚ splits` (`no_k3DescentInvolution_iff_...`),
   - `(-1, 3)_ℚ` and `(-3, 2)_ℚ` are division algebras without zero divisors,
   - **Honesty finding:** every quaternion algebra splits over `ℂ`
     (`quat_splits_over_complex`); hence the arithmetic Brauer class over `ℚ` is NOT directly
     a Brauer class on the complex variety.
2. **Section 2 — `c_2(A)` lift** (fully proved, with Bertini surface as input data):
   - `c_1(End E) = 0`, `c_2(End E) = Δ(E)` (derived from the splitting principle formula),
   - `Δ(E)` is invariant under formal B-field twists (`bogomolovDiscriminant_formalTwist_...`),
   - `c_2(A) = [S] - q H²` and `[S]` is algebraic, `⟨c_2(A), α⟩ ≠ 0 ⇒ α ∉ Phantom`.
3. **Section 3 — Projective hyperholomorphic transfer** (conditional, with explicit hypotheses):
   - `⟨c_2(A_t), τα₀⟩ = ⟨c_2(A_0), α₀⟩`, hence `τα₀ ∉ Phantom`,
   - REQUIRED condition for transfer: `τ c_2(A_0) + q H²` must be algebraic.
4. **Section 4 — Synthesis and remaining obstructions** (`brauerAzumaya_frontier`).

## Remaining Concrete Obstructions (Unconcealed)

- **R1:** `(-d, δ)_ℚ` splits on the complex variety; the Azumaya class in `H²(X, 𝒪^*)_tors`
  must originate from the transcendental lattice. The link between `(-d, δ)_ℚ` and this class is NOT ESTABLISHED.
- **R2:** Existence of `A_0` on special fibers giving `⟨Δ(A_0), α₀⟩ ≠ 0` (Kummer/Mukai) is OPEN.
- **R3:** `F^{0,2} = 0 ⇒ A_t` deforms (Verbitsky/Markman) is NOT formalized;
  the `flat_c₂` field is an input.
- **R4:** Smoothness of the degeneracy surface (Kleiman–Bertini) is an input.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeConjecture.Cycles
  HodgeConjecture.Cohomology HodgeConjecture.Statement
open scoped BigOperators TensorProduct

universe u

-- === SECTION 1: Quaternion Algebra (-d, δ) and the Brauer Class Bridge ===

/-- Generalized quaternion algebra `(a, b)_R` (`i² = a`, `j² = b`, `ij = -ji`),
4-component over `R`: `x0 + x1 i + x2 j + x3 ij`. -/
@[ext]
structure QuatAlg (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R

namespace QuatAlg

section CommRingPart

variable {R : Type*} [CommRing R]

/-- Zero element. -/
def zero : QuatAlg R := ⟨0, 0, 0, 0⟩

/-- Non-zeroness (componentwise, without requiring a `Zero` instance). -/
def NonzeroQ (x : QuatAlg R) : Prop := ¬ (x.x0 = 0 ∧ x.x1 = 0 ∧ x.x2 = 0 ∧ x.x3 = 0)

/-- `(a, b)` quaternion multiplication. -/
def mul (a b : R) (x y : QuatAlg R) : QuatAlg R where
  x0 := x.x0 * y.x0 + a * x.x1 * y.x1 + b * x.x2 * y.x2 - a * b * x.x3 * y.x3
  x1 := x.x0 * y.x1 + x.x1 * y.x0 - b * x.x2 * y.x3 + b * x.x3 * y.x2
  x2 := x.x0 * y.x2 + x.x2 * y.x0 + a * x.x1 * y.x3 - a * x.x3 * y.x1
  x3 := x.x0 * y.x3 + x.x3 * y.x0 + x.x1 * y.x2 - x.x2 * y.x1

/-- Quaternion conjugate. -/
def conj (x : QuatAlg R) : QuatAlg R := ⟨x.x0, -x.x1, -x.x2, -x.x3⟩

/-- Reduced norm `x0² - a x1² - b x2² + ab x3²`. -/
def nrm (a b : R) (x : QuatAlg R) : R :=
  x.x0 ^ 2 - a * x.x1 ^ 2 - b * x.x2 ^ 2 + a * b * x.x3 ^ 2

/-- Having zero divisors (i.e., split as `M₂`): criterion for triviality of the Brauer class. -/
def HasZeroDivisor (a b : R) : Prop :=
  ∃ x y : QuatAlg R, NonzeroQ x ∧ NonzeroQ y ∧ mul a b x y = zero

/-- `x · x̄ = nrm(x)`. -/
theorem mul_conj_self (a b : R) (x : QuatAlg R) :
    mul a b x (conj x) = ⟨nrm a b x, 0, 0, 0⟩ := by
  ext <;> (dsimp only [mul, conj, nrm]; ring)

/-- The reduced norm is multiplicative. -/
theorem nrm_mul (a b : R) (x y : QuatAlg R) :
    nrm a b (mul a b x y) = nrm a b x * nrm a b y := by
  dsimp only [nrm, mul]; ring

end CommRingPart

section FieldPart

variable {K : Type*} [Field K]

/-- Existence of a zero divisor ⇔ existence of a nonzero isotropic element. -/
theorem hasZeroDivisor_iff_isotropic (a b : K) :
    HasZeroDivisor a b ↔ ∃ x : QuatAlg K, NonzeroQ x ∧ nrm a b x = 0 := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have h := nrm_mul a b x y
    have hz : nrm a b (zero : QuatAlg K) = 0 := by dsimp only [nrm, zero]; ring
    rw [hxy, hz] at h
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact ⟨x, hx, h0⟩
    · exact ⟨y, hy, h0⟩
  · rintro ⟨x, hx, hn⟩
    refine ⟨x, conj x, hx, ?_, ?_⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact hx ⟨h0, neg_eq_zero.mp h1, neg_eq_zero.mp h2, neg_eq_zero.mp h3⟩
    · rw [mul_conj_self, hn]; rfl

end FieldPart

end QuatAlg

/-- Helper lemma: for `d > 0`, `u² + d v² = 0 ⇒ u = v = 0`. -/
private lemma b37_sq_add_mul_sq_eq_zero {d : ℚ} (hd : 0 < d) {u v : ℚ}
    (h : u ^ 2 + d * v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have hu : u ^ 2 = 0 := by linarith [sq_nonneg u, mul_nonneg hd.le (sq_nonneg v)]
  have hv : d * v ^ 2 = 0 := by linarith [sq_nonneg u, mul_nonneg hd.le (sq_nonneg v)]
  refine ⟨(pow_eq_zero_iff two_ne_zero).mp hu, ?_⟩
  have hv2 : v ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left hd.ne'
  exact (pow_eq_zero_iff two_ne_zero).mp hv2

/-- **QUATERNION–NORM BRIDGE (`hasZeroDivisor_iff_isQuadNorm`)**:
The algebra `(-d, δ)_ℚ` has a zero divisor **if and only if** `δ ∈ N_{ℚ(√-d)/ℚ}`. -/
theorem hasZeroDivisor_iff_isQuadNorm (d δ : ℚ) (hd : 0 < d) :
    QuatAlg.HasZeroDivisor (-d) δ ↔ IsQuadNorm d δ := by
  rw [QuatAlg.hasZeroDivisor_iff_isotropic]
  constructor
  · rintro ⟨x, hx, hn⟩
    dsimp only [QuatAlg.nrm] at hn
    have hkey : x.x0 ^ 2 + d * x.x1 ^ 2 = δ * (x.x2 ^ 2 + d * x.x3 ^ 2) := by
      linear_combination hn
    have hw : x.x2 ^ 2 + d * x.x3 ^ 2 ≠ 0 := by
      intro hw
      have hz : x.x0 ^ 2 + d * x.x1 ^ 2 = 0 := by rw [hkey, hw, mul_zero]
      obtain ⟨e2, e3⟩ := b37_sq_add_mul_sq_eq_zero hd hw
      obtain ⟨e0, e1⟩ := b37_sq_add_mul_sq_eq_zero hd hz
      exact hx ⟨e0, e1, e2, e3⟩
    generalize hN : x.x2 ^ 2 + d * x.x3 ^ 2 = N at hkey hw
    have hid : (x.x0 * x.x2 + d * x.x1 * x.x3) ^ 2 + d * (x.x1 * x.x2 - x.x0 * x.x3) ^ 2 =
        (x.x0 ^ 2 + d * x.x1 ^ 2) * N := by
      rw [← hN]; ring
    refine ⟨((x.x0 * x.x2 + d * x.x1 * x.x3) * N⁻¹, (x.x1 * x.x2 - x.x0 * x.x3) * N⁻¹), ?_⟩
    dsimp only [qnorm]
    calc ((x.x0 * x.x2 + d * x.x1 * x.x3) * N⁻¹) ^ 2 +
          d * ((x.x1 * x.x2 - x.x0 * x.x3) * N⁻¹) ^ 2
        = ((x.x0 * x.x2 + d * x.x1 * x.x3) ^ 2 + d * (x.x1 * x.x2 - x.x0 * x.x3) ^ 2) *
            (N⁻¹) ^ 2 := by ring
      _ = (δ * N) * N * (N⁻¹) ^ 2 := by rw [hid, hkey]
      _ = δ * (N * N⁻¹) ^ 2 := by ring
      _ = δ := by rw [mul_inv_cancel₀ hw, one_pow, mul_one]
  · rintro ⟨z, hz⟩
    refine ⟨⟨z.1, z.2, 1, 0⟩, ?_, ?_⟩
    · rintro ⟨_, _, h, _⟩
      exact one_ne_zero h
    · dsimp only [QuatAlg.nrm]
      dsimp only [qnorm] at hz
      linear_combination hz

/-- **K3 DESCENT INVOLUTION ⇔ QUATERNION ALGEBRA SPLITS
(`k3DescentInvolution_exists_iff_quat_splits`)**:
An involution `(λ ⋆_h)² = id` exists ⇔ `(-d, δ(h))_ℚ` has zero divisors. -/
theorem k3DescentInvolution_exists_iff_quat_splits (d c₀ c₁ c₂ c₃ : ℚ) (hd : 0 < d)
    (hδ : c₀ * c₁ * c₂ * c₃ ≠ 0) :
    (∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
        scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) = ξ) ↔
      QuatAlg.HasZeroDivisor (-d) (c₀ * c₁ * c₂ * c₃) :=
  (exists_k3DescentInvolution_iff_disc_is_norm d c₀ c₁ c₂ c₃ hδ).trans
    (hasZeroDivisor_iff_isQuadNorm d _ hd).symm

/-- **NO DESCENT INVOLUTION ⇔ `(-d, δ)_ℚ` IS A DIVISION ALGEBRA
(`no_k3DescentInvolution_iff_quat_division`)**. -/
theorem no_k3DescentInvolution_iff_quat_division (d c₀ c₁ c₂ c₃ : ℚ) (hd : 0 < d)
    (hδ : c₀ * c₁ * c₂ * c₃ ≠ 0) :
    (¬ ∃ lam : ℚ × ℚ, ∀ ξ : ExtTwoK4,
        scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam (scaledWeilHodgeStar d c₀ c₁ c₂ c₃ lam ξ) = ξ) ↔
      ¬ QuatAlg.HasZeroDivisor (-d) (c₀ * c₁ * c₂ * c₃) :=
  not_congr (k3DescentInvolution_exists_iff_quat_splits d c₀ c₁ c₂ c₃ hd hδ)

/-- **`(-1, 3)_ℚ` IS A DIVISION ALGEBRA** (`K = ℚ(i)`, `δ = 3`). -/
theorem quat_neg1_three_isDivision : ¬ QuatAlg.HasZeroDivisor (-1 : ℚ) 3 := by
  have h := hasZeroDivisor_iff_isQuadNorm 1 3 one_pos
  rw [h]
  exact not_isQuadNorm_one_three

/-- **`(-3, 2)_ℚ` IS A DIVISION ALGEBRA** (`K = ℚ(√-3)`, `δ = 2`). -/
theorem quat_neg3_two_isDivision : ¬ QuatAlg.HasZeroDivisor (-3 : ℚ) 2 := by
  have h := hasZeroDivisor_iff_isQuadNorm 3 2 (by norm_num)
  rw [h]
  exact not_isQuadNorm_three_two

/-- In the `δ = 1` (norm) case, the algebra splits for every `d` (the regime studied by Markman). -/
theorem quat_splits_of_disc_one (d : ℚ) : QuatAlg.HasZeroDivisor (-d) (1 : ℚ) := by
  refine ⟨⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ?_, ?_, ?_⟩
  · rintro ⟨h, _, _, _⟩
    exact one_ne_zero h
  · rintro ⟨h, _, _, _⟩
    exact one_ne_zero h
  · ext <;> (dsimp only [QuatAlg.mul, QuatAlg.zero]; ring)

/-- **HONESTY FINDING (`quat_splits_over_complex`)**: EVERY quaternion algebra splits over
`ℂ`. Therefore, the `(-d, δ)` Brauer class over `ℚ` does not directly yield a
Brauer class on the complex variety. -/
theorem quat_splits_over_complex (a b : ℂ) : QuatAlg.HasZeroDivisor a b := by
  rw [QuatAlg.hasZeroDivisor_iff_isotropic]
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare a
  refine ⟨⟨s, 1, 0, 0⟩, ?_, ?_⟩
  · rintro ⟨_, h, _, _⟩
    exact one_ne_zero h
  · dsimp only [QuatAlg.nrm]
    rw [hs]; ring

-- === SECTION 2: Azumaya Algebra A = End(E) and Lifting c₂(A) ===

section AzumayaChern

/-- Shorthand for `H^k(X(ℂ), ℚ)`. -/
abbrev CohDeg {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u}) [IsProjectiveOverSpecC toSpecX]
    (k : ℕ) :=
  RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k

/-- `H² × H² → H⁴` intersection product. -/
def cup22 {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecX]
    (u v : CohDeg toSpecX 2) : CohDeg toSpecX 4 :=
  rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 2 2 u v

variable {X : Scheme.{u}} {toSpecX : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecX]

theorem cup22_add_left (u u' v : CohDeg toSpecX 2) :
    cup22 (u + u') v = cup22 u v + cup22 u' v := by
  unfold cup22; rw [map_add, LinearMap.add_apply]

theorem cup22_add_right (u v v' : CohDeg toSpecX 2) :
    cup22 u (v + v') = cup22 u v + cup22 u v' := by
  unfold cup22; rw [map_add]

theorem cup22_smul_left (q : ℚ) (u v : CohDeg toSpecX 2) :
    cup22 (q • u) v = q • cup22 u v := by
  unfold cup22; rw [map_smul, LinearMap.smul_apply]

theorem cup22_smul_right (q : ℚ) (u v : CohDeg toSpecX 2) :
    cup22 u (q • v) = q • cup22 u v := by
  unfold cup22; rw [map_smul]

theorem cup22_neg_left (u v : CohDeg toSpecX 2) : cup22 (-u) v = -cup22 u v := by
  unfold cup22; rw [map_neg, LinearMap.neg_apply]

theorem cup22_neg_right (u v : CohDeg toSpecX 2) : cup22 u (-v) = -cup22 u v := by
  unfold cup22; rw [map_neg]

theorem cup22_zero_left (v : CohDeg toSpecX 2) : cup22 0 v = 0 := by
  unfold cup22; rw [map_zero, LinearMap.zero_apply]

/-- Helper: `cohomCast` is the identity along `m = m`. -/
private lemma b37_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

/-- For degree-2 classes, the intersection product is commutative. -/
theorem cup22_comm [SmoothOfRelativeDimension 4 toSpecX]
    (u v : CohDeg toSpecX 2) : cup22 u v = cup22 v u := by
  have hcomm := smoothProjective_cup_comm (d := 4) (toSpecC := toSpecX) u v
  have hev : Even (2 * 2) := ⟨2, by ring⟩
  rw [hev.neg_one_pow, one_smul] at hcomm
  exact hcomm.symm.trans (b37_cohomCast_self _ _)

/-- The `cup22` form of the Bogomolov discriminant. -/
theorem bogomolovDiscriminant_eq_cup22 (r : ℚ)
    (c₁ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    bogomolovDiscriminant r c₁ c₂ = (2 * r) • c₂ - (r - 1) • cup22 c₁ c₁ := rfl

/-- First Chern class of the tensor product: `c₁(E ⊗ F) = rk F · c₁(E) + rk E · c₁(F)`. -/
def tensorChernOne (rE rF : ℚ) (a b : CohDeg toSpecX 2) : CohDeg toSpecX 2 :=
  rF • a + rE • b

/-- Second Chern class of the tensor product (splitting principle formula; taken as input). -/
def tensorChernTwo (rE rF : ℚ) (a₁ b₁ : CohDeg toSpecX 2) (a₂ b₂ : CohDeg toSpecX 4) :
    CohDeg toSpecX 4 :=
  rF • a₂ + rE • b₂ + (rF * (rF - 1) / 2) • cup22 a₁ a₁ +
    (rE * (rE - 1) / 2) • cup22 b₁ b₁ + (rE * rF - 1) • cup22 a₁ b₁

/-- **`c₁(End E) = 0`** (`End E = E ⊗ E^∨`, `c₁(E^∨) = -c₁(E)`). -/
theorem tensorChernOne_end_eq_zero (r : ℚ) (c₁ : CohDeg toSpecX 2) :
    tensorChernOne r r c₁ (-c₁) = 0 := by
  unfold tensorChernOne; module

/-- **`c₂(End E) = Δ(E)`** (`c₂(E^∨) = c₂(E)`): the second Chern class of the
endomorphism Azumaya algebra equals the Bogomolov discriminant. -/
theorem tensorChernTwo_end_eq_bogomolov (r : ℚ)
    (c₁ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    tensorChernTwo r r c₁ (-c₁) c₂ c₂ = bogomolovDiscriminant r c₁ c₂ := by
  rw [bogomolovDiscriminant_eq_cup22]
  unfold tensorChernTwo
  simp only [cup22_neg_left, cup22_neg_right, neg_neg, smul_neg]
  module

/-- **`Δ(E)` IS INDEPENDENT OF FORMAL B-FIELD TWISTING**:
`Δ` is invariant under `E ↦ E ⊗ L` (`c₁(L) = ℓ`, formal); thus `c₂(End E)` is
well-defined even if the `c₁, c₂` classes of the twisted bundle are only chosen with `ℚ`-coefficients. -/
theorem bogomolovDiscriminant_formalTwist_invariant [SmoothOfRelativeDimension 4 toSpecX]
    (r : ℚ) (c₁ ℓ : CohDeg toSpecX 2) (c₂ : CohDeg toSpecX 4) :
    bogomolovDiscriminant r (c₁ + r • ℓ)
        (c₂ + (r - 1) • cup22 c₁ ℓ + (r * (r - 1) / 2) • cup22 ℓ ℓ) =
      bogomolovDiscriminant r c₁ c₂ := by
  rw [bogomolovDiscriminant_eq_cup22, bogomolovDiscriminant_eq_cup22]
  simp only [cup22_add_left, cup22_add_right, cup22_smul_left, cup22_smul_right]
  rw [cup22_comm ℓ c₁]
  module

/-- **Azumaya Algebra Data (`AzumayaBundleData`)**: the `c₁, c₂` classes (with formal
`ℚ`-coefficients) of a `β`-twisted rank-`r` bundle `E`, together with a smooth degeneracy
surface `S² → X⁴` (`[S] = c₂(A(k))`; Kleiman–Bertini input) for the Serre twist `A(k)`
of the untwisted algebraic vector bundle `A = End(E)` (rank `r²`, `c₁(A) = 0`). -/
structure AzumayaBundleData [SmoothOfRelativeDimension 4 toSpecX]
    (e : ProjectiveEmbedding toSpecX) where
  rk : ℚ
  c₁ : CohDeg toSpecX 2
  c₂ : CohDeg toSpecX 4
  twistK : ℚ
  S : Scheme.{u}
  toSpecS : S ⟶ SpecComplex.{u}
  [smS : SmoothOfRelativeDimension 2 toSpecS]
  [prS : IsProjectiveOverSpecC toSpecS]
  i_S : S ⟶ X
  i_S_comm : i_S ≫ toSpecX = toSpecS
  c₂A_twist_eq_surface :
    serreTwistedChernTwo e (rk * rk) twistK (tensorChernOne rk rk c₁ (-c₁))
      (tensorChernTwo rk rk c₁ (-c₁) c₂ c₂) =
    smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
      (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))

attribute [instance] AzumayaBundleData.smS AzumayaBundleData.prS

namespace AzumayaBundleData

variable [SmoothOfRelativeDimension 4 toSpecX]
  {e : ProjectiveEmbedding toSpecX} (A : AzumayaBundleData e)

/-- `c₂(A)`, `A = End(E)`. -/
def c₂A : CohDeg toSpecX 4 := tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂

/-- Class of the degeneracy surface `[S] = i_{S*}(1_S)`. -/
def surfaceClass : CohDeg toSpecX 4 :=
  smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) A.i_S A.i_S_comm
    (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints A.toSpecS)))

/-- Lefschetz coefficient in the Serre twist `q = rk_A (rk_A - 1) k² / 2`. -/
def lefschetzCoeff : ℚ := (A.rk * A.rk) * (A.rk * A.rk - 1) / 2 * A.twistK ^ 2

/-- `c₂(A) = Δ(E)`. -/
theorem c₂A_eq_disc : A.c₂A = bogomolovDiscriminant A.rk A.c₁ A.c₂ :=
  tensorChernTwo_end_eq_bogomolov A.rk A.c₁ A.c₂

/-- **`c₂(A) = [S] - q H²`**: since `A` is untwisted (`c₁(A) = 0`), `c₂(A)` is the algebraic
surface class minus the Lefschetz `H²` term. -/
theorem c₂A_eq_surface_sub_lefschetz :
    A.c₂A = A.surfaceClass - A.lefschetzCoeff •
      cup22 (toSpecX := toSpecX) e.hyperplaneClass e.hyperplaneClass := by
  have h := A.c₂A_twist_eq_surface
  have hs : serreTwistedChernTwo e (A.rk * A.rk) A.twistK
      (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂) =
      tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂ +
        ((A.rk * A.rk - 1) * A.twistK) •
          cup22 (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) e.hyperplaneClass +
        ((A.rk * A.rk) * (A.rk * A.rk - 1) / 2 * A.twistK ^ 2) •
          cup22 (toSpecX := toSpecX) e.hyperplaneClass e.hyperplaneClass := rfl
  rw [hs, tensorChernOne_end_eq_zero, cup22_zero_left, smul_zero, add_zero] at h
  exact eq_sub_of_add_eq h

/-- `[S]` is unconditionally algebraic: `[S] ∈ canonicalAlgebraicClasses 4 X 2`. -/
theorem surfaceClass_mem_canonicalAlgebraicClasses :
    A.surfaceClass ∈ canonicalAlgebraicClasses 4 toSpecX 2 := by
  have h1 := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    (d_Y := 2) (d_X := 4) (q := 0) A.i_S A.i_S_comm (by omega) (Nat.zero_le 2)
    (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := 2) (toSpecC := A.toSpecS))
  exact h1

end AzumayaBundleData

/-- Helper: the smooth surface class pairs to `0` with every phantom class. -/
private lemma b37_surface_pairing {S : Scheme.{u}} {toSpecS : S ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpecX]
    [SmoothOfRelativeDimension 2 toSpecS] [IsProjectiveOverSpecC toSpecS]
    (e : ProjectiveEmbedding toSpecX) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e)
    (i_S : S ⟶ X) (i_S_comm : i_S ≫ toSpecX = toSpecS) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
      (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
        (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))) α.val = 0 := by
  have hpb0 : smoothProjective_pullback (d₁ := 2) (d₂ := 4) i_S i_S_comm 4 α.val = 0 :=
    hα S 2 toSpecS i_S i_S_comm (by omega) (by omega)
  have hpair := smoothProjective_gysinPushforward_pairing (d₁ := 2) (d₂ := 4)
    (k₁ := 0) (k₂ := 4) i_S i_S_comm (Nat.zero_le _) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS)))
    (cohomCast (by omega : 4 = 2 * 4 - 4) α.val)
  change smoothProjective_rationalPoincarePairing (d := 4) (toSpecC := toSpecX) (by omega)
    (smoothProjective_gysinPushforward (d₁ := 2) (d₂ := 4) i_S i_S_comm
      (Nat.zero_le _) (by omega : 4 ≤ 2 * 4) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecS))))
    (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0
  rw [hpair]
  have hpb_cast : smoothProjective_pullback (d₁ := 2) (d₂ := 4) i_S i_S_comm (2 * 4 - 4)
      (cohomCast (by omega : 4 = 2 * 4 - 4) α.val) = 0 := hpb0
  rw [hpb_cast, map_zero, map_zero]

/-- **`⟨c₂(A), α⟩ = 0` FOR EVERY PHANTOM `α` (`azumaya_c2A_pairing_phantom_eq_zero`)**. -/
theorem azumaya_c2A_pairing_phantom_eq_zero [SmoothOfRelativeDimension 4 toSpecX]
    {e : ProjectiveEmbedding toSpecX}
    (A : AzumayaBundleData e) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hα : α ∈ primitivePhantomSubspace (m := 2) e) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) A.c₂A α.val = 0 := by
  change smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX)
    (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂) α.val = 0
  rw [← serreTwistedChernTwo_pairing_primitive e (A.rk * A.rk) A.twistK
    (tensorChernOne A.rk A.rk A.c₁ (-A.c₁)) (tensorChernTwo A.rk A.rk A.c₁ (-A.c₁) A.c₂ A.c₂)
    α.prop.1, A.c₂A_twist_eq_surface]
  exact b37_surface_pairing e hα A.i_S A.i_S_comm

/-- **`⟨c₂(A), α⟩ ≠ 0 ⇒ α ∉ Phantom₄(X, e)`
(`not_mem_phantom_of_azumaya_c2_pairing_ne_zero`)**. -/
theorem not_mem_phantom_of_azumaya_c2_pairing_ne_zero [SmoothOfRelativeDimension 4 toSpecX]
    {e : ProjectiveEmbedding toSpecX}
    (A : AzumayaBundleData e) {α : primitiveMiddleHodgeSubspace (m := 2) e}
    (hDet : smoothProjective_middlePairing (m := 2) (toSpecX := toSpecX) A.c₂A α.val ≠ 0) :
    α ∉ primitivePhantomSubspace (m := 2) e :=
  fun hα ↦ hDet (azumaya_c2A_pairing_phantom_eq_zero A hα)

end AzumayaChern

-- === SECTION 3: Projective Hyperholomorphic Deformation Transfer ===

section ProjectiveHyperholomorphicTransfer

/-- **Projective Hyperholomorphic Transfer Data**: the Azumaya algebra on the special
fiber `A₀` and its deformation to the general fiber `A_t`. `flat_c₂` (the Chern class is constant
in a flat family) and the existence of `deformed` are inputs: the theorem
`F^{0,2} = 0 ⇒ deformation exists` (Verbitsky/Markman) is NOT formalized. -/
structure ProjectiveHyperholomorphicTransfer {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    (e₀ : ProjectiveEmbedding toSpec₀) (e_t : ProjectiveEmbedding toSpec_t) where
  τ : CohDeg toSpec₀ 4 ≃ₗ[ℚ] CohDeg toSpec_t 4
  τ_isometry : ∀ u v,
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) (τ u) (τ v) =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) u v
  special : AzumayaBundleData e₀
  deformed : AzumayaBundleData e_t
  flat_c₂ : deformed.c₂A = τ special.c₂A

variable {A₀ A_t : Scheme.{u}}
  {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
  [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
  [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
  {e₀ : ProjectiveEmbedding toSpec₀} {e_t : ProjectiveEmbedding toSpec_t}

/-- **PAIRING IS PRESERVED AND TRANSFER KILLS PHANTOMS
(`transfer_kills_phantom`)**. -/
theorem transfer_kills_phantom (H : ProjectiveHyperholomorphicTransfer e₀ e_t)
    (α₀ : CohDeg toSpec₀ 4)
    (hDet₀ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0)
    (α_t : primitiveMiddleHodgeSubspace (m := 2) e_t) (hT : α_t.val = H.τ α₀) :
    smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) H.deformed.c₂A α_t.val =
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ∧
    α_t ∉ primitivePhantomSubspace (m := 2) e_t := by
  have hEq : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec_t) H.deformed.c₂A
      α_t.val = smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀)
        H.special.c₂A α₀ := by
    rw [hT, H.flat_c₂, H.τ_isometry]
  refine ⟨hEq, not_mem_phantom_of_azumaya_c2_pairing_ne_zero H.deformed ?_⟩
  rw [hEq]
  exact hDet₀

/-- **NECESSARY CONDITION FOR TRANSFER (`transfer_necessary_algebraicity`)**:
if a deformation exists, then `τ c₂(A₀) + q H²` must be algebraic (a strong necessary
condition from the cohomological counterpart of `F^{0,2} = 0`). -/
theorem transfer_necessary_algebraicity (H : ProjectiveHyperholomorphicTransfer e₀ e_t) :
    H.τ H.special.c₂A +
        H.deformed.lefschetzCoeff •
          cup22 (toSpecX := toSpec_t) e_t.hyperplaneClass e_t.hyperplaneClass ∈
      canonicalAlgebraicClasses 4 toSpec_t 2 := by
  have h := H.deformed.c₂A_eq_surface_sub_lefschetz
  rw [H.flat_c₂] at h
  rw [eq_sub_iff_add_eq.mp h]
  exact H.deformed.surfaceClass_mem_canonicalAlgebraicClasses

/-- **WEIL SUBSPACE KILLING (`transfer_weilSubspace_inf_phantom_eq_bot`)**. -/
theorem transfer_weilSubspace_inf_phantom_eq_bot (H : ProjectiveHyperholomorphicTransfer e₀ e_t)
    (W : Submodule ℚ (primitiveMiddleHodgeSubspace (m := 2) e_t))
    (hdet : ∀ w ∈ W, w ≠ 0 → ∃ α₀ : CohDeg toSpec₀ 4, w.val = H.τ α₀ ∧
      smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0) :
    W ⊓ primitivePhantomSubspace (m := 2) e_t = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨hW, hP⟩ := hw
  by_contra hne
  obtain ⟨α₀, hT, hne0⟩ := hdet w hW hne
  exact (transfer_kills_phantom H α₀ hne0 w hT).2 hP

end ProjectiveHyperholomorphicTransfer

-- === SECTION 4: Synthesis and Remaining Obstructions ===

section Phase37Synthesis

/-- **PHASE 37 SYNTHESIS (`brauerAzumaya_frontier`)**:
1. `(-1, 3)_ℚ` and `(-3, 2)_ℚ` are division algebras; for `δ = 1` the algebra splits,
2. every quaternion algebra splits over `ℂ` (R1: the arithmetic Brauer class vanishes),
3. whenever projective hyperholomorphic transfer data exist, `τα₀` cannot be a phantom,
   and the transfer forces the algebraicity of `τ c₂(A₀) + q H²` (R2–R4 are inputs). -/
theorem brauerAzumaya_frontier {A₀ A_t : Scheme.{u}}
    {toSpec₀ : A₀ ⟶ SpecComplex.{u}} {toSpec_t : A_t ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 4 toSpec₀] [IsProjectiveOverSpecC toSpec₀]
    [SmoothOfRelativeDimension 4 toSpec_t] [IsProjectiveOverSpecC toSpec_t]
    {e₀ : ProjectiveEmbedding toSpec₀} {e_t : ProjectiveEmbedding toSpec_t}
    (H : ProjectiveHyperholomorphicTransfer e₀ e_t) (α₀ : CohDeg toSpec₀ 4)
    (hDet₀ : smoothProjective_middlePairing (m := 2) (toSpecX := toSpec₀) H.special.c₂A α₀ ≠ 0)
    (α_t : primitiveMiddleHodgeSubspace (m := 2) e_t) (hT : α_t.val = H.τ α₀) :
    (¬ QuatAlg.HasZeroDivisor (-1 : ℚ) 3) ∧ (¬ QuatAlg.HasZeroDivisor (-3 : ℚ) 2) ∧
    (∀ d : ℚ, QuatAlg.HasZeroDivisor (-d) (1 : ℚ)) ∧
    (∀ a b : ℂ, QuatAlg.HasZeroDivisor a b) ∧
    (α_t ∉ primitivePhantomSubspace (m := 2) e_t) ∧
    (H.τ H.special.c₂A +
        H.deformed.lefschetzCoeff •
          cup22 (toSpecX := toSpec_t) e_t.hyperplaneClass e_t.hyperplaneClass ∈
      canonicalAlgebraicClasses 4 toSpec_t 2) :=
  ⟨quat_neg1_three_isDivision, quat_neg3_two_isDivision, quat_splits_of_disc_one,
    quat_splits_over_complex, (transfer_kills_phantom H α₀ hDet₀ α_t hT).2,
    transfer_necessary_algebraicity H⟩

end Phase37Synthesis

end HodgeConjecture.Research
