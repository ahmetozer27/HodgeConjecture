/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.KnownCases

/-!
# Lefschetz `(1, 1)` Theorem and the Hodge Conjecture in Dimension `≤ 3`

This file formalizes:
1. `ExponentialSequencePackage X`: the exact cohomological triangle arising from the exponential
   sheaf sequence `0 → ℤ → 𝒪_X → 𝒪_X^* → 0` combined with Serre's GAGA (`Pic(X^{an}) ≅ Pic(X)`).
2. **Lefschetz `(1, 1)` Theorem** (`lefschetz_one_one_of_exponential_sequence`): every rational
   `(1, 1)` Hodge class `α ∈ Hdg¹(X)` is a rational linear combination of Weil divisor classes,
   proving `LefschetzOneOne X` (`SatisfiesHodgeConjectureAt X 1`).
3. **Hard Lefschetz Transfer to Codimension `n - 1`** and the **Dimension `≤ 3` Theorem**
   (`hodgeConjecture_of_dim_le_three`): every smooth complex projective variety of dimension
   `n ≤ 3` (curves, surfaces, threefolds) satisfies the full Hodge Conjecture at all codimensions.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles HodgeConjecture.Legacy HodgeConjecture.Research

universe u

-- === BÖLÜM 1: Üstel Demet Dizisi (0 → ℤ → 𝒪_X → 𝒪_X^* → 0) ve GAGA Paketi ===

/-- Cohomological data of the exponential sheaf sequence `0 → ℤ → 𝒪_X → 𝒪_X^* → 0` and Serre's
GAGA for a smooth complex projective variety package `X`:
- `Pic`: Picard group `H¹(X, 𝒪_X^*)` of holomorphic (by GAGA, algebraic) line bundles.
- `H2Z`: integral cohomology `H²(X, ℤ)`.
- `H02`: Dolbeault cohomology `H²(X, 𝒪_X) ≅ H^{0,2}(X)`.
- `c1 : Pic →+ H2Z` (first Chern class) and `j : H2Z →+ H02` with exactness `ker j ⊆ range c1`. -/
structure ExponentialSequencePackage (X : SmoothProjectiveHodgePackage.{u}) where
  /-- Picard group `H¹(X, 𝒪_X^*)` of line bundles on `X`. -/
  Pic : Type u
  [picGroup : AddCommGroup Pic]
  /-- Integral cohomology group `H²(X, ℤ)`. -/
  H2Z : Type u
  [h2zGroup : AddCommGroup H2Z]
  /-- Coherent cohomology `H²(X, 𝒪_X) ≅ H^{0,2}(X)`. -/
  H02 : Type u
  [h02Group : AddCommGroup H02]
  /-- First Chern class map `c₁ : Pic(X) →+ H²(X, ℤ)`. -/
  c1 : Pic →+ H2Z
  /-- Induced sheaf cohomology map `j : H²(X, ℤ) →+ H²(X, 𝒪_X)`. -/
  j : H2Z →+ H02
  /-- Rationalization map `H²(X, ℤ) →+ H²(X, ℚ)`. -/
  toRat : H2Z →+ (X.cohomology 1).carrier
  /-- Clearing denominators: every rational class `α ∈ H²(X, ℚ)` has a nonzero integer multiple
  coming from `H²(X, ℤ)`. -/
  clear_denominators :
    ∀ α : (X.cohomology 1).carrier,
      ∃ (m : ℤ) (_ : m ≠ 0) (β : H2Z), toRat β = (m : ℚ) • α
  /-- Exactness of the exponential sequence at `H²(X, ℤ)`: `j β = 0 → β ∈ im(c₁)`. -/
  exact_at_H2Z : ∀ β : H2Z, j β = 0 → ∃ L : Pic, c1 L = β
  /-- Every `(1, 1)` Hodge class projects to `0` in `H^{0,2}(X)`. -/
  hodge_ker_j : ∀ β : H2Z, toRat β ∈ (X.cohomology 1).hodgeClasses → j β = 0
  /-- Serre's GAGA + divisor-line bundle correspondence: every `c₁(L)` in `H²(X, ℚ)` is the
  cycle class of a codimension-1 algebraic cycle (Weil divisor). -/
  gaga_divisor :
    ∀ L : Pic, ∃ D : RationalCodimCycle X.scheme 1, X.cycleClassMap 1 D = toRat (c1 L)

attribute [instance] ExponentialSequencePackage.picGroup
attribute [instance] ExponentialSequencePackage.h2zGroup
attribute [instance] ExponentialSequencePackage.h02Group

-- === BÖLÜM 2: Lefschetz (1, 1) Teoremi'nin Biçimsel Kanıtı ===

/-- **Lefschetz `(1, 1)` Theorem**: Given the exponential sheaf sequence and GAGA on `X`,
every rational `(1, 1)` Hodge class `α ∈ Hdg¹(X)` is a rational linear combination of classes
of algebraic divisors (`SatisfiesHodgeConjectureAt X 1`).

Notice that the proof explicitly divides by the clearing denominator `m ∈ ℤ \ {0}` inside
`RationalCodimCycle X.scheme 1`, pinpointing why `ℚ`-coefficients are essential. -/
theorem lefschetz_one_one_of_exponential_sequence
    (X : SmoothProjectiveHodgePackage.{u})
    (E : ExponentialSequencePackage X) :
    LefschetzOneOne X := by
  intro α hα
  -- 1. Clear denominators: `m • α = toRat β` for some `m ≠ 0` and `β ∈ H²(X, ℤ)`
  rcases E.clear_denominators α with ⟨m, hm, β, hβ⟩
  -- 2. Since `α ∈ Hdg¹(X)`, `toRat β = m • α ∈ Hdg¹(X)`, so `j β = 0`
  have hβ_hodge : E.toRat β ∈ (X.cohomology 1).hodgeClasses := by
    rw [hβ]
    exact (X.cohomology 1).hodgeClasses.smul_mem (m : ℚ) hα
  have hj : E.j β = 0 := E.hodge_ker_j β hβ_hodge
  -- 3. By exactness of `Pic(X) → H²(X, ℤ) → H²(X, 𝒪_X)`, `β = c₁(L)` for a line bundle `L`
  rcases E.exact_at_H2Z β hj with ⟨L, hL⟩
  -- 4. By GAGA, `toRat (c₁ L) = cl₁(D)` for a codimension-1 algebraic cycle `D`
  rcases E.gaga_divisor L with ⟨D, hD⟩
  -- 5. Divide by `m ≠ 0` over `ℚ`: `cl₁((m : ℚ)⁻¹ • D) = α`
  refine ⟨(m : ℚ)⁻¹ • D, ?_⟩
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [map_smul, hD, hL, hβ, smul_smul, inv_mul_cancel₀ hmQ, one_smul]

-- === BÖLÜM 3: Boyut n ≤ 3 İçin Tam Hodge Varsayımı Teoremi ===

/-- Standard classical geometric package of a smooth complex projective variety `X` of dimension
`n`: fundamental class at `p = 0`, exponential sequence at `p = 1`, Hard Lefschetz transfer from
`p = 1` to `p = n - 1` (for `n ≥ 2`), point class at `p = n`, and vanishing for `p > n`. -/
structure ClassicalHodgeAxioms (X : SmoothProjectiveHodgePackage.{u}) where
  /-- Fundamental class `[X]` generates `H⁰(X, ℚ)`. -/
  hodge_zero : SatisfiesHodgeConjectureAt X 0
  /-- Exponential sheaf sequence + GAGA at `p = 1`. -/
  expSeq : ExponentialSequencePackage X
  /-- Transfer from `p = 1` to `p = n - 1` via Hard Lefschetz isomorphism `L^{n-2}`:
  if Lefschetz `(1, 1)` holds then `Hdg^{n-1}(X)` is algebraic. -/
  hardLefschetz_transfer_one :
    2 ≤ X.dim → SatisfiesHodgeConjectureAt X 1 → SatisfiesHodgeConjectureAt X (X.dim - 1)
  /-- Point class `[pt]` generates `H^{2n}(X, ℚ)`. -/
  hodge_top : SatisfiesHodgeConjectureAt X X.dim
  /-- Cohomology vanishes above complex dimension `n` (`p > n → Hdg^p(X) = ⊥`). -/
  vanish_above_dim : ∀ p : ℕ, X.dim < p → (X.cohomology p).hodgeClasses = ⊥

/-- **Dimension `≤ 3` Hodge Conjecture Theorem**: Every smooth complex projective variety of
dimension `n ≤ 3` (points, curves, surfaces, and threefolds) satisfies the full Hodge Conjecture
at every codimension `p : ℕ`. -/
theorem hodgeConjecture_of_dim_le_three
    (X : SmoothProjectiveHodgePackage.{u})
    (C : ClassicalHodgeAxioms X)
    (hdim : X.dim ≤ 3) :
    SatisfiesHodgeConjecture X := by
  have h1 : SatisfiesHodgeConjectureAt X 1 :=
    lefschetz_one_one_of_exponential_sequence X C.expSeq
  intro p
  by_cases hgt : X.dim < p
  · exact satisfiesHodgeConjectureAt_of_hodgeClasses_eq_bot X p (C.vanish_above_dim p hgt)
  · have hle : p ≤ X.dim := Nat.le_of_not_lt hgt
    have hp3 : p ≤ 3 := le_trans hle hdim
    match p with
    | 0 => exact C.hodge_zero
    | 1 => exact h1
    | 2 =>
      by_cases hd2 : X.dim = 2
      · rw [← hd2]
        exact C.hodge_top
      · have hd3 : X.dim = 3 := by omega
        have htr := C.hardLefschetz_transfer_one (by omega) h1
        rw [hd3] at htr
        exact htr
    | 3 =>
      have hd3 : X.dim = 3 := by omega
      rw [← hd3]
      exact C.hodge_top
    | _ + 4 => omega

end HodgeConjecture.Cohomology
