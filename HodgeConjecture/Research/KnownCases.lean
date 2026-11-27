/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Known Cases and Zero-Free-Field Structural Reductions

This module tracks proved cases and structural reductions directly targeting the official
zero-free-field Clay Millennium Hodge Conjecture (`SatisfiesClayHodgeConjectureAt` /
`SatisfiesClayHodgeConjecture`):

1. **Zero-cohomology / vanishing criterion**
   (`satisfiesClayHodgeConjectureAt_of_hodgeClasses_eq_bot`):
   whenever `Hdg^p(X) = ⊥` (e.g. `p > d`), `SatisfiesClayHodgeConjectureAt d toSpecC p` holds.
2. **Bounded-codimension reduction** (`satisfiesClayHodgeConjecture_of_forall_le_dim`):
   proving `SatisfiesClayHodgeConjectureAt d toSpecC p` for all `p ≤ d` suffices for the full
   `SatisfiesClayHodgeConjecture d toSpecC`.
3. **Projective-space & base-point milestones**: `satisfiesClayHodgeConjecture_projSpace` (`∀ N`)
   and `satisfiesClayHodgeConjecture_specComplex`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement

universe u

-- === BÖLÜM 1: Sıfır-Serbest-Alanlı Yapısal İndirgemeler ===

/-- To establish the full zero-free-field Hodge Conjecture `SatisfiesClayHodgeConjecture d toSpecC`
on a smooth complex projective `d`-fold `X / Spec ℂ`, it suffices to prove it for codimensions
`p ≤ d` (since `H^{2p}_sing(X(ℂ), ℚ) = 0` for `p > d`). -/
theorem satisfiesClayHodgeConjecture_of_forall_le_dim {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (hle : ∀ p : ℕ, p ≤ d → SatisfiesClayHodgeConjectureAt d toSpecC p) :
    SatisfiesClayHodgeConjecture d toSpecC := by
  intro p
  by_cases hp : p ≤ d
  · exact hle p hp
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC (Nat.lt_of_not_ge hp)

/-- Surjective functorial transfer on canonical Hodge classes: if a `ℚ`-linear map
`onCohom : H^{2p}(X, ℚ) → H^{2p}(Y, ℚ)` is compatible with `onCycles : Z^p(X)_ℚ → Z^p(Y)_ℚ` and
maps `Hdg^p(X)` surjectively onto `Hdg^p(Y)`, then `SatisfiesClayHodgeConjectureAt dX toSpecX p`
implies `SatisfiesClayHodgeConjectureAt dY toSpecY p`. -/
theorem satisfiesClayHodgeConjectureAt_of_compatible_surj {X Y : Scheme.{u}} {dX dY : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension dX toSpecX] [SmoothOfRelativeDimension dY toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] {p : ℕ}
    (onCycles : RationalCodimCycle X p →ₗ[ℚ] RationalCodimCycle Y p)
    (onCohom : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * p))
    (hcomm : ∀ z, smoothProjective_canonicalCycleClassMap (d := dY) (toSpecC := toSpecY) p
        (onCycles z) =
      onCohom (smoothProjective_canonicalCycleClassMap (d := dX) (toSpecC := toSpecX) p z))
    (hsurj : ∀ β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := dY)
        (toSpecC := toSpecY) p).hodgeClasses,
      ∃ α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := dX)
        (toSpecC := toSpecX) p).hodgeClasses, onCohom α = β)
    (hX : SatisfiesClayHodgeConjectureAt dX toSpecX p) :
    SatisfiesClayHodgeConjectureAt dY toSpecY p := by
  intro β hβ
  rcases hsurj β hβ with ⟨α, hα, rfl⟩
  rcases hX α hα with ⟨z, hz⟩
  exact ⟨onCycles z, (hcomm z).trans (congrArg onCohom hz)⟩

end HodgeConjecture.Research
