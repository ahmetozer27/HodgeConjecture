/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Semi-Regularity Obstruction Vanishing vs. Counterexample Invariant Detection

This file formalizes the **exact mathematical interface** where the two opposing frontiers of the
official zero-free-field Clay Millennium Hodge Conjecture (`ClayMillenniumHodgeConjecture`) meet:

1. **Positive Side — Bloch / Buchweitz–Flenner / Pridham / Markman Semi-Regularity**:
   Given a cycle/sheaf deformation obstruction space `ObsSpace`, the Hodge-locus cohomological
   obstruction space `HodgeObs` (`H^{p+1}(X, Ω_X^{p-1})`), and the semi-regularity map
   `π_sr : ObsSpace →ₗ[ℚ] HodgeObs`, if `π_sr` is injective (**semi-regularity**) and a class
   deforms horizontally along the Hodge locus (`π_sr obs = 0`), then `obs = 0`
   (`obstruction_vanishes_of_semiRegular`).
2. **Counterexample Side — Algebraic-Vanishing Obstruction Invariant Detector**:
   Conversely, suppose an invariant (such as a Griffiths normal function / Abel–Jacobi residual
   or a Bloch–Beilinson / non-semi-regular obstruction map)
   `𝒪 : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] Target` vanishes on all canonical algebraic cycle classes
   (`∀ z, 𝒪 (cl_p z) = 0`). If there exists `α ∈ Hdg^p(X)` with `𝒪 α ≠ 0`, then
   **`¬ SatisfiesClayHodgeConjectureAt d toSpecC p`**
   (`not_satisfiesClayHodgeConjectureAt_of_obstruction`), producing a **verified counterexample**!
3. **Exact Duality Theorem (`satisfiesClayHodgeConjectureAt_iff_all_obstructions_vanish`)**:
   `SatisfiesClayHodgeConjectureAt d toSpecC p` holds **if and only if** EVERY `ℚ`-linear
   obstruction invariant vanishing on `canonicalAlgebraicClasses d toSpecC p` also vanishes on all
   of `Hdg^p(X)`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement

universe u

-- === BÖLÜM 1: Pozitif Kol — Bloch–Pridham–Markman Yarı-Düzenlilik (Semi-Regularity) ===

/-- Formal deformation-obstruction package for an algebraic cycle or coherent sheaf along a
variation of Hodge structure / Hodge locus:
- `ObsSpace`: deformation obstruction space (`H²(Z, N_{Z/X})` or `Ext²(F, F)`),
- `HodgeObs`: cohomological Hodge obstruction space (`H^{p+1}(X, Ω^{p-1})`),
- `semiRegularityMap`: Bloch / Buchweitz–Flenner / Pridham semi-regularity map `π_sr`. -/
structure SemiRegularityPackage where
  /-- Obstruction space for lifting the cycle/sheaf. -/
  ObsSpace : Type u
  [obsGroup : AddCommGroup ObsSpace]
  [obsModule : Module ℚ ObsSpace]
  /-- Cohomological Hodge-locus obstruction space. -/
  HodgeObs : Type u
  [hodgeObsGroup : AddCommGroup HodgeObs]
  [hodgeObsModule : Module ℚ HodgeObs]
  /-- The semi-regularity linear map `π_sr : ObsSpace →ₗ[ℚ] HodgeObs`. -/
  semiRegularityMap : ObsSpace →ₗ[ℚ] HodgeObs

attribute [instance] SemiRegularityPackage.obsGroup
attribute [instance] SemiRegularityPackage.obsModule
attribute [instance] SemiRegularityPackage.hodgeObsGroup
attribute [instance] SemiRegularityPackage.hodgeObsModule

/-- **Bloch–Pridham–Markman Semi-Regularity Principle**:
If the semi-regularity map `π_sr` is injective (`IsSemiRegular`) and an obstruction class
`obs ∈ ObsSpace` vanishes in cohomology along the Hodge locus (`π_sr obs = 0`), then the
geometric obstruction itself vanishes (`obs = 0`), enabling cycle deformation! -/
theorem obstruction_vanishes_of_semiRegular (S : SemiRegularityPackage.{u})
    (hSemiReg : Function.Injective S.semiRegularityMap)
    {obs : S.ObsSpace}
    (hHoriz : S.semiRegularityMap obs = 0) :
    obs = 0 := by
  apply hSemiReg
  rw [hHoriz, map_zero]

/-- Equivalent kernel formulation: semi-regularity (`ker π_sr = ⊥`) implies that horizontal
deformations along the Hodge locus are unobstructed. -/
theorem obstruction_vanishes_of_ker_eq_bot (S : SemiRegularityPackage.{u})
    (hker : LinearMap.ker S.semiRegularityMap = ⊥)
    {obs : S.ObsSpace}
    (hHoriz : S.semiRegularityMap obs = 0) :
    obs = 0 :=
  obstruction_vanishes_of_semiRegular S (LinearMap.ker_eq_bot.mp hker) hHoriz

-- === BÖLÜM 2: Sıfır-Serbest-Alanlı Resmi Clay İfadesi İçin Engel İkiliği ===

/-- **Zero-Free-Field Algebraic-Vanishing Obstruction Invariant**:
a `ℚ`-linear map `𝒪 : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] Target` vanishing identically on the image of
the canonical rational cycle class map `smoothProjective_canonicalCycleClassMap p`. -/
structure ClayAlgebraicObstructionInvariant {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) where
  /-- Target `ℚ`-vector space where obstruction values live. -/
  Target : Type u
  [targetGroup : AddCommGroup Target]
  [targetModule : Module ℚ Target]
  /-- The linear invariant `𝒪 : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] Target`. -/
  eval : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) →ₗ[ℚ] Target
  /-- Every canonical algebraic cycle class has zero obstruction: `𝒪(cl_p(z)) = 0`. -/
  vanishes_on_algebraic :
    ∀ z : RationalCodimCycle X p,
      eval (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z) = 0

attribute [instance] ClayAlgebraicObstructionInvariant.targetGroup
attribute [instance] ClayAlgebraicObstructionInvariant.targetModule

/-- If a `ClayAlgebraicObstructionInvariant` evaluates to nonzero on a class `α`, then `α` CANNOT
be an algebraic cycle class (`α ∉ canonicalAlgebraicClasses d toSpecC p`). -/
theorem not_mem_canonicalAlgebraicClasses_of_obstruction_ne_zero {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hne : 𝒪.eval α ≠ 0) :
    α ∉ canonicalAlgebraicClasses d toSpecC p := by
  rintro ⟨z, rfl⟩
  exact hne (𝒪.vanishes_on_algebraic z)

/-- **Zero-Free-Field Counterexample Detection Theorem**:
if a `ClayAlgebraicObstructionInvariant` `𝒪` is nonzero on some canonical Hodge class
`α ∈ Hdg^p(X)`, then `¬ SatisfiesClayHodgeConjectureAt d toSpecC p`! -/
theorem not_satisfiesClayHodgeConjectureAt_of_obstruction {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hne : 𝒪.eval α ≠ 0) :
    ¬ SatisfiesClayHodgeConjectureAt d toSpecC p := by
  intro hHC
  rcases hHC α hα with ⟨z, hz⟩
  apply hne
  rw [← hz]
  exact 𝒪.vanishes_on_algebraic z

/-- Canonical universal obstruction invariant on the zero-free-field Clay statement:
`H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] H^{2p}_sing(X(ℂ), ℚ) ⧸ canonicalAlgebraicClasses d toSpecC p`. -/
def clayUniversalObstructionInvariant {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    ClayAlgebraicObstructionInvariant d toSpecC p where
  Target :=
    RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) ⧸
      canonicalAlgebraicClasses d toSpecC p
  eval := (canonicalAlgebraicClasses d toSpecC p).mkQ
  vanishes_on_algebraic z := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, rfl⟩

/-- **Zero-Free-Field Proof-vs-Counterexample Duality Theorem**:
`SatisfiesClayHodgeConjectureAt d toSpecC p` holds **if and only if** every
`ClayAlgebraicObstructionInvariant` vanishes on every canonical Hodge class `α ∈ Hdg^p(X)`! -/
theorem satisfiesClayHodgeConjectureAt_iff_all_obstructions_vanish {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    SatisfiesClayHodgeConjectureAt d toSpecC p ↔
      ∀ (𝒪 : ClayAlgebraicObstructionInvariant d toSpecC p)
        (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)),
        α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecC) p).hodgeClasses →
        𝒪.eval α = 0 := by
  constructor
  · intro hHC 𝒪 α hα
    rcases hHC α hα with ⟨z, rfl⟩
    exact 𝒪.vanishes_on_algebraic z
  · intro hall α hα
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
    have hq := hall (clayUniversalObstructionInvariant d toSpecC p) α' hα
    change (canonicalAlgebraicClasses d toSpecC p).mkQ α' = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq

end HodgeConjecture.Research
