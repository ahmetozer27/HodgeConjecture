/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Legacy.LegacyHodgePackage
public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# Semi-Regularity Obstruction Vanishing vs. Counterexample Invariant Detection

This file formalizes the **exact mathematical interface** where the two opposing frontiers of the
Hodge Conjecture meet:

1. **Positive Side — Bloch / Buchweitz–Flenner / Pridham / Markman Semi-Regularity**:
   Given a cycle/sheaf deformation obstruction space `ObsSpace`, the Hodge-locus cohomological
   obstruction space `HodgeObs` (`H^{p+1}(X, Ω_X^{p-1})`), and the semi-regularity map
   `π_sr : ObsSpace →ₗ[ℚ] HodgeObs`, if `π_sr` is injective (**semi-regularity**) and a class
   deforms horizontally along the Hodge locus (`π_sr obs = 0`), then `obs = 0`
   (`obstruction_vanishes_of_semiRegular`).
2. **Counterexample Side — Algebraic-Vanishing Obstruction Invariant Detector**:
   Conversely, suppose an invariant (such as a Griffiths normal function / Abel–Jacobi residual
   or a Bloch–Beilinson / non-semi-regular obstruction map) `𝒪 : H^{2p}(X, ℚ) →ₗ[ℚ] O` vanishes
   on all algebraic cycle classes (`∀ z, 𝒪 (cl_p z) = 0`). If there exists `α ∈ Hdg^p(X)` with
   `𝒪 α ≠ 0`, then **`¬ SatisfiesHodgeConjectureAt X p`**
   (`not_satisfiesHodgeConjectureAt_of_obstruction`), producing a **verified counterexample**!
3. **Exact Duality Theorem (`satisfiesHodgeConjectureAt_iff_all_obstructions_vanish`)**:
   `SatisfiesHodgeConjectureAt X p` holds **if and only if** EVERY `ℚ`-linear obstruction invariant
   vanishing on `X.algebraicClasses p` also vanishes on all of `Hdg^p(X)`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture.Legacy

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

-- === BÖLÜM 2: Karşıt Örnek Kolu — Cebirsel-Sönümlü Engel Değişmezi Dedektörü ===

/-- An **algebraic-vanishing obstruction invariant** at codimension `p` on `X` is a `ℚ`-linear
map `𝒪 : H^{2p}(X, ℚ) →ₗ[ℚ] Target` that vanishes identically on the image of the cycle class map
`cl_p : Z^p(X)_ℚ → H^{2p}(X, ℚ)` (for instance, a Griffiths Abel–Jacobi / normal function residual
or quotient obstruction modulo algebraic classes). -/
structure AlgebraicObstructionInvariant (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Target `ℚ`-vector space where obstruction values live. -/
  Target : Type u
  [targetGroup : AddCommGroup Target]
  [targetModule : Module ℚ Target]
  /-- The linear invariant `𝒪 : H^{2p}(X, ℚ) →ₗ[ℚ] Target`. -/
  eval : (X.cohomology p).carrier →ₗ[ℚ] Target
  /-- Every algebraic cycle class has zero obstruction: `𝒪(cl_p(z)) = 0`. -/
  vanishes_on_algebraic : ∀ z : RationalCodimCycle X.scheme p, eval (X.cycleClassMap p z) = 0

attribute [instance] AlgebraicObstructionInvariant.targetGroup
attribute [instance] AlgebraicObstructionInvariant.targetModule

/-- If an algebraic-vanishing obstruction invariant evaluates to nonzero on a class `α`, then
`α` CANNOT be algebraic (`α ∉ X.algebraicClasses p`). -/
theorem not_mem_algebraicClasses_of_obstruction_ne_zero
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (𝒪 : AlgebraicObstructionInvariant X p)
    {α : (X.cohomology p).carrier}
    (hne : 𝒪.eval α ≠ 0) :
    α ∉ X.algebraicClasses p := by
  rintro ⟨z, rfl⟩
  exact hne (𝒪.vanishes_on_algebraic z)

/-- **Counterexample Detection Theorem**: If an algebraic-vanishing obstruction invariant `𝒪`
is nonzero on some Hodge class `α ∈ Hdg^p(X)`, then the Hodge Conjecture FAILS at `(X, p)`! -/
theorem not_satisfiesHodgeConjectureAt_of_obstruction
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (𝒪 : AlgebraicObstructionInvariant X p)
    {α : (X.cohomology p).carrier}
    (hα : α ∈ (X.cohomology p).hodgeClasses)
    (hne : 𝒪.eval α ≠ 0) :
    ¬ SatisfiesHodgeConjectureAt X p := by
  intro hHC
  rcases hHC α hα with ⟨z, hz⟩
  apply hne
  rw [← hz]
  exact 𝒪.vanishes_on_algebraic z

-- === BÖLÜM 3: Tam İkilik Teoremi — Hodge Varsayımı ⇔ Tüm Engellerin Sönmesi ===

/-- The canonical universal obstruction invariant: the quotient map
`H^{2p}(X, ℚ) →ₗ[ℚ] H^{2p}(X, ℚ) ⧸ X.algebraicClasses p`. -/
def universalObstructionInvariant (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    AlgebraicObstructionInvariant X p where
  Target := (X.cohomology p).carrier ⧸ X.algebraicClasses p
  eval := (X.algebraicClasses p).mkQ
  vanishes_on_algebraic z := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, rfl⟩

/-- **Exact Proof-vs-Counterexample Duality Theorem**:
The Hodge Conjecture holds at `(X, p)` **if and only if** every algebraic-vanishing obstruction
invariant `𝒪` vanishes on every Hodge class `α ∈ Hdg^p(X)`!
Equivalently, `X` fails the Hodge Conjecture at `p` iff a nontrivial obstruction invariant detects
a transcendental Hodge class. -/
theorem satisfiesHodgeConjectureAt_iff_all_obstructions_vanish
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    SatisfiesHodgeConjectureAt X p ↔
      ∀ (𝒪 : AlgebraicObstructionInvariant X p) (α : (X.cohomology p).carrier),
        α ∈ (X.cohomology p).hodgeClasses → 𝒪.eval α = 0 := by
  constructor
  · intro hHC 𝒪 α hα
    rcases hHC α hα with ⟨z, rfl⟩
    exact 𝒪.vanishes_on_algebraic z
  · intro hall α hα
    have hq := hall (universalObstructionInvariant X p) α hα
    change (X.algebraicClasses p).mkQ α = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq

-- === BÖLÜM 4: Sıfır-Serbest-Alanlı Resmi Clay İfadesi İçin Engel İkiliği ===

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
