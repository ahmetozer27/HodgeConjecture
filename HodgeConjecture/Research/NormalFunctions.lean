/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.DeformationObstructions

/-!
# Track 2: Griffiths Normal Functions, Abel–Jacobi Maps, and Obstruction Detection

This file formalizes the counterexample & geometric obstruction machinery of Track 2 directly on
the official zero-free-field Clay statement (`ClayMillenniumHodgeConjecture`):

1. **Homologically Trivial Cycles** `HomTrivialCycles d toSpecC p := ker (cl_p)` and the rational
   **Abel–Jacobi Package** `AbelJacobiPackage d toSpecC p` (`AJ_p : Z^p_{hom}(X)_ℚ → J^p(X)`).
2. **Griffiths Normal Function & Infinitesimal Invariant Package**
   (`GriffithsNormalFunctionPackage`): models the horizontal normal-function obstruction `δν`
   attached to deforming a Hodge class across a family `X / S`, vanishing on algebraic cycles.
3. **Counterexample Bridge (`counterexample_via_griffiths_invariant`)**:
   converts any `GriffithsNormalFunctionPackage` directly into a `ClayAlgebraicObstructionInvariant`
   and proves that a single canonical Hodge class `α ∈ Hdg^p(X)` with nonzero Griffiths obstruction
   `δν α ≠ 0` refutes `SatisfiesClayHodgeConjectureAt d toSpecC p`.
4. **Bloch–Srinivas Projector Splitting Criterion (`clayHodgeConjectureAt_of_projector_split`)**:
   tracks the exact interplay between `ker π ⊓ Hdg^p`, `im π`, and canonical algebraic classes.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement

universe u

-- === SECTION 1: Homologically Trivial Cycles and Intermediate Jacobian / Abel–Jacobi Package ===

/-- The `ℚ`-subspace `Z^p_{hom}(X)_ℚ = ker(cl_p : Z^p(X)_ℚ → H^{2p}_sing(X(ℂ), ℚ))` of
**homologically trivial** codimension-`p` rational algebraic cycles on `X`. -/
def HomTrivialCycles {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) :
    Submodule ℚ (RationalCodimCycle X p) :=
  LinearMap.ker (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p)

@[simp]
lemma mem_homTrivialCycles_iff {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {z : RationalCodimCycle X p} :
    z ∈ HomTrivialCycles d toSpecC p ↔
      smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z = 0 :=
  LinearMap.mem_ker

/-- Rational **Abel–Jacobi Package** at codimension `p` on `X`, packaging the Griffiths
intermediate Jacobian `J^p(X)` (as an additive group / `ℚ`-module after tensoring with `ℚ`)
and the Abel–Jacobi homomorphism `AJ_p : Z^p_{hom}(X)_ℚ →ₗ[ℚ] IntermediateJacobian`. -/
structure AbelJacobiPackage {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) where
  /-- Rationalized Griffiths intermediate Jacobian `J^p(X)_ℚ`. -/
  IntermediateJacobian : Type u
  [ijGroup : AddCommGroup IntermediateJacobian]
  [ijModule : Module ℚ IntermediateJacobian]
  /-- The Abel–Jacobi map `AJ_p : Z^p_{hom}(X)_ℚ →ₗ[ℚ] J^p(X)_ℚ`. -/
  abelJacobiMap : HomTrivialCycles d toSpecC p →ₗ[ℚ] IntermediateJacobian

attribute [instance] AbelJacobiPackage.ijGroup
attribute [instance] AbelJacobiPackage.ijModule

/-- The **Griffiths group** (rationalized slice): homologically trivial cycles whose Abel–Jacobi
invariant is nonzero (`z ∉ ker AJ_p`) witness nontrivial algebraic equivalence phenomena. -/
def AbelJacobiPackage.abelJacobiKernel {X : Scheme.{u}} {d p : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (AJ : AbelJacobiPackage d toSpecC p) : Submodule ℚ (HomTrivialCycles d toSpecC p) :=
  LinearMap.ker AJ.abelJacobiMap

-- === SECTION 2: Griffiths Normal Function and Infinitesimal Invariant (δν) Package ===

/-- Package encoding a **Griffiths normal function / infinitesimal invariant** `δν` at
codimension `p` on `X`: a `ℚ`-linear map `δν : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] InfObs` into an
infinitesimal obstruction space vanishing identically on canonical algebraic cycle classes. -/
structure GriffithsNormalFunctionPackage {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (p : ℕ) where
  /-- Target space for Griffiths infinitesimal invariant values `δν`. -/
  InfObs : Type u
  [infObsGroup : AddCommGroup InfObs]
  [infObsModule : Module ℚ InfObs]
  /-- Griffiths infinitesimal invariant map `δν : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] InfObs`. -/
  deltaNu : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) →ₗ[ℚ] InfObs
  /-- Spreading algebraic cycles have vanishing infinitesimal obstruction: `δν(cl_p(z)) = 0`. -/
  vanishes_on_cycles :
    ∀ z : RationalCodimCycle X p,
      deltaNu (smoothProjective_canonicalCycleClassMap (d := d) (toSpecC := toSpecC) p z) = 0

attribute [instance] GriffithsNormalFunctionPackage.infObsGroup
attribute [instance] GriffithsNormalFunctionPackage.infObsModule

/-- Canonical conversion of a `GriffithsNormalFunctionPackage` into a
`ClayAlgebraicObstructionInvariant` from `DeformationObstructions.lean`. -/
def GriffithsNormalFunctionPackage.toObstructionInvariant {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (G : GriffithsNormalFunctionPackage d toSpecC p) :
    ClayAlgebraicObstructionInvariant d toSpecC p where
  Target := G.InfObs
  eval := G.deltaNu
  vanishes_on_algebraic := G.vanishes_on_cycles

/-- **Griffiths Counterexample Criterion**: If the Griffiths infinitesimal invariant `δν` is
nonzero on a canonical Hodge class `α ∈ Hdg^p(X)`, then `α` is NOT algebraic and the official Clay
Hodge Conjecture FAILS at `(X, d, p)`. -/
theorem counterexample_via_griffiths_invariant {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (G : GriffithsNormalFunctionPackage d toSpecC p)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses)
    (hne : G.deltaNu α ≠ 0) :
    ¬ SatisfiesClayHodgeConjectureAt d toSpecC p :=
  not_satisfiesClayHodgeConjectureAt_of_obstruction G.toObstructionInvariant hα hne

-- === SECTION 3: Bloch–Srinivas Decomposition Reduction and Bidirectional Criterion ===

/-- **Diagonal / Correspondence Splitting Criterion (Bloch–Srinivas Pattern)**:
If `H^{2p}_sing(X(ℂ), ℚ)` admits a projector/endomorphism `π` preserving canonical `Hdg^p(X)`
whose kernel lands inside canonical algebraic classes (`ker π ⊓ Hdg^p(X) ≤ Alg^p(X)`) and whose
image on `Hdg^p(X)` is algebraic, then `SatisfiesClayHodgeConjectureAt d toSpecC p` holds. -/
theorem clayHodgeConjectureAt_of_projector_split {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (π : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p))
    (hker_alg : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses →
      π α = 0 → α ∈ canonicalAlgebraicClasses d toSpecC p)
    (hdiff_ker : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses →
      π (α - π α) = 0)
    (hpres : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses →
      π α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses)
    (him_alg : ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecC) p).hodgeClasses →
      π α ∈ canonicalAlgebraicClasses d toSpecC p) :
    SatisfiesClayHodgeConjectureAt d toSpecC p := by
  intro α hα
  let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
  have hsub_hodge : α' - π α' ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses :=
    (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) p).hodgeClasses.sub_mem hα (hpres α' hα)
  have hsub_alg : α' - π α' ∈ canonicalAlgebraicClasses d toSpecC p :=
    hker_alg (α' - π α') hsub_hodge (hdiff_ker α' hα)
  have hpi_alg : π α' ∈ canonicalAlgebraicClasses d toSpecC p := him_alg α' hα
  have hadd : (α' - π α') + π α' ∈ canonicalAlgebraicClasses d toSpecC p :=
    (canonicalAlgebraicClasses d toSpecC p).add_mem hsub_alg hpi_alg
  rw [sub_add_cancel] at hadd
  exact hadd

end HodgeConjecture.Research
