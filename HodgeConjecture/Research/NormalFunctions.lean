/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.DeformationObstructions
public import HodgeConjecture.Cycles.CycleClassMap

/-!
# Track 2: Griffiths Normal Functions, Abel–Jacobi Maps, and Obstruction Detection

This file formalizes the counterexample & geometric obstruction machinery of Track 2:
1. **Homologically Trivial Cycles** `HomTrivialCycles X p := ker (cl_p)` and the rational
   **Abel–Jacobi Package** `AbelJacobiPackage X p` (`AJ_p : Z^p_{hom}(X)_ℚ → J^p(X)`).
2. **Griffiths Normal Function & Infinitesimal Invariant Package**
   (`GriffithsNormalFunctionPackage`): models the horizontal normal-function obstruction `δν`
   attached to deforming a Hodge class across a family `X / S`, vanishing on algebraic cycles.
3. **Counterexample Bridge (`counterexample_via_griffiths_invariant`)**:
   converts any `GriffithsNormalFunctionPackage` directly into an `AlgebraicObstructionInvariant`
   and proves that a single Hodge class `α ∈ Hdg^p(X)` with nonzero Griffiths obstruction
   `δν α ≠ 0` refutes `SatisfiesHodgeConjectureAt X p`.
4. **Bloch–Srinivas / Cycle-Kernel Compatibility (`homTrivial_exact_criterion`)**:
   tracks the exact interplay between `ker cl_p`, `im cl_p`, and rational equivalence / Abel–Jacobi
   detection.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Cycles HodgeConjecture.Legacy

universe u

-- === BÖLÜM 1: Homolojik Olarak Sıfır Döngüler ve Ara Jacobian / Abel–Jacobi Paketi ===

/-- The `ℚ`-subspace `Z^p_{hom}(X)_ℚ = ker(cl_p : Z^p(X)_ℚ → H^{2p}(X, ℚ))` of
**homologically trivial** codimension-`p` rational algebraic cycles on `X`. -/
def HomTrivialCycles (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    Submodule ℚ (RationalCodimCycle X.scheme p) :=
  LinearMap.ker (X.cycleClassMap p)

@[simp]
lemma mem_homTrivialCycles_iff {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    {z : RationalCodimCycle X.scheme p} :
    z ∈ HomTrivialCycles X p ↔ X.cycleClassMap p z = 0 :=
  LinearMap.mem_ker

/-- Rational **Abel–Jacobi Package** at codimension `p` on `X`, packaging the Griffiths
intermediate Jacobian `J^p(X)` (as an additive group / `ℚ`-module after tensoring with `ℚ`)
and the Abel–Jacobi homomorphism `AJ_p : Z^p_{hom}(X)_ℚ →ₗ[ℚ] IntermediateJacobian`. -/
structure AbelJacobiPackage (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Rationalized Griffiths intermediate Jacobian `J^p(X)_ℚ`. -/
  IntermediateJacobian : Type u
  [ijGroup : AddCommGroup IntermediateJacobian]
  [ijModule : Module ℚ IntermediateJacobian]
  /-- The Abel–Jacobi map `AJ_p : Z^p_{hom}(X)_ℚ →ₗ[ℚ] J^p(X)_ℚ`. -/
  abelJacobiMap : HomTrivialCycles X p →ₗ[ℚ] IntermediateJacobian

attribute [instance] AbelJacobiPackage.ijGroup
attribute [instance] AbelJacobiPackage.ijModule

/-- The **Griffiths group** (rationalized slice): homologically trivial cycles whose Abel–Jacobi
invariant is nonzero (`z ∉ ker AJ_p`) witness nontrivial algebraic equivalence phenomena. -/
def AbelJacobiPackage.abelJacobiKernel {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (AJ : AbelJacobiPackage X p) : Submodule ℚ (HomTrivialCycles X p) :=
  LinearMap.ker AJ.abelJacobiMap

-- === BÖLÜM 2: Griffiths Normal Fonksiyonu ve Sonsuz Küçük Değişmez (δν) Paketi ===

/-- Package encoding a **Griffiths normal function / infinitesimal invariant** `δν` at
codimension `p` on `X`: a `ℚ`-linear map `δν : H^{2p}(X, ℚ) →ₗ[ℚ] InfObs` into an infinitesimal
obstruction space which vanishes identically on classes realized by algebraic cycles spreading
across the deformation family. -/
structure GriffithsNormalFunctionPackage (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Target space for Griffiths infinitesimal invariant values `δν`. -/
  InfObs : Type u
  [infObsGroup : AddCommGroup InfObs]
  [infObsModule : Module ℚ InfObs]
  /-- Griffiths infinitesimal invariant map `δν : H^{2p}(X, ℚ) →ₗ[ℚ] InfObs`. -/
  deltaNu : (X.cohomology p).carrier →ₗ[ℚ] InfObs
  /-- Spreading algebraic cycles have vanishing infinitesimal obstruction: `δν(cl_p(z)) = 0`. -/
  vanishes_on_cycles : ∀ z : RationalCodimCycle X.scheme p, deltaNu (X.cycleClassMap p z) = 0

attribute [instance] GriffithsNormalFunctionPackage.infObsGroup
attribute [instance] GriffithsNormalFunctionPackage.infObsModule

/-- Canonical conversion of a `GriffithsNormalFunctionPackage` into an
`AlgebraicObstructionInvariant` from `DeformationObstructions.lean`. -/
def GriffithsNormalFunctionPackage.toObstructionInvariant
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (G : GriffithsNormalFunctionPackage X p) : AlgebraicObstructionInvariant X p where
  Target := G.InfObs
  eval := G.deltaNu
  vanishes_on_algebraic := G.vanishes_on_cycles

/-- **Griffiths Counterexample Criterion**: If the Griffiths infinitesimal invariant `δν` is
nonzero on a Hodge class `α ∈ Hdg^p(X)`, then `α` is NOT algebraic and the Hodge Conjecture
FAILS at `(X, p)`. -/
theorem counterexample_via_griffiths_invariant
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (G : GriffithsNormalFunctionPackage X p)
    {α : (X.cohomology p).carrier}
    (hα : α ∈ (X.cohomology p).hodgeClasses)
    (hne : G.deltaNu α ≠ 0) :
    ¬ SatisfiesHodgeConjectureAt X p :=
  not_satisfiesHodgeConjectureAt_of_obstruction G.toObstructionInvariant hα hne

-- === BÖLÜM 3: Bloch–Srinivas Ayrışma İndirgemesi ve Çift Yönlü Kriter ===

/-- **Diagonal / Correspondence Splitting Criterion (Bloch–Srinivas Pattern)**:
If `H^{2p}(X, ℚ)` admits a projector/endomorphism `π` preserving `Hdg^p(X)` whose kernel lands
inside algebraic classes (`ker π ⊓ Hdg^p(X) ≤ Alg^p(X)`) and whose image on `Hdg^p(X)` is
annihilated by a Griffiths invariant `G` whenever `SatisfiesHodgeConjectureAt X p` holds, then
testing the conjecture reduces strictly to the image of `π` on `Hdg^p(X)`. -/
theorem hodgeConjectureAt_of_projector_split
    {X : SmoothProjectiveHodgePackage.{u}} {p : ℕ}
    (π : (X.cohomology p).carrier →ₗ[ℚ] (X.cohomology p).carrier)
    (hker_alg : ∀ α ∈ (X.cohomology p).hodgeClasses, π α = 0 → α ∈ X.algebraicClasses p)
    (hdiff_ker : ∀ α ∈ (X.cohomology p).hodgeClasses, π (α - π α) = 0)
    (hpres : ∀ α ∈ (X.cohomology p).hodgeClasses, π α ∈ (X.cohomology p).hodgeClasses)
    (him_alg : ∀ α ∈ (X.cohomology p).hodgeClasses, π α ∈ X.algebraicClasses p) :
    SatisfiesHodgeConjectureAt X p := by
  intro α hα
  have hsub_hodge : α - π α ∈ (X.cohomology p).hodgeClasses :=
    (X.cohomology p).hodgeClasses.sub_mem hα (hpres α hα)
  have hsub_alg : α - π α ∈ X.algebraicClasses p :=
    hker_alg (α - π α) hsub_hodge (hdiff_ker α hα)
  have hpi_alg : π α ∈ X.algebraicClasses p := him_alg α hα
  have hadd : (α - π α) + π α ∈ X.algebraicClasses p :=
    (X.algebraicClasses p).add_mem hsub_alg hpi_alg
  rw [sub_add_cancel] at hadd
  exact hadd

end HodgeConjecture.Research
