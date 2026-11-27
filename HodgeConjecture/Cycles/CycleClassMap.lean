/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.HodgeStructure
public import HodgeConjecture.Cycles.AlgebraicCycles
public import HodgeConjecture.Cycles.ProjectiveAnalytification
public import HodgeConjecture.Cycles.SingularCohomologyBase
public import HodgeConjecture.Cohomology.ProjectiveHyperplaneClass

/-!
# Singular-Cohomology Hodge Package, Projective Analytification, and All-Codimension Calibration

This file implements **Phases 14–16 Architectural Foundations**, resolving the foundational
interface traps for the Clay Millennium **Hodge Conjecture**:

1. **Genuine Projectivity (`IsProjectiveOverSpecC`) & Canonical Analytic Topology on `X(ℂ)`**:
   - Every `X : SmoothProjectiveHodgePackage.{u}` is anchored over `SpecComplex.{u}` (`Spec ℂ`)
     via `toSpecC : X.scheme ⟶ SpecComplex.{u}` with Mathlib typeclass instances
     `[SmoothOfRelativeDimension X.dim X.toSpecC]` and `[IsProjectiveOverSpecC X.toSpecC]`
     (closed immersion into `ℙ^N_ℂ = Proj (ℂ[X₀, ..., X_N])` over `Spec ℂ`, ruling out smooth
     proper non-projective varieties such as Hironaka threefolds).
   - Both `IsProper X.toSpecC` and `CompactSpace X.scheme` are derived automatically from
     `IsProjectiveOverSpecC X.toSpecC`.
   - The complex analytic topology on `ComplexPoints X.toSpecC` is **no longer a free structure
     field** (permanently closing the discrete-topology `⊥` trap): it is canonically defined in
     `ProjectiveAnalytification.lean` (`canonicalAnalyticTopology`) by pulling back the Euclidean
     quotient topology of `ℂℙ^N` along any projective closed immersion `X ↪ ℙ^N_ℂ`, proved
     independent of the choice of embedding (`canonicalAnalyticTopology_eq`), compact, Hausdorff,
     Zariski-continuous (`continuous_toSchemePoint`), functorially continuous for all
     `Spec ℂ`-morphisms (`analyticMap`), and provably non-discrete on `ℙ^N_ℂ` for `N ≥ 1`.
2. **All-Codimension (`p ≤ X.dim`) Hyperplane-Intersection Degree Calibration
   (`AlgebraicCycle.degree`)**:
   - Cycle classes across **all** codimensions `p ≤ X.dim` (including `p = 0`, all intermediate
     codimensions `0 < p < X.dim`, and top codimension `p = X.dim`) are calibrated against Mathlib's
     `AlgebraicCycle.degree X.toSpecC` via cycle-level hyperplane intersection
     `hyperplaneIntersectToTop p : Z^p(X)_ℚ →ₗ[ℚ] Z^{dim}(X)_ℚ` (`z ↦ z · H^{dim - p}`),
     cohomological Lefschetz cup-product
     `lefschetzToTop p : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] H^{2·dim}_sing(X(ℂ), ℚ)`
     (`α ↦ α ⌣ [H]^{dim - p}`), the orientation trace map `traceTop : H^{2n}_sing(X(ℂ), ℚ) → ℚ`,
     and projective hyperplane witnesses (`exists_cycle_hyperplaneDegree_ne_zero`).
   - Consequently, setting `cycleClassMap p := 0` is **provably impossible for any `p ≤ X.dim`**
     (`cycleClassMap_ne_zero_of_le_dim`, `cycleClassMap_intermediate_ne_zero`,
     `cycleClassMap_dim_ne_zero`, `cycleClassMap_zero_ne_zero`).
3. **Separation of Non-Projective Compact Kähler Models (`CompactKahlerHodgePackage`)**:
   - Non-projective compact Kähler counterexamples (such as Zucker's and Voisin's complex tori) are
     separated into `CompactKahlerHodgePackage`, preventing non-projective manifolds with trivial
     algebraic cycles from masquerading as `SmoothProjectiveHodgePackage` instances.
4. **Constructing `cohomology` as a `def` from Mathlib's `singularHomologyFunctor`**:
   - Instead of leaving `cohomology` as an unconstrained free field, we define
     `singularHomologyObj T k` directly from Mathlib's
     `AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) k`, define
     `RationalSingularCohomology T k` as its `ℚ`-linear dual (Universal Coefficient Theorem
     over `ℚ`), and construct `X.cohomology p : PureHodgeStructure (2 * (p : ℤ))` as an
     explicit definition on `RationalSingularCohomology X.analyticSpace (2 * p)`.
   - Finally, we construct the concrete, zero-`sorry` geometric instance
     `specComplexHodgePackage : SmoothProjectiveHodgePackage.{u}` for `X = Spec ℂ ≅ ℙ⁰_ℂ`
     (`dim = 0`), whose derived `analyticSpace` carries the canonical projective analytic topology
     `canonicalAnalyticTopology (𝟙 SpecComplex.{u})`, computing its singular cohomology directly
     from Mathlib's `singularHomologyFunctorZeroOfTotallyDisconnectedSpace` and
     `isZero_singularHomologyFunctor_of_totallyDisconnectedSpace`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cycles

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology

universe u

-- === BÖLÜM 1: AlgebraicCycle.degree Doğrusal Dönüşümleri ===

/-- Mathlib's `AlgebraicCycle.degree f` promoted to a `ℚ`-linear map on rational algebraic cycles
for any morphism `f : X ⟶ Y` from a compact scheme `X`. -/
def rationalDegreeLinearMap {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] :
    AlgebraicCycle X ℚ →ₗ[ℚ] ℚ :=
  (AlgebraicCycle.degree f).toRatLinearMap

@[simp]
lemma rationalDegreeLinearMap_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X]
    (c : AlgebraicCycle X ℚ) :
    rationalDegreeLinearMap f c = AlgebraicCycle.degree f c :=
  rfl

/-- Mathlib's `AlgebraicCycle.degree f` restricted to codimension-`p` rational algebraic cycles
`Z^p(X)_ℚ →ₗ[ℚ] ℚ`. -/
def codimDegreeLinearMap {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] (p : ℕ) :
    RationalCodimCycle X p →ₗ[ℚ] ℚ :=
  (rationalDegreeLinearMap f).comp (rationalCodimCycleSubmodule X p).subtype

@[simp]
lemma codimDegreeLinearMap_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] (p : ℕ)
    (z : RationalCodimCycle X p) :
    codimDegreeLinearMap f p z = AlgebraicCycle.degree f z.val :=
  rfl

-- === BÖLÜM 2: Pürüzsüz Projektif Karmaşık Çeşit Paketi (ℂ-Noktaları & Kanonik Lefschetz) ===

/-- Codimension-equality cast for `RationalCodimCycle` (equals `LinearMap.id` at `rfl`). -/
def cycleCast {S : Scheme.{u}} {m n : ℕ} (h : m = n) :
    RationalCodimCycle S m →ₗ[ℚ] RationalCodimCycle S n := by
  subst h
  exact LinearMap.id

/-- Recursive iteration of a step-by-step cycle hyperplane intersection operator from codimension
`p` to top codimension `d`. -/
def iterHyperplaneIntersectToTop {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1))
    (d k p : ℕ) (hk : d - p = k) (hp : p ≤ d) :
    RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S d :=
  match k, hk with
  | 0, _ => cycleCast (by omega)
  | k + 1, _ =>
    (iterHyperplaneIntersectToTop step d k (p + 1) (by omega) (by omega)).comp (step p)

/-- Iterated cycle hyperplane intersection `z ↦ z · H^{d - p}` derived canonically from
step-by-step `step : Z^p(X)_ℚ →ₗ[ℚ] Z^{p+1}(X)_ℚ`. -/
def hyperplaneIntersectToTopOf {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1))
    (d p : ℕ) : RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S d :=
  if h : p ≤ d then iterHyperplaneIntersectToTop step d (d - p) p rfl h else 0

theorem hyperplaneIntersectToTopOf_dim {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1)) (d : ℕ) :
    hyperplaneIntersectToTopOf step d d = LinearMap.id := by
  unfold hyperplaneIntersectToTopOf
  simp only [le_rfl, ↓reduceDIte]
  have haux : ∀ (k : ℕ) (hk : d - d = k),
      iterHyperplaneIntersectToTop step d k d hk le_rfl = LinearMap.id := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  exact haux (d - d) rfl

theorem hyperplaneIntersectToTopOf_step {S : Scheme.{u}}
    (step : (p : ℕ) → RationalCodimCycle S p →ₗ[ℚ] RationalCodimCycle S (p + 1))
    (d p : ℕ) (hp : p + 1 ≤ d) :
    (hyperplaneIntersectToTopOf step d (p + 1)).comp (step p) =
      hyperplaneIntersectToTopOf step d p := by
  unfold hyperplaneIntersectToTopOf
  have hp0 : p ≤ d := Nat.le_of_succ_le hp
  simp only [hp, hp0, ↓reduceDIte]
  have haux : ∀ (k : ℕ) (hk : d - p = k),
      (iterHyperplaneIntersectToTop step d (d - (p + 1)) (p + 1) rfl hp).comp (step p) =
        iterHyperplaneIntersectToTop step d k p hk hp0 := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨d - (p + 1), by omega⟩
    have hk' : d - (p + 1) = k' := by omega
    subst hk'
    rfl
  exact haux (d - p) rfl

/-- Interface packaging a smooth complex **projective** variety `scheme` of complex dimension
`dim` over `Spec ℂ` (`toSpecC`), together with:
- an explicit projective closed immersion `projEmbedding : ProjectiveEmbedding toSpecC`
  (`X ↪ ℙ^N_ℂ = Proj(ℂ[X₀, ..., X_N])` over `Spec ℂ`), which automatically yields
  `IsProjectiveOverSpecC toSpecC`, `IsProper toSpecC`, `CompactSpace scheme`, the canonical
  Euclidean complex analytic topology on `ComplexPoints toSpecC`, AND the **canonical pullback
  hyperplane class** `X.hyperplaneClass := e^*(c₁(𝒪(1))) ∈ H²_sing(X(ℂ), ℚ)` and **canonical
  Alexander–Whitney Lefschetz operators** `X.lefschetzStep p := (- ⌣ e^*(c₁(𝒪(1))))` and
  `X.lefschetzToTop p := (- ⌣ e^*(c₁(𝒪(1)))^{dim - p})` (with ZERO free Lefschetz structure
  fields!),
- the Hodge decomposition on its singular cohomology
  `RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)` (built from Mathlib's
  `singularHomologyFunctor`),
- step-by-step cycle hyperplane intersection `hyperplaneIntersectStep` (`z ↦ z · H`) with
  derived iterated `X.hyperplaneIntersectToTop` and compatibility
  `cl_{p+1}(z · H) = L_e(cl_p(z))`, and
- top-degree calibration against Mathlib's `AlgebraicCycle.degree toSpecC` together with the
  fundamental projective hyperplane degree witness
  (`exists_fundamental_hyperplaneDegree_ne_zero`). -/
structure SmoothProjectiveHodgePackage where
  /-- The underlying algebraic scheme `X`. -/
  scheme : Scheme.{u}
  /-- Complex dimension `n = dim_ℂ(X)`. -/
  dim : ℕ
  /-- Structural morphism `X ⟶ Spec ℂ`. -/
  toSpecC : scheme ⟶ SpecComplex.{u}
  /-- Relative smoothness of dimension `dim` over `Spec ℂ` (linking `scheme` and `dim`). -/
  [isSmoothOfDim : SmoothOfRelativeDimension dim toSpecC]
  /-- Explicit projective closed immersion `e : X ↪ ℙ^N_ℂ = Proj (ℂ[X₀, ..., X_N])` over
  `Spec ℂ`. Automatically yields `IsProjectiveOverSpecC toSpecC`, `IsProper toSpecC`,
  `CompactSpace scheme`, the canonical analytic topology on `ComplexPoints toSpecC`, and the
  canonical Alexander–Whitney Lefschetz cup-product operator `X.lefschetzStep` via
  `e^*(c₁(𝒪_{ℙ^N}(1)))`! -/
  projEmbedding : ProjectiveEmbedding toSpecC
  /-- Finite-dimensionality of even rational singular cohomology `H^{2p}_sing(X(ℂ), ℚ)`. -/
  [singularCohomology_finite :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ p : ℕ, Module.Finite ℚ (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p))]
  /-- The `(r, 2p - r)` Hodge piece `H^{r, 2p-r}(X) ⊆ ℂ ⊗_ℚ H^{2p}_sing(X(ℂ), ℚ)`. -/
  hodgePiece :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    (p : ℕ) → ℤ →
      Submodule ℂ
        (Complexification (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)))
  /-- Internal direct sum `ℂ ⊗_ℚ H^{2p}_sing(X(ℂ), ℚ) = ⨁_r H^{r, 2p-r}(X)`. -/
  hodge_isInternal : ∀ p : ℕ, DirectSum.IsInternal (hodgePiece p)
  /-- Hodge conjugation symmetry `conj(H^{r, 2p-r}(X)) = H^{2p-r, r}(X)`. -/
  hodge_symmetry :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ) (r : ℤ)
      (x : Complexification (RationalSingularCohomology (complexPointsTop toSpecC) (2 * p))),
      x ∈ hodgePiece p r → complexificationConj _ x ∈ hodgePiece p (2 * (p : ℤ) - r)
  /-- The `ℚ`-linear cycle class map `cl_p : Z^p(X)_ℚ → H^{2p}_sing(X(ℂ), ℚ)`. -/
  cycleClassMap :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    (p : ℕ) →
      RationalCodimCycle scheme p →ₗ[ℚ]
        RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)
  /-- Every algebraic cycle class is a rational Hodge class of bidegree `(p, p)`. -/
  cycleClassMap_mem_hodgeClasses' :
    ∀ (p : ℕ) (z : RationalCodimCycle scheme p),
      complexificationMap _ (cycleClassMap p z) ∈ hodgePiece p (p : ℤ)
  /-- **Step-by-Step Cycle Hyperplane Intersection (`z ↦ z · H`)**:
  intersects a codimension-`p` rational algebraic cycle with the ample hyperplane section `H`
  to produce a codimension-`(p + 1)` rational algebraic cycle. -/
  hyperplaneIntersectStep :
    (p : ℕ) → RationalCodimCycle scheme p →ₗ[ℚ] RationalCodimCycle scheme (p + 1)
  /-- The **canonical** Alexander–Whitney Lefschetz hyperplane operator
  `L_e = (- ⌣ e^*(c₁(𝒪(1))))` preserves rational Hodge classes (mapping `(p, p)` Hodge classes to
  `(p + 1, p + 1)` Hodge classes). -/
  lefschetzStep_mem_hodgeClasses' :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ)
      (α : RationalSingularCohomology (complexPointsTop toSpecC) (2 * p)),
      complexificationMap _ α ∈ hodgePiece p (p : ℤ) →
        complexificationMap _ (projEmbedding.canonicalLefschetzStep p α) ∈
          hodgePiece (p + 1) ((p + 1 : ℕ) : ℤ)
  /-- **Step-by-Step Hyperplane Intersection Compatibility of the Cycle Class Map**:
  for every codimension `p : ℕ` and cycle `z ∈ Z^p(X)_ℚ`, the cycle class of the hyperplane
  section `z · H ∈ Z^{p+1}(X)_ℚ` equals the **canonical** Lefschetz cup-product
  `projEmbedding.canonicalLefschetzStep p (cl_p(z))`. -/
  cycleClassMap_hyperplaneIntersectStep :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    ∀ (p : ℕ) (z : RationalCodimCycle scheme p),
      cycleClassMap (p + 1) (hyperplaneIntersectStep p z) =
        projEmbedding.canonicalLefschetzStep p (cycleClassMap p z)
  /-- Top-degree orientation trace map `∫_{X(ℂ)} : H^{2n}_sing(X(ℂ), ℚ) → ℚ`. -/
  traceTop :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    RationalSingularCohomology (complexPointsTop toSpecC) (2 * dim) →ₗ[ℚ] ℚ
  /-- **Top-Degree Calibration**: on top-codimension 0-cycles `z ∈ Z^n(X)_ℚ`, the cycle class map
  followed by `traceTop` agrees identically with Mathlib's `AlgebraicCycle.degree toSpecC`. -/
  traceTop_cycleClassMap :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    have : CompactSpace scheme := compactSpace_of_isProperToSpecC toSpecC
    ∀ z : RationalCodimCycle scheme dim,
      traceTop (cycleClassMap dim z) = AlgebraicCycle.degree toSpecC z.val
  /-- **Fundamental Projective Hyperplane Degree Witness (`deg_H(X) ≠ 0`)**:
  there exists a fundamental rational codimension-`0` cycle `z₀ ∈ Z⁰(X)_ℚ` (such as `[X]`) whose
  iterated top hyperplane intersection `z₀ · H^{dim} ∈ Z^{dim}(X)_ℚ` has non-zero Mathlib degree
  `AlgebraicCycle.degree toSpecC`. -/
  exists_fundamental_hyperplaneDegree_ne_zero :
    haveI : IsProjectiveOverSpecC toSpecC := ⟨⟨projEmbedding⟩⟩
    have : CompactSpace scheme := compactSpace_of_isProperToSpecC toSpecC
    ∃ z₀ : RationalCodimCycle scheme 0,
      AlgebraicCycle.degree toSpecC
        (hyperplaneIntersectToTopOf hyperplaneIntersectStep dim 0 z₀).val ≠ 0

attribute [instance] SmoothProjectiveHodgePackage.isSmoothOfDim
attribute [instance] SmoothProjectiveHodgePackage.singularCohomology_finite

namespace SmoothProjectiveHodgePackage

/-- Genuine projectivity `[IsProjectiveOverSpecC X.toSpecC]` derived automatically from
`X.projEmbedding`. -/
instance isProjective (X : SmoothProjectiveHodgePackage.{u}) : IsProjectiveOverSpecC X.toSpecC :=
  ⟨⟨X.projEmbedding⟩⟩

/-- Properness of `X.scheme` over `Spec ℂ`, derived automatically from genuine projectivity
`[IsProjectiveOverSpecC X.toSpecC]`. -/
instance isProper (X : SmoothProjectiveHodgePackage.{u}) : IsProper X.toSpecC :=
  inferInstance

/-- Compactness of the underlying Zariski topological space of `X.scheme`, derived automatically
from `[IsProjectiveOverSpecC X.toSpecC]` via `IsProper` and Mathlib's
`QuasiCompact.compactSpace_of_compactSpace`. -/
instance compactSpace (X : SmoothProjectiveHodgePackage.{u}) : CompactSpace X.scheme :=
  compactSpace_of_isProperToSpecC X.toSpecC

/-- **Derived Canonical Complex Analytic Space (`X.analyticSpace`)**:
Constructed directly as `complexPointsTop X.toSpecC = TopCat.of (ComplexPoints X.toSpecC)` endowed
with the canonical projective Euclidean analytic topology `canonicalAnalyticTopology X.toSpecC`
(independent of the choice of projective embedding into `ℙ^N_ℂ`). -/
abbrev analyticSpace (X : SmoothProjectiveHodgePackage.{u}) : TopCat.{u} :=
  complexPointsTop X.toSpecC

/-- **Canonical Rational Hyperplane Class (`X.hyperplaneClass ∈ H²_sing(X(ℂ), ℚ)`)**:
Constructed as the singular cohomology pullback `e^*(c₁(𝒪_{ℙ^N}(1)))` of the Hopf–Chern
hyperplane class `projHyperplaneClass` along `X.projEmbedding`! -/
def hyperplaneClass (X : SmoothProjectiveHodgePackage.{u}) :
    RationalSingularCohomology X.analyticSpace 2 :=
  X.projEmbedding.hyperplaneClass

/-- **Canonical Step-by-Step Lefschetz Operator (`X.lefschetzStep p`)**:
No longer a free structure field! Defined canonically as the Alexander–Whitney cup product with
`X.hyperplaneClass = e^*(c₁(𝒪(1)))`: `α ↦ α ⌣ e^*(c₁(𝒪(1)))`! -/
def lefschetzStep (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalSingularCohomology X.analyticSpace (2 * p) →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * (p + 1)) :=
  X.projEmbedding.canonicalLefschetzStep p

/-- Definitional verification that `X.lefschetzStep p` IS the canonical Alexander–Whitney
cup-product Lefschetz operator `canonicalLefschetzOp X.analyticSpace X.hyperplaneClass p`. -/
lemma lefschetzStep_eq_canonicalLefschetzOp (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    X.lefschetzStep p =
      HodgeConjecture.Cohomology.canonicalLefschetzOp X.analyticSpace X.hyperplaneClass p :=
  rfl

/-- **Canonical Top Lefschetz Operator (`X.lefschetzToTop p`)**:
No longer a free structure field! Defined canonically by iterating `X.lefschetzStep`
`X.dim - p` times (`α ↦ α ⌣ e^*(c₁(𝒪(1)))^{dim - p}`). -/
def lefschetzToTop (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalSingularCohomology X.analyticSpace (2 * p) →ₗ[ℚ]
      RationalSingularCohomology X.analyticSpace (2 * X.dim) :=
  X.projEmbedding.lefschetzToTopCanonical X.dim p

/-- Derived theorem: at top codimension `p = X.dim`, `X.lefschetzToTop X.dim = LinearMap.id`. -/
theorem lefschetzToTop_dim (X : SmoothProjectiveHodgePackage.{u}) :
    X.lefschetzToTop X.dim = LinearMap.id :=
  X.projEmbedding.lefschetzToTopCanonical_dim X.dim

/-- Derived theorem: for every `p + 1 ≤ X.dim`, `L^{dim - p} = L^{dim - (p + 1)} ∘ L`. -/
theorem lefschetzToTop_step (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (hp : p + 1 ≤ X.dim) :
    (X.lefschetzToTop (p + 1)).comp (X.lefschetzStep p) = X.lefschetzToTop p :=
  X.projEmbedding.lefschetzToTopCanonical_step X.dim p hp

/-- **Canonical Iterated Cycle Hyperplane Intersection (`X.hyperplaneIntersectToTop p`)**:
No longer a free structure field! Defined by iterating `X.hyperplaneIntersectStep` `X.dim - p`
times (`z ↦ z · H^{dim - p}`). -/
def hyperplaneIntersectToTop (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalCodimCycle X.scheme p →ₗ[ℚ] RationalCodimCycle X.scheme X.dim :=
  hyperplaneIntersectToTopOf X.hyperplaneIntersectStep X.dim p

/-- Derived theorem: at top codimension `p = X.dim`, `X.hyperplaneIntersectToTop X.dim = id`. -/
theorem hyperplaneIntersectToTop_dim (X : SmoothProjectiveHodgePackage.{u}) :
    X.hyperplaneIntersectToTop X.dim = LinearMap.id :=
  hyperplaneIntersectToTopOf_dim X.hyperplaneIntersectStep X.dim

/-- Derived theorem: for every `p + 1 ≤ X.dim`, intersecting with `H^{dim - p}` factors through
`X.hyperplaneIntersectStep p`. -/
theorem hyperplaneIntersectToTop_step (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (hp : p + 1 ≤ X.dim) :
    (X.hyperplaneIntersectToTop (p + 1)).comp (X.hyperplaneIntersectStep p) =
      X.hyperplaneIntersectToTop p :=
  hyperplaneIntersectToTopOf_step X.hyperplaneIntersectStep X.dim p hp

/-- Compactness of `X.analyticSpace`, derived automatically from the closed embedding of `X(ℂ)`
into `ℂℙ^N`. -/
instance analyticSpace_compactSpace (X : SmoothProjectiveHodgePackage.{u}) :
    CompactSpace X.analyticSpace :=
  instCompactSpaceComplexPointsOfProjective X.toSpecC

/-- Hausdorffness (`T2Space`) of `X.analyticSpace`, derived automatically from the closed
embedding of `X(ℂ)` into `ℂℙ^N`. -/
instance analyticSpace_t2Space (X : SmoothProjectiveHodgePackage.{u}) :
    T2Space X.analyticSpace :=
  instT2SpaceComplexPointsOfProjective X.toSpecC

/-- **Derived Zariski Continuity**: the canonical evaluation map `X(ℂ) → X` is automatically
continuous from the canonical complex analytic topology to the underlying Zariski topology. -/
theorem continuous_toSchemePoint (X : SmoothProjectiveHodgePackage.{u}) :
    Continuous (ComplexPoints.toSchemePoint (toSpecC := X.toSpecC)) :=
  continuous_toSchemePoint_of_isProjective X.toSpecC

@[simp]
lemma analyticSpace_coe (X : SmoothProjectiveHodgePackage.{u}) :
    (X.analyticSpace : Type u) = ComplexPoints X.toSpecC :=
  rfl

/-- Definitional verification that `X.analyticSpace` carries the canonical projective Euclidean
analytic topology `canonicalAnalyticTopology X.toSpecC` (zero free topology parameter). -/
lemma analyticSpace_str_eq_canonical (X : SmoothProjectiveHodgePackage.{u}) :
    X.analyticSpace.str = canonicalAnalyticTopology X.toSpecC :=
  rfl

/-- Every `SmoothProjectiveHodgePackage` has a nonempty underlying scheme `X.scheme` (derived
automatically from `exists_fundamental_hyperplaneDegree_ne_zero`, since on an empty scheme every
algebraic cycle is `0` and has degree `0`). -/
instance nonempty_scheme (X : SmoothProjectiveHodgePackage.{u}) : Nonempty X.scheme := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨z₀, hz₀⟩ := X.exists_fundamental_hyperplaneDegree_ne_zero
  apply hz₀
  have hzero : (X.hyperplaneIntersectToTop 0 z₀).val = 0 := by
    ext x
    exact (IsEmpty.false x).elim
  change AlgebraicCycle.degree X.toSpecC (X.hyperplaneIntersectToTop 0 z₀).val = 0
  rw [hzero, map_zero]

/-- Every `SmoothProjectiveHodgePackage` has at least one `ℂ`-point (`Nonempty X.analyticSpace`),
derived automatically from `nonempty_scheme` and the scheme Nullstellensatz over `Spec ℂ`. -/
instance nonempty_analyticSpace (X : SmoothProjectiveHodgePackage.{u}) :
    Nonempty X.analyticSpace :=
  nonempty_complexPoints_of_smooth X.toSpecC (d := X.dim)

/-- **Universal Infinitude of `ℂ`-Points for Positive-Dimensional Packages**:
Every `X : SmoothProjectiveHodgePackage` with `1 ≤ X.dim` has infinitely many complex points. -/
theorem infinite_analyticSpace_of_pos_dim (X : SmoothProjectiveHodgePackage.{u})
    (hdim : 1 ≤ X.dim) : Infinite X.analyticSpace :=
  infinite_complexPoints_of_smooth X.toSpecC (d := X.dim) hdim

/-- **Universal Anti-Discrete-Topology Theorem Across ALL Positive-Dimensional Packages**:
For **EVERY** `X : SmoothProjectiveHodgePackage` with `1 ≤ X.dim`, its canonical analytic space
`X.analyticSpace` is compact and infinite, hence **provably non-discrete**
(`¬ DiscreteTopology X.analyticSpace`). -/
theorem not_discreteTopology_analyticSpace_of_pos_dim (X : SmoothProjectiveHodgePackage.{u})
    (hdim : 1 ≤ X.dim) : ¬ DiscreteTopology X.analyticSpace :=
  not_discreteTopology_of_smooth_projective X.toSpecC (d := X.dim) hdim

/-- Functorial morphism `X.analyticSpace ⟶ Y.analyticSpace` in `TopCat.{u}` induced automatically
by any `Spec ℂ`-scheme morphism `f : X.scheme ⟶ Y.scheme` (analytic continuity is proved via
`continuous_map_of_isProjective`). -/
def analyticMap {X Y : SmoothProjectiveHodgePackage.{u}}
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toSpecC = X.toSpecC) :
    X.analyticSpace ⟶ Y.analyticSpace :=
  complexPointsTopMap f hf (continuous_map_of_isProjective f hf)

@[simp]
lemma analyticMap_id (X : SmoothProjectiveHodgePackage.{u}) :
    analyticMap (X := X) (Y := X) (𝟙 X.scheme) (Category.id_comp X.toSpecC) =
      𝟙 X.analyticSpace :=
  complexPointsTopMap_id X.toSpecC

@[simp]
lemma analyticMap_comp {X Y Z : SmoothProjectiveHodgePackage.{u}}
    (f : X.scheme ⟶ Y.scheme) (g : Y.scheme ⟶ Z.scheme)
    (hf : f ≫ Y.toSpecC = X.toSpecC) (hg : g ≫ Z.toSpecC = Y.toSpecC) :
    analyticMap (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      analyticMap f hf ≫ analyticMap g hg :=
  complexPointsTopMap_comp f g hf hg
    (continuous_map_of_isProjective f hf) (continuous_map_of_isProjective g hg)

/-- **Step 2 Construction (`cohomology` as a reducible `def` / `abbrev`)**:
The even-degree pure weight-`2p` rational Hodge structure `H^{2p}(X, ℚ)` of a smooth
projective variety package `X`, constructed directly on top of Mathlib's
`singularHomologyFunctor`-based space `RationalSingularCohomology X.analyticSpace (2 * p)`. -/
abbrev cohomology (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    PureHodgeStructure (2 * (p : ℤ)) where
  carrier := RationalSingularCohomology X.analyticSpace (2 * p)
  addCommGroup := inferInstance
  moduleQ := inferInstance
  finiteDimensional := X.singularCohomology_finite p
  hodgePiece := X.hodgePiece p
  isInternal := X.hodge_isInternal p
  hodgeSymmetry := X.hodge_symmetry p

@[simp]
lemma cohomology_carrier (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    (X.cohomology p).carrier = RationalSingularCohomology X.analyticSpace (2 * p) :=
  rfl

/-- Contravariant pullback `f^* : H^{2p}_sing(Y(ℂ), ℚ) →ₗ[ℚ] H^{2p}_sing(X(ℂ), ℚ)` on rational
singular cohomology induced automatically by any `Spec ℂ`-morphism `f : X.scheme ⟶ Y.scheme`. -/
def pullbackCohomology {X Y : SmoothProjectiveHodgePackage.{u}}
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toSpecC = X.toSpecC) (p : ℕ) :
    (Y.cohomology p).carrier →ₗ[ℚ] (X.cohomology p).carrier :=
  singularCohomologyPullback (analyticMap f hf) (2 * p)

@[simp]
lemma pullbackCohomology_id (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    pullbackCohomology (X := X) (Y := X) (𝟙 X.scheme) (Category.id_comp X.toSpecC) p =
      LinearMap.id := by
  dsimp [pullbackCohomology]
  rw [analyticMap_id, singularCohomologyPullback_id]

lemma pullbackCohomology_comp {X Y Z : SmoothProjectiveHodgePackage.{u}}
    (f : X.scheme ⟶ Y.scheme) (g : Y.scheme ⟶ Z.scheme)
    (hf : f ≫ Y.toSpecC = X.toSpecC) (hg : g ≫ Z.toSpecC = Y.toSpecC) (p : ℕ) :
    pullbackCohomology (f ≫ g) (by rw [Category.assoc, hg, hf]) p =
      (pullbackCohomology f hf p).comp (pullbackCohomology g hg p) := by
  dsimp [pullbackCohomology]
  rw [analyticMap_comp, singularCohomologyPullback_comp]

/-- Every `SmoothProjectiveHodgePackage` is smooth over $\mathrm{Spec}\,\mathbb{C}$ in Mathlib's
sense (`AlgebraicGeometry.Smooth X.toSpecC`). -/
theorem smooth (X : SmoothProjectiveHodgePackage.{u}) : Smooth X.toSpecC :=
  SmoothOfRelativeDimension.smooth X.dim X.toSpecC

/-- Every algebraic cycle class is a Hodge class of type `(p, p)`. -/
lemma cycleClassMap_mem_hodgeClasses (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (z : RationalCodimCycle X.scheme p) :
    X.cycleClassMap p z ∈ (X.cohomology p).hodgeClasses :=
  X.cycleClassMap_mem_hodgeClasses' p z

/-- The `ℚ`-subspace of **algebraic cohomology classes** in `H^{2p}_sing(X(ℂ), ℚ)`:
the image `im(cl_p : Z^p(X)_ℚ → H^{2p}_sing(X(ℂ), ℚ))`. -/
def algebraicClasses (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    Submodule ℚ (X.cohomology p).carrier :=
  LinearMap.range (X.cycleClassMap p)

/-- Fundamental inclusion: every algebraic cohomology class is a Hodge class,
`im(cl_p) ⊆ Hdg^p(X)`. -/
theorem algebraicClasses_le_hodgeClasses (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    X.algebraicClasses p ≤ (X.cohomology p).hodgeClasses := by
  rintro _ ⟨z, rfl⟩
  exact X.cycleClassMap_mem_hodgeClasses p z

/-- The cycle class map corestricted to the `ℚ`-vector space of Hodge classes `Hdg^p(X)`. -/
def cycleClassToHodge (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalCodimCycle X.scheme p →ₗ[ℚ] (X.cohomology p).hodgeClasses :=
  (X.cycleClassMap p).codRestrict (X.cohomology p).hodgeClasses
    (X.cycleClassMap_mem_hodgeClasses p)

/-- Pointwise form of `hyperplaneIntersectToTop_step`. -/
lemma hyperplaneIntersectToTop_step_apply (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p + 1 ≤ X.dim) (z : RationalCodimCycle X.scheme p) :
    X.hyperplaneIntersectToTop (p + 1) (X.hyperplaneIntersectStep p z) =
      X.hyperplaneIntersectToTop p z :=
  LinearMap.congr_fun (X.hyperplaneIntersectToTop_step p hp) z

/-- Pointwise form of `lefschetzToTop_step`. -/
lemma lefschetzToTop_step_apply (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p + 1 ≤ X.dim) (α : (X.cohomology p).carrier) :
    X.lefschetzToTop (p + 1) (X.lefschetzStep p α) =
      X.lefschetzToTop p α :=
  LinearMap.congr_fun (X.lefschetzToTop_step p hp) α

/-- The step-by-step Lefschetz operator `L = (- ⌣ [H])` maps `Hdg^p(X)` into `Hdg^{p+1}(X)`. -/
theorem lefschetzStep_mem_hodgeClasses (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) {α : (X.cohomology p).carrier} (hα : α ∈ (X.cohomology p).hodgeClasses) :
    X.lefschetzStep p α ∈ (X.cohomology (p + 1)).hodgeClasses :=
  X.lefschetzStep_mem_hodgeClasses' p α hα

/-- The step-by-step Lefschetz operator `L = (- ⌣ [H])` maps `Alg^p(X)` into `Alg^{p+1}(X)`. -/
theorem lefschetzStep_mem_algebraicClasses (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) {α : (X.cohomology p).carrier} (hα : α ∈ X.algebraicClasses p) :
    X.lefschetzStep p α ∈ X.algebraicClasses (p + 1) := by
  rcases hα with ⟨z, rfl⟩
  exact ⟨X.hyperplaneIntersectStep p z, X.cycleClassMap_hyperplaneIntersectStep p z⟩

/-- **Derived All-Codimension Hyperplane Intersection Compatibility of the Cycle Class Map**:
Proved by induction on `X.dim - p` from step-by-step compatibility
`cycleClassMap_hyperplaneIntersectStep` and associative step factorizations
`hyperplaneIntersectToTop_step` / `lefschetzToTop_step`:
for every codimension `p ≤ X.dim` (including all intermediate codimensions `0 < p < X.dim`),
`cl_dim(z · H^{dim - p}) = L^{dim - p}(cl_p(z))`. -/
theorem cycleClassMap_hyperplaneIntersectToTop (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (hp : p ≤ X.dim) (z : RationalCodimCycle X.scheme p) :
    X.cycleClassMap X.dim (X.hyperplaneIntersectToTop p z) =
      X.lefschetzToTop p (X.cycleClassMap p z) := by
  suffices h :
      ∀ (k p : ℕ), X.dim - p = k → p ≤ X.dim → ∀ z : RationalCodimCycle X.scheme p,
        X.cycleClassMap X.dim (X.hyperplaneIntersectToTop p z) =
          X.lefschetzToTop p (X.cycleClassMap p z) from
    h (X.dim - p) p rfl hp z
  intro k
  induction k with
  | zero =>
    intro p hk hp z
    obtain rfl : p = X.dim := by omega
    rw [X.hyperplaneIntersectToTop_dim, X.lefschetzToTop_dim,
      LinearMap.id_apply, LinearMap.id_apply]
  | succ k ih =>
    intro p hk hp z
    have hp1 : p + 1 ≤ X.dim := by omega
    have hk1 : X.dim - (p + 1) = k := by omega
    rw [← X.hyperplaneIntersectToTop_step_apply hp1 z,
      ih (p + 1) hk1 hp1 (X.hyperplaneIntersectStep p z),
      X.cycleClassMap_hyperplaneIntersectStep p z]
    exact X.lefschetzToTop_step_apply hp1 (X.cycleClassMap p z)

/-- For every `p ≤ X.dim`, the top Lefschetz operator `L^{dim - p}` maps `Hdg^p(X)` into
`Hdg^{dim}(X)`. -/
theorem lefschetzToTop_mem_hodgeClasses (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) {α : (X.cohomology p).carrier}
    (hα : α ∈ (X.cohomology p).hodgeClasses) :
    X.lefschetzToTop p α ∈ (X.cohomology X.dim).hodgeClasses := by
  suffices h :
      ∀ (k p : ℕ), X.dim - p = k → p ≤ X.dim →
        ∀ {α : (X.cohomology p).carrier}, α ∈ (X.cohomology p).hodgeClasses →
          X.lefschetzToTop p α ∈ (X.cohomology X.dim).hodgeClasses from
    h (X.dim - p) p rfl hp hα
  intro k
  induction k with
  | zero =>
    intro p hk hp α hα
    obtain rfl : p = X.dim := by omega
    rwa [X.lefschetzToTop_dim, LinearMap.id_apply]
  | succ k ih =>
    intro p hk hp α hα
    have hp1 : p + 1 ≤ X.dim := by omega
    have hk1 : X.dim - (p + 1) = k := by omega
    rw [← X.lefschetzToTop_step_apply hp1 α]
    exact ih (p + 1) hk1 hp1 (X.lefschetzStep_mem_hodgeClasses p hα)

/-- For every `p ≤ X.dim`, the top Lefschetz operator `L^{dim - p}` maps `Alg^p(X)` into
`Alg^{dim}(X)`. -/
theorem lefschetzToTop_mem_algebraicClasses (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) {α : (X.cohomology p).carrier}
    (hα : α ∈ X.algebraicClasses p) :
    X.lefschetzToTop p α ∈ X.algebraicClasses X.dim := by
  rcases hα with ⟨z, rfl⟩
  exact ⟨X.hyperplaneIntersectToTop p z, X.cycleClassMap_hyperplaneIntersectToTop p hp z⟩

/-- The `p`-fold hyperplane section `z₀ · H^p ∈ Z^p(X)_ℚ` obtained by iteratively applying
`X.hyperplaneIntersectStep` `p` times to a codimension-`0` cycle `z₀ ∈ Z⁰(X)_ℚ`. -/
def hyperplanePowerCycle (X : SmoothProjectiveHodgePackage.{u})
    (z₀ : RationalCodimCycle X.scheme 0) : (p : ℕ) → RationalCodimCycle X.scheme p
  | 0 => z₀
  | p + 1 => X.hyperplaneIntersectStep p (X.hyperplanePowerCycle z₀ p)

/-- **Associative Invariance of Hyperplane Powers**:
For every `p ≤ X.dim` and `z₀ ∈ Z⁰(X)_ℚ`, intersecting the `p`-fold hyperplane section
`z₀ · H^p ∈ Z^p(X)_ℚ` with `H^{dim - p}` recovers `z₀ · H^{dim} ∈ Z^{dim}(X)_ℚ`. -/
theorem hyperplaneIntersectToTop_hyperplanePowerCycle (X : SmoothProjectiveHodgePackage.{u})
    (z₀ : RationalCodimCycle X.scheme 0) {p : ℕ} (hp : p ≤ X.dim) :
    X.hyperplaneIntersectToTop p (X.hyperplanePowerCycle z₀ p) =
      X.hyperplaneIntersectToTop 0 z₀ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change X.hyperplaneIntersectToTop (p + 1)
      (X.hyperplaneIntersectStep p (X.hyperplanePowerCycle z₀ p)) =
      X.hyperplaneIntersectToTop 0 z₀
    rw [X.hyperplaneIntersectToTop_step_apply hp, ih (Nat.le_of_succ_le hp)]

/-- **Derived Projective Hyperplane Degree Witness Across All Codimensions `p ≤ X.dim`**:
From the single fundamental projective degree witness `exists_fundamental_hyperplaneDegree_ne_zero`
at `p = 0`, iterative hyperplane intersection `z₀ · H^p` produces a rational codimension-`p`
algebraic cycle of non-zero projective degree for EVERY `p ≤ X.dim` (including all intermediate
codimensions `0 < p < X.dim`). -/
theorem exists_cycle_hyperplaneDegree_ne_zero (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (hp : p ≤ X.dim) :
    ∃ z : RationalCodimCycle X.scheme p,
      AlgebraicCycle.degree X.toSpecC (X.hyperplaneIntersectToTop p z).val ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := X.exists_fundamental_hyperplaneDegree_ne_zero
  refine ⟨X.hyperplanePowerCycle z₀ p, ?_⟩
  rwa [X.hyperplaneIntersectToTop_hyperplanePowerCycle z₀ hp]

/-- The projective hyperplane degree linear map `deg_H : Z^p(X)_ℚ →ₗ[ℚ] ℚ` at codimension `p`,
defined by intersecting a codimension-`p` cycle with `H^{dim - p}` and applying Mathlib's
`AlgebraicCycle.degree X.toSpecC`. -/
def hyperplaneDegreeLinearMap (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ) :
    RationalCodimCycle X.scheme p →ₗ[ℚ] ℚ :=
  (codimDegreeLinearMap X.toSpecC X.dim).comp (X.hyperplaneIntersectToTop p)

@[simp]
lemma hyperplaneDegreeLinearMap_apply (X : SmoothProjectiveHodgePackage.{u})
    (p : ℕ) (z : RationalCodimCycle X.scheme p) :
    X.hyperplaneDegreeLinearMap p z =
      AlgebraicCycle.degree X.toSpecC (X.hyperplaneIntersectToTop p z).val :=
  rfl

/-- **All-Codimension Hyperplane Degree Calibration**:
For every codimension `p ≤ X.dim` (including all intermediate codimensions `0 < p < X.dim`),
applying `X.cycleClassMap p` followed by the Lefschetz cup-product `X.lefschetzToTop p` and
orientation trace `X.traceTop` recovers the Mathlib projective degree
`AlgebraicCycle.degree X.toSpecC (X.hyperplaneIntersectToTop p z).val`. -/
theorem traceTop_lefschetzToTop_cycleClassMap (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) (z : RationalCodimCycle X.scheme p) :
    X.traceTop (X.lefschetzToTop p (X.cycleClassMap p z)) =
      AlgebraicCycle.degree X.toSpecC (X.hyperplaneIntersectToTop p z).val := by
  rw [← X.cycleClassMap_hyperplaneIntersectToTop p hp z, X.traceTop_cycleClassMap]

/-- **Non-Degeneracy of the Calibrated Cycle Class Map Across All Codimensions `p ≤ X.dim`**:
Because `X.cycleClassMap p` is calibrated via hyperplane intersection against Mathlib's
`AlgebraicCycle.degree X.toSpecC`, the cycle class map `X.cycleClassMap p` can NEVER be the
zero map `0` for any `p ≤ X.dim`! -/
theorem cycleClassMap_ne_zero_of_le_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) :
    X.cycleClassMap p ≠ 0 := by
  obtain ⟨z, hz⟩ := X.exists_cycle_hyperplaneDegree_ne_zero p hp
  intro hzero
  apply hz
  rw [← X.traceTop_lefschetzToTop_cycleClassMap hp z, hzero,
    LinearMap.zero_apply, map_zero, map_zero]

/-- **Intermediate-Codimension Cycle Class Non-Degeneracy (`0 < p < X.dim`)**:
For every intermediate codimension `0 < p < X.dim`, setting `X.cycleClassMap p = 0` is
provably impossible. -/
theorem cycleClassMap_intermediate_ne_zero (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (_ : 0 < p) (hplt : p < X.dim) :
    X.cycleClassMap p ≠ 0 :=
  X.cycleClassMap_ne_zero_of_le_dim (Nat.le_of_lt hplt)

/-- For every codimension `p ≤ X.dim`, the subspace of algebraic cohomology classes
`Alg^p(X)` is non-trivial (`≠ ⊥`). -/
theorem algebraicClasses_ne_bot_of_le_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) :
    X.algebraicClasses p ≠ ⊥ := by
  rw [algebraicClasses, Ne, LinearMap.range_eq_bot]
  exact X.cycleClassMap_ne_zero_of_le_dim hp

/-- For every codimension `p ≤ X.dim`, the space of rational Hodge classes `Hdg^p(X)` is
non-trivial (`≠ ⊥`). -/
theorem hodgeClasses_ne_bot_of_le_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) :
    (X.cohomology p).hodgeClasses ≠ ⊥ := by
  intro hbot
  exact X.algebraicClasses_ne_bot_of_le_dim hp
    (le_antisymm (hbot ▸ X.algebraicClasses_le_hodgeClasses p) bot_le)

/-- For every codimension `p ≤ X.dim`, the Lefschetz cup-product operator
`L^{dim - p} : H^{2p}_sing(X(ℂ), ℚ) → H^{2·dim}_sing(X(ℂ), ℚ)` is non-zero. -/
theorem lefschetzToTop_ne_zero_of_le_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) :
    X.lefschetzToTop p ≠ 0 := by
  obtain ⟨z, hz⟩ := X.exists_cycle_hyperplaneDegree_ne_zero p hp
  intro hzero
  apply hz
  rw [← X.traceTop_lefschetzToTop_cycleClassMap hp z, hzero,
    LinearMap.zero_apply, map_zero]

/-- For every codimension `p ≤ X.dim`, the cycle-level hyperplane intersection map
`z ↦ z · H^{dim - p}` is non-zero. -/
theorem hyperplaneIntersectToTop_ne_zero_of_le_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p ≤ X.dim) :
    X.hyperplaneIntersectToTop p ≠ 0 := by
  obtain ⟨z, hz⟩ := X.exists_cycle_hyperplaneDegree_ne_zero p hp
  intro hzero
  apply hz
  rw [hzero, LinearMap.zero_apply] at hz
  exact False.elim (hz (map_zero (AlgebraicCycle.degree X.toSpecC)))

/-- For every codimension `p < X.dim`, the single-step cycle hyperplane intersection operator
`z ↦ z · H : Z^p(X)_ℚ →ₗ[ℚ] Z^{p+1}(X)_ℚ` is non-zero. -/
theorem hyperplaneIntersectStep_ne_zero_of_lt_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p < X.dim) :
    X.hyperplaneIntersectStep p ≠ 0 := by
  intro hzero
  apply X.hyperplaneIntersectToTop_ne_zero_of_le_dim (Nat.le_of_lt hp)
  rw [← X.hyperplaneIntersectToTop_step p hp, hzero, LinearMap.comp_zero]

/-- For every codimension `p < X.dim`, the single-step cohomological Lefschetz operator
`L = (- ⌣ [H]) : H^{2p}_sing(X(ℂ), ℚ) →ₗ[ℚ] H^{2(p+1)}_sing(X(ℂ), ℚ)` is non-zero. -/
theorem lefschetzStep_ne_zero_of_lt_dim (X : SmoothProjectiveHodgePackage.{u})
    {p : ℕ} (hp : p < X.dim) :
    X.lefschetzStep p ≠ 0 := by
  intro hzero
  apply X.lefschetzToTop_ne_zero_of_le_dim (Nat.le_of_lt hp)
  rw [← X.lefschetzToTop_step p hp, hzero, LinearMap.comp_zero]

/-- Every smooth projective complex variety possesses a rational `0`-cycle of non-zero degree
(derived at `p = X.dim` from `exists_cycle_hyperplaneDegree_ne_zero` and
`hyperplaneIntersectToTop_dim`). -/
theorem exists_zeroCycle_degree_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    ∃ z : RationalCodimCycle X.scheme X.dim, AlgebraicCycle.degree X.toSpecC z.val ≠ 0 := by
  obtain ⟨z, hz⟩ := X.exists_cycle_hyperplaneDegree_ne_zero X.dim le_rfl
  rw [X.hyperplaneIntersectToTop_dim, LinearMap.id_apply] at hz
  exact ⟨z, hz⟩

/-- **Top-Codimension Cycle Class Non-Degeneracy (`p = X.dim`)**:
The top codimension cycle class map can NEVER be the zero map `0`. -/
theorem cycleClassMap_dim_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    X.cycleClassMap X.dim ≠ 0 :=
  X.cycleClassMap_ne_zero_of_le_dim le_rfl

/-- **Zero-Codimension Cycle Class Non-Degeneracy (`p = 0`)**:
The fundamental class map at codimension `p = 0` can NEVER be the zero map `0`. -/
theorem cycleClassMap_zero_ne_zero (X : SmoothProjectiveHodgePackage.{u}) :
    X.cycleClassMap 0 ≠ 0 :=
  X.cycleClassMap_ne_zero_of_le_dim (Nat.zero_le X.dim)

/-- Consequently, the subspace of top-codimension algebraic classes `Alg^n(X)` is non-trivial. -/
theorem algebraicClasses_dim_ne_bot (X : SmoothProjectiveHodgePackage.{u}) :
    X.algebraicClasses X.dim ≠ ⊥ :=
  X.algebraicClasses_ne_bot_of_le_dim le_rfl

/-- Consequently, the space of top-codimension rational Hodge classes `Hdg^n(X)` is non-trivial. -/
theorem hodgeClasses_dim_ne_bot (X : SmoothProjectiveHodgePackage.{u}) :
    (X.cohomology X.dim).hodgeClasses ≠ ⊥ :=
  X.hodgeClasses_ne_bot_of_le_dim le_rfl

end SmoothProjectiveHodgePackage

-- === BÖLÜM 4: Projektif Olmayan Kompakt Kähler Modellerinin Ayrılması ===

/-- Interface packaging a general (not necessarily projective) **compact Kähler manifold**
together with its rational analytic cycle spaces `Cycles p`, even-degree pure rational Hodge
structures `cohomology p`, and cycle class maps `cycleClassMap p`.

Separating `CompactKahlerHodgePackage` from `SmoothProjectiveHodgePackage` reflects the mathematical
fact that the Kähler Hodge Conjecture is **false** for non-projective compact Kähler manifolds
(Zucker 1977, Voisin 2002), whereas the Clay Millennium Hodge Conjecture applies strictly to
smooth **projective** algebraic varieties. -/
structure CompactKahlerHodgePackage where
  /-- Complex dimension `n = dim_ℂ(M)`. -/
  dim : ℕ
  /-- Rational codimension-`p` analytic cycle space on `M`. -/
  CycleSpace : ℕ → Type u
  [cyclesGroup : ∀ p, AddCommGroup (CycleSpace p)]
  [cyclesModule : ∀ p, Module ℚ (CycleSpace p)]
  /-- Even-degree cohomology `H^{2p}(M, ℚ)` with its pure weight-`2p` Hodge structure. -/
  cohomology : (p : ℕ) → PureHodgeStructure (2 * (p : ℤ))
  /-- The `ℚ`-linear cycle class map `cl_p : CycleSpace p →ₗ[ℚ] H^{2p}(M, ℚ)`. -/
  cycleClassMap : (p : ℕ) → CycleSpace p →ₗ[ℚ] (cohomology p).carrier
  /-- Every cycle class is a Hodge class of type `(p, p)`. -/
  cycleClassMap_mem_hodgeClasses :
    ∀ (p : ℕ) (z : CycleSpace p), cycleClassMap p z ∈ (cohomology p).hodgeClasses

attribute [instance] CompactKahlerHodgePackage.cyclesGroup
attribute [instance] CompactKahlerHodgePackage.cyclesModule

namespace CompactKahlerHodgePackage

/-- Subspace of cycle-realized cohomology classes on a compact Kähler package `M`. -/
def algebraicClasses (M : CompactKahlerHodgePackage.{u}) (p : ℕ) :
    Submodule ℚ (M.cohomology p).carrier :=
  LinearMap.range (M.cycleClassMap p)

/-- Every cycle class on `M` lies in `Hdg^p(M)`. -/
theorem algebraicClasses_le_hodgeClasses (M : CompactKahlerHodgePackage.{u}) (p : ℕ) :
    M.algebraicClasses p ≤ (M.cohomology p).hodgeClasses := by
  rintro _ ⟨z, rfl⟩
  exact M.cycleClassMap_mem_hodgeClasses p z

/-- The cycle class map of `M` corestricted to `Hdg^p(M)`. -/
def cycleClassToHodge (M : CompactKahlerHodgePackage.{u}) (p : ℕ) :
    M.CycleSpace p →ₗ[ℚ] (M.cohomology p).hodgeClasses :=
  (M.cycleClassMap p).codRestrict (M.cohomology p).hodgeClasses
    (M.cycleClassMap_mem_hodgeClasses p)

end CompactKahlerHodgePackage

/-- Every `SmoothProjectiveHodgePackage` canonically induces a `CompactKahlerHodgePackage` by
forgetting its projective scheme structure and degree calibration. -/
def SmoothProjectiveHodgePackage.toCompactKahlerHodgePackage
    (X : SmoothProjectiveHodgePackage.{u}) : CompactKahlerHodgePackage.{u} where
  dim := X.dim
  CycleSpace p := RationalCodimCycle X.scheme p
  cohomology := X.cohomology
  cycleClassMap := X.cycleClassMap
  cycleClassMap_mem_hodgeClasses := X.cycleClassMap_mem_hodgeClasses

-- === BÖLÜM 5: Spec ℂ (dim = 0) İçin ℂ-Noktaları, singularHomologyFunctor & degree Somut İnşası ===

/-- The canonical `ℂ`-point `𝟙 SpecComplex : Spec ℂ ⟶ Spec ℂ` of `Spec ℂ` over itself. -/
def specComplexBasePoint : ComplexPoints (𝟙 SpecComplex.{u}) :=
  ⟨𝟙 SpecComplex.{u}, Category.comp_id _⟩

/-- The `ℂ`-points `ComplexPoints (𝟙 SpecComplex)` of `Spec ℂ` over `Spec ℂ` form a `Unique`
type with unique element `specComplexBasePoint = ⟨𝟙 SpecComplex, _⟩`. -/
instance instUniqueComplexPointsSpecComplex :
    Unique (ComplexPoints (𝟙 SpecComplex.{u})) where
  default := specComplexBasePoint.{u}
  uniq x := by
    ext
    calc
      x.val = x.val ≫ 𝟙 SpecComplex.{u} := (Category.comp_id x.val).symm
      _ = 𝟙 SpecComplex.{u} := x.property

/-- The single-point complex analytic space $(\mathrm{Spec}\,\mathbb{C})(\mathbb{C}) =
\mathrm{complexPointsTop}(\mathbb{1}_{\mathrm{Spec}\,\mathbb{C}})$ in `TopCat.{u}`, endowed with
the **canonical** projective analytic topology `canonicalAnalyticTopology (𝟙 SpecComplex.{u})`
induced by the isomorphism `Spec ℂ ≅ ℙ⁰_ℂ` (with no manually chosen `⊥` topology). -/
abbrev pointTop : TopCat.{u} :=
  complexPointsTop (𝟙 SpecComplex.{u})

/-- Coproduct over the single-point space `pointTop.{u}` in `ModuleCat.{u} ℚ` is canonically
isomorphic to the summand object `R`. -/
def pointCoprodIso (R : ModuleCat.{u} ℚ) :
    (∐ fun _ : pointTop.{u} ↦ R) ≅ R where
  hom := Sigma.desc (fun _ ↦ 𝟙 R)
  inv := Sigma.ι (fun _ : pointTop.{u} ↦ R) (default : ComplexPoints (𝟙 SpecComplex.{u}))
  hom_inv_id := by
    ext x
    obtain rfl : x = (default : ComplexPoints (𝟙 SpecComplex.{u})) :=
      Subsingleton.elim x (default : ComplexPoints (𝟙 SpecComplex.{u}))
    simp
  inv_hom_id := by
    simp

/-- Explicit isomorphism $H_0^{\mathrm{sing}}(\{*\}, \mathbb{Q}) \cong \mathbb{Q}$ in
`ModuleCat.{u} ℚ`, derived directly from Mathlib's
`singularHomologyFunctorZeroOfTotallyDisconnectedSpace`. -/
def pointH0Iso : singularHomologyObj.{u} pointTop.{u} 0 ≅ RatCoeffObj.{u} :=
  singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{u} ℚ) RatCoeffObj.{u} pointTop.{u} ≪≫
    pointCoprodIso.{u} RatCoeffObj.{u}

/-- Explicit `ℚ`-linear equivalence `H_0({*}, ℚ) ≃ₗ[ℚ] ℚ`. -/
def pointH0LinearEquiv : (singularHomologyObj.{u} pointTop.{u} 0 : Type u) ≃ₗ[ℚ] ℚ :=
  (pointH0Iso.{u}).toLinearEquiv.trans uliftRatEquiv.{u}

/-- Explicit `ℚ`-linear equivalence `H^0_sing({*}, ℚ) ≃ₗ[ℚ] ℚ`. -/
def pointCohom0LinearEquiv : RationalSingularCohomology pointTop.{u} 0 ≃ₗ[ℚ] ℚ where
  toFun φ := φ (pointH0LinearEquiv.{u}.symm 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := q • pointH0LinearEquiv.{u}.toLinearMap
  left_inv φ := by
    ext x
    have hx : x = (pointH0LinearEquiv.{u} x) • (pointH0LinearEquiv.{u}.symm 1) := by
      apply pointH0LinearEquiv.{u}.injective
      simp
    dsimp
    conv_rhs => rw [hx]
    rw [map_smul, smul_eq_mul, mul_comm]
  right_inv q := by
    simp

instance instFinitePointCohom0 : Module.Finite ℚ (RationalSingularCohomology pointTop.{u} 0) :=
  Module.Finite.equiv pointCohom0LinearEquiv.{u}.symm

/-- For every degree `k ≠ 0`, $H_k^{\mathrm{sing}}(\{*\}, \mathbb{Q}) = 0$ by Mathlib's
`isZero_singularHomologyFunctor_of_totallyDisconnectedSpace`. -/
lemma pointHomology_subsingleton_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (singularHomologyObj.{u} pointTop.{u} k) := by
  have hzero : IsZero (singularHomologyObj.{u} pointTop.{u} k) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) k RatCoeffObj.{u} pointTop.{u} hk
  constructor
  intro a b
  have h0 : (𝟙 (singularHomologyObj.{u} pointTop.{u} k)) = 0 := hzero.eq_of_src _ _
  have ha : (𝟙 (singularHomologyObj.{u} pointTop.{u} k)) a = 0 := by
    rw [h0]
    rfl
  have hb : (𝟙 (singularHomologyObj.{u} pointTop.{u} k)) b = 0 := by
    rw [h0]
    rfl
  exact ha.trans hb.symm

/-- For every degree `k ≠ 0`, $H^k_{\mathrm{sing}}(\{*\}, \mathbb{Q}) = 0$. -/
lemma pointCohom_subsingleton_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (RationalSingularCohomology pointTop.{u} k) := by
  have := pointHomology_subsingleton_of_ne_zero.{u} hk
  constructor
  intro f g
  ext x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

instance instFinitePointEvenCohom (p : ℕ) :
    Module.Finite ℚ (RationalSingularCohomology pointTop.{u} (2 * p)) := by
  rcases p with _ | p
  · change Module.Finite ℚ (RationalSingularCohomology pointTop.{u} 0)
    infer_instance
  · have hk : 2 * (p + 1) ≠ 0 := by omega
    have : Subsingleton (RationalSingularCohomology pointTop.{u} (2 * (p + 1))) :=
      pointCohom_subsingleton_of_ne_zero.{u} hk
    infer_instance

/-- The Hodge decomposition of $(\mathrm{Spec}\,\mathbb{C})(\mathbb{C}) = \{*\}$: concentrated in
degree `p = 0, r = 0` and vanishing in all higher degrees. -/
def pointHodgePiece (p : ℕ) (r : ℤ) :
    Submodule ℂ (Complexification (RationalSingularCohomology pointTop.{u} (2 * p))) :=
  if p = 0 ∧ r = 0 then ⊤ else ⊥

lemma pointHodge_isInternal (p : ℕ) :
    DirectSum.IsInternal (pointHodgePiece.{u} p) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  rcases p with _ | p
  · constructor
    · intro r
      by_cases hr : r = 0
      · subst hr
        have hbot :
            (⨆ (q : ℤ) (_ : q ≠ 0), pointHodgePiece.{u} 0 q) = ⊥ := by
          refine le_antisymm (iSup₂_le fun q hq ↦ ?_) bot_le
          simp [pointHodgePiece, hq]
        rw [hbot]
        exact disjoint_bot_right
      · simp [pointHodgePiece, hr]
    · refine le_antisymm le_top ?_
      exact le_iSup_of_le (0 : ℤ) (by simp [pointHodgePiece])
  · have hk : 2 * (p + 1) ≠ 0 := by omega
    have : Subsingleton (RationalSingularCohomology pointTop.{u} (2 * (p + 1))) :=
      pointCohom_subsingleton_of_ne_zero.{u} hk
    constructor
    · intro r
      simp [pointHodgePiece]
    · refine le_antisymm le_top fun x _ ↦ ?_
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _

lemma pointHodge_symmetry (p : ℕ) (r : ℤ)
    (x : Complexification (RationalSingularCohomology pointTop.{u} (2 * p)))
    (hx : x ∈ pointHodgePiece.{u} p r) :
    complexificationConj (RationalSingularCohomology pointTop.{u} (2 * p)) x ∈
      pointHodgePiece.{u} p (2 * (p : ℤ) - r) := by
  by_cases hpr : p = 0 ∧ r = 0
  · rcases hpr with ⟨rfl, rfl⟩
    simp [pointHodgePiece]
  · simp only [pointHodgePiece, hpr, ↓reduceIte, Submodule.mem_bot] at hx
    subst hx
    simp

/-- The fundamental 0-cycle `1 · [pt] ∈ Z⁰(Spec ℂ)_ℚ`. -/
def specComplexUnitCycle : RationalCodimCycle SpecComplex.{u} 0 := by
  classical
  refine ⟨Function.locallyFinsuppWithin.single (default : SpecComplex.{u}) (1 : ℚ), ?_⟩
  intro x _
  simp only [CharP.cast_eq_zero, WithTop.coe_eq_zero, Order.coheight_eq_zero, Set.mem_ofPred_eq]
  intro y _
  exact le_of_eq (Subsingleton.elim y x)

/-- The fundamental 0-cycle `1 · [pt]` on $\mathrm{Spec}\,\mathbb{C}$ has degree `1` under
Mathlib's `AlgebraicCycle.degree (𝟙 SpecComplex)`. -/
lemma specComplexUnitCycle_degree :
    AlgebraicCycle.degree (𝟙 SpecComplex.{u}) specComplexUnitCycle.{u}.val = 1 := by
  classical
  dsimp [specComplexUnitCycle]
  rw [AlgebraicCycle.degree_single, Scheme.Hom.residueDegree_id, one_smul]

/-- Cycle class map of $\mathrm{Spec}\,\mathbb{C}$ at codimension `p`: at `p = 0` it is induced by
Mathlib's `AlgebraicCycle.degree (𝟙 SpecComplex)` into $H^0_{\mathrm{sing}}(\{*\}, \mathbb{Q})$,
and for `p ≥ 1` it is `0`. -/
def specComplexCycleClassMap (p : ℕ) :
    RationalCodimCycle SpecComplex.{u} p →ₗ[ℚ]
      RationalSingularCohomology pointTop.{u} (2 * p) :=
  match p with
  | 0 => pointCohom0LinearEquiv.{u}.symm.toLinearMap.comp
      (codimDegreeLinearMap (𝟙 SpecComplex.{u}) 0)
  | _ + 1 => 0

/-- Step-by-step cycle hyperplane intersection on `Spec ℂ` (`dim = 0`). -/
def specComplexHyperplaneIntersectStep (p : ℕ) :
    RationalCodimCycle SpecComplex.{u} p →ₗ[ℚ] RationalCodimCycle SpecComplex.{u} (p + 1) :=
  0

/-- **Concrete Geometric Instance (`specComplexHodgePackage`)**:
$\mathrm{Spec}\,\mathbb{C} \cong \mathbb{P}^0_{\mathbb{C}}$ (`dim = 0`) instantiates
`SmoothProjectiveHodgePackage.{u}` with:
- `toSpecC := 𝟙 SpecComplex.{u}` (`SmoothOfRelativeDimension 0`),
- `projEmbedding := specComplexProjEmbedding.{u}` (`Spec ℂ ≅ ℙ⁰_ℂ`), automatically deriving
  `IsProjectiveOverSpecC`, `analyticSpace`, `hyperplaneClass`, `lefschetzStep`, and
  `lefschetzToTop` as canonical `def`s (zero free Lefschetz fields!),
- `cohomology` built directly from Mathlib's `singularHomologyFunctor` on `pointTop.{u}`, and
- `cycleClassMap` calibrated across `p ≤ 0` by Mathlib's
  `AlgebraicCycle.degree (𝟙 SpecComplex.{u})`. -/
def specComplexHodgePackage : SmoothProjectiveHodgePackage.{u} where
  scheme := SpecComplex.{u}
  dim := 0
  toSpecC := 𝟙 SpecComplex.{u}
  projEmbedding := specComplexProjEmbedding.{u}
  hodgePiece := pointHodgePiece.{u}
  hodge_isInternal := pointHodge_isInternal.{u}
  hodge_symmetry := pointHodge_symmetry.{u}
  cycleClassMap := specComplexCycleClassMap.{u}
  cycleClassMap_mem_hodgeClasses' p z := by
    rcases p with _ | p
    · simp [pointHodgePiece]
    · simp [specComplexCycleClassMap]
  hyperplaneIntersectStep := specComplexHyperplaneIntersectStep.{u}
  lefschetzStep_mem_hodgeClasses' p α _ := by
    have : Subsingleton (RationalSingularCohomology pointTop.{u} (2 * (p + 1))) :=
      pointCohom_subsingleton_of_ne_zero.{u} (by omega)
    have h0 : specComplexProjEmbedding.{u}.canonicalLefschetzStep p α = 0 := Subsingleton.elim _ _
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  cycleClassMap_hyperplaneIntersectStep p _ := by
    have : Subsingleton (RationalSingularCohomology pointTop.{u} (2 * (p + 1))) :=
      pointCohom_subsingleton_of_ne_zero.{u} (by omega)
    exact Subsingleton.elim _ _
  traceTop := pointCohom0LinearEquiv.{u}.toLinearMap
  traceTop_cycleClassMap z := by
    change pointCohom0LinearEquiv.{u}
      (pointCohom0LinearEquiv.{u}.symm (AlgebraicCycle.degree (𝟙 SpecComplex.{u}) z.val)) =
      AlgebraicCycle.degree (𝟙 SpecComplex.{u}) z.val
    exact pointCohom0LinearEquiv.{u}.apply_symm_apply _
  exists_fundamental_hyperplaneDegree_ne_zero :=
    ⟨specComplexUnitCycle.{u}, by
      rw [hyperplaneIntersectToTopOf_dim, LinearMap.id_apply]
      change AlgebraicCycle.degree (𝟙 SpecComplex.{u}) specComplexUnitCycle.{u}.val ≠ 0
      rw [specComplexUnitCycle_degree]
      exact one_ne_zero⟩

/-- On `specComplexHodgePackage`, the degree-0 cycle class map is provably non-zero. -/
theorem specComplex_cycleClassMap_zero_ne_zero :
    specComplexHodgePackage.{u}.cycleClassMap 0 ≠ 0 :=
  specComplexHodgePackage.{u}.cycleClassMap_dim_ne_zero

-- === BÖLÜM 6: Çeşitler Arası Uyumlu Hodge ve Döngü Dönüşümleri ===

/-- A compatible morphism (or correspondence) between two `SmoothProjectiveHodgePackage`s
at codimension `p`, relating algebraic cycles and singular cohomology via a Hodge morphism. -/
structure CompatibleHodgeMap (X Y : SmoothProjectiveHodgePackage.{u}) (p : ℕ) where
  /-- Pushforward/pullback on rational codimension-`p` algebraic cycles. -/
  onCycles : RationalCodimCycle X.scheme p →ₗ[ℚ] RationalCodimCycle Y.scheme p
  /-- Induced morphism of pure weight-`2p` Hodge structures on singular cohomology. -/
  onCohomology : HodgeMorphism (X.cohomology p) (Y.cohomology p)
  /-- Compatibility with the cycle class maps: `cl_Y ∘ onCycles = onCohomology ∘ cl_X`. -/
  comm :
    ∀ z : RationalCodimCycle X.scheme p,
      Y.cycleClassMap p (onCycles z) = onCohomology.toLinearMap (X.cycleClassMap p z)

end HodgeConjecture.Cycles
