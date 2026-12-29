/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cycles.AlgebraicCycles
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complex Projective Space `ℙ^N_ℂ`, Genuine Projectivity, and Canonical Analytification

This module resolves two foundational interface gaps for the Clay Millennium **Hodge Conjecture**
formalization:

1. **Genuine Projectivity over `Spec ℂ` (`ProjSpaceComplex`, `ProjectiveEmbedding`,
   `IsProjectiveOverSpecC`)**:
   - Constructs the complex projective space scheme
     `ProjSpaceComplex.{u} N := Proj (ℂ[X₀, ..., X_N])` with its structural morphism
     `projSpaceToSpecC.{u} N : ProjSpaceComplex.{u} N ⟶ SpecComplex.{u}` using Mathlib4's
     `AlgebraicGeometry.Proj` and `MvPolynomial.homogeneousSubmodule`.
   - Proves `IsProper (projSpaceToSpecC.{u} N)` via Mathlib4's `Proj.instIsProperToSpecZero`.
   - Defines `ProjectiveEmbedding toSpecC` (a scheme `IsClosedImmersion` into `ProjSpaceComplex N`
     over `Spec ℂ`) and the `Prop` typeclass `IsProjectiveOverSpecC toSpecC`, automatically
     deriving `IsProper toSpecC` and `CompactSpace X` while excluding non-projective smooth proper
     varieties (Hironaka threefolds) and non-projective compact Kähler manifolds.
   - Proves `IsIso (projSpaceToSpecC.{u} 0)` (`ℙ⁰_ℂ ≅ Spec ℂ`), yielding the canonical closed
     immersion `specComplexProjEmbedding : ProjectiveEmbedding (𝟙 SpecComplex.{u})`.
2. **Canonical Complex Analytic Topology on `ComplexPoints` (Closing the Discrete Topology Trap)**:
   - Establishes the canonical bijection
     `projComplexPointsEquiv N : ComplexPoints (projSpaceToSpecC.{u} N) ≃ ℙ ℂ (Fin (N + 1) → ℂ)`
     into Mathlib's `Projectivization ℂ (Fin (N + 1) → ℂ)` endowed with its quotient Euclidean
     topology (`Mathlib.Topology.Algebra.Projectivization`).
   - Proves `CompactSpace`, `T2Space`, `PathConnectedSpace`, `ConnectedSpace`, and (for `N ≥ 1`)
     `¬ DiscreteTopology` on `ℙ ℂ (Fin (N + 1) → ℂ)`.
   - Defines `ProjectiveEmbedding.analyticTopology` as the induced Euclidean subspace topology on
     `ComplexPoints toSpecC`, proves that `ComplexPoints.toSchemePoint` is automatically continuous
     to the Zariski topology, proves that `e.analyticEmbedding` is a `Topology.IsClosedEmbedding`
     (so `X(ℂ)` is automatically compact and Hausdorff), and proves **functorial continuity** of
     every `Spec ℂ`-morphism `f : X ⟶ Y` between projective schemes.
   - Deduces **independence of the projective embedding**
     (`e₁.analyticTopology = e₂.analyticTopology`), yielding the canonical, choice-independent
     `canonicalAnalyticTopology` instance on `ComplexPoints toSpecC` whenever
     `[IsProjectiveOverSpecC toSpecC]`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cycles

open CategoryTheory Limits AlgebraicGeometry Topology
open scoped LinearAlgebra.Projectivization

universe u

-- === SECTION 1: Complex Base Scheme Spec ℂ and ℂ-Points X(ℂ) ===

/-- The base scheme `Spec ℂ` in universe `u` (via `ULift.{u} ℂ`). -/
abbrev SpecComplex : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

instance instUniqueSpecComplex : Unique SpecComplex.{u} :=
  inferInstanceAs (Unique (Spec (CommRingCat.of (ULift.{u} ℂ))))

instance instSmoothZeroIdSpecComplex : SmoothOfRelativeDimension 0 (𝟙 SpecComplex.{u}) :=
  inferInstance

instance instIsProperIdSpecComplex : IsProper (𝟙 SpecComplex.{u}) :=
  inferInstance

instance instCompactSpaceSpecComplex : CompactSpace SpecComplex.{u} :=
  inferInstance

/-- Every scheme `X` that is proper over `Spec ℂ` (`[IsProper toSpecC]`) has a compact underlying
Zariski topological space (`CompactSpace X`), derived automatically from Mathlib's
`QuasiCompact.compactSpace_of_compactSpace`. -/
lemma compactSpace_of_isProperToSpecC {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    [IsProper toSpecC] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace toSpecC

/-- The type of `ℂ`-points `X(ℂ) = Hom_{Spec ℂ}(Spec ℂ, X)` of a scheme `X` over `SpecComplex.{u}`
(`Spec ℂ`), defined as scheme morphisms `x : SpecComplex.{u} ⟶ X` that are sections of the
structural morphism `toSpecC` (`x ≫ toSpecC = 𝟙 SpecComplex.{u}`). -/
def ComplexPoints {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u}) : Type u :=
  { x : SpecComplex.{u} ⟶ X // x ≫ toSpecC = 𝟙 SpecComplex.{u} }

@[ext]
lemma ComplexPoints.ext {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    {x y : ComplexPoints toSpecC} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- Underlying point in the Zariski topological space of `X` determined by a `ℂ`-point
`x : Spec ℂ ⟶ X` (evaluating `x.val.base` at the unique point of `Spec ℂ`). -/
def ComplexPoints.toSchemePoint {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) : X :=
  x.val.base (default : SpecComplex.{u})

@[simp]
lemma ComplexPoints.toSpecC_toSchemePoint {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) :
    toSpecC.base x.toSchemePoint = (default : SpecComplex.{u}) :=
  Subsingleton.elim _ _

/-- Functorial action `f(ℂ) : X(ℂ) → Y(ℂ)` on `ℂ`-points induced by a morphism `f : X ⟶ Y` of
schemes over `Spec ℂ` (`f ≫ toSpecY = toSpecX`). -/
def ComplexPoints.map {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (x : ComplexPoints toSpecX) : ComplexPoints toSpecY :=
  ⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩

@[simp]
lemma ComplexPoints.toSchemePoint_map {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (x : ComplexPoints toSpecX) :
    (ComplexPoints.map f hf x).toSchemePoint = f.base x.toSchemePoint :=
  rfl

@[simp]
lemma ComplexPoints.map_id {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    (x : ComplexPoints toSpecX) :
    ComplexPoints.map (𝟙 X) (Category.id_comp toSpecX) x = x := by
  ext
  exact Category.comp_id x.val

@[simp]
lemma ComplexPoints.map_comp {X Y Z : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ toSpecY = toSpecX) (hg : g ≫ toSpecZ = toSpecY)
    (x : ComplexPoints toSpecX) :
    ComplexPoints.map (f ≫ g) (by rw [Category.assoc, hg, hf]) x =
      ComplexPoints.map g hg (ComplexPoints.map f hf x) := by
  ext
  exact Category.assoc x.val f g

/-- Any monomorphism of `Spec ℂ`-schemes (in particular, any `IsClosedImmersion`) induces an
injective map on `ℂ`-points. -/
lemma ComplexPoints.map_injective_of_mono {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) [Mono f] :
    Function.Injective (ComplexPoints.map f hf) := by
  intro x y hxy
  ext
  exact (cancel_mono f).mp (congrArg Subtype.val hxy)

/-- The fiber product `X ×_{Spec ℂ} Y` of two schemes over `Spec ℂ`. -/
abbrev fiberProdSpecComplex {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) : Scheme.{u} :=
  pullback toSpecX toSpecY

/-- The structural morphism `X ×_{Spec ℂ} Y ⟶ Spec ℂ` of a fiber product over `Spec ℂ`. -/
abbrev fiberProdToSpecC {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    fiberProdSpecComplex toSpecX toSpecY ⟶ SpecComplex.{u} :=
  pullback.fst toSpecX toSpecY ≫ toSpecX

/-- The `ℂ`-points of a fiber product `X ×_{Spec ℂ} Y` over `Spec ℂ` are canonically in bijection
with the product of `ℂ`-points `X(ℂ) × Y(ℂ)`: `(X ×_{Spec ℂ} Y)(ℂ) ≃ X(ℂ) × Y(ℂ)`. -/
def complexPointsFiberProdEquiv {X Y : Scheme.{u}}
    (toSpecX : X ⟶ SpecComplex.{u}) (toSpecY : Y ⟶ SpecComplex.{u}) :
    ComplexPoints (fiberProdToSpecC toSpecX toSpecY) ≃
      ComplexPoints toSpecX × ComplexPoints toSpecY where
  toFun z :=
    (ComplexPoints.map (pullback.fst toSpecX toSpecY) rfl z,
     ComplexPoints.map (pullback.snd toSpecX toSpecY) pullback.condition.symm z)
  invFun xy :=
    ⟨pullback.lift xy.1.val xy.2.val (xy.1.property.trans xy.2.property.symm), by
      rw [← Category.assoc, pullback.lift_fst, xy.1.property]⟩
  left_inv z := by
    ext <;> simp [ComplexPoints.map]
  right_inv xy := by
    rcases xy with ⟨x, y⟩
    ext <;> simp [ComplexPoints.map]

/-- Every `ℂ`-point `x : Spec ℂ ⟶ X` (`x ≫ toSpecC = 𝟙 (Spec ℂ)`) has residue field degree `1`
over `Spec ℂ` at its underlying scheme point `x.toSchemePoint : X`. -/
theorem ComplexPoints.residueDegree_toSchemePoint {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (x : ComplexPoints toSpecC) :
    toSpecC.residueDegree x.toSchemePoint = 1 := by
  let pt : SpecComplex.{u} := default
  let K := SpecComplex.{u}.residueField (toSpecC x.toSchemePoint)
  let L := X.residueField x.toSchemePoint
  let M := SpecComplex.{u}.residueField pt
  let φ : K →+* L := (toSpecC.residueFieldMap x.toSchemePoint).hom
  let ψ : L →+* M := (x.val.residueFieldMap pt).hom
  have hcomp :
      toSpecC.residueFieldMap x.toSchemePoint ≫ x.val.residueFieldMap pt =
        (SpecComplex.{u}.residueFieldCongr
          (by change (x.val ≫ toSpecC) pt = (𝟙 SpecComplex.{u}) pt; rw [x.property])).hom := by
    have h1 := (Scheme.residueFieldMap_comp x.val toSpecC pt).symm
    have h2 := Scheme.Hom.residueFieldMap_congr x.property pt
    simp only [Scheme.residueFieldMap_id] at h2
    exact h1.trans h2
  let eKM : K ≃+* M :=
    (SpecComplex.{u}.residueFieldCongr
      (by
        change (x.val ≫ toSpecC) pt = (𝟙 SpecComplex.{u}) pt
        rw [x.property])).commRingCatIsoToRingEquiv
  have hψφ : ∀ a : K, ψ (φ a) = eKM a := by
    intro a
    exact congrArg (fun f ↦ f.hom a) hcomp
  have hφ_surj : Function.Surjective φ := by
    intro l
    refine ⟨eKM.symm (ψ l), ?_⟩
    apply ψ.injective
    rw [hψφ, eKM.apply_symm_apply]
  let eKL : K ≃+* L := RingEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  dsimp [Scheme.Hom.residueDegree]
  let : Algebra K L := φ.toAlgebra
  let eLin : K ≃ₗ[K] L :=
    { eKL with
      map_smul' := fun k a ↦ by
        change eKL (k * a) = φ k * eKL a
        rw [eKL.map_mul]
        rfl }
  rw [← eLin.finrank_eq]
  exact Module.finrank_self K

/-- The 0-cycle `q · [x.toSchemePoint]` on `X` associated to a `ℂ`-point
`x : ComplexPoints toSpecC` and rational coefficient `q : ℚ`. -/
def ComplexPoints.pointCycle {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (x : ComplexPoints toSpecC) (q : ℚ) : AlgebraicCycle X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single x.toSchemePoint q

/-- **Bridge Between `ComplexPoints` and `AlgebraicCycle.degree`**:
For every `ℂ`-point `x : ComplexPoints toSpecC` on a compact scheme `X` over `Spec ℂ`, the
Mathlib degree `AlgebraicCycle.degree toSpecC` of `q · [x.toSchemePoint]` is `q`. -/
@[simp]
theorem ComplexPoints.degree_pointCycle {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [CompactSpace X] (x : ComplexPoints toSpecC) (q : ℚ) :
    AlgebraicCycle.degree toSpecC (x.pointCycle q) = q := by
  classical
  dsimp [ComplexPoints.pointCycle]
  rw [AlgebraicCycle.degree_single, x.residueDegree_toSchemePoint, one_smul]

/-- The complex analytic topological space `X(ℂ)` in `TopCat.{u}`, derived directly from the
scheme's `ℂ`-points `ComplexPoints toSpecC` endowed with a `TopologicalSpace` instance. -/
abbrev complexPointsTop {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    [TopologicalSpace (ComplexPoints toSpecC)] : TopCat.{u} :=
  TopCat.of (ComplexPoints toSpecC)

/-- Functorial morphism `X(ℂ) ⟶ Y(ℂ)` in `TopCat.{u}` induced by a `Spec ℂ`-morphism `f : X ⟶ Y`
whose action on `ℂ`-points is continuous with respect to the chosen topologies. -/
def complexPointsTopMap {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [TopologicalSpace (ComplexPoints toSpecX)] [TopologicalSpace (ComplexPoints toSpecY)]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX)
    (hcont : Continuous (ComplexPoints.map f hf)) :
    complexPointsTop toSpecX ⟶ complexPointsTop toSpecY :=
  TopCat.ofHom ⟨ComplexPoints.map f hf, hcont⟩

@[simp]
lemma complexPointsTopMap_id {X : Scheme.{u}} (toSpecX : X ⟶ SpecComplex.{u})
    [TopologicalSpace (ComplexPoints toSpecX)] :
    complexPointsTopMap (𝟙 X) (Category.id_comp toSpecX)
      (by
        have hEq : ComplexPoints.map (𝟙 X) (Category.id_comp toSpecX) = id := by
          funext x
          exact ComplexPoints.map_id toSpecX x
        rw [hEq]
        exact continuous_id) =
      𝟙 (complexPointsTop toSpecX) := by
  ext x
  exact congrArg Subtype.val (ComplexPoints.map_id toSpecX x)

@[simp]
lemma complexPointsTopMap_comp {X Y Z : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}}
    [TopologicalSpace (ComplexPoints toSpecX)]
    [TopologicalSpace (ComplexPoints toSpecY)]
    [TopologicalSpace (ComplexPoints toSpecZ)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ toSpecY = toSpecX) (hg : g ≫ toSpecZ = toSpecY)
    (hcf : Continuous (ComplexPoints.map f hf))
    (hcg : Continuous (ComplexPoints.map g hg)) :
    complexPointsTopMap (f ≫ g) (by rw [Category.assoc, hg, hf])
      (by
        have hEq : ComplexPoints.map (f ≫ g) (by rw [Category.assoc, hg, hf]) =
            ComplexPoints.map g hg ∘ ComplexPoints.map f hf := by
          funext x
          exact ComplexPoints.map_comp f g hf hg x
        rw [hEq]
        exact hcg.comp hcf) =
      complexPointsTopMap f hf hcf ≫ complexPointsTopMap g hg hcg := by
  ext x
  exact congrArg Subtype.val (ComplexPoints.map_comp f g hf hg x)

-- === SECTION 2: Complex Projective Space ℙ^N_ℂ = Proj(ℂ[X₀,...,X_N]) and True Projectivity ===

/-- The graded homogeneous coordinate ring `ℂ[X₀, ..., X_N]` in universe `u`. -/
abbrev ProjRing (N : ℕ) : Type u :=
  MvPolynomial (Fin (N + 1)) (ULift.{u} ℂ)

/-- The standard degree grading on `ℂ[X₀, ..., X_N]`. -/
abbrev projGrading (N : ℕ) : ℕ → Submodule (ULift.{u} ℂ) (ProjRing.{u} N) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℂ)

attribute [local instance] MvPolynomial.gradedAlgebra

lemma mem_projGrading_X (N : ℕ) (i : Fin (N + 1)) :
    (MvPolynomial.X i : ProjRing.{u} N) ∈ projGrading.{u} N 1 :=
  MvPolynomial.isHomogeneous_X (ULift.{u} ℂ) i

lemma mem_projGrading_C (N : ℕ) (c : ULift.{u} ℂ) :
    (MvPolynomial.C c : ProjRing.{u} N) ∈ projGrading.{u} N 0 :=
  MvPolynomial.isHomogeneous_C (Fin (N + 1)) c

/-- The degree-`0` part of `ℂ[X₀, ..., X_N]` is canonically isomorphic to `ULift.{u} ℂ`. -/
def degZeroRingEquiv (N : ℕ) : ULift.{u} ℂ ≃+* projGrading.{u} N 0 where
  toFun c := ⟨MvPolynomial.C c, mem_projGrading_C N c⟩
  invFun p := MvPolynomial.constantCoeff p.val
  left_inv c := by simp
  right_inv p := by
    ext1
    have htd : p.val.totalDegree = 0 := Nat.eq_zero_of_le_zero p.property.totalDegree_le
    have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p.val)).mp htd
    change MvPolynomial.C (MvPolynomial.constantCoeff p.val) = p.val
    rw [MvPolynomial.constantCoeff_eq]
    exact hC.symm
  map_mul' _ _ := by
    ext1
    exact MvPolynomial.C_mul
  map_add' _ _ := by
    ext1
    exact MvPolynomial.C_add

/-- Categorical ring isomorphism `ULift.{u} ℂ ≅ (ℂ[X₀, ..., X_N])₀` in `CommRingCat.{u}`. -/
def degZeroIsoComplex (N : ℕ) :
    CommRingCat.of (ULift.{u} ℂ) ≅ CommRingCat.of (projGrading.{u} N 0) :=
  (degZeroRingEquiv.{u} N).toCommRingCatIso

/-- The complex projective space scheme `ℙ^N_ℂ := Proj(ℂ[X₀, ..., X_N])` in `Scheme.{u}`. -/
abbrev ProjSpaceComplex (N : ℕ) : Scheme.{u} :=
  AlgebraicGeometry.Proj (projGrading.{u} N)

/-- The structural morphism `ℙ^N_ℂ ⟶ Spec ℂ`, obtained by composing `Proj.toSpecZero` with the
canonical isomorphism `Spec((ℂ[X₀, ..., X_N])₀) ≅ Spec ℂ`. -/
def projSpaceToSpecC (N : ℕ) : ProjSpaceComplex.{u} N ⟶ SpecComplex.{u} :=
  Proj.toSpecZero (projGrading.{u} N) ≫ Spec.map (degZeroIsoComplex.{u} N).hom

/-- `ℂ[X₀, ..., X_N]` is generated as an algebra over its degree-0 piece by `X₀, ..., X_N`. -/
lemma adjoin_X_eq_top (N : ℕ) :
    Algebra.adjoin (projGrading.{u} N 0)
      (Set.range (MvPolynomial.X : Fin (N + 1) → ProjRing.{u} N)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C a, mem_projGrading_C N a⟩ : projGrading.{u} N 0)
  | add p q hp hq =>
    exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- `ℂ[X₀, ..., X_N]` is of finite type over its degree-0 subring. -/
instance instFiniteTypeProjRing (N : ℕ) :
    Algebra.FiniteType (projGrading.{u} N 0) (ProjRing.{u} N) := by
  constructor
  refine ⟨Finset.univ.image MvPolynomial.X, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact adjoin_X_eq_top.{u} N

/-- Complex projective space `ℙ^N_ℂ` is **proper** over `Spec ℂ`, derived directly from Mathlib's
`Proj.instIsProperToSpecZero`. -/
instance instIsProperProjSpaceToSpecC (N : ℕ) : IsProper (projSpaceToSpecC.{u} N) := by
  dsimp [projSpaceToSpecC]
  have : IsProper (Proj.toSpecZero (projGrading.{u} N)) := inferInstance
  have : IsProper (Spec.map (degZeroIsoComplex.{u} N).hom) := inferInstance
  infer_instance

/-- **Genuine Projective Embedding over `Spec ℂ`**: a closed immersion
`X ↪ ℙ^N_ℂ = Proj(ℂ[X₀, ..., X_N])` commuting with the structural morphisms to `Spec ℂ`. -/
structure ProjectiveEmbedding {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u}) where
  /-- Ambient projective space dimension `N`. -/
  ambientDim : ℕ
  /-- The closed immersion `X ↪ ℙ^N_ℂ`. -/
  hom : X ⟶ ProjSpaceComplex.{u} ambientDim
  /-- Scheme-theoretic closed immersion property (`AlgebraicGeometry.IsClosedImmersion`). -/
  [isClosedImmersion : IsClosedImmersion hom]
  /-- Commutativity over `Spec ℂ`: `hom ≫ projSpaceToSpecC ambientDim = toSpecC`. -/
  comm : hom ≫ projSpaceToSpecC.{u} ambientDim = toSpecC

attribute [instance] ProjectiveEmbedding.isClosedImmersion

/-- Every `Spec ℂ`-scheme admitting a projective embedding `X ↪ ℙ^N_ℂ` is automatically **proper**
over `Spec ℂ` (since closed immersions are finite hence proper, and `ℙ^N_ℂ ⟶ Spec ℂ` is proper). -/
theorem ProjectiveEmbedding.isProper {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (e : ProjectiveEmbedding toSpecC) : IsProper toSpecC := by
  rw [← e.comm]
  infer_instance

/-- **Genuine Projectivity over `Spec ℂ` (`IsProjectiveOverSpecC`)**:
A scheme `X ⟶ Spec ℂ` is projective if it admits a closed immersion `X ↪ ℙ^N_ℂ` over `Spec ℂ` for
some `N : ℕ`. Unlike mere properness (`IsProper`), this excludes non-projective smooth proper
varieties (Hironaka threefolds) as well as non-projective compact Kähler manifolds. -/
class IsProjectiveOverSpecC {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u}) : Prop where
  /-- Existence of a closed immersion into some complex projective space `ℙ^N_ℂ`. -/
  exists_closedImmersion : Nonempty (ProjectiveEmbedding toSpecC)

/-- Every projective scheme over `Spec ℂ` is automatically proper over `Spec ℂ`. -/
instance (priority := 900) isProper_of_isProjectiveOverSpecC {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [h : IsProjectiveOverSpecC toSpecC] :
    IsProper toSpecC :=
  h.exists_closedImmersion.elim ProjectiveEmbedding.isProper

/-- The identity embedding of `ℙ^N_ℂ` into itself. -/
def projSpaceProjEmbedding (N : ℕ) : ProjectiveEmbedding (projSpaceToSpecC.{u} N) where
  ambientDim := N
  hom := 𝟙 (ProjSpaceComplex.{u} N)
  comm := Category.id_comp _

instance instIsProjectiveProjSpace (N : ℕ) : IsProjectiveOverSpecC (projSpaceToSpecC.{u} N) :=
  ⟨⟨projSpaceProjEmbedding.{u} N⟩⟩

/-- In `Proj(ℂ[X₀])` (`N = 0`), the single basic open `D₊(X₀)` covers all of `ℙ⁰_ℂ`. -/
lemma basicOpen_X_zero_eq_top :
    Proj.basicOpen (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1)) = ⊤ := by
  have hsup : ⨆ i : Fin 1, Proj.basicOpen (projGrading.{u} 0) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} 0) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X 0 i⟩) (adjoin_X_eq_top.{u} 0)
  rw [← hsup]
  refine le_antisymm
    (le_iSup (fun i : Fin 1 ↦ Proj.basicOpen (projGrading.{u} 0) (MvPolynomial.X i)) (0 : Fin 1))
    (iSup_le fun i ↦ ?_)
  rw [Fin.eq_zero i]

lemma val_fromZeroRingHom {N : ℕ} (f : ProjRing.{u} N) (c : projGrading.{u} N 0) :
    (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) (.powers f) c).val =
      Localization.mk c.val 1 :=
  rfl

/-- On `ℙ⁰_ℂ = Proj(ℂ[X₀])`, `fromZeroRingHom : (ℂ[X₀])₀ →+* (ℂ[X₀]_{X₀})₀` is bijective. -/
lemma bijective_fromZeroRingHom_zero :
    Function.Bijective
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} 0)
        (.powers (MvPolynomial.X (0 : Fin 1)))) := by
  constructor
  · intro a b hab
    apply_fun HomogeneousLocalization.val at hab
    rw [val_fromZeroRingHom, val_fromZeroRingHom, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hab
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := hab
    simp only [OneMemClass.coe_one, one_mul] at hc
    have hXk : (MvPolynomial.X (0 : Fin 1) : ProjRing.{u} 0) ^ k ≠ 0 :=
      pow_ne_zero k (MvPolynomial.X_ne_zero (0 : Fin 1))
    exact Subtype.ext (mul_left_cancel₀ hXk hc)
  · intro y
    obtain ⟨n, a, ha, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (projGrading.{u} 0)
        (mem_projGrading_X 0 (0 : Fin 1)) y
    have hcoeff : a = MvPolynomial.C (a.coeff (Finsupp.single 0 n)) *
        (MvPolynomial.X (0 : Fin 1)) ^ n := by
      ext d
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hd
      · subst hd
        simp
      · by_contra hne
        have hne' : a.coeff d ≠ 0 := fun h0 ↦ hne (by simp [h0])
        have hdeg : n = ∑ i ∈ d.support, d i := by
          have h := (show a.IsHomogeneous n by simpa using ha).degree_eq_sum_deg_support
            (MvPolynomial.mem_support_iff.mpr hne')
          exact h
        apply hd
        refine Finsupp.ext fun i ↦ ?_
        rw [Fin.eq_zero i, Finsupp.single_eq_same]
        by_cases h0 : (0 : Fin 1) ∈ d.support
        · have hsupp : d.support = {0} := by
            ext j
            rw [Finset.mem_singleton, Fin.eq_zero j]
            exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
          rw [hsupp, Finset.sum_singleton] at hdeg
          exact hdeg
        · have hd0 : d 0 = 0 := Finsupp.notMem_support_iff.mp h0
          have hsupp : d.support = ∅ := by
            ext j
            rw [Fin.eq_zero j]
            exact ⟨fun h ↦ (h0 h).elim, fun h ↦ (Finset.notMem_empty _ h).elim⟩
          rw [hsupp, Finset.sum_empty] at hdeg
          rw [hd0, hdeg]
    refine ⟨⟨MvPolynomial.C (a.coeff (Finsupp.single 0 n)),
      mem_projGrading_C 0 _⟩, ?_⟩
    ext
    rw [val_fromZeroRingHom, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [mul_comm]
    exact hcoeff.symm

/-- `ℙ⁰_ℂ ≅ Spec ℂ`: the structural morphism `projSpaceToSpecC.{u} 0` is an isomorphism. -/
instance instIsIsoProjSpaceToSpecCZero : IsIso (projSpaceToSpecC.{u} 0) := by
  have : IsIso (Proj.awayι (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))
      (mem_projGrading_X 0 0) Nat.zero_lt_one) := by
    rw [Proj.awayι]
    have : IsIso (Proj.basicOpen (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))).ι := by
      let e := Scheme.isoOfEq (ProjSpaceComplex.{u} 0) basicOpen_X_zero_eq_top.{u}
      have hfac : (Proj.basicOpen (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))).ι =
          e.hom ≫ (Scheme.topIso (ProjSpaceComplex.{u} 0)).hom := by
        simp [e, Scheme.topIso]
      rw [hfac]
      infer_instance
    infer_instance
  let eRing : projGrading.{u} 0 0 ≃+*
      HomogeneousLocalization.Away (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1)) :=
    RingEquiv.ofBijective _ bijective_fromZeroRingHom_zero.{u}
  have : IsIso (CommRingCat.ofHom
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} 0)
        (.powers (MvPolynomial.X (0 : Fin 1))))) :=
    inferInstanceAs (IsIso eRing.toCommRingCatIso.hom)
  have hcomp :
      Proj.awayι (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))
          (mem_projGrading_X 0 0) Nat.zero_lt_one ≫
        Proj.toSpecZero (projGrading.{u} 0) =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} 0)
          (.powers (MvPolynomial.X (0 : Fin 1))))) :=
    Proj.awayι_toSpecZero _ _ _ _
  have : IsIso (Proj.toSpecZero (projGrading.{u} 0)) := by
    have : IsIso (Proj.awayι (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))
        (mem_projGrading_X 0 0) Nat.zero_lt_one ≫
        Proj.toSpecZero (projGrading.{u} 0)) := by
      rw [hcomp]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (Proj.awayι (projGrading.{u} 0) (MvPolynomial.X (0 : Fin 1))
        (mem_projGrading_X 0 0) Nat.zero_lt_one)
      (Proj.toSpecZero (projGrading.{u} 0))
  dsimp [projSpaceToSpecC]
  infer_instance

/-- **Concrete Projective Embedding of `Spec ℂ`**: `Spec ℂ ≅ ℙ⁰_ℂ` via the inverse of
`projSpaceToSpecC.{u} 0`, which is an isomorphism and hence a closed immersion. -/
def specComplexProjEmbedding : ProjectiveEmbedding (𝟙 SpecComplex.{u}) where
  ambientDim := 0
  hom := inv (projSpaceToSpecC.{u} 0)
  comm := IsIso.inv_hom_id (projSpaceToSpecC.{u} 0)

instance instIsProjectiveSpecComplex : IsProjectiveOverSpecC (𝟙 SpecComplex.{u}) :=
  ⟨⟨specComplexProjEmbedding.{u}⟩⟩

-- === SECTION 3: Classical ℂℙ^N Topological Properties (Compact, Hausdorff, Connected, Non-Discrete) ===

/-- Complex projective `N`-space `ℂℙ^N = Projectivization ℂ (Fin (N + 1) → ℂ)` equipped with
Mathlib's quotient Euclidean topology. -/
abbrev ComplexProjectiveSpace (N : ℕ) : Type :=
  ℙ ℂ (Fin (N + 1) → ℂ)

/-- Squared Euclidean norm `∑ i, |v i|²` on `Fin (N + 1) → ℂ`. -/
def euclideanNormSq {N : ℕ} (v : Fin (N + 1) → ℂ) : ℝ :=
  ∑ i : Fin (N + 1), Complex.normSq (v i)

lemma euclideanNormSq_nonneg {N : ℕ} (v : Fin (N + 1) → ℂ) : 0 ≤ euclideanNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

lemma euclideanNormSq_pos {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    0 < euclideanNormSq v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (v j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

lemma euclideanNormSq_smul {N : ℕ} (t : ℂ) (v : Fin (N + 1) → ℂ) :
    euclideanNormSq (t • v) = Complex.normSq t * euclideanNormSq v := by
  simp [euclideanNormSq, Finset.mul_sum, Complex.normSq_mul]

lemma continuous_euclideanNormSq (N : ℕ) :
    Continuous (euclideanNormSq (N := N)) := by
  unfold euclideanNormSq
  fun_prop

/-- Chordal (Fubini–Study sine-squared) distance from a fixed point `[u]` on `ℂℙ^N`:
`d²([u], [v]) = (∑ i j, |uᵢ vⱼ - uⱼ vᵢ|²) / ((∑ |uᵢ|²)(∑ |vⱼ|²))`. -/
def cpnChordalDistSq {N : ℕ} (u : Fin (N + 1) → ℂ) :
    ComplexProjectiveSpace N → ℝ :=
  Projectivization.lift
    (fun v ↦
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), Complex.normSq (u i * v.val j - u j * v.val i)) /
        (euclideanNormSq u * euclideanNormSq v.val))
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := by
        intro h0
        apply a.property
        rw [ht, h0, zero_smul]
      have hnt : Complex.normSq t ≠ 0 := (Complex.normSq_pos.mpr ht0).ne'
      have hnum :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            Complex.normSq (u i * a.val j - u j * a.val i)) =
          Complex.normSq t *
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              Complex.normSq (u i * b.val j - u j * b.val i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have ha : a.val = t • b.val := ht
        rw [ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hfac : u i * (t * b.val j) - u j * (t * b.val i) =
            t * (u i * b.val j - u j * b.val i) := by ring
        rw [hfac, Complex.normSq_mul]
      have hden : euclideanNormSq u * euclideanNormSq a.val =
          Complex.normSq t * (euclideanNormSq u * euclideanNormSq b.val) := by
        have ha : a.val = t • b.val := ht
        rw [ha, euclideanNormSq_smul]
        ring
      rw [hnum, hden, mul_div_mul_left _ _ hnt])

lemma continuous_cpnChordalDistSq {N : ℕ} (u : Fin (N + 1) → ℂ) (hu : u ≠ 0) :
    Continuous (cpnChordalDistSq u) := by
  rw [Projectivization.continuous_iff]
  have hden_ne : ∀ v : { w : Fin (N + 1) → ℂ // w ≠ 0 },
      euclideanNormSq u * euclideanNormSq v.val ≠ 0 := fun v ↦
    mul_ne_zero (euclideanNormSq_pos hu).ne' (euclideanNormSq_pos v.property).ne'
  refine Continuous.div ?_ ?_ hden_ne
  · have hnum : Continuous (fun w : Fin (N + 1) → ℂ ↦
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          Complex.normSq (u i * w j - u j * w i)) := by
      fun_prop
    exact hnum.comp continuous_subtypeVal
  · exact continuous_const.mul ((continuous_euclideanNormSq N).comp continuous_subtypeVal)

lemma cpnChordalDistSq_self {N : ℕ} (u : Fin (N + 1) → ℂ) (hu : u ≠ 0) :
    cpnChordalDistSq u (Projectivization.mk ℂ u hu) = 0 := by
  simp [cpnChordalDistSq, mul_comm]

lemma cpnChordalDistSq_eq_zero_iff {N : ℕ} (u : Fin (N + 1) → ℂ) (hu : u ≠ 0)
    (y : ComplexProjectiveSpace N) :
    cpnChordalDistSq u y = 0 ↔ y = Projectivization.mk ℂ u hu := by
  induction y using Projectivization.ind with
  | h v hv =>
    constructor
    · intro h0
      simp only [cpnChordalDistSq, Projectivization.lift_mk] at h0
      have hden : euclideanNormSq u * euclideanNormSq v ≠ 0 :=
        mul_ne_zero (euclideanNormSq_pos hu).ne' (euclideanNormSq_pos hv).ne'
      rw [div_eq_zero_iff] at h0
      have hsum :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            Complex.normSq (u i * v j - u j * v i)) = 0 := h0.resolve_right hden
      have hzero : ∀ i j : Fin (N + 1), u i * v j - u j * v i = 0 := by
        intro i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
        have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
          Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp hij
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v i₀ / u i₀, ?_⟩
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have heq : u i₀ * v j = u j * v i₀ := sub_eq_zero.mp (hzero i₀ j)
      rw [div_mul_eq_mul_div, div_eq_iff hi₀]
      linear_combination -heq
    · intro hy
      rw [hy]
      exact cpnChordalDistSq_self u hu

/-- `ℂℙ^N` is **Hausdorff** (`T2Space`), proved via the continuous chordal distance
`cpnChordalDistSq`. -/
instance instT2SpaceComplexProjectiveSpace (N : ℕ) : T2Space (ComplexProjectiveSpace N) where
  t2 x y hxy := by
    induction x using Projectivization.ind with
    | h u hu =>
      have hne : cpnChordalDistSq u (Projectivization.mk ℂ u hu) ≠ cpnChordalDistSq u y := by
        rw [cpnChordalDistSq_self]
        intro h0
        exact hxy ((cpnChordalDistSq_eq_zero_iff u hu y).mp h0.symm).symm
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
      exact ⟨cpnChordalDistSq u ⁻¹' U, cpnChordalDistSq u ⁻¹' V,
        hU.preimage (continuous_cpnChordalDistSq u hu),
        hV.preimage (continuous_cpnChordalDistSq u hu),
        hxU, hyV, hUV.preimage _⟩

/-- `ℂℙ^N` is **compact** (`CompactSpace`), as the continuous image of the unit sphere in
`Fin (N + 1) → ℂ`. -/
instance instCompactSpaceComplexProjectiveSpace (N : ℕ) :
    CompactSpace (ComplexProjectiveSpace N) := by
  let S : Set (Fin (N + 1) → ℂ) := Metric.sphere (0 : Fin (N + 1) → ℂ) 1
  have hScmp : IsCompact S := isCompact_sphere (0 : Fin (N + 1) → ℂ) 1
  have hS_ne : ∀ x : S, x.val ≠ 0 := fun x hx ↦ by
    have hnorm : ‖x.val‖ = 1 := by
      have hx2 := x.property
      simp only [S, Metric.mem_sphere, dist_zero_right] at hx2
      exact hx2
    rw [hx, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let f : S → ComplexProjectiveSpace N := fun x ↦ Projectivization.mk ℂ x.val (hS_ne x)
  have hf_cont : Continuous f :=
    Projectivization.continuous_mk continuous_subtypeVal hS_ne
  have hf_surj : Function.Surjective f := by
    intro y
    induction y using Projectivization.ind with
    | h v hv =>
      have hnv : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv
      let w : Fin (N + 1) → ℂ := ((‖v‖ : ℂ)⁻¹) • v
      have hwS : w ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
        exact inv_mul_cancel₀ hnv
      refine ⟨⟨w, hwS⟩, ?_⟩
      change Projectivization.mk ℂ w (hS_ne ⟨w, hwS⟩) = Projectivization.mk ℂ v hv
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(‖v‖ : ℂ)⁻¹, rfl⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScmp
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  exact isCompact_range hf_cont

/-- `ℂℙ^N` is **path-connected** (`PathConnectedSpace`): any two distinct points `[u] ≠ [v]` are
joined by the projective line segment `t ↦ [(1 - t)u + t v]`, which never passes through `0`. -/
instance instPathConnectedSpaceComplexProjectiveSpace (N : ℕ) :
    PathConnectedSpace (ComplexProjectiveSpace N) := by
  refine ⟨⟨Projectivization.mk ℂ (Pi.single 0 1) (by
    intro h
    have := congrFun h 0
    simp at this)⟩, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact Joined.refl x
  · induction x using Projectivization.ind with
    | h u hu =>
      induction y using Projectivization.ind with
      | h v hv =>
        have hseg_ne : ∀ t : unitInterval,
            ((1 - (t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v) ≠ 0 := by
          intro t h0
          by_cases ht0 : (t : ℝ) = 0
          · have hu0 : u = 0 := by
              simpa only [ht0, Complex.ofReal_zero, sub_zero, one_smul, zero_smul, add_zero]
                using h0
            exact hu hu0
          · have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
            apply hxy
            rw [Projectivization.mk_eq_mk_iff']
            refine ⟨-((1 - (t : ℝ) : ℂ) / ((t : ℝ) : ℂ))⁻¹, ?_⟩
            have hv_eq : ((t : ℝ) : ℂ) • v = -(1 - (t : ℝ) : ℂ) • u := by
              rw [neg_smul]
              exact eq_neg_of_add_eq_zero_right h0
            have h1t : (1 - (t : ℝ) : ℂ) ≠ 0 := by
              intro h1
              rw [h1, neg_zero, zero_smul] at hv_eq
              exact hv ((smul_eq_zero.mp hv_eq).resolve_left htC)
            have hu_eq : u = (-(((t : ℝ) : ℂ) / (1 - (t : ℝ) : ℂ))) • v := by
              calc
                u = ((1 - (t : ℝ) : ℂ)⁻¹ * (1 - (t : ℝ) : ℂ)) • u := by
                  rw [inv_mul_cancel₀ h1t, one_smul]
                _ = (1 - (t : ℝ) : ℂ)⁻¹ • ((1 - (t : ℝ) : ℂ) • u) := by rw [mul_smul]
                _ = (1 - (t : ℝ) : ℂ)⁻¹ • (-(((t : ℝ) : ℂ) • v)) := by
                  rw [eq_neg_of_add_eq_zero_left h0]
                _ = (-(((t : ℝ) : ℂ) / (1 - (t : ℝ) : ℂ))) • v := by
                  rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
            rw [inv_div]
            exact hu_eq.symm
        let γ : Path (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) :=
          { toFun := fun t ↦
              Projectivization.mk ℂ ((1 - (t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v) (hseg_ne t)
            continuous_toFun := by
              refine Projectivization.continuous_mk ?_ hseg_ne
              have hc : Continuous (fun t : unitInterval ↦ ((t : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.comp continuous_subtypeVal
              exact ((continuous_const.sub hc).smul continuous_const).add
                (hc.smul continuous_const)
            source' := by simp
            target' := by simp }
        exact ⟨γ⟩

/-- `ℂℙ^N` is **connected** (`ConnectedSpace`) for every `N : ℕ`. -/
instance instConnectedSpaceComplexProjectiveSpace (N : ℕ) :
    ConnectedSpace (ComplexProjectiveSpace N) :=
  inferInstance

/-- For every `N ≥ 1`, `ℂℙ^N` has at least two distinct points (`[1:0:...]` and `[0:1:...]`). -/
lemma nontrivial_complexProjectiveSpace_of_pos {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (ComplexProjectiveSpace N) := by
  let i0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hu : (Pi.single i0 (1 : ℂ) : Fin (N + 1) → ℂ) ≠ 0 := by
    intro h
    have := congrFun h i0
    simp at this
  have hv : (Pi.single i1 (1 : ℂ) : Fin (N + 1) → ℂ) ≠ 0 := by
    intro h
    have := congrFun h i1
    simp at this
  refine ⟨⟨Projectivization.mk ℂ (Pi.single i0 1) hu,
    Projectivization.mk ℂ (Pi.single i1 1) hv, ?_⟩⟩
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp heq
  have hval := congrFun hc i0
  simp [Pi.single_eq_of_ne h01] at hval

/-- **Anti-Discrete-Topology Theorem for `ℂℙ^N`**: for every `N ≥ 1`, the canonical topology on
`ℂℙ^N` is **never** discrete (`¬ DiscreteTopology`). -/
theorem not_discreteTopology_complexProjectiveSpace {N : ℕ} (hN : 1 ≤ N) :
    ¬ DiscreteTopology (ComplexProjectiveSpace N) := by
  intro hdisc
  obtain ⟨x, y, hxy⟩ := nontrivial_complexProjectiveSpace_of_pos hN
  have hclopen : IsClopen ({x} : Set (ComplexProjectiveSpace N)) :=
    ⟨isClosed_discrete {x}, isOpen_discrete {x}⟩
  have hcases := isClopen_iff.mp hclopen
  rcases hcases with hempty | huniv
  · exact (Set.singleton_nonempty x).ne_empty hempty
  · have hy : y ∈ ({x} : Set (ComplexProjectiveSpace N)) := by
      rw [huniv]
      trivial
    exact hxy (Set.mem_singleton_iff.mp hy).symm

-- === SECTION 4: Canonical Identification ℙ^N_ℂ(ℂ) ≃ ℂℙ^N ===

/-- The standard homogeneous ratio `X_j / X_i` in the degree-0 localization
`(ℂ[X₀,...,X_N]_{X_i})₀`. -/
def coordRatio (N : ℕ) (i j : Fin (N + 1)) :
    HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (projGrading.{u} N)
    (mem_projGrading_X N i) 1 (MvPolynomial.X j)
    (by simpa using mem_projGrading_X N j)

lemma coordRatio_self (N : ℕ) (i : Fin (N + 1)) : coordRatio.{u} N i i = 1 := by
  ext
  rw [coordRatio, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp

/-- Cocycle transition identity on `D₊(X_i X_k)`:
`X_j / X_i = (X_k / X_i) * (X_j / X_k)` inside `(ℂ[X₀,...,X_N]_{X_i X_k})₀`. -/
lemma awayMap_coordRatio_mul (N : ℕ) (i k j : Fin (N + 1)) :
    HomogeneousLocalization.awayMap (projGrading.{u} N)
        (mem_projGrading_X N k)
        (x := MvPolynomial.X i * MvPolynomial.X k) rfl
        (coordRatio.{u} N i j) =
      HomogeneousLocalization.awayMap (projGrading.{u} N)
          (mem_projGrading_X N k)
          (x := MvPolynomial.X i * MvPolynomial.X k) rfl
          (coordRatio.{u} N i k) *
        HomogeneousLocalization.awayMap (projGrading.{u} N)
          (mem_projGrading_X N i)
          (x := MvPolynomial.X i * MvPolynomial.X k) (mul_comm _ _)
          (coordRatio.{u} N k j) := by
  ext
  simp only [coordRatio, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- Ring homomorphisms out of `(ℂ[X₀,...,X_N]_{X_i})₀` are uniquely determined by their action on
the degree-0 constants and the coordinate ratios `X_j / X_i`. -/
lemma away_ringHom_ext {R : Type*} [CommRing R] (N : ℕ) (i : Fin (N + 1))
    {φ ψ : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+* R}
    (h0 : ∀ c : projGrading.{u} N 0,
      φ (HomogeneousLocalization.fromZeroRingHom
          (projGrading.{u} N) (.powers (MvPolynomial.X i)) c) =
      ψ (HomogeneousLocalization.fromZeroRingHom
          (projGrading.{u} N) (.powers (MvPolynomial.X i)) c))
    (hX : ∀ j : Fin (N + 1), φ (coordRatio.{u} N i j) = ψ (coordRatio.{u} N i j)) :
    φ = ψ := by
  ext z
  have hz_mem : z ∈ Submodule.span (projGrading.{u} N 0)
      { (HomogeneousLocalization.Away.mk (projGrading.{u} N)
          (mem_projGrading_X N i) a
          (∏ j : Fin (N + 1), MvPolynomial.X j ^ ai j)
          (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦
            mem_projGrading_X N j) :
          HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i)) |
        (a : ℕ) (ai : Fin (N + 1) → ℕ) (hai : ∑ j : Fin (N + 1), ai j • (1 : ℕ) = a • 1) } := by
    rw [HomogeneousLocalization.Away.span_mk_prod_pow_eq_top
      (mem_projGrading_X N i)
      MvPolynomial.X (adjoin_X_eq_top.{u} N) (fun _ ↦ 1)
      (fun j ↦ mem_projGrading_X N j)]
    trivial
  induction hz_mem using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx =>
    change φ (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _ c * x) =
      ψ (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _ c * x)
    rw [map_mul, map_mul, h0 c, hx]
  | mem x hx =>
    rcases hx with ⟨a, ai, hai, rfl⟩
    have hprod :
        HomogeneousLocalization.Away.mk (projGrading.{u} N)
          (mem_projGrading_X N i) a
          (∏ j : Fin (N + 1), MvPolynomial.X j ^ ai j)
          (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦
            mem_projGrading_X N j) =
        ∏ j : Fin (N + 1), (coordRatio.{u} N i j) ^ ai j := by
      ext
      rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply,
        map_prod]
      simp_rw [map_pow, HomogeneousLocalization.algebraMap_apply, coordRatio,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_prod, pow_one]
      have hsum : ∑ j : Fin (N + 1), ai j = a := by simpa using hai
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul,
        SubmonoidClass.coe_pow, Finset.prod_pow_eq_pow_sum, hsum]
    rw [hprod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_pow, hX j]

/-- Every `ℂ`-point of `ℙ^N_ℂ` lies in some standard affine chart `D₊(X_i)`. -/
lemma exists_chart_projComplexPoint {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    ∃ i : Fin (N + 1),
      x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := by
  have htop :
      ⨆ i : Fin (N + 1), Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (projGrading.{u} N) MvPolynomial.X
      (fun i ↦ ⟨1, mem_projGrading_X N i⟩) (adjoin_X_eq_top.{u} N)
  have hmem : x.toSchemePoint ∈
      ⨆ i : Fin (N + 1), Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := by
    rw [htop]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hmem

/-- Lift of a `ℂ`-point `x : Spec ℂ ⟶ ℙ^N_ℂ` lying in `D₊(X_i)` to the affine chart
`Spec((ℂ[X₀,...,X_N]_{X_i})₀)`. -/
def projPointChartLift {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    SpecComplex.{u} ⟶
      Spec (CommRingCat.of
        (HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i))) :=
  IsOpenImmersion.lift
    (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one)
    x.val
    (by
      have hr : (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
          (mem_projGrading_X N i) Nat.zero_lt_one).opensRange =
          Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) :=
        Proj.opensRange_awayι _ _ _ _
      rintro _ ⟨pt, rfl⟩
      obtain rfl : pt = default := Subsingleton.elim pt default
      change x.toSchemePoint ∈ (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one).opensRange
      rw [hr]
      exact hi)

@[reassoc]
lemma projPointChartLift_awayι {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    projPointChartLift x i hi ≫
      Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one = x.val :=
  IsOpenImmersion.lift_fac _ _ _

/-- Ring homomorphism `(ℂ[X₀,...,X_N]_{X_i})₀ →+* ULift ℂ` associated to a `ℂ`-point `x` in
chart `D₊(X_i)`. -/
def projPointChartRingHom {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+* ULift.{u} ℂ :=
  (Spec.preimage (projPointChartLift x i hi)).hom

lemma projPointChartRingHom_fromZero {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i))
    (c : projGrading.{u} N 0) :
    projPointChartRingHom x i hi
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
        (.powers (MvPolynomial.X i)) c) = (degZeroRingEquiv.{u} N).symm c := by
  have h1 :
      Spec.map ((degZeroIsoComplex.{u} N).hom ≫
        CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
            (.powers (MvPolynomial.X i))) ≫
        Spec.preimage (projPointChartLift x i hi)) =
      𝟙 SpecComplex.{u} := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Category.assoc,
      ← Proj.awayι_toSpecZero_assoc (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one,
      projPointChartLift_awayι_assoc]
    exact x.property
  have h2 :
      (degZeroIsoComplex.{u} N).hom ≫
        CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
            (.powers (MvPolynomial.X i))) ≫
        Spec.preimage (projPointChartLift x i hi) =
      𝟙 (CommRingCat.of (ULift.{u} ℂ)) :=
    Spec.map_injective (h1.trans (Spec.map_id _).symm)
  have h3 := congrArg (fun f ↦ f.hom ((degZeroRingEquiv.{u} N).symm c)) h2
  have h4 : (degZeroIsoComplex.{u} N).hom.hom ((degZeroRingEquiv.{u} N).symm c) = c :=
    (degZeroRingEquiv.{u} N).apply_symm_apply c
  simpa [projPointChartRingHom, h4] using h3

/-- Normalized homogeneous coordinate vector `v : Fin (N + 1) → ℂ` of a `ℂ`-point `x ∈ D₊(X_i)`,
with `v i = 1`. -/
def projPointChartVec {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    Fin (N + 1) → ℂ :=
  fun j ↦ (projPointChartRingHom x i hi (coordRatio.{u} N i j)).down

lemma projPointChartVec_self {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    projPointChartVec x i hi i = 1 := by
  simp [projPointChartVec, coordRatio_self]

lemma projPointChartVec_ne_zero {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    projPointChartVec x i hi ≠ 0 := by
  intro h
  have := congrFun h i
  rw [projPointChartVec_self] at this
  exact one_ne_zero this

/-- Chart independence of homogeneous coordinates on overlaps `D₊(X_i) ∩ D₊(X_k)`. -/
lemma projPointChartVec_mk_eq {N : ℕ} (x : ComplexPoints (projSpaceToSpecC.{u} N))
    (i k : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i))
    (hk : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X k)) :
    Projectivization.mk ℂ (projPointChartVec x i hi) (projPointChartVec_ne_zero x i hi) =
      Projectivization.mk ℂ (projPointChartVec x k hk) (projPointChartVec_ne_zero x k hk) := by
  have hik : x.toSchemePoint ∈
      Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i * MvPolynomial.X k) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hk⟩
  have hdeg : MvPolynomial.X i * MvPolynomial.X k ∈ projGrading.{u} N (1 + 1) :=
    SetLike.mul_mem_graded (mem_projGrading_X N i) (mem_projGrading_X N k)
  let liftIK :
      SpecComplex.{u} ⟶
        Spec (CommRingCat.of
          (HomogeneousLocalization.Away (projGrading.{u} N)
            (MvPolynomial.X i * MvPolynomial.X k))) :=
    IsOpenImmersion.lift
      (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i * MvPolynomial.X k)
        hdeg (by decide))
      x.val
      (by
        have hr := Proj.opensRange_awayι (projGrading.{u} N)
          (MvPolynomial.X i * MvPolynomial.X k) hdeg (by decide)
        rintro _ ⟨pt, rfl⟩
        obtain rfl : pt = default := Subsingleton.elim pt default
        change x.toSchemePoint ∈ (Proj.awayι (projGrading.{u} N)
          (MvPolynomial.X i * MvPolynomial.X k) hdeg (by decide)).opensRange
        rw [hr]
        exact hik)
  let φik : HomogeneousLocalization.Away (projGrading.{u} N)
      (MvPolynomial.X i * MvPolynomial.X k) →+* ULift.{u} ℂ :=
    (Spec.preimage liftIK).hom
  have hφi : projPointChartRingHom x i hi =
      φik.comp (HomogeneousLocalization.awayMap (projGrading.{u} N)
        (mem_projGrading_X N k) rfl) := by
    have hfac :
        liftIK ≫
          Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.awayMap (projGrading.{u} N)
              (mem_projGrading_X N k)
              (x := MvPolynomial.X i * MvPolynomial.X k) rfl)) =
        projPointChartLift x i hi := by
      rw [← cancel_mono (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
          (mem_projGrading_X N i) Nat.zero_lt_one),
        Category.assoc,
        Proj.SpecMap_awayMap_awayι (projGrading.{u} N)
          (mem_projGrading_X N i) Nat.zero_lt_one
          (mem_projGrading_X N k) rfl]
      exact (IsOpenImmersion.lift_fac _ _ _).trans (projPointChartLift_awayι x i hi).symm
    have hpre :
        CommRingCat.ofHom
          (HomogeneousLocalization.awayMap (projGrading.{u} N)
            (mem_projGrading_X N k) rfl) ≫
        Spec.preimage liftIK = Spec.preimage (projPointChartLift x i hi) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hfac]
    exact (congrArg CommRingCat.Hom.hom hpre).symm
  have hφk : projPointChartRingHom x k hk =
      φik.comp (HomogeneousLocalization.awayMap (projGrading.{u} N)
        (mem_projGrading_X N i) (mul_comm _ _)) := by
    have hfac :
        liftIK ≫
          Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.awayMap (projGrading.{u} N)
              (mem_projGrading_X N i)
              (x := MvPolynomial.X i * MvPolynomial.X k) (mul_comm _ _))) =
        projPointChartLift x k hk := by
      rw [← cancel_mono (Proj.awayι (projGrading.{u} N) (MvPolynomial.X k)
          (mem_projGrading_X N k) Nat.zero_lt_one),
        Category.assoc,
        Proj.SpecMap_awayMap_awayι (projGrading.{u} N)
          (mem_projGrading_X N k) Nat.zero_lt_one
          (mem_projGrading_X N i) (mul_comm _ _)]
      exact (IsOpenImmersion.lift_fac _ _ _).trans (projPointChartLift_awayι x k hk).symm
    have hpre :
        CommRingCat.ofHom
          (HomogeneousLocalization.awayMap (projGrading.{u} N)
            (mem_projGrading_X N i) (mul_comm _ _)) ≫
        Spec.preimage liftIK = Spec.preimage (projPointChartLift x k hk) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hfac]
    exact (congrArg CommRingCat.Hom.hom hpre).symm
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨projPointChartVec x i hi k, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, projPointChartVec, hφi, hφk,
    RingHom.coe_comp, Function.comp_apply]
  rw [awayMap_coordRatio_mul N i k j, map_mul]
  rfl

/-- Canonical map `ℙ^N_ℂ(ℂ) → ℂℙ^N` sending a `ℂ`-point of `Proj(ℂ[X₀,...,X_N])` to its
homogeneous coordinate point in `Projectivization ℂ (Fin (N + 1) → ℂ)`. -/
def projComplexPointsToCPN (N : ℕ) (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    ComplexProjectiveSpace N :=
  let h := exists_chart_projComplexPoint x
  Projectivization.mk ℂ (projPointChartVec x h.choose h.choose_spec)
    (projPointChartVec_ne_zero x h.choose h.choose_spec)

lemma projComplexPointsToCPN_eq_mk_chartVec {N : ℕ}
    (x : ComplexPoints (projSpaceToSpecC.{u} N)) (i : Fin (N + 1))
    (hi : x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) :
    projComplexPointsToCPN N x =
      Projectivization.mk ℂ (projPointChartVec x i hi) (projPointChartVec_ne_zero x i hi) :=
  projPointChartVec_mk_eq x _ i _ hi

/-- Evaluation ring homomorphism `ℂ[X₀,...,X_N] →+* ULift ℂ` at a vector `v : Fin (N + 1) → ℂ`. -/
def evalProjRing {N : ℕ} (v : Fin (N + 1) → ℂ) : ProjRing.{u} N →+* ULift.{u} ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id (ULift.{u} ℂ)) (fun j ↦ ULift.up (v j))

@[simp]
lemma evalProjRing_C {N : ℕ} (v : Fin (N + 1) → ℂ) (c : ULift.{u} ℂ) :
    evalProjRing.{u} v (MvPolynomial.C c) = c :=
  MvPolynomial.eval₂Hom_C _ _ c

@[simp]
lemma evalProjRing_X {N : ℕ} (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    evalProjRing.{u} v (MvPolynomial.X j) = ULift.up (v j) :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma evalProjRing_X_ne_zero {N : ℕ} {v : Fin (N + 1) → ℂ} {i : Fin (N + 1)} (hvi : v i ≠ 0) :
    evalProjRing.{u} v (MvPolynomial.X i) ≠ 0 := by
  rw [evalProjRing_X]
  intro h
  exact hvi (congrArg ULift.down h)

lemma ulift_pow_eq (t : ℂ) (d : ℕ) :
    (ULift.up t : ULift.{u} ℂ) ^ d = ULift.up (t ^ d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, pow_succ, ih]
    rfl

lemma evalProjRing_smul_of_isHomogeneous {N : ℕ} {d : ℕ} {P : ProjRing.{u} N}
    (hP : P.IsHomogeneous d) (t : ℂ) (v : Fin (N + 1) → ℂ) :
    evalProjRing.{u} (t • v) P = ULift.up (t ^ d) * evalProjRing.{u} v P := by
  have h1 : (fun j ↦ ULift.up ((t • v) j)) =
      (ULift.up t : ULift.{u} ℂ) • (fun j ↦ ULift.up (v j)) := by
    ext j
    rfl
  change MvPolynomial.eval (fun j ↦ ULift.up ((t • v) j)) P = _
  rw [h1, hP.eval_smul, ulift_pow_eq]
  rfl

/-- Evaluation ring homomorphism `(ℂ[X₀,...,X_N]_f)₀ →+* ULift ℂ` at `v` whenever
`evalProjRing v f ≠ 0`. -/
def evalAwayHom {N : ℕ} (v : Fin (N + 1) → ℂ) (f : ProjRing.{u} N)
    (hf : evalProjRing.{u} v f ≠ 0) :
    HomogeneousLocalization.Away (projGrading.{u} N) f →+* ULift.{u} ℂ :=
  (IsLocalization.Away.lift f (g := evalProjRing.{u} v) (isUnit_iff_ne_zero.mpr hf)).comp
    (algebraMap (HomogeneousLocalization.Away (projGrading.{u} N) f) (Localization.Away f))

lemma evalAwayHom_mk {N : ℕ} (v : Fin (N + 1) → ℂ) {d : ℕ} {f : ProjRing.{u} N}
    (hf_deg : f ∈ projGrading.{u} N d) (hf : evalProjRing.{u} v f ≠ 0)
    (n : ℕ) (a : ProjRing.{u} N) (ha : a ∈ projGrading.{u} N (n • d)) :
    evalAwayHom.{u} v f hf (HomogeneousLocalization.Away.mk (projGrading.{u} N) hf_deg n a ha) =
      evalProjRing.{u} v a / (evalProjRing.{u} v f) ^ n := by
  have hmul :
      evalAwayHom.{u} v f hf (HomogeneousLocalization.Away.mk (projGrading.{u} N) hf_deg n a ha) *
        (evalProjRing.{u} v f) ^ n = evalProjRing.{u} v a := by
    let g : Localization.Away f →+* ULift.{u} ℂ :=
      IsLocalization.Away.lift f (g := evalProjRing.{u} v) (isUnit_iff_ne_zero.mpr hf)
    have hg_eq : ∀ r : ProjRing.{u} N, g (algebraMap (ProjRing.{u} N) (Localization.Away f) r) =
        evalProjRing.{u} v r := fun r ↦ IsLocalization.Away.lift_eq _ _ r
    change g (HomogeneousLocalization.Away.mk (projGrading.{u} N) hf_deg n a ha).val *
      (evalProjRing.{u} v f) ^ n = evalProjRing.{u} v a
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
      ← map_pow (evalProjRing.{u} v), ← hg_eq (f ^ n), ← map_mul, mul_comm]
    let fn : Submonoid.powers f := ⟨f ^ n, (Submonoid.mem_powers_iff (f ^ n) f).mpr ⟨n, rfl⟩⟩
    have hspec :
        algebraMap (ProjRing.{u} N) (Localization.Away f) (f ^ n) *
          IsLocalization.mk' (Localization.Away f) a fn =
        algebraMap (ProjRing.{u} N) (Localization.Away f) a :=
      IsLocalization.mk'_spec' (Localization.Away f) a fn
    change g (algebraMap (ProjRing.{u} N) (Localization.Away f) (f ^ n) *
        IsLocalization.mk' (Localization.Away f) a fn) =
      evalProjRing.{u} v a
    rw [hspec, hg_eq]
  exact eq_div_of_mul_eq (pow_ne_zero n hf) hmul

lemma evalAwayHom_fromZero {N : ℕ} (v : Fin (N + 1) → ℂ) (f : ProjRing.{u} N)
    (hf : evalProjRing.{u} v f ≠ 0) (c : projGrading.{u} N 0) :
    evalAwayHom.{u} v f hf
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) (.powers f) c) =
      (degZeroRingEquiv.{u} N).symm c := by
  change IsLocalization.Away.lift f (g := evalProjRing.{u} v) (isUnit_iff_ne_zero.mpr hf)
    (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) (.powers f) c).val = _
  rw [val_fromZeroRingHom, Localization.mk_one_eq_algebraMap]
  dsimp only [IsLocalization.Away.lift]
  rw [IsLocalization.lift_eq]
  have hc : c.val = MvPolynomial.C ((degZeroRingEquiv.{u} N).symm c) :=
    congrArg Subtype.val ((degZeroRingEquiv.{u} N).apply_symm_apply c).symm
  rw [hc, evalProjRing_C]

lemma evalAwayHom_coordRatio {N : ℕ} (v : Fin (N + 1) → ℂ) (i j : Fin (N + 1))
    (hvi : v i ≠ 0) :
    evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi)
        (coordRatio.{u} N i j) =
      ULift.up (v j / v i) := by
  rw [coordRatio, evalAwayHom_mk]
  simp only [evalProjRing_X, pow_one]
  rfl

lemma evalAwayHom_smul {N : ℕ} (t : ℂ) (ht : t ≠ 0) (v : Fin (N + 1) → ℂ) (i : Fin (N + 1))
    (hvi : v i ≠ 0) :
    evalAwayHom.{u} (t • v) (MvPolynomial.X i)
        (evalProjRing_X_ne_zero (mul_ne_zero ht hvi)) =
      evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) := by
  apply away_ringHom_ext N i
  · intro c
    rw [evalAwayHom_fromZero, evalAwayHom_fromZero]
  · intro j
    rw [evalAwayHom_coordRatio (t • v) i j (mul_ne_zero ht hvi),
      evalAwayHom_coordRatio v i j hvi]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

/-- The `ℂ`-point of `ℙ^N_ℂ` defined on chart `D₊(X_i)` by a vector `v` with `v i ≠ 0`. -/
def cpnChartPoint {N : ℕ} (v : Fin (N + 1) → ℂ) (i : Fin (N + 1)) (hvi : v i ≠ 0) :
    ComplexPoints (projSpaceToSpecC.{u} N) :=
  ⟨Spec.map (CommRingCat.ofHom (evalAwayHom.{u} v (MvPolynomial.X i)
      (evalProjRing_X_ne_zero hvi))) ≫
      Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one, by
    rw [Category.assoc, projSpaceToSpecC,
      Proj.awayι_toSpecZero_assoc (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one,
      ← Spec.map_comp, ← Spec.map_comp]
    have hcomp :
        ((degZeroIsoComplex.{u} N).hom ≫
          CommRingCat.ofHom
            (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
              (.powers (MvPolynomial.X i)))) ≫
          CommRingCat.ofHom (evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi)) =
        𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
      apply CommRingCat.hom_ext
      ext c
      change (evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi)
        (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _
          (degZeroRingEquiv.{u} N c))).down = c.down
      rw [evalAwayHom_fromZero, (degZeroRingEquiv.{u} N).symm_apply_apply]
    rw [hcomp, Spec.map_id]⟩

lemma cpnChartPoint_eq_of_charts {N : ℕ} (v : Fin (N + 1) → ℂ) (i k : Fin (N + 1))
    (hvi : v i ≠ 0) (hvk : v k ≠ 0) :
    cpnChartPoint.{u} v i hvi = cpnChartPoint.{u} v k hvk := by
  ext
  have hvik : evalProjRing.{u} v (MvPolynomial.X i * MvPolynomial.X k) ≠ 0 := by
    simp only [map_mul, evalProjRing_X]
    exact fun h ↦ mul_ne_zero hvi hvk (congrArg ULift.down h)
  have hcomp_i :
      (evalAwayHom.{u} v (MvPolynomial.X i * MvPolynomial.X k) hvik).comp
        (HomogeneousLocalization.awayMap (projGrading.{u} N)
          (mem_projGrading_X N k) rfl) =
      evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) := by
    apply away_ringHom_ext N i
    · intro c
      change evalAwayHom.{u} v _ hvik
        (HomogeneousLocalization.awayMap (projGrading.{u} N) (mem_projGrading_X N k) rfl
          (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _ c)) = _
      rw [HomogeneousLocalization.awayMap_fromZeroRingHom, evalAwayHom_fromZero,
        evalAwayHom_fromZero]
    · intro j
      change evalAwayHom.{u} v _ hvik
        (HomogeneousLocalization.awayMap (projGrading.{u} N) (mem_projGrading_X N k) rfl
          (coordRatio.{u} N i j)) = _
      rw [coordRatio, HomogeneousLocalization.awayMap_mk, evalAwayHom_mk, evalAwayHom_mk]
      simp only [pow_one, map_mul, evalProjRing_X]
      have hvkU : (ULift.up (v k) : ULift.{u} ℂ) ≠ 0 := fun h ↦ hvk (congrArg ULift.down h)
      exact mul_div_mul_right _ _ hvkU
  have hcomp_k :
      (evalAwayHom.{u} v (MvPolynomial.X i * MvPolynomial.X k) hvik).comp
        (HomogeneousLocalization.awayMap (projGrading.{u} N)
          (mem_projGrading_X N i) (mul_comm _ _)) =
      evalAwayHom.{u} v (MvPolynomial.X k) (evalProjRing_X_ne_zero hvk) := by
    apply away_ringHom_ext N k
    · intro c
      change evalAwayHom.{u} v _ hvik
        (HomogeneousLocalization.awayMap (projGrading.{u} N) (mem_projGrading_X N i) (mul_comm _ _)
          (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _ c)) = _
      rw [HomogeneousLocalization.awayMap_fromZeroRingHom, evalAwayHom_fromZero,
        evalAwayHom_fromZero]
    · intro j
      change evalAwayHom.{u} v _ hvik
        (HomogeneousLocalization.awayMap (projGrading.{u} N) (mem_projGrading_X N i) (mul_comm _ _)
          (coordRatio.{u} N k j)) = _
      rw [coordRatio, HomogeneousLocalization.awayMap_mk, evalAwayHom_mk, evalAwayHom_mk]
      simp only [pow_one, map_mul, evalProjRing_X]
      have hviU : (ULift.up (v i) : ULift.{u} ℂ) ≠ 0 := fun h ↦ hvi (congrArg ULift.down h)
      rw [mul_comm (ULift.up (v i)) (ULift.up (v k))]
      exact mul_div_mul_right _ _ hviU
  have hL :
      (cpnChartPoint.{u} v i hvi).val =
      Spec.map (CommRingCat.ofHom (evalAwayHom.{u} v (MvPolynomial.X i * MvPolynomial.X k) hvik)) ≫
        Proj.awayι (projGrading.{u} N) (MvPolynomial.X i * MvPolynomial.X k)
          (SetLike.mul_mem_graded (mem_projGrading_X N i) (mem_projGrading_X N k)) (by decide) := by
    rw [← Proj.SpecMap_awayMap_awayι (projGrading.{u} N)
      (mem_projGrading_X N i) Nat.zero_lt_one (mem_projGrading_X N k) rfl,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hcomp_i]
    rfl
  have hR :
      (cpnChartPoint.{u} v k hvk).val =
      Spec.map (CommRingCat.ofHom (evalAwayHom.{u} v (MvPolynomial.X i * MvPolynomial.X k) hvik)) ≫
        Proj.awayι (projGrading.{u} N) (MvPolynomial.X i * MvPolynomial.X k)
          (SetLike.mul_mem_graded (mem_projGrading_X N i) (mem_projGrading_X N k)) (by decide) := by
    rw [← Proj.SpecMap_awayMap_awayι (projGrading.{u} N)
      (mem_projGrading_X N k) Nat.zero_lt_one (mem_projGrading_X N i) (mul_comm _ _),
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hcomp_k]
    rfl
  exact hL.trans hR.symm

/-- Canonical inverse map `ℂℙ^N → ℙ^N_ℂ(ℂ)` sending `[v] ∈ ℂℙ^N` to the corresponding `ℂ`-point
of `Proj(ℂ[X₀,...,X_N])`. -/
def cpnToProjComplexPoints (N : ℕ) :
    ComplexProjectiveSpace N → ComplexPoints (projSpaceToSpecC.{u} N) :=
  Projectivization.lift
    (fun v ↦
      have hne : ∃ i, v.val i ≠ 0 := Function.ne_iff.mp v.property
      cpnChartPoint.{u} v.val hne.choose hne.choose_spec)
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := by
        intro h0
        apply a.property
        rw [ht, h0, zero_smul]
      have ha : ∃ i, a.val i ≠ 0 := Function.ne_iff.mp a.property
      have hb : ∃ i, b.val i ≠ 0 := Function.ne_iff.mp b.property
      let i := hb.choose
      have hbi : b.val i ≠ 0 := hb.choose_spec
      have hai : a.val i ≠ 0 := by
        have : a.val i = t * b.val i := congrFun ht i
        rw [this]
        exact mul_ne_zero ht0 hbi
      rw [cpnChartPoint_eq_of_charts a.val ha.choose i ha.choose_spec hai]
      have hsmul : cpnChartPoint.{u} (t • b.val) i (mul_ne_zero ht0 hbi) =
          cpnChartPoint.{u} b.val i hbi := by
        ext
        dsimp [cpnChartPoint]
        congr 2
        exact congrArg CommRingCat.ofHom (evalAwayHom_smul t ht0 b.val i hbi)
      have hEq : cpnChartPoint.{u} a.val i hai =
          cpnChartPoint.{u} (t • b.val) i (mul_ne_zero ht0 hbi) := by
        congr 1
      exact hEq.trans hsmul)

lemma cpnToProjComplexPoints_mk_eq_chartPoint {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0)
    (i : Fin (N + 1)) (hvi : v i ≠ 0) :
    cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv) = cpnChartPoint.{u} v i hvi := by
  dsimp [cpnToProjComplexPoints]
  exact cpnChartPoint_eq_of_charts v _ i _ hvi

/-- **Canonical Bijection `ℙ^N_ℂ(ℂ) ≃ ℂℙ^N`**:
The `ℂ`-points of the Mathlib projective scheme `Proj(ℂ[X₀,...,X_N])` are canonically in bijection
with the classical complex projective space `Projectivization ℂ (Fin (N + 1) → ℂ)`. -/
def projComplexPointsEquiv (N : ℕ) :
    ComplexPoints (projSpaceToSpecC.{u} N) ≃ ComplexProjectiveSpace N where
  toFun := projComplexPointsToCPN N
  invFun := cpnToProjComplexPoints.{u} N
  left_inv x := by
    obtain ⟨i, hi⟩ := exists_chart_projComplexPoint x
    rw [projComplexPointsToCPN_eq_mk_chartVec x i hi]
    let v := projPointChartVec x i hi
    have hvi : v i ≠ 0 := by
      dsimp [v]
      rw [projPointChartVec_self]
      exact one_ne_zero
    rw [cpnToProjComplexPoints_mk_eq_chartPoint v (projPointChartVec_ne_zero x i hi) i hvi]
    ext
    dsimp [cpnChartPoint]
    rw [← projPointChartLift_awayι x i hi]
    congr 1
    rw [← Spec.map_preimage (projPointChartLift x i hi)]
    congr 1
    apply CommRingCat.hom_ext
    apply away_ringHom_ext N i
    · intro c
      change evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) _ =
        projPointChartRingHom x i hi _
      rw [evalAwayHom_fromZero, projPointChartRingHom_fromZero]
    · intro j
      change evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) _ =
        projPointChartRingHom x i hi _
      rw [evalAwayHom_coordRatio v i j hvi]
      simp [v, projPointChartVec_self, projPointChartVec]
  right_inv y := by
    induction y using Projectivization.ind with
    | h v hv =>
      obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      rw [cpnToProjComplexPoints_mk_eq_chartPoint v hv i hvi]
      have hi : (cpnChartPoint.{u} v i hvi).toSchemePoint ∈
          Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := by
        have hr := Proj.opensRange_awayι (projGrading.{u} N) (MvPolynomial.X i)
          (mem_projGrading_X N i) Nat.zero_lt_one
        rw [← hr]
        exact ⟨(Spec.map (CommRingCat.ofHom
          (evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi)))).base default, rfl⟩
      rw [projComplexPointsToCPN_eq_mk_chartVec _ i hi]
      have hlift : projPointChartLift (cpnChartPoint.{u} v i hvi) i hi =
          Spec.map (CommRingCat.ofHom
            (evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi))) := by
        rw [← cancel_mono (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
          (mem_projGrading_X N i) Nat.zero_lt_one),
          projPointChartLift_awayι]
        rfl
      have hring : projPointChartRingHom (cpnChartPoint.{u} v i hvi) i hi =
          evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) := by
        dsimp [projPointChartRingHom]
        rw [hlift, Spec.preimage_map]
        rfl
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(v i)⁻¹, ?_⟩
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, projPointChartVec, hring]
      rw [evalAwayHom_coordRatio v i j hvi]
      simp [div_eq_inv_mul]

@[simp]
lemma projComplexPointsEquiv_apply (N : ℕ) (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    projComplexPointsEquiv.{u} N x = projComplexPointsToCPN N x :=
  rfl

@[simp]
lemma projComplexPointsEquiv_symm_apply (N : ℕ) (y : ComplexProjectiveSpace N) :
    (projComplexPointsEquiv.{u} N).symm y = cpnToProjComplexPoints.{u} N y :=
  rfl

lemma primeSpectrum_ulift_complex_asIdeal (p : PrimeSpectrum (ULift.{u} ℂ)) :
    p.asIdeal = ⊥ :=
  (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top

/-- Membership characterization for homogeneous polynomials at a `ℂ`-point of `ℙ^N_ℂ`:
a homogeneous polynomial `g` of degree `d` belongs to `toSchemePoint (cpnToProj [v])`
if and only if `evalProjRing v g = 0`. -/
lemma mem_toSchemePoint_cpnToProj_iff {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0)
    {d : ℕ} {g : ProjRing.{u} N} (hg : g ∈ projGrading.{u} N d) :
    g ∈ (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv)).toSchemePoint.asHomogeneousIdeal
      ↔ evalProjRing.{u} v g = 0 := by
  obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  rw [cpnToProjComplexPoints_mk_eq_chartPoint v hv i hvi]
  let φ : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+* ULift.{u} ℂ :=
    evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi)
  have hpt_mem : (cpnChartPoint.{u} v i hvi).toSchemePoint ∈
      Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := by
    have hr := Proj.opensRange_awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    rw [← hr]
    exact ⟨(Spec.map (CommRingCat.ofHom φ)).base default, rfl⟩
  let q : PrimeSpectrum (HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i)) :=
    (Spec.map (CommRingCat.ofHom φ)).base default
  let e := Proj.basicOpenIsoSpec (projGrading.{u} N) (MvPolynomial.X i)
    (mem_projGrading_X N i) Nat.zero_lt_one
  have hpt_eq :
      (⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩ :
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)) =
      e.inv.base q := by
    apply Subtype.ext
    change (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one).base q = _
    rfl
  have he_toSpec :
      (e.hom.base ⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩) =
        (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} N) (MvPolynomial.X i)).base
          ⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩ := by
    have hLRS :
        Scheme.forgetToLocallyRingedSpace.map e.hom =
          ProjectiveSpectrum.Proj.toSpec (projGrading.{u} N) (MvPolynomial.X i) := by
      refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
      dsimp [e, Proj.basicOpenIsoSpec, Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
      simp only [Category.assoc, ← Spec.map_comp]
      rfl
    exact congrArg (fun m ↦ m.base ⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩) hLRS
  have htoSpec_q :
      (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} N) (MvPolynomial.X i)).base
        ⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩ = q := by
    rw [← he_toSpec, hpt_eq]
    change (e.inv ≫ e.hom).base q = q
    rw [e.inv_hom_id]
    rfl
  let z : HomogeneousLocalization.NumDenSameDeg (projGrading.{u} N) (.powers (MvPolynomial.X i)) :=
    ⟨d, ⟨g, hg⟩, ⟨(MvPolynomial.X i) ^ d, by
      simpa using SetLike.pow_mem_graded d (mem_projGrading_X N i)⟩,
      ⟨d, rfl⟩⟩
  have hmk_iff := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply
    (projGrading.{u} N) (f := MvPolynomial.X i)
    ⟨(cpnChartPoint.{u} v i hvi).toSchemePoint, hpt_mem⟩ z
  rw [← hmk_iff, htoSpec_q]
  have hq_mem : ∀ s, s ∈ q.asIdeal ↔ φ s = 0 := by
    intro s
    let pt : PrimeSpectrum (ULift.{u} ℂ) := default
    have hq_eq : q = PrimeSpectrum.comap φ pt := by
      dsimp only [q]
      rw [Subsingleton.elim (default : SpecComplex.{u}) pt]
      rfl
    have hbot : pt.asIdeal = ⊥ := primeSpectrum_ulift_complex_asIdeal pt
    rw [hq_eq, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot]
  rw [hq_mem]
  have hmk_eq : HomogeneousLocalization.mk z =
      HomogeneousLocalization.Away.mk (projGrading.{u} N)
        (mem_projGrading_X N i) d g (by simpa using hg) := by
    ext
    simp [z]
  rw [hmk_eq]
  change evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) _ = 0 ↔ _
  rw [evalAwayHom_mk, div_eq_zero_iff]
  have hpow_ne : (evalProjRing.{u} v (MvPolynomial.X i)) ^ d ≠ 0 :=
    pow_ne_zero d (evalProjRing_X_ne_zero hvi)
  exact ⟨fun h ↦ h.resolve_right hpow_ne, Or.inl⟩

/-- Polynomial evaluation `v ↦ (evalProjRing v g).down` is continuous on `Fin (N + 1) → ℂ`. -/
lemma continuous_evalProjRing_down {N : ℕ} (g : ProjRing.{u} N) :
    Continuous (fun v : Fin (N + 1) → ℂ ↦ (evalProjRing.{u} v g).down) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simpa [evalProjRing_C] using (continuous_const : Continuous (fun _ : Fin (N + 1) → ℂ ↦ a.down))
  | add p q hp hq =>
    have hEq : (fun v : Fin (N + 1) → ℂ ↦ (evalProjRing.{u} v (p + q)).down) =
        fun v ↦ (evalProjRing.{u} v p).down + (evalProjRing.{u} v q).down := by
      funext v; simp [map_add]
    rw [hEq]
    exact hp.add hq
  | mul_X p i hp =>
    have hEq : (fun v : Fin (N + 1) → ℂ ↦ (evalProjRing.{u} v (p * MvPolynomial.X i)).down) =
        fun v ↦ (evalProjRing.{u} v p).down * v i := by
      funext v; simp [map_mul, evalProjRing_X]
    rw [hEq]
    exact hp.mul (continuous_apply i)

/-- Continuity of the canonical map `ℂℙ^N → Proj(ℂ[X₀,...,X_N])` from the Euclidean quotient
topology on `ℂℙ^N` to the Zariski topology on `ℙ^N_ℂ`. -/
theorem continuous_toSchemePoint_cpnToProj (N : ℕ) :
    Continuous (fun y : ComplexProjectiveSpace N ↦
      (cpnToProjComplexPoints.{u} N y).toSchemePoint) := by
  rw [Projectivization.continuous_iff]
  refine (ProjectiveSpectrum.isTopologicalBasis_basic_opens
    (projGrading.{u} N)).continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  have hpre :
      ((fun y : ComplexProjectiveSpace N ↦
        (cpnToProjComplexPoints.{u} N y).toSchemePoint) ∘ Projectivization.mk' ℂ) ⁻¹'
        (ProjectiveSpectrum.basicOpen (projGrading.{u} N) f :
          Set (ProjectiveSpectrum (projGrading.{u} N))) =
      ⋃ d : ℕ, { v : { w : Fin (N + 1) → ℂ // w ≠ 0 } |
        (evalProjRing.{u} v.val (MvPolynomial.homogeneousComponent d f)).down ≠ 0 } := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    have hbasic := Proj.basicOpen_eq_iSup_proj (projGrading.{u} N) f
    change (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v.val v.property)).toSchemePoint ∈
      Proj.basicOpen (projGrading.{u} N) f ↔ _
    rw [hbasic, TopologicalSpace.Opens.mem_iSup]
    refine exists_congr fun d ↦ ?_
    rw [Proj.mem_basicOpen]
    have hproj : GradedRing.proj (projGrading.{u} N) d f =
        MvPolynomial.homogeneousComponent d f :=
      MvPolynomial.decomposition.decompose'_apply f d
    rw [hproj, mem_toSchemePoint_cpnToProj_iff v.val v.property
      (MvPolynomial.homogeneousComponent_mem d f)]
    exact ⟨fun h h0 ↦ h (ULift.ext h0), fun h h0 ↦ h (congrArg ULift.down h0)⟩
  change IsOpen (((fun y : ComplexProjectiveSpace N ↦
    (cpnToProjComplexPoints.{u} N y).toSchemePoint) ∘ Projectivization.mk' ℂ) ⁻¹'
    (ProjectiveSpectrum.basicOpen (projGrading.{u} N) f :
      Set (ProjectiveSpectrum (projGrading.{u} N))))
  rw [hpre]
  refine isOpen_iUnion fun d ↦ ?_
  have hcont : Continuous (fun v : { w : Fin (N + 1) → ℂ // w ≠ 0 } ↦
      (evalProjRing.{u} v.val (MvPolynomial.homogeneousComponent d f)).down) :=
    (continuous_evalProjRing_down _).comp continuous_subtypeVal
  exact isOpen_ne.preimage hcont

-- === SECTION 5: Projective Embedding Analytic Topology & Independence from Embedding ===

/-- The canonical analytic embedding `X(ℂ) → ℂℙ^N` induced by a projective embedding
`e : ProjectiveEmbedding toSpecC`. -/
def ProjectiveEmbedding.analyticEmbedding {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (e : ProjectiveEmbedding toSpecC) :
    ComplexPoints toSpecC → ComplexProjectiveSpace e.ambientDim :=
  projComplexPointsToCPN e.ambientDim ∘ ComplexPoints.map e.hom e.comm

/-- The canonical Euclidean/complex-analytic topology on `ComplexPoints toSpecC` induced by a
projective embedding `e : X ↪ ℙ^N_ℂ`. -/
@[instance_reducible]
def ProjectiveEmbedding.analyticTopology {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (e : ProjectiveEmbedding toSpecC) : TopologicalSpace (ComplexPoints toSpecC) :=
  TopologicalSpace.induced e.analyticEmbedding inferInstance

/-- `e.analyticEmbedding : X(ℂ) → ℂℙ^N` is always injective (since closed immersions are
monomorphisms). -/
lemma ProjectiveEmbedding.analyticEmbedding_injective {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (e : ProjectiveEmbedding toSpecC) :
    Function.Injective e.analyticEmbedding := by
  unfold ProjectiveEmbedding.analyticEmbedding
  exact (projComplexPointsEquiv.{u} e.ambientDim).injective.comp
    (ComplexPoints.map_injective_of_mono e.hom e.comm)

/-- **Derived Zariski Continuity**: `ComplexPoints.toSchemePoint` is automatically continuous from
`e.analyticTopology` to the Zariski topology of `X`. -/
theorem ProjectiveEmbedding.continuous_toSchemePoint {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (e : ProjectiveEmbedding toSpecC) :
    @Continuous _ _ e.analyticTopology _ (ComplexPoints.toSchemePoint (toSpecC := toSpecC)) := by
  let : TopologicalSpace (ComplexPoints toSpecC) := e.analyticTopology
  rw [e.hom.isClosedEmbedding.isInducing.continuous_iff]
  have hcomp :
      (e.hom.base ∘ (ComplexPoints.toSchemePoint (toSpecC := toSpecC))) =
      (fun y : ComplexProjectiveSpace e.ambientDim ↦
        (cpnToProjComplexPoints.{u} e.ambientDim y).toSchemePoint) ∘
        e.analyticEmbedding := by
    funext x
    change e.hom.base x.toSchemePoint =
      ((projComplexPointsEquiv.{u} e.ambientDim).symm
        (projComplexPointsEquiv.{u} e.ambientDim (ComplexPoints.map e.hom e.comm x))).toSchemePoint
    rw [(projComplexPointsEquiv.{u} e.ambientDim).symm_apply_apply]
    rfl
  rw [hcomp]
  exact (continuous_toSchemePoint_cpnToProj e.ambientDim).comp continuous_induced_dom

private lemma germ_isUnit_of_eq {Z : Scheme.{u}} {U : Z.Opens} {p q : Z} (hpq : p = q)
    (hp : p ∈ U) (s : Γ(Z, U)) :
    IsUnit (Z.presheaf.germ U p hp s) ↔ IsUnit (Z.presheaf.germ U q (hpq ▸ hp) s) := by
  subst hpq
  rfl

private lemma stalk_specComplex_eq_zero_of_not_isUnit (pt : PrimeSpectrum (ULift.{u} ℂ))
    {a : SpecComplex.{u}.presheaf.stalk pt} (ha : ¬ IsUnit a) : a = 0 := by
  let eStalk : SpecComplex.{u}.presheaf.stalk pt ≃+* Localization.AtPrime pt.asIdeal :=
    (StructureSheaf.stalkIso (ULift.{u} ℂ) pt).toRingEquiv.symm
  let eField : ULift.{u} ℂ ≃+* Localization.AtPrime pt.asIdeal :=
    RingEquiv.ofBijective (algebraMap (ULift.{u} ℂ) _) <| by
      refine ⟨?_, ?_⟩
      · refine IsLocalization.injective (M := pt.asIdeal.primeCompl)
          (Localization.AtPrime pt.asIdeal) ?_
        intro x hx
        have hx0 : x ≠ 0 := fun h0 ↦ hx (h0.symm ▸ zero_mem _)
        exact mem_nonZeroDivisors_iff_ne_zero.mpr hx0
      · intro z
        obtain ⟨⟨x, ⟨b, hb⟩⟩, hspec⟩ := IsLocalization.surj pt.asIdeal.primeCompl z
        have hb0 : b ≠ 0 := fun h0 ↦ hb (h0.symm ▸ zero_mem _)
        refine ⟨x * b⁻¹, ?_⟩
        have hbu : IsUnit (algebraMap (ULift.{u} ℂ) (Localization.AtPrime pt.asIdeal) b) :=
          (isUnit_iff_ne_zero.mpr hb0).map _
        apply hbu.mul_right_cancel
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
        exact hspec.symm
  let eTot : SpecComplex.{u}.presheaf.stalk pt ≃+* ULift.{u} ℂ :=
    eStalk.trans eField.symm
  apply eTot.injective
  rw [map_zero]
  by_contra hne
  have hu : IsUnit (eTot a) := isUnit_iff_ne_zero.mpr hne
  have hu' : IsUnit a := by
    have := hu.map eTot.symm.toRingHom
    simpa using this
  exact ha hu'

/-- Every `ℂ`-point `y : Spec ℂ ⟶ Y` whose underlying scheme point lies in the set-theoretic image
of a closed immersion `i : X ⟶ Y` lifts uniquely through `i`. -/
lemma exists_lift_of_isClosedImmersion_specComplex {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (y : SpecComplex.{u} ⟶ Y)
    (hy : y.base default ∈ Set.range i.base) :
    ∃ x : SpecComplex.{u} ⟶ X, x ≫ i = y := by
  obtain ⟨x₀, hx₀⟩ := hy
  have hker : i.ker ≤ y.ker := by
    change i.ker ≤ Scheme.IdealSheafData.ofIdeals (fun U ↦ RingHom.ker (y.app U.val).hom)
    rw [Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U s hs
    rw [RingHom.mem_ker]
    by_cases hyU : y.base default ∈ U.val
    · have hs_app : (i.app U.val).hom s = 0 := by
        rw [Scheme.Hom.ker_apply i U] at hs
        exact hs
      have hgerm_nonunit :
          ¬ IsUnit (Y.presheaf.germ U.val (i.base x₀) (hx₀ ▸ hyU) s) := by
        intro hu
        have hzero :
            (i.stalkMap x₀).hom (Y.presheaf.germ U.val (i.base x₀) (hx₀ ▸ hyU) s) = 0 := by
          rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap,
            CommRingCat.hom_comp, RingHom.comp_apply, hs_app, map_zero]
        have hu' : IsUnit ((i.stalkMap x₀).hom
            (Y.presheaf.germ U.val (i.base x₀) (hx₀ ▸ hyU) s)) := hu.map _
        rw [hzero] at hu'
        exact not_isUnit_zero hu'
      have hy_nonunit :
          ¬ IsUnit ((y.stalkMap default).hom
            (Y.presheaf.germ U.val (y.base default) hyU s)) := by
        intro hu
        have hloc : IsUnit (Y.presheaf.germ U.val (y.base default) hyU s) :=
          isUnit_of_map_unit (y.stalkMap default).hom _ hu
        exact hgerm_nonunit ((germ_isUnit_of_eq hx₀ (hx₀ ▸ hyU) s).mpr hloc)
      have hy_germ_zero :
          SpecComplex.{u}.presheaf.germ (y ⁻¹ᵁ U.val) default hyU ((y.app U.val).hom s) = 0 := by
        have hEq :
            SpecComplex.{u}.presheaf.germ (y ⁻¹ᵁ U.val) default hyU ((y.app U.val).hom s) =
            (y.stalkMap default).hom (Y.presheaf.germ U.val (y.base default) hyU s) := by
          rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.germ_stalkMap]
          rfl
        rw [hEq]
        exact stalk_specComplex_eq_zero_of_not_isUnit (default : SpecComplex.{u}) hy_nonunit
      obtain ⟨V, hVU, hptV, hres⟩ :=
        SpecComplex.{u}.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (y ⁻¹ᵁ U.val) ((y.app U.val).hom s) ⟨default, hyU⟩ hy_germ_zero
      have hV_eq : V = y ⁻¹ᵁ U.val := by
        ext p
        obtain rfl : p = default := Subsingleton.elim p default
        exact ⟨fun _ ↦ hyU, fun _ ↦ hptV⟩
      subst hV_eq
      have hVU_id : hVU = 𝟙 (y ⁻¹ᵁ U.val) := Subsingleton.elim _ _
      rw [hVU_id, op_id] at hres
      simpa only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply] using hres
    · have hbot : y ⁻¹ᵁ U.val = ⊥ := by
        ext p
        obtain rfl : p = default := Subsingleton.elim p default
        exact ⟨fun hp ↦ (hyU hp).elim, False.elim⟩
      have : Subsingleton Γ(SpecComplex.{u}, y ⁻¹ᵁ U.val) := by
        rw [hbot]
        infer_instance
      exact Subsingleton.elim _ _
  exact ⟨IsClosedImmersion.lift i y hker, IsClosedImmersion.lift_fac i y hker⟩

/-- The image of `e.analyticEmbedding : X(ℂ) → ℂℙ^N` is exactly the preimage of the Zariski-closed
range of `e.hom.base : X → ℙ^N_ℂ`. -/
lemma ProjectiveEmbedding.range_analyticEmbedding {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (e : ProjectiveEmbedding toSpecC) :
    Set.range e.analyticEmbedding =
      (fun y : ComplexProjectiveSpace e.ambientDim ↦
        (cpnToProjComplexPoints.{u} e.ambientDim y).toSchemePoint) ⁻¹'
        Set.range e.hom.base := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change ((projComplexPointsEquiv.{u} e.ambientDim).symm
      (projComplexPointsEquiv.{u} e.ambientDim (ComplexPoints.map e.hom e.comm x))).toSchemePoint ∈
      Set.range e.hom.base
    rw [(projComplexPointsEquiv.{u} e.ambientDim).symm_apply_apply]
    exact ⟨x.toSchemePoint, rfl⟩
  · intro hy
    let pt := cpnToProjComplexPoints.{u} e.ambientDim y
    obtain ⟨xval, hxval⟩ := exists_lift_of_isClosedImmersion_specComplex e.hom pt.val hy
    let x : ComplexPoints toSpecC :=
      ⟨xval, by rw [← e.comm, ← Category.assoc, hxval, pt.property]⟩
    refine ⟨x, ?_⟩
    change projComplexPointsToCPN e.ambientDim (ComplexPoints.map e.hom e.comm x) = y
    have hmap : ComplexPoints.map e.hom e.comm x = pt := Subtype.ext hxval
    rw [hmap]
    exact (projComplexPointsEquiv.{u} e.ambientDim).apply_symm_apply y

/-- **Closed Analytic Embedding Theorem**: `e.analyticEmbedding` is a topological closed embedding
from `e.analyticTopology` into `ℂℙ^N`. -/
theorem ProjectiveEmbedding.isClosedEmbedding_analyticEmbedding {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} (e : ProjectiveEmbedding toSpecC) :
    @IsClosedEmbedding _ _ e.analyticTopology _ e.analyticEmbedding := by
  let : TopologicalSpace (ComplexPoints toSpecC) := e.analyticTopology
  refine IsClosedEmbedding.mk ⟨⟨rfl⟩, e.analyticEmbedding_injective⟩ ?_
  rw [e.range_analyticEmbedding]
  exact e.hom.isClosedEmbedding.isClosed_range.preimage
    (continuous_toSchemePoint_cpnToProj e.ambientDim)

/-- On the open chart `{[v] ∈ ℂℙ^M | v i ≠ 0}`, evaluating any element `P ∈ (ℂ[X₀,...,X_M]_{X_i})₀`
via `projPointChartRingHom` is a continuous `ℂ`-valued function. -/
lemma continuousOn_projPointChartRingHom {M : ℕ} (i : Fin (M + 1))
    (P : HomogeneousLocalization.Away (projGrading.{u} M) (MvPolynomial.X i)) :
    ContinuousOn
      (fun y : ComplexProjectiveSpace M ↦
        @dite ℂ
          ((cpnToProjComplexPoints.{u} M y).toSchemePoint ∈
            Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i))
          (Classical.dec _)
          (fun hi ↦ (projPointChartRingHom (cpnToProjComplexPoints.{u} M y) i hi P).down)
          (fun _ ↦ 0))
      ((fun y : ComplexProjectiveSpace M ↦
        (cpnToProjComplexPoints.{u} M y).toSchemePoint) ⁻¹'
        ((Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i)).carrier)) := by
  obtain ⟨d, Q, hQ, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (projGrading.{u} M)
    (mem_projGrading_X M i) P
  let U : Set (ComplexProjectiveSpace M) :=
    (fun y : ComplexProjectiveSpace M ↦
      (cpnToProjComplexPoints.{u} M y).toSchemePoint) ⁻¹'
      (Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i)).carrier
  have hU_open : IsOpen U :=
    (Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i)).is_open'.preimage
      (continuous_toSchemePoint_cpnToProj M)
  let F : ComplexProjectiveSpace M → ℂ :=
    Projectivization.lift
      (fun v ↦ (evalProjRing.{u} v.val Q).down / (v.val i) ^ d)
      (fun a b t ht ↦ by
        have ht0 : t ≠ 0 := fun h0 ↦ a.property (by rw [ht, h0, zero_smul])
        have ha : a.val = t • b.val := ht
        rw [ha, evalProjRing_smul_of_isHomogeneous (by simpa using hQ) t b.val]
        change (t ^ d * (evalProjRing.{u} b.val Q).down) / (t * b.val i) ^ d = _
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero d ht0)])
  have hF_cont : ContinuousOn F U := by
    rw [continuousOn_open_iff hU_open]
    intro W hW
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
    let V : Set { w : Fin (M + 1) → ℂ // w ≠ 0 } := Projectivization.mk' ℂ ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage Projectivization.continuous_mk'
    have hFq : ContinuousOn (F ∘ Projectivization.mk' ℂ) V := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact ((continuous_evalProjRing_down Q).comp continuous_subtypeVal).continuousOn
      · exact (((continuous_apply i).comp continuous_subtypeVal).pow d).continuousOn
      · intro v hvV
        have hmem_open : (cpnToProjComplexPoints.{u} M
            (Projectivization.mk ℂ v.val v.property)).toSchemePoint ∈
            Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i) := hvV
        have hne : v.val i ≠ 0 := by
          intro h0
          have hmem := (mem_toSchemePoint_cpnToProj_iff v.val v.property
            (mem_projGrading_X M i)).mpr (by rw [evalProjRing_X, h0]; rfl)
          exact hmem_open hmem
        exact pow_ne_zero d hne
    exact (continuousOn_open_iff hV_open).mp hFq W hW
  refine hF_cont.congr fun y hy ↦ ?_
  have hy' : (cpnToProjComplexPoints.{u} M y).toSchemePoint ∈
      Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i) := hy
  split_ifs
  induction y using Projectivization.ind with
  | h v hv =>
    have hvi : v i ≠ 0 := by
      intro h0
      have hmem := (mem_toSchemePoint_cpnToProj_iff v hv
        (mem_projGrading_X M i)).mpr (by rw [evalProjRing_X, h0]; rfl)
      exact hy hmem
    have hpt : cpnToProjComplexPoints.{u} M (Projectivization.mk ℂ v hv) =
        cpnChartPoint.{u} v i hvi :=
      cpnToProjComplexPoints_mk_eq_chartPoint v hv i hvi
    have hring : projPointChartRingHom (cpnToProjComplexPoints.{u} M (Projectivization.mk ℂ v hv))
        i hy = evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi) := by
      have hlift : projPointChartLift
          (cpnToProjComplexPoints.{u} M (Projectivization.mk ℂ v hv)) i hy =
          Spec.map (CommRingCat.ofHom
            (evalAwayHom.{u} v (MvPolynomial.X i) (evalProjRing_X_ne_zero hvi))) := by
        rw [← cancel_mono (Proj.awayι (projGrading.{u} M) (MvPolynomial.X i)
          (mem_projGrading_X M i) Nat.zero_lt_one),
          projPointChartLift_awayι, hpt]
        rfl
      dsimp [projPointChartRingHom]
      rw [hlift, Spec.preimage_map]
      rfl
    rw [hring, evalAwayHom_mk]
    simp only [F, Projectivization.lift_mk, evalProjRing_X]
    change (evalProjRing.{u} v Q).down / ((ULift.up (v i) : ULift.{u} ℂ) ^ d).down = _
    rw [ulift_pow_eq]

/-- Key algebraic compatibility on chart `D₊(X_k)` of `ℙ^K_ℂ`:
`awayToSection ≫ awayι.appLE Uk ⊤ = (Scheme.ΓSpecIso _).inv`. -/
lemma awayToSection_comp_awayι_appLE (K : ℕ) (k : Fin (K + 1)) :
    let Uk := Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
    let awayι := Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one
    Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫
      awayι.appLE Uk ⊤ (fun pt _ ↦ by
        have hr := Proj.opensRange_awayι (projGrading.{u} K) (MvPolynomial.X k)
          (mem_projGrading_X K k) Nat.zero_lt_one
        change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
        rw [← hr]
        exact ⟨pt, rfl⟩) =
      (Scheme.ΓSpecIso
        (CommRingCat.of
          (HomogeneousLocalization.Away (projGrading.{u} K) (MvPolynomial.X k)))).inv := by
  intro Uk awayι
  let e := Proj.basicOpenIsoSpec (projGrading.{u} K) (MvPolynomial.X k)
    (mem_projGrading_X K k) Nat.zero_lt_one
  have hle : ⊤ ≤ awayι ⁻¹ᵁ Uk := fun pt _ ↦ by
    have hr := Proj.opensRange_awayι (projGrading.{u} K) (MvPolynomial.X k)
      (mem_projGrading_X K k) Nat.zero_lt_one
    change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
    rw [← hr]
    exact ⟨pt, rfl⟩
  have h1 :
      (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫
      awayι.appLE Uk ⊤ hle =
      𝟙 _ := by
    have hcomp_app :
        awayι.appLE Uk ⊤ hle = Uk.topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl := by
      change (e.inv ≫ Uk.ι).appLE Uk ⊤ hle =
        Uk.ι.appLE Uk ⊤ Uk.ι_preimage_self.ge ≫ e.inv.appLE ⊤ ⊤ le_rfl
      rw [Scheme.Hom.comp_appLE e.inv Uk.ι Uk ⊤ hle]
      rw [Scheme.Hom.appLE, Category.assoc]
      congr 1
      exact (Scheme.Hom.map_appLE e.inv le_rfl (homOfLE Uk.ι_preimage_self.ge).op).symm
    rw [hcomp_app]
    have hspec : (Scheme.ΓSpecIso _).hom ≫
        Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫ Uk.topIso.inv =
        e.hom.app ⊤ :=
      (Proj.basicOpenToSpec_app_top (projGrading.{u} K) (MvPolynomial.X k)).symm
    calc
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫
          Uk.topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl
        = ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫
            Uk.topIso.inv) ≫ e.inv.appLE ⊤ ⊤ le_rfl := by
          simp only [Category.assoc]
      _ = e.hom.app ⊤ ≫ e.inv.appLE ⊤ ⊤ le_rfl := by rw [hspec]; rfl
      _ = (e.inv ≫ e.hom).appLE ⊤ ⊤ le_rfl := by
          rw [Scheme.Hom.comp_appLE e.inv e.hom ⊤ ⊤ le_rfl]
          rfl
      _ = 𝟙 _ := by
          rw [e.inv_hom_id]
          simp [Scheme.Hom.appLE]
  rw [← Iso.eq_inv_comp] at h1
  simpa using h1

/-- **Functorial Analytic Continuity**: EVERY `Spec ℂ`-scheme morphism `f : X ⟶ Y` between
projective schemes induces a **continuous** map `f(ℂ) : X(ℂ) → Y(ℂ)` with respect to the
projective analytic topologies. -/
theorem ProjectiveEmbedding.continuous_map {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (eX : ProjectiveEmbedding toSpecX) (eY : ProjectiveEmbedding toSpecY)
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    @Continuous _ _ eX.analyticTopology eY.analyticTopology (ComplexPoints.map f hf) := by
  let : TopologicalSpace (ComplexPoints toSpecX) := eX.analyticTopology
  change @Continuous _ _ eX.analyticTopology
    (TopologicalSpace.induced eY.analyticEmbedding inferInstance) (ComplexPoints.map f hf)
  rw [continuous_induced_rng]
  let M := eX.ambientDim
  let N := eY.ambientDim
  let g : X ⟶ ProjSpaceComplex.{u} N := f ≫ eY.hom
  have hg : g ≫ projSpaceToSpecC.{u} N = toSpecX := by
    rw [Category.assoc, eY.comm, hf]
  have hF_eq : eY.analyticEmbedding ∘ ComplexPoints.map f hf =
      fun x : ComplexPoints toSpecX ↦ projComplexPointsToCPN N (ComplexPoints.map g hg x) := by
    funext x
    change projComplexPointsToCPN N
      (ComplexPoints.map eY.hom eY.comm (ComplexPoints.map f hf x)) = _
    rw [← ComplexPoints.map_comp f eY.hom hf eY.comm x]
  rw [hF_eq, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨i, hi₀⟩ := exists_chart_projComplexPoint (ComplexPoints.map eX.hom eX.comm x₀)
  obtain ⟨j, hj₀⟩ := exists_chart_projComplexPoint (ComplexPoints.map g hg x₀)
  let Ui : (ProjSpaceComplex.{u} M).Opens := Proj.basicOpen (projGrading.{u} M) (MvPolynomial.X i)
  let Vj : (ProjSpaceComplex.{u} N).Opens := Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X j)
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} M) (MvPolynomial.X i)
      (mem_projGrading_X M i) Nat.zero_lt_one
  let W : X.Opens := eX.hom ⁻¹ᵁ Ui
  have hW_aff : IsAffineOpen W := hUi_aff.preimage eX.hom
  have hx₀W : x₀.toSchemePoint ∈ W := hi₀
  have hx₀V : x₀.toSchemePoint ∈ g ⁻¹ᵁ Vj := hj₀
  obtain ⟨h, hDh_le_V, hx₀Dh⟩ :=
    hW_aff.exists_basicOpen_le (V := g ⁻¹ᵁ Vj) ⟨x₀.toSchemePoint, hx₀V⟩ hx₀W
  let Dh : X.Opens := X.basicOpen h
  have hDh_le_W : Dh ≤ W := X.basicOpen_le h
  -- Surjective ring map `Away (X_i) ⟶ Γ(ℙ^M, Ui) ⟶ Γ(X, W)`
  let eUi : CommRingCat.of (HomogeneousLocalization.Away (projGrading.{u} M) (MvPolynomial.X i)) ≅
      Γ(ProjSpaceComplex.{u} M, Ui) :=
    Proj.basicOpenIsoAway (projGrading.{u} M) (MvPolynomial.X i)
      (mem_projGrading_X M i) Nat.zero_lt_one
  let eVj : CommRingCat.of (HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X j)) ≅
      Γ(ProjSpaceComplex.{u} N, Vj) :=
    Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X j)
      (mem_projGrading_X N j) Nat.zero_lt_one
  let ρX : HomogeneousLocalization.Away (projGrading.{u} M) (MvPolynomial.X i) →+* Γ(X, W) :=
    (eUi.hom ≫ eX.hom.app Ui).hom
  have hρX_surj : Function.Surjective ρX :=
    (eX.hom.app_surjective Ui hUi_aff).comp (ConcreteCategory.bijective_of_isIso eUi.hom).2
  -- Pullback ring map `Away (Y_j) ⟶ Γ(ℙ^N, Vj) ⟶ Γ(X, g⁻¹ Vj) ⟶ Γ(X, Dh)`
  let ψ : HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X j) →+* Γ(X, Dh) :=
    (eVj.hom ≫ g.app Vj ≫ X.presheaf.map (homOfLE hDh_le_V).op).hom
  -- Express each `ψ (Y_l / Y_j)` as `a_l / h^{k_l}` in the localization `Γ(X, Dh) ≃ Γ(X, W)_h`
  have : IsLocalization.Away h Γ(X, Dh) := hW_aff.isLocalization_basicOpen h
  have hfrac : ∀ l : Fin (N + 1), ∃ (a : Γ(X, W)) (k : ℕ),
      (X.presheaf.map (homOfLE hDh_le_W).op).hom (h ^ k) * ψ (coordRatio.{u} N j l) =
        (X.presheaf.map (homOfLE hDh_le_W).op).hom a := by
    intro l
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hspec⟩ :=
      IsLocalization.surj (Submonoid.powers h) (ψ (coordRatio.{u} N j l))
    refine ⟨a, k, ?_⟩
    rw [mul_comm]
    exact hspec
  choose a_sec k_exp ha_spec using hfrac
  -- Lift `h` and `a_sec l` along the surjection `ρX : Away (X_i) ↠ Γ(X, W)`
  obtain ⟨H_away, hH_away⟩ := hρX_surj h
  have hA_lift : ∀ l : Fin (N + 1), ∃ A : HomogeneousLocalization.Away (projGrading.{u} M)
      (MvPolynomial.X i), ρX A = a_sec l := fun l ↦ hρX_surj (a_sec l)
  choose A_away hA_away using hA_lift
  -- Open neighborhood `Ω = toSchemePoint ⁻¹' Dh` of `x₀`
  let Ω : Set (ComplexPoints toSpecX) :=
    ComplexPoints.toSchemePoint ⁻¹' (Dh : Set X)
  have hΩ_open : IsOpen Ω := Dh.is_open'.preimage eX.continuous_toSchemePoint
  have hx₀Ω : x₀ ∈ Ω := hx₀Dh
  -- Helper evaluating an element `P ∈ Away (X_i)` at `x`
  let evalAwayAt (P : HomogeneousLocalization.Away (projGrading.{u} M) (MvPolynomial.X i))
      (x : ComplexPoints toSpecX) : ℂ :=
    @dite ℂ
      ((cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x)).toSchemePoint ∈ Ui)
      (Classical.dec _)
      (fun hi ↦
        (projPointChartRingHom (cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x)) i hi P).down)
      (fun _ ↦ 0)
  have heval_cont : ∀ P, ContinuousOn (evalAwayAt P) Ω := by
    intro P
    exact (continuousOn_projPointChartRingHom i P).comp
      continuous_induced_dom.continuousOn
      (fun x hx ↦ by
        change (cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x)).toSchemePoint ∈ Ui
        have hEq : cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x) =
            ComplexPoints.map eX.hom eX.comm x :=
          (projComplexPointsEquiv M).left_inv _
        rw [hEq]
        exact hDh_le_W hx)
  -- Evaluation ring hom `xEv x U hxU : Γ(X, U) →+* ULift ℂ`
  let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
    Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let xEv (x : ComplexPoints toSpecX) (U : X.Opens) (hxU : x.toSchemePoint ∈ U) :
      Γ(X, U) →+* ULift.{u} ℂ :=
    (x.val.appLE U ⊤ (fun pt _ ↦ by
      obtain rfl : pt = default := Subsingleton.elim pt default
      exact hxU) ≫ eTop.hom).hom
  have hxEv_res : ∀ (x : ComplexPoints toSpecX) {U V : X.Opens} (hUV : U ≤ V)
      (hxU : x.toSchemePoint ∈ U) (s : Γ(X, V)),
      xEv x U hxU ((X.presheaf.map (homOfLE hUV).op).hom s) = xEv x V (hUV hxU) s := by
    intro x U V hUV hxU s
    have hmap : X.presheaf.map (homOfLE hUV).op ≫
        x.val.appLE U ⊤ (fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hxU) =
        x.val.appLE V ⊤ (fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hUV hxU) :=
      Scheme.Hom.map_appLE x.val _ (homOfLE hUV).op
    exact congrArg (fun m ↦ (m ≫ eTop.hom).hom s) hmap
  have hchart_ev :
      ∀ (x : ComplexPoints toSpecX) (K : ℕ) (k : Fin (K + 1))
        (hmap : X ⟶ ProjSpaceComplex.{u} K)
        (hcomm : hmap ≫ projSpaceToSpecC.{u} K = toSpecX)
        (hxK : x.toSchemePoint ∈ hmap ⁻¹ᵁ Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k))
        (Q : HomogeneousLocalization.Away (projGrading.{u} K) (MvPolynomial.X k)),
        projPointChartRingHom (ComplexPoints.map hmap hcomm x) k hxK Q =
          xEv x (hmap ⁻¹ᵁ Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)) hxK
            (((Proj.basicOpenIsoAway (projGrading.{u} K) (MvPolynomial.X k)
              (mem_projGrading_X K k) Nat.zero_lt_one).hom ≫
              hmap.app (Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k))).hom Q) := by
    intro x K k hmap hcomm hxK Q
    let Uk := Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
    let y := ComplexPoints.map hmap hcomm x
    let yLift := projPointChartLift y k hxK
    have hfac : yLift ≫ Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one = x.val ≫ hmap :=
      projPointChartLift_awayι y k hxK
    have hpre_eq :
        Spec.preimage yLift =
          (Scheme.ΓSpecIso _).inv ≫ yLift.appTop ≫ eTop.hom := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (Spec.preimage yLift)
      rw [Spec.map_preimage] at hnat
      have h1 : (Scheme.ΓSpecIso _).inv ≫ yLift.appTop =
          Spec.preimage yLift ≫ eTop.inv := hnat.symm
      rw [← Category.assoc, h1, Category.assoc, eTop.inv_hom_id, Category.comp_id]
    have htop_le : ⊤ ≤ (x.val ≫ hmap) ⁻¹ᵁ Uk := fun pt _ ↦ by
      obtain rfl : pt = default := Subsingleton.elim pt default
      exact hxK
    have haway_top : ⊤ ≤ (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one) ⁻¹ᵁ Uk := fun pt _ ↦ by
      have hr := Proj.opensRange_awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one
      change (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
        (mem_projGrading_X K k) Nat.zero_lt_one).base pt ∈
        Proj.basicOpen (projGrading.{u} K) (MvPolynomial.X k)
      rw [← hr]
      exact ⟨pt, rfl⟩
    have hcomp_eq :
        Proj.awayToSection (projGrading.{u} K) (MvPolynomial.X k) ≫
          hmap.app Uk ≫
          x.val.appLE (hmap ⁻¹ᵁ Uk) ⊤ (fun pt _ ↦ by
            obtain rfl : pt = default := Subsingleton.elim pt default
            exact hxK) ≫ eTop.hom =
        Spec.preimage yLift := by
      rw [hpre_eq, ← awayToSection_comp_awayι_appLE K k, Category.assoc]
      congr 1
      have h1 : (Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
          (mem_projGrading_X K k) Nat.zero_lt_one).appLE Uk ⊤ haway_top ≫
          yLift.appTop =
          (yLift ≫ Proj.awayι (projGrading.{u} K) (MvPolynomial.X k)
            (mem_projGrading_X K k) Nat.zero_lt_one).appLE Uk ⊤ (hfac.symm ▸ htop_le) := by
        rw [Scheme.Hom.comp_appLE yLift _ Uk ⊤ (hfac.symm ▸ htop_le),
          Scheme.Hom.appLE, Category.assoc]
        congr 1
        exact yLift.naturality (homOfLE haway_top).op
      have h2 : (x.val ≫ hmap).appLE Uk ⊤ htop_le =
          hmap.app Uk ≫ x.val.appLE (hmap ⁻¹ᵁ Uk) ⊤ (fun pt _ ↦ by
            obtain rfl : pt = default := Subsingleton.elim pt default
            exact hxK) := by
        rw [Scheme.Hom.comp_appLE x.val hmap Uk ⊤ htop_le]
      rw [← Category.assoc, ← Category.assoc, h1, ← h2]
      congr 1
      have hcongr_appLE : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
          (U : B.Opens) (V : A.Opens) (hf₁ : V ≤ f₁ ⁻¹ᵁ U),
          f₁.appLE U V hf₁ = f₂.appLE U V (h ▸ hf₁) := by
        rintro _ _ _ _ rfl _ _ _; rfl
      exact (hcongr_appLE hfac Uk ⊤ _).symm
    change (Spec.preimage yLift).hom Q = _
    rw [← hcomp_eq]
    rfl
  -- Compatibility of `evalAwayAt` and `projPointChartRingHom` with `xEv`
  have hW_ev : ∀ (x : ComplexPoints toSpecX) (hx : x ∈ Ω)
      (P : HomogeneousLocalization.Away (projGrading.{u} M) (MvPolynomial.X i)),
      ULift.up (evalAwayAt P x) = xEv x W (hDh_le_W hx) (ρX P) := by
    intro x hx P
    have hEq : cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x) =
        ComplexPoints.map eX.hom eX.comm x :=
      (projComplexPointsEquiv.{u} M).symm_apply_apply _
    have hxUi : (cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x)).toSchemePoint ∈ Ui := by
      rw [hEq]
      exact hDh_le_W hx
    dsimp only [evalAwayAt]
    split_ifs
    have hcongr : projPointChartRingHom
        (cpnToProjComplexPoints.{u} M (eX.analyticEmbedding x)) i hxUi P =
        projPointChartRingHom (ComplexPoints.map eX.hom eX.comm x) i (hDh_le_W hx) P := by
      revert hxUi
      rw [hEq]
      intro _
      rfl
    have h1 := hchart_ev x M i eX.hom eX.comm (hDh_le_W hx) P
    exact congrArg ULift.up (congrArg ULift.down (hcongr.trans h1))
  -- On `Ω`, `evalAwayAt H_away x ≠ 0`
  have hH_ne : ∀ x ∈ Ω, evalAwayAt H_away x ≠ 0 := by
    intro x hx h0
    have h1 := hW_ev x hx H_away
    rw [h0, hH_away] at h1
    have hx_basic : default ∈ SpecComplex.{u}.basicOpen ((x.val.app W).hom h) := by
      have hpre := Scheme.preimage_basicOpen x.val h
      have hmem : default ∈ x.val ⁻¹ᵁ X.basicOpen h := hx
      rwa [hpre] at hmem
    have hres_iso : IsIso (SpecComplex.{u}.presheaf.map
        (homOfLE (show ⊤ ≤ x.val ⁻¹ᵁ W from fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hDh_le_W hx)).op) := by
      have htop : x.val ⁻¹ᵁ W = ⊤ := eq_top_iff.mpr (fun pt _ ↦ by
        obtain rfl : pt = default := Subsingleton.elim pt default
        exact hDh_le_W hx)
      have h_eq : (homOfLE (show ⊤ ≤ x.val ⁻¹ᵁ W from fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default
          exact hDh_le_W hx)) = eqToHom htop.symm := rfl
      rw [h_eq]
      infer_instance
    have happ_zero : (x.val.app W).hom h = 0 := by
      have hcomp_zero : ((x.val.app W ≫
          SpecComplex.{u}.presheaf.map (homOfLE (show ⊤ ≤ x.val ⁻¹ᵁ W from fun pt _ ↦ by
            obtain rfl : pt = default := Subsingleton.elim pt default
            exact hDh_le_W hx)).op ≫ eTop.hom)).hom h = 0 := h1.symm
      have hinj1 : Function.Injective eTop.hom.hom :=
        (ConcreteCategory.bijective_of_isIso eTop.hom).1
      have hinj2 : Function.Injective (SpecComplex.{u}.presheaf.map
          (homOfLE (show ⊤ ≤ x.val ⁻¹ᵁ W from fun pt _ ↦ by
            obtain rfl : pt = default := Subsingleton.elim pt default
            exact hDh_le_W hx)).op).hom :=
        (ConcreteCategory.bijective_of_isIso _).1
      apply hinj2
      apply hinj1
      simpa using hcomp_zero
    rw [happ_zero, Scheme.basicOpen_zero] at hx_basic
    exact hx_basic
  -- Explicit rational formula for `projPointChartVec (g x) j _ l` on `Ω`
  have hcoord_eq : ∀ x (hx : x ∈ Ω) (l : Fin (N + 1)),
      projPointChartVec (ComplexPoints.map g hg x) j (hDh_le_V hx) l =
        evalAwayAt (A_away l) x / (evalAwayAt H_away x) ^ (k_exp l) := by
    intro x hx l
    have hspec := congrArg (xEv x Dh hx) (ha_spec l)
    rw [map_mul, hxEv_res x hDh_le_W hx, hxEv_res x hDh_le_W hx, map_pow] at hspec
    rw [← hH_away, ← hA_away l, ← hW_ev x hx H_away, ← hW_ev x hx (A_away l)] at hspec
    have hψ_ev : xEv x Dh hx (ψ (coordRatio.{u} N j l)) =
        projPointChartRingHom (ComplexPoints.map g hg x) j (hDh_le_V hx)
          (coordRatio.{u} N j l) := by
      rw [hchart_ev x N j g hg (hDh_le_V hx) (coordRatio.{u} N j l)]
      exact hxEv_res x hDh_le_V hx _
    rw [hψ_ev, ulift_pow_eq] at hspec
    have hdown := congrArg ULift.down hspec
    change (evalAwayAt H_away x) ^ (k_exp l) *
      projPointChartVec (ComplexPoints.map g hg x) j (hDh_le_V hx) l =
      evalAwayAt (A_away l) x at hdown
    rw [mul_comm] at hdown
    exact eq_div_of_mul_eq (pow_ne_zero (k_exp l) (hH_ne x hx)) hdown
  -- Conclude continuity at `x₀`
  let vMap : ComplexPoints toSpecX → (Fin (N + 1) → ℂ) :=
    fun x l ↦ evalAwayAt (A_away l) x / (evalAwayAt H_away x) ^ (k_exp l)
  have hvMap_cont : ContinuousOn vMap Ω := by
    rw [continuousOn_pi]
    intro l
    exact (heval_cont (A_away l)).div ((heval_cont H_away).pow (k_exp l))
      (fun x hx ↦ pow_ne_zero (k_exp l) (hH_ne x hx))
  have hvMap_ne : ∀ x ∈ Ω, vMap x ≠ 0 := by
    intro x hx hv0
    have hl := congrFun hv0 j
    dsimp only [vMap] at hl
    rw [← hcoord_eq x hx j] at hl
    have hself := projPointChartVec_self (ComplexPoints.map g hg x) j (hDh_le_V hx)
    rw [hself] at hl
    exact one_ne_zero hl
  have hF_on : Set.EqOn
      (fun x : ComplexPoints toSpecX ↦ projComplexPointsToCPN N (ComplexPoints.map g hg x))
      (fun x : ComplexPoints toSpecX ↦
        @dite (ComplexProjectiveSpace N) (x ∈ Ω) (Classical.dec _)
          (fun hx ↦ Projectivization.mk ℂ (vMap x) (hvMap_ne x hx))
          (fun _ ↦ projComplexPointsToCPN N (ComplexPoints.map g hg x₀)))
      Ω := by
    intro x hx
    dsimp only
    split_ifs
    rw [projComplexPointsToCPN_eq_mk_chartVec (ComplexPoints.map g hg x) j (hDh_le_V hx)]
    congr 1
    ext l
    exact hcoord_eq x hx l
  have hcont_rhs : ContinuousOn
      (fun x : ComplexPoints toSpecX ↦
        @dite (ComplexProjectiveSpace N) (x ∈ Ω) (Classical.dec _)
          (fun hx ↦ Projectivization.mk ℂ (vMap x) (hvMap_ne x hx))
          (fun _ ↦ projComplexPointsToCPN N (ComplexPoints.map g hg x₀)))
      Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq :
        Ω.domRestrict (fun x : ComplexPoints toSpecX ↦
          @dite (ComplexProjectiveSpace N) (x ∈ Ω) (Classical.dec _)
            (fun hx ↦ Projectivization.mk ℂ (vMap x) (hvMap_ne x hx))
            (fun _ ↦ projComplexPointsToCPN N (ComplexPoints.map g hg x₀))) =
        fun x : Ω ↦ Projectivization.mk ℂ (vMap x.val) (hvMap_ne x.val x.property) := by
      funext x
      change @dite (ComplexProjectiveSpace N) (x.val ∈ Ω) (Classical.dec _) _ _ = _
      have hx' : x.val ∈ Ω := x.property
      split_ifs
      rfl
    rw [hEq]
    exact Projectivization.continuous_mk (continuousOn_iff_continuous_domRestrict.mp hvMap_cont)
      (fun x ↦ hvMap_ne x.val x.property)
  exact (hcont_rhs.congr hF_on).continuousAt (hΩ_open.mem_nhds hx₀Ω)

/-- **Independence of Projective Embedding**: any two closed immersions `e₁ : X ↪ ℙ^{N₁}_ℂ` and
`e₂ : X ↪ ℙ^{N₂}_ℂ` over `Spec ℂ` induce the **exact same** complex analytic topology on
`ComplexPoints toSpecC`. -/
theorem ProjectiveEmbedding.analyticTopology_eq {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (e₁ e₂ : ProjectiveEmbedding toSpecC) :
    e₁.analyticTopology = e₂.analyticTopology := by
  have h12 : @Continuous _ _ e₁.analyticTopology e₂.analyticTopology id := by
    have h := ProjectiveEmbedding.continuous_map e₁ e₂ (𝟙 X) (Category.id_comp toSpecC)
    have hEq : ComplexPoints.map (𝟙 X) (Category.id_comp toSpecC) = id := by
      funext x
      exact ComplexPoints.map_id toSpecC x
    rw [hEq] at h
    exact h
  have h21 : @Continuous _ _ e₂.analyticTopology e₁.analyticTopology id := by
    have h := ProjectiveEmbedding.continuous_map e₂ e₁ (𝟙 X) (Category.id_comp toSpecC)
    have hEq : ComplexPoints.map (𝟙 X) (Category.id_comp toSpecC) = id := by
      funext x
      exact ComplexPoints.map_id toSpecC x
    rw [hEq] at h
    exact h
  exact le_antisymm (continuous_id_iff_le.mp h12) (continuous_id_iff_le.mp h21)

/-- **Canonical Complex Analytic Topology (`canonicalAnalyticTopology`)**:
For any projective `Spec ℂ`-scheme `[IsProjectiveOverSpecC toSpecC]`, the complex analytic
Euclidean topology on `ComplexPoints toSpecC`, canonically independent of the choice of projective
embedding (see `canonicalAnalyticTopology_eq`). -/
@[instance_reducible]
def canonicalAnalyticTopology {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    [h : IsProjectiveOverSpecC toSpecC] : TopologicalSpace (ComplexPoints toSpecC) :=
  (Classical.choice h.exists_closedImmersion).analyticTopology

/-- Canonical `TopologicalSpace` instance on `ComplexPoints toSpecC` for every projective
`Spec ℂ`-scheme. Completely eliminates any free `TopologicalSpace` parameter (and hence the
discrete-topology `⊥` trap). -/
instance instTopologicalSpaceComplexPointsOfProjective {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [IsProjectiveOverSpecC toSpecC] :
    TopologicalSpace (ComplexPoints toSpecC) :=
  canonicalAnalyticTopology toSpecC

/-- `canonicalAnalyticTopology toSpecC` equals `e.analyticTopology` for **every** projective
embedding `e : ProjectiveEmbedding toSpecC`. -/
theorem canonicalAnalyticTopology_eq {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    canonicalAnalyticTopology toSpecC = e.analyticTopology :=
  ProjectiveEmbedding.analyticTopology_eq _ e

/-- Every projective complex variety's canonical analytic space `ComplexPoints toSpecC` is
**compact**. -/
instance instCompactSpaceComplexPointsOfProjective {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [h : IsProjectiveOverSpecC toSpecC] :
    CompactSpace (ComplexPoints toSpecC) :=
  (Classical.choice h.exists_closedImmersion).isClosedEmbedding_analyticEmbedding.compactSpace

/-- Every projective complex variety's canonical analytic space `ComplexPoints toSpecC` is
**Hausdorff** (`T2Space`). -/
instance instT2SpaceComplexPointsOfProjective {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [h : IsProjectiveOverSpecC toSpecC] :
    T2Space (ComplexPoints toSpecC) :=
  (Classical.choice h.exists_closedImmersion).isClosedEmbedding_analyticEmbedding
    |>.isEmbedding.t2Space

/-- **Derived Zariski Continuity** for every projective `Spec ℂ`-scheme. -/
theorem continuous_toSchemePoint_of_isProjective {X : Scheme.{u}}
    (toSpecC : X ⟶ SpecComplex.{u}) [h : IsProjectiveOverSpecC toSpecC] :
    Continuous (ComplexPoints.toSchemePoint (toSpecC := toSpecC)) :=
  (Classical.choice h.exists_closedImmersion).continuous_toSchemePoint

/-- **Derived Functorial Continuity**: every `Spec ℂ`-morphism `f : X ⟶ Y` between projective
schemes is automatically continuous on `ℂ`-points with their canonical analytic topologies. -/
theorem continuous_map_of_isProjective {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [hX : IsProjectiveOverSpecC toSpecX] [hY : IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    Continuous (ComplexPoints.map f hf) :=
  ProjectiveEmbedding.continuous_map
    (Classical.choice hX.exists_closedImmersion)
    (Classical.choice hY.exists_closedImmersion) f hf

/-- **Homeomorphism `ℙ^N_ℂ(ℂ) ≃ₜ ℂℙ^N`**:
The canonical analytic space `ComplexPoints (projSpaceToSpecC.{u} N)` of `ℙ^N_ℂ` is canonically
homeomorphic to `ComplexProjectiveSpace N = ℙ ℂ (Fin (N + 1) → ℂ)`. -/
def projSpaceCanonicalHomeomorph (N : ℕ) :
    ComplexPoints (projSpaceToSpecC.{u} N) ≃ₜ ComplexProjectiveSpace N :=
  have htop : canonicalAnalyticTopology (projSpaceToSpecC.{u} N) =
      TopologicalSpace.induced (projComplexPointsEquiv.{u} N) inferInstance := by
    rw [canonicalAnalyticTopology_eq (projSpaceProjEmbedding.{u} N)]
    dsimp [ProjectiveEmbedding.analyticTopology, ProjectiveEmbedding.analyticEmbedding,
      projSpaceProjEmbedding]
    have hEq : projComplexPointsToCPN N ∘ ComplexPoints.map (𝟙 _) (Category.id_comp _) =
        (projComplexPointsEquiv.{u} N : _ → _) := by
      funext x
      rw [projComplexPointsEquiv_apply, Function.comp_apply, ComplexPoints.map_id]
    rw [hEq]
  { toEquiv := projComplexPointsEquiv.{u} N
    continuous_toFun := by
      change @Continuous _ _ (canonicalAnalyticTopology (projSpaceToSpecC.{u} N)) _ _
      rw [htop]
      exact continuous_induced_dom
    continuous_invFun := by
      change @Continuous _ _ _ (canonicalAnalyticTopology (projSpaceToSpecC.{u} N)) _
      rw [htop, continuous_induced_rng]
      have hEq : (fun y ↦ projComplexPointsEquiv.{u} N ((projComplexPointsEquiv.{u} N).symm y)) =
          id := by
        funext y
        exact (projComplexPointsEquiv.{u} N).apply_symm_apply y
      change Continuous (fun y ↦ projComplexPointsEquiv.{u} N
        ((projComplexPointsEquiv.{u} N).symm y))
      rw [hEq]
      exact continuous_id }

/-- **Elimination of the Discrete-Topology Trap**:
For every `N ≥ 1`, the canonical analytic topology on `ComplexPoints (projSpaceToSpecC.{u} N)`
is connected and **provably non-discrete** (`¬ DiscreteTopology`). -/
theorem not_discreteTopology_projSpaceComplex {N : ℕ} (hN : 1 ≤ N) :
    ¬ DiscreteTopology (ComplexPoints (projSpaceToSpecC.{u} N)) := by
  intro hdisc
  have : DiscreteTopology (ComplexProjectiveSpace N) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    have hopen : IsOpen ({(projSpaceCanonicalHomeomorph.{u} N).symm y} :
        Set (ComplexPoints (projSpaceToSpecC.{u} N))) := isOpen_discrete _
    have hpre : (projSpaceCanonicalHomeomorph.{u} N).symm ⁻¹'
        {(projSpaceCanonicalHomeomorph.{u} N).symm y} = {y} := by
      ext z
      simp
    rw [← hpre]
    exact hopen.preimage (projSpaceCanonicalHomeomorph.{u} N).symm.continuous
  exact not_discreteTopology_complexProjectiveSpace hN this

instance instConnectedSpaceProjSpaceComplex (N : ℕ) :
    ConnectedSpace (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  (projSpaceCanonicalHomeomorph.{u} N).symm.surjective.connectedSpace
    (projSpaceCanonicalHomeomorph.{u} N).symm.continuous

-- === SECTION 6: Closed Subschemes, Isomorphisms & Projective Analytification Closure ===

/-- Composing a closed immersion `i : Z ⟶ X` with a projective embedding `e : X ↪ ℙ^N_ℂ`
produces a projective embedding of `Z` into the same ambient `ℙ^N_ℂ`. -/
def ProjectiveEmbedding.compClosedImmersion {Z X : Scheme.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecZ)
    (e : ProjectiveEmbedding toSpecX) : ProjectiveEmbedding toSpecZ where
  ambientDim := e.ambientDim
  hom := i ≫ e.hom
  comm := by rw [Category.assoc, e.comm, hi]

/-- Every closed subscheme `i : Z ⟶ X` of a projective `Spec ℂ`-scheme `X` is projective
over `Spec ℂ`. -/
theorem isProjectiveOverSpecC_of_isClosedImmersion {Z X : Scheme.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecZ)
    [hX : IsProjectiveOverSpecC toSpecX] :
    IsProjectiveOverSpecC toSpecZ :=
  ⟨hX.exists_closedImmersion.map fun e ↦ e.compClosedImmersion i hi⟩

/-- Projectivity over `Spec ℂ` is invariant under `Spec ℂ`-scheme isomorphisms. -/
theorem isProjectiveOverSpecC_of_iso {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    (e : X ≅ Y) (he : e.hom ≫ toSpecY = toSpecX)
    [IsProjectiveOverSpecC toSpecY] :
    IsProjectiveOverSpecC toSpecX :=
  isProjectiveOverSpecC_of_isClosedImmersion e.hom he

/-- Every closed immersion `i : Z ⟶ X` between projective `Spec ℂ`-schemes induces a topological
closed embedding `i(ℂ) : Z(ℂ) ↪ X(ℂ)` with respect to their canonical analytic topologies. -/
theorem isClosedEmbedding_map_of_isClosedImmersion {Z X : Scheme.{u}}
    {toSpecZ : Z ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecZ] [hX : IsProjectiveOverSpecC toSpecX]
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i ≫ toSpecX = toSpecZ) :
    IsClosedEmbedding (ComplexPoints.map i hi) := by
  let eX := Classical.choice hX.exists_closedImmersion
  let eZ := eX.compClosedImmersion i hi
  have htopZ : canonicalAnalyticTopology toSpecZ = eZ.analyticTopology :=
    canonicalAnalyticTopology_eq eZ
  have htopX : canonicalAnalyticTopology toSpecX = eX.analyticTopology :=
    canonicalAnalyticTopology_eq eX
  change @IsClosedEmbedding _ _ (canonicalAnalyticTopology toSpecZ)
    (canonicalAnalyticTopology toSpecX) (ComplexPoints.map i hi)
  rw [htopZ, htopX]
  let : TopologicalSpace (ComplexPoints toSpecZ) := eZ.analyticTopology
  let : TopologicalSpace (ComplexPoints toSpecX) := eX.analyticTopology
  have hcomp_eq : eX.analyticEmbedding ∘ ComplexPoints.map i hi = eZ.analyticEmbedding := by
    funext z
    change projComplexPointsToCPN eX.ambientDim
      (ComplexPoints.map eX.hom eX.comm (ComplexPoints.map i hi z)) = _
    rw [← ComplexPoints.map_comp i eX.hom hi eX.comm z]
    rfl
  have hclosedZ : IsClosedEmbedding eZ.analyticEmbedding := eZ.isClosedEmbedding_analyticEmbedding
  have hclosedX : IsClosedEmbedding eX.analyticEmbedding := eX.isClosedEmbedding_analyticEmbedding
  have hcont : Continuous (ComplexPoints.map i hi) :=
    ProjectiveEmbedding.continuous_map eZ eX i hi
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont
    (ComplexPoints.map_injective_of_mono i hi) ?_
  intro s hs
  rw [hclosedX.isClosed_iff_image_isClosed, ← Set.image_comp, hcomp_eq]
  exact hclosedZ.isClosedMap s hs

/-- Every `Spec ℂ`-scheme isomorphism `e : X ≅ Y` between projective schemes induces a canonical
homeomorphism `X(ℂ) ≃ₜ Y(ℂ)` on complex points. -/
def homeomorph_of_iso_of_isProjective {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (e : X ≅ Y) (he : e.hom ≫ toSpecY = toSpecX) :
    ComplexPoints toSpecX ≃ₜ ComplexPoints toSpecY :=
  have he_inv : e.inv ≫ toSpecX = toSpecY := by
    rw [← he, e.inv_hom_id_assoc]
  { toFun := ComplexPoints.map e.hom he
    invFun := ComplexPoints.map e.inv he_inv
    left_inv := fun x ↦ by
      rw [← ComplexPoints.map_comp e.hom e.inv he he_inv x]
      ext
      simp [ComplexPoints.map]
    right_inv := fun y ↦ by
      rw [← ComplexPoints.map_comp e.inv e.hom he_inv he y]
      ext
      simp [ComplexPoints.map]
    continuous_toFun := continuous_map_of_isProjective e.hom he
    continuous_invFun := continuous_map_of_isProjective e.inv he_inv }

-- === SECTION 7: Smoothness of ℙ^N_ℂ (SmoothOfRelativeDimension N) & Affine Euclidean ℂ^N Charts ===

/-- The structural ring homomorphism `ULift ℂ →+* (ℂ[X₀,...,X_N]_{X_i})₀` on standard chart `i`. -/
def complexToAwayHom (N : ℕ) (i : Fin (N + 1)) :
    ULift.{u} ℂ →+* HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) :=
  (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) (.powers (MvPolynomial.X i))).comp
    (degZeroRingEquiv.{u} N).toRingHom

/-- Dehomogenization ring homomorphism `ℂ[X₀,...,X_N] →+* ℂ[t_j | j ≠ i]` setting `X_i ↦ 1`. -/
def dehomogProjRingHom (N : ℕ) (i : Fin (N + 1)) :
    ProjRing.{u} N →+* MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ) :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j : Fin (N + 1) ↦ if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

lemma dehomogProjRingHom_C (N : ℕ) (i : Fin (N + 1)) (c : ULift.{u} ℂ) :
    dehomogProjRingHom.{u} N i (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ c

lemma dehomogProjRingHom_X_self (N : ℕ) (i : Fin (N + 1)) :
    dehomogProjRingHom.{u} N i (MvPolynomial.X i) = 1 := by
  simp [dehomogProjRingHom]

lemma dehomogProjRingHom_X_ne (N : ℕ) {i j : Fin (N + 1)} (hij : j ≠ i) :
    dehomogProjRingHom.{u} N i (MvPolynomial.X j) = MvPolynomial.X ⟨j, hij⟩ := by
  simp [dehomogProjRingHom, hij]

/-- Dehomogenization ring homomorphism `(ℂ[X₀,...,X_N]_{X_i})₀ →+* ℂ[t_j | j ≠ i]`. -/
def awayToMvPolyHom (N : ℕ) (i : Fin (N + 1)) :
    HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) →+*
      MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ) :=
  (IsLocalization.Away.lift (x := (MvPolynomial.X i : ProjRing.{u} N))
    (g := dehomogProjRingHom.{u} N i)
    (by rw [dehomogProjRingHom_X_self]; exact isUnit_one)).comp
    (algebraMap (HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i : ProjRing.{u} N)))

lemma awayToMvPolyHom_fromZero (N : ℕ) (i : Fin (N + 1)) (c : projGrading.{u} N 0) :
    awayToMvPolyHom.{u} N i
      (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) (.powers (MvPolynomial.X i)) c) =
      MvPolynomial.C ((degZeroRingEquiv.{u} N).symm c) := by
  change IsLocalization.Away.lift (x := (MvPolynomial.X i : ProjRing.{u} N))
    (g := dehomogProjRingHom.{u} N i)
    (by rw [dehomogProjRingHom_X_self]; exact isUnit_one)
    (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
      (.powers (MvPolynomial.X i)) c).val = _
  rw [val_fromZeroRingHom, Localization.mk_one_eq_algebraMap]
  dsimp only [IsLocalization.Away.lift]
  rw [IsLocalization.lift_eq]
  have hc : c.val = MvPolynomial.C ((degZeroRingEquiv.{u} N).symm c) :=
    congrArg Subtype.val ((degZeroRingEquiv.{u} N).apply_symm_apply c).symm
  rw [hc, dehomogProjRingHom_C]

lemma awayToMvPolyHom_coordRatio (N : ℕ) (i j : Fin (N + 1)) :
    awayToMvPolyHom.{u} N i (coordRatio.{u} N i j) =
      if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩ := by
  let g : Localization.Away (MvPolynomial.X i : ProjRing.{u} N) →+*
      MvPolynomial { k : Fin (N + 1) // k ≠ i } (ULift.{u} ℂ) :=
    IsLocalization.Away.lift (x := (MvPolynomial.X i : ProjRing.{u} N))
      (g := dehomogProjRingHom.{u} N i)
      (by rw [dehomogProjRingHom_X_self]; exact isUnit_one)
  have hg_eq : ∀ r : ProjRing.{u} N,
      g (algebraMap (ProjRing.{u} N) (Localization.Away (MvPolynomial.X i : ProjRing.{u} N)) r) =
        dehomogProjRingHom.{u} N i r := fun r ↦ IsLocalization.Away.lift_eq _ _ r
  have hmul :
      awayToMvPolyHom.{u} N i (coordRatio.{u} N i j) * 1 =
        dehomogProjRingHom.{u} N i (MvPolynomial.X j) := by
    change g (coordRatio.{u} N i j).val * 1 = _
    rw [← dehomogProjRingHom_X_self N i, ← hg_eq (MvPolynomial.X i), ← map_mul, mul_comm,
      coordRatio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    let xi1 : Submonoid.powers (MvPolynomial.X i : ProjRing.{u} N) :=
      ⟨(MvPolynomial.X i) ^ 1, (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩
    have hxi1 : (xi1 : ProjRing.{u} N) = MvPolynomial.X i := pow_one _
    have hspec :
        algebraMap (ProjRing.{u} N) (Localization.Away (MvPolynomial.X i : ProjRing.{u} N))
            (xi1 : ProjRing.{u} N) *
          IsLocalization.mk' (Localization.Away (MvPolynomial.X i : ProjRing.{u} N))
            (MvPolynomial.X j) xi1 =
        algebraMap (ProjRing.{u} N) (Localization.Away (MvPolynomial.X i : ProjRing.{u} N))
          (MvPolynomial.X j) :=
      IsLocalization.mk'_spec' (Localization.Away (MvPolynomial.X i : ProjRing.{u} N))
        (MvPolynomial.X j) xi1
    rw [hxi1] at hspec
    change g (algebraMap (ProjRing.{u} N)
        (Localization.Away (MvPolynomial.X i : ProjRing.{u} N)) (MvPolynomial.X i) *
      IsLocalization.mk' (Localization.Away (MvPolynomial.X i : ProjRing.{u} N))
        (MvPolynomial.X j) xi1) = _
    rw [hspec, hg_eq]
  rw [mul_one] at hmul
  rw [hmul]
  by_cases hji : j = i
  · subst hji
    simp [dehomogProjRingHom_X_self]
  · simp [hji, dehomogProjRingHom_X_ne N hji]

/-- Forward ring homomorphism `ℂ[t_j | j ≠ i] →+* (ℂ[X₀,...,X_N]_{X_i})₀`. -/
def mvPolyToAwayHom (N : ℕ) (i : Fin (N + 1)) :
    MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ) →+*
      HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom (complexToAwayHom.{u} N i) (fun j ↦ coordRatio.{u} N i j.val)

lemma awayToMvPoly_comp_mvPolyToAway (N : ℕ) (i : Fin (N + 1)) :
    (awayToMvPolyHom.{u} N i).comp (mvPolyToAwayHom.{u} N i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mvPolyToAwayHom,
      MvPolynomial.eval₂Hom_C, complexToAwayHom]
    rw [awayToMvPolyHom_fromZero]
    change MvPolynomial.C ((degZeroRingEquiv.{u} N).symm (degZeroRingEquiv.{u} N c)) = _
    rw [(degZeroRingEquiv.{u} N).symm_apply_apply]
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mvPolyToAwayHom,
      MvPolynomial.eval₂Hom_X']
    rw [awayToMvPolyHom_coordRatio]
    simp [j.property]

lemma mvPolyToAway_comp_awayToMvPoly (N : ℕ) (i : Fin (N + 1)) :
    (mvPolyToAwayHom.{u} N i).comp (awayToMvPolyHom.{u} N i) = RingHom.id _ := by
  apply away_ringHom_ext N i
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mvPolyToAwayHom]
    rw [awayToMvPolyHom_fromZero, MvPolynomial.eval₂Hom_C]
    change HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N) _
      ((degZeroRingEquiv.{u} N) ((degZeroRingEquiv.{u} N).symm c)) = _
    rw [(degZeroRingEquiv.{u} N).apply_symm_apply]
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mvPolyToAwayHom]
    rw [awayToMvPolyHom_coordRatio]
    by_cases hji : j = i
    · subst hji
      simp [coordRatio_self]
    · simp [hji]

/-- Ring isomorphism `ℂ[t_j | j ≠ i] ≃+* (ℂ[X₀,...,X_N]_{X_i})₀` identifying the standard affine
chart `D₊(X_i) ⊂ ℙ^N_ℂ` with affine `N`-space `𝔸^N_ℂ`. -/
def mvPolyEquivAway (N : ℕ) (i : Fin (N + 1)) :
    MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ) ≃+*
      HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) where
  toFun := mvPolyToAwayHom.{u} N i
  invFun := awayToMvPolyHom.{u} N i
  left_inv p := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway.{u} N i) p
  right_inv z := RingHom.congr_fun (mvPolyToAway_comp_awayToMvPoly.{u} N i) z
  map_mul' := (mvPolyToAwayHom.{u} N i).map_mul
  map_add' := (mvPolyToAwayHom.{u} N i).map_add

lemma mvPolyEquivAway_C (N : ℕ) (i : Fin (N + 1)) (c : ULift.{u} ℂ) :
    mvPolyEquivAway.{u} N i (MvPolynomial.C c) = complexToAwayHom.{u} N i c :=
  MvPolynomial.eval₂Hom_C (complexToAwayHom.{u} N i)
    (fun j : { j : Fin (N + 1) // j ≠ i } ↦ coordRatio.{u} N i j.val) c

/-- **Smoothness of Complex Projective Space (`ℙ^N_ℂ`)**:
For every `N : ℕ`, `projSpaceToSpecC.{u} N : ℙ^N_ℂ ⟶ Spec ℂ` is **smooth of relative dimension `N`**
(`AlgebraicGeometry.SmoothOfRelativeDimension N`), verified by showing every standard affine chart
`D₊(X_i)` is `Spec ℂ`-isomorphic to `𝔸^N_ℂ = Spec(ℂ[t_j | j ≠ i])`. -/
instance instSmoothOfRelativeDimensionProjSpace (N : ℕ) :
    SmoothOfRelativeDimension N (projSpaceToSpecC.{u} N) where
  exists_isStandardSmoothOfRelativeDimension x := by
    have htop :
        ⨆ i : Fin (N + 1), Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top' (projGrading.{u} N) MvPolynomial.X
        (fun i ↦ ⟨1, mem_projGrading_X N i⟩) (adjoin_X_eq_top.{u} N)
    have hx_mem : x ∈ ⨆ i : Fin (N + 1), Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := by
      rw [htop]
      trivial
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_mem
    let Ui : (ProjSpaceComplex.{u} N).Opens := Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    have hUi_le : Ui ≤ (projSpaceToSpecC.{u} N) ⁻¹ᵁ ⊤ := le_top
    refine ⟨⊤, isAffineOpen_top SpecComplex.{u}, Ui, hUi_aff, hxi, hUi_le, ?_⟩
    -- Identify `Γ(SpecComplex, ⊤) ⟶ Γ(ℙ^N, Ui)` with `ULift ℂ ⟶ ℂ[t_j | j ≠ i]`
    let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
      Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let eUi : CommRingCat.of (HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i)) ≅
        Γ(ProjSpaceComplex.{u} N, Ui) :=
      Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    let awayι := Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    have hle_away : ⊤ ≤ awayι ⁻¹ᵁ Ui := fun pt _ ↦ by
      have hr := Proj.opensRange_awayι (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
      change awayι.base pt ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      rw [← hr]
      exact ⟨pt, rfl⟩
    have hcomp_scheme :
        awayι ≫ projSpaceToSpecC.{u} N =
          Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} N i)) := by
      dsimp [awayι, projSpaceToSpecC, complexToAwayHom]
      rw [Proj.awayι_toSpecZero_assoc (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one, ← Spec.map_comp]
      rfl
    have hsq_cat :
        eTop.inv ≫ (projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le =
          CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom := by
      have happ_top :
          (projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
            (Spec.map (CommRingCat.ofHom (complexToAwayHom.{u} N i))).appTop := by
        have hcomp_app :
            (projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le ≫ awayι.appLE Ui ⊤ hle_away =
              (awayι ≫ projSpaceToSpecC.{u} N).appLE ⊤ ⊤ le_top := by
          rw [Scheme.Hom.comp_appLE awayι (projSpaceToSpecC.{u} N) ⊤ ⊤ le_top,
            Scheme.Hom.appLE, Category.assoc]
          congr 1
          exact Scheme.Hom.map_appLE awayι hle_away (homOfLE hUi_le).op
        rw [hcomp_app]
        have hcongr : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂)
            (U : B.Opens) (V : A.Opens) (hf₁ : V ≤ f₁ ⁻¹ᵁ U),
            f₁.appLE U V hf₁ = f₂.appLE U V (h ▸ hf₁) := by
          rintro _ _ _ _ rfl _ _ _; rfl
        have happ_top_eq : ∀ {A B : Scheme.{u}} (f : A ⟶ B), f.appLE ⊤ ⊤ le_top = f.appTop := by
          intro A B f
          have hmap :
              A.presheaf.map (homOfLE (le_top : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤)).op = 𝟙 Γ(A, ⊤) :=
            CategoryTheory.Functor.map_id A.presheaf (Opposite.op (⊤ : A.Opens))
          exact (congrArg (fun m ↦ f.app ⊤ ≫ m) hmap).trans (Category.comp_id _)
        exact (hcongr hcomp_scheme ⊤ ⊤ le_top).trans (happ_top_eq _)
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (complexToAwayHom.{u} N i))
      have hcancel :
          (eTop.inv ≫ (projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le) ≫ awayι.appLE Ui ⊤ hle_away =
            (CommRingCat.ofHom (complexToAwayHom.{u} N i) ≫ eUi.hom) ≫
              awayι.appLE Ui ⊤ hle_away := by
        rw [Category.assoc, happ_top, ← hnat, Category.assoc]
        congr 1
        exact (awayToSection_comp_awayι_appLE.{u} N i).symm
      have : IsIso (awayι.appLE Ui ⊤ hle_away) := by
        have h1 := awayToSection_comp_awayι_appLE.{u} N i
        have : IsIso (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i)) :=
          inferInstanceAs (IsIso eUi.hom)
        have : IsIso (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i) ≫
            awayι.appLE Ui ⊤ hle_away) := by
          rw [h1]
          infer_instance
        exact IsIso.of_isIso_comp_left
          (Proj.awayToSection (projGrading.{u} N) (MvPolynomial.X i))
          (awayι.appLE Ui ⊤ hle_away)
      exact (cancel_mono (awayι.appLE Ui ⊤ hle_away)).mp hcancel
    -- Transfer `IsStandardSmoothOfRelativeDimension N` from `MvPolynomial`
    have hcard : Nat.card { j : Fin (N + 1) // j ≠ i } = N := by
      rw [Nat.card_eq_fintype_card]
      let eIdx : Fin N ≃ { j : Fin (N + 1) // j ≠ i } :=
        Equiv.ofBijective (fun k : Fin N ↦ ⟨i.succAbove k, Fin.succAbove_ne i k⟩)
          ⟨fun a b hab ↦ Fin.succAbove_right_injective (congrArg Subtype.val hab),
           fun ⟨j, hj⟩ ↦ by
             obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
             exact ⟨k, Subtype.ext hk⟩⟩
      rw [← Fintype.card_congr eIdx, Fintype.card_fin]
    have hpoly :
        RingHom.IsStandardSmoothOfRelativeDimension N
          (algebraMap (ULift.{u} ℂ)
            (MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ))) := by
      rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
      have hmv := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial
        (ULift.{u} ℂ) { j : Fin (N + 1) // j ≠ i }
      rwa [hcard] at hmv
    let eR : ULift.{u} ℂ ≃+* Γ(SpecComplex.{u}, ⊤) := eTop.symm.commRingCatIsoToRingEquiv
    let eS : MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ) ≃+*
        Γ(ProjSpaceComplex.{u} N, Ui) :=
      (mvPolyEquivAway.{u} N i).trans eUi.commRingCatIsoToRingEquiv
    have hcomm :
        ((projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le).hom.comp eR.toRingHom =
          eS.toRingHom.comp
            (algebraMap (ULift.{u} ℂ)
              (MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ))) := by
      ext c
      have h1 := congrArg (fun m ↦ m.hom c) hsq_cat
      change ((projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le).hom (eTop.inv.hom c) =
        eUi.hom.hom (mvPolyEquivAway.{u} N i (MvPolynomial.C c))
      rw [mvPolyEquivAway_C]
      exact h1
    have hcomp_sm :
        RingHom.IsStandardSmoothOfRelativeDimension N
          (eS.toRingHom.comp
            (algebraMap (ULift.{u} ℂ)
              (MvPolynomial { j : Fin (N + 1) // j ≠ i } (ULift.{u} ℂ)))) :=
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eS hpoly
    rw [← hcomm] at hcomp_sm
    have hfinal :
        RingHom.IsStandardSmoothOfRelativeDimension N
          ((((projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le).hom.comp eR.toRingHom).comp
            eR.symm.toRingHom) :=
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ eR.symm hcomp_sm
    have hcancel_eR :
        (((projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le).hom.comp eR.toRingHom).comp
          eR.symm.toRingHom =
          ((projSpaceToSpecC.{u} N).appLE ⊤ Ui hUi_le).hom := by
      ext a
      simp
    rwa [hcancel_eR] at hfinal

/-- The `i`-th standard affine open chart `D₊(X_i) ⊂ ℙ^N_ℂ`. -/
def projBasicOpen (N : ℕ) (i : Fin (N + 1)) : (ProjSpaceComplex.{u} N).Opens :=
  Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)

/-- **Standard Affine Euclidean Chart Homeomorphism `D₊(X_i)(ℂ) ≃ₜ ℂ^N`**:
On every standard affine chart `D₊(X_i) ⊂ ℙ^N_ℂ`, the canonical projective analytic topology
`canonicalAnalyticTopology (projSpaceToSpecC.{u} N)` restricts to a homeomorphism with Euclidean
complex space `Fin N → ℂ`. -/
def projChartHomeomorph (N : ℕ) (i : Fin (N + 1)) :
    { x : ComplexPoints (projSpaceToSpecC.{u} N) //
      x.toSchemePoint ∈ projBasicOpen.{u} N i } ≃ₜ
      (Fin N → ℂ) := by
  change { x : ComplexPoints (projSpaceToSpecC.{u} N) //
      x.toSchemePoint ∈ Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) } ≃ₜ (Fin N → ℂ)
  let Ui := Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i)
  let toFun : { x : ComplexPoints (projSpaceToSpecC.{u} N) // x.toSchemePoint ∈ Ui } →
      (Fin N → ℂ) :=
    fun x k ↦ projPointChartVec x.val i x.property (i.succAbove k)
  let invVec : (Fin N → ℂ) → (Fin (N + 1) → ℂ) := fun w ↦ Fin.insertNth i (1 : ℂ) w
  have hinvVec_i : ∀ w : Fin N → ℂ, invVec w i = 1 := fun w ↦ by
    simp [invVec]
  have hinvVec_ne : ∀ w : Fin N → ℂ, invVec w ≠ 0 := fun w h0 ↦ by
    have := congrFun h0 i
    rw [hinvVec_i w] at this
    exact one_ne_zero this
  have hinvVec_mem : ∀ w : Fin N → ℂ,
      (cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ (invVec w) (hinvVec_ne w))).toSchemePoint ∈ Ui := by
    intro w hmem
    have h0 := (mem_toSchemePoint_cpnToProj_iff (invVec w) (hinvVec_ne w)
      (mem_projGrading_X N i)).mp hmem
    rw [evalProjRing_X, hinvVec_i w] at h0
    exact one_ne_zero (congrArg ULift.down h0)
  let invFun : (Fin N → ℂ) →
      { x : ComplexPoints (projSpaceToSpecC.{u} N) // x.toSchemePoint ∈ Ui } :=
    fun w ↦ ⟨cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (invVec w) (hinvVec_ne w)),
      hinvVec_mem w⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply (projComplexPointsEquiv.{u} N).injective
        change (projComplexPointsEquiv.{u} N)
          ((projComplexPointsEquiv.{u} N).symm (Projectivization.mk ℂ (invVec (toFun x)) _)) =
          projComplexPointsToCPN N x.val
        rw [(projComplexPointsEquiv.{u} N).apply_symm_apply,
          projComplexPointsToCPN_eq_mk_chartVec x.val i x.property]
        congr 1
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · rw [hinvVec_i, projPointChartVec_self]
        · intro k
          change Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (toFun x) (i.succAbove k) = _
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) i (1 : ℂ) (toFun x) k]
      right_inv := fun w ↦ by
        ext k
        dsimp only [toFun, invFun]
        have hwi : invVec w i ≠ 0 := by rw [hinvVec_i]; exact one_ne_zero
        have hpt :
            cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (invVec w) (hinvVec_ne w)) =
              cpnChartPoint.{u} (invVec w) i hwi :=
          cpnToProjComplexPoints_mk_eq_chartPoint (invVec w) (hinvVec_ne w) i hwi
        have hring :
            projPointChartRingHom
              (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (invVec w) (hinvVec_ne w)))
              i (hinvVec_mem w) =
            evalAwayHom.{u} (invVec w) (MvPolynomial.X i) (evalProjRing_X_ne_zero hwi) := by
          have hlift :
              projPointChartLift
                (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (invVec w) (hinvVec_ne w)))
                i (hinvVec_mem w) =
              Spec.map (CommRingCat.ofHom (evalAwayHom.{u} (invVec w) (MvPolynomial.X i)
                (evalProjRing_X_ne_zero hwi))) := by
            rw [← cancel_mono (Proj.awayι (projGrading.{u} N) (MvPolynomial.X i)
              (mem_projGrading_X N i) Nat.zero_lt_one),
              projPointChartLift_awayι, hpt]
            rfl
          dsimp [projPointChartRingHom]
          rw [hlift, Spec.preimage_map]
          rfl
        dsimp only [projPointChartVec]
        rw [hring, evalAwayHom_coordRatio (invVec w) i (i.succAbove k) hwi, hinvVec_i, div_one]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) i (1 : ℂ) w k
      continuous_toFun := by
        rw [continuous_pi_iff]
        intro k
        have hcontOn := continuousOn_projPointChartRingHom.{u} i
          (coordRatio.{u} N i (i.succAbove k))
        have hcomp :
            ContinuousOn
              (fun y : ComplexProjectiveSpace N ↦
                @dite ℂ
                  ((cpnToProjComplexPoints.{u} N y).toSchemePoint ∈ Ui)
                  (Classical.dec _)
                  (fun hi ↦
                    (projPointChartRingHom (cpnToProjComplexPoints.{u} N y) i hi
                      (coordRatio.{u} N i (i.succAbove k))).down)
                  (fun _ ↦ 0))
              ((fun y : ComplexProjectiveSpace N ↦
                (cpnToProjComplexPoints.{u} N y).toSchemePoint) ⁻¹' (Ui : Set _)) :=
          hcontOn
        have hsub : Continuous (fun x : { x : ComplexPoints (projSpaceToSpecC.{u} N) //
            x.toSchemePoint ∈ Ui } ↦ projSpaceCanonicalHomeomorph.{u} N x.val) :=
          (projSpaceCanonicalHomeomorph.{u} N).continuous.comp continuous_subtypeVal
        have hmaps : ∀ x : { x : ComplexPoints (projSpaceToSpecC.{u} N) // x.toSchemePoint ∈ Ui },
            projSpaceCanonicalHomeomorph.{u} N x.val ∈
              (fun y : ComplexProjectiveSpace N ↦
                (cpnToProjComplexPoints.{u} N y).toSchemePoint) ⁻¹' (Ui : Set _) := by
          intro x
          change ((projComplexPointsEquiv.{u} N).symm
            (projComplexPointsEquiv.{u} N x.val)).toSchemePoint ∈ Ui
          rw [(projComplexPointsEquiv.{u} N).symm_apply_apply]
          exact x.property
        have hc := hcomp.comp_continuous hsub hmaps
        refine hc.congr fun x ↦ ?_
        have hEq : cpnToProjComplexPoints.{u} N (projSpaceCanonicalHomeomorph.{u} N x.val) =
            x.val :=
          (projComplexPointsEquiv.{u} N).symm_apply_apply x.val
        have hmem :
            (cpnToProjComplexPoints.{u} N
              (projSpaceCanonicalHomeomorph.{u} N x.val)).toSchemePoint ∈ Ui :=
          hmaps x
        dsimp only [Function.comp_apply, toFun, projPointChartVec]
        split_ifs
        revert hmem
        rw [hEq]
        intro _
        rfl
      continuous_invFun := by
        refine Continuous.subtype_mk
          (p := fun x : ComplexPoints (projSpaceToSpecC.{u} N) ↦ x.toSchemePoint ∈ Ui)
          ?_ hinvVec_mem
        have hinvVec_cont : Continuous invVec := by
          rw [continuous_pi_iff]
          intro j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp only [invVec, Fin.insertNth_apply_same]
            exact continuous_const
          · intro k
            simp only [invVec, Fin.insertNth_apply_succAbove]
            exact continuous_apply k
        have hmk : Continuous (fun w : Fin N → ℂ ↦
            Projectivization.mk ℂ (invVec w) (hinvVec_ne w)) :=
          Projectivization.continuous_mk hinvVec_cont hinvVec_ne
        exact (projSpaceCanonicalHomeomorph.{u} N).symm.continuous.comp hmk }

-- === SECTION 8: Generic Nullstellensatz, Infinitude & Positive-Dimensional Projective Varieties ===

/-- `ULift.{u} ℂ` is algebraically closed (`IsAlgClosed`), transported from
`Complex.isAlgClosed`. -/
instance instIsAlgClosedULiftComplex : IsAlgClosed (ULift.{u} ℂ) :=
  IsAlgClosed.of_exists_root (k := ULift.{u} ℂ) fun (p : Polynomial (ULift.{u} ℂ)) _ hirr ↦ by
    let e : ULift.{u} ℂ ≃+* ℂ := ULift.ringEquiv
    let pC : Polynomial ℂ := p.map e.toRingHom
    have hdeg : pC.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      intro h0
      have hne0 : p ≠ 0 := hirr.ne_zero
      have hle : p.degree ≤ 0 := le_of_eq h0
      have hu : IsUnit p := by
        rw [Polynomial.eq_C_of_degree_le_zero hle]
        exact (isUnit_iff_ne_zero.mpr (by
          intro hc0
          apply hne0
          rw [Polynomial.eq_C_of_degree_le_zero hle, hc0, map_zero])).map Polynomial.C
      exact hirr.not_isUnit hu
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pC hdeg
    refine ⟨ULift.up z, ?_⟩
    rw [Polynomial.IsRoot.def] at hz
    apply e.injective
    rw [map_zero]
    change e.toRingHom (Polynomial.eval (ULift.up z) p) = 0
    rw [← Polynomial.eval_map_apply]
    exact hz

/-- **Hilbert Nullstellensatz (Maximal Ideal Form over `ULift ℂ`)**:
Every maximal ideal of a finite-type `ULift ℂ`-algebra `A` is the kernel of a `ULift ℂ`-algebra
homomorphism `A →ₐ[ULift ℂ] ULift ℂ`. -/
lemma exists_algHom_ker_eq_of_isMaximal {A : Type u} [CommRing A] [Algebra (ULift.{u} ℂ) A]
    [Algebra.FiniteType (ULift.{u} ℂ) A] (m : Ideal A) [m.IsMaximal] :
    ∃ φ : A →ₐ[ULift.{u} ℂ] ULift.{u} ℂ, RingHom.ker φ.toRingHom = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType (ULift.{u} ℂ) (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ULift.{u} ℂ) m)
      Ideal.Quotient.mk_surjective
  have : Module.Finite (ULift.{u} ℂ) (A ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing (ULift.{u} ℂ) (A ⧸ m)
  have : Algebra.IsAlgebraic (ULift.{u} ℂ) (A ⧸ m) :=
    Algebra.IsAlgebraic.of_finite (ULift.{u} ℂ) (A ⧸ m)
  let ψ : (A ⧸ m) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ (ULift.{u} ℂ) m), ?_⟩
  ext a
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma polynomial_pow_coeff_of_coeff_zero_eq_zero {K : Type u} [CommRing K]
    (q : Polynomial K) (hq0 : q.coeff 0 = 0) :
    ∀ m : ℕ, (∀ j < m, (q ^ m).coeff j = 0) ∧ (q ^ m).coeff m = (q.coeff 1) ^ m := by
  intro m
  induction m with
  | zero =>
    exact ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, by simp⟩
  | succ m ih =>
    constructor
    · intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases eq_or_ne ab.2 0 with hb0 | hbne
      · rw [hb0, hq0, mul_zero]
      · have ha : ab.1 < m := by omega
        rw [ih.1 ab.1 ha, zero_mul]
    · rw [pow_succ, Polynomial.coeff_mul, pow_succ]
      rw [Finset.sum_eq_single (m, 1)]
      · rw [ih.2]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        rcases eq_or_ne ab.2 0 with hb0 | hbne
        · rw [hb0, hq0, mul_zero]
        · have ha : ab.1 < m := by
            by_contra hge
            have hge' : m ≤ ab.1 := Nat.le_of_not_lt hge
            have hab1 : ab.1 = m := by omega
            have hab2 : ab.2 = 1 := by omega
            exact hne (Prod.ext hab1 hab2)
          rw [ih.1 ab.1 ha, zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma polynomial_mul_pow_coeff_eq {K : Type u} [CommRing K]
    (p q : Polynomial K) (hq0 : q.coeff 0 = 0) (k : ℕ) :
    (p * q ^ k).coeff k = p.coeff 0 * (q.coeff 1) ^ k := by
  have hq := polynomial_pow_coeff_of_coeff_zero_eq_zero q hq0 k
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [hq.2]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hb : ab.2 < k := by
      by_contra hge
      have hge' : k ≤ ab.2 := Nat.le_of_not_lt hge
      have ha0 : ab.1 = 0 := by omega
      have hbk : ab.2 = k := by omega
      exact hne (Prod.ext ha0 hbk)
    rw [hq.1 ab.2 hb, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr (zero_add k))).elim

private lemma isPrime_le_of_finset_inf_le {A : Type u} [CommRing A]
    {P : Ideal A} (hP : P.IsPrime) (F : Finset (Ideal A)) (hF : F.inf id ≤ P) :
    ∃ I ∈ F, I ≤ P := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty] at hF
    exact (hP.ne_top (top_le_iff.mp hF)).elim
  | @insert J G hJG ih =>
    rw [Finset.inf_insert] at hF
    have hmul : J * G.inf id ≤ P := le_trans Ideal.mul_le_inf hF
    rcases hP.mul_le.mp hmul with hJP | hGP
    · exact ⟨J, Finset.mem_insert_self J G, hJP⟩
    · obtain ⟨I, hIG, hIP⟩ := ih hGP
      exact ⟨I, Finset.mem_insert_of_mem hIG, hIP⟩

/-- **Algebraic Infinitude of `ℂ`-Points on Positive-Dimensional Smooth Affine Charts**:
Any nontrivial `ULift ℂ`-algebra `A` that is standard smooth of relative dimension `d ≥ 1` has
infinitely many `ULift ℂ`-algebra homomorphisms `A →ₐ[ULift ℂ] ULift ℂ`. -/
lemma infinite_algHom_of_isStandardSmooth_pos {A : Type u} [CommRing A] [Nontrivial A]
    [Algebra (ULift.{u} ℂ) A] {d : ℕ} (hd : 1 ≤ d)
    [Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) A] :
    Infinite (A →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) := by
  classical
  rw [← not_finite_iff_infinite]
  intro hfin
  let K := ULift.{u} ℂ
  have : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.FinitePresentation K A := inferInstance
  have : Algebra.FiniteType K A := inferInstance
  have : Algebra.FormallySmooth K A := inferInstance
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  -- Step 1: Finitely many maximal ideals in `A`
  have hmax_fin : Set.Finite { I : Ideal A | I.IsMaximal } := by
    have hsub : { I : Ideal A | I.IsMaximal } ⊆
        Set.range (fun φ : A →ₐ[K] K ↦ RingHom.ker φ.toRingHom) := by
      intro I hI
      have : I.IsMaximal := hI
      obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal I
      exact ⟨φ, hφ⟩
    exact (Set.finite_range _).subset hsub
  -- Step 2: Because `A` is Jacobson with finitely many maximal ideals, every prime ideal is maximal
  have hprime_max : ∀ P : Ideal A, P.IsPrime → P.IsMaximal := by
    intro P hP
    obtain ⟨M, hM_max, hP_eq⟩ := (isJacobsonRing_iff_sInf_maximal.mp ‹IsJacobsonRing A›) hP
    let S : Set (Ideal A) := M \ {⊤}
    have hS_max : ∀ I ∈ S, I.IsMaximal := fun I hI ↦ (hM_max I hI.1).resolve_right hI.2
    have hS_fin : S.Finite := hmax_fin.subset hS_max
    have hP_eq_S : P = sInf S := by
      rw [hP_eq]
      refine le_antisymm (le_sInf fun I hI ↦ sInf_le hI.1) (le_sInf fun I hI ↦ ?_)
      by_cases htop : I = ⊤
      · subst htop
        exact le_top
      · exact sInf_le ⟨hI, htop⟩
    have hinf_le : hS_fin.toFinset.inf id ≤ P := by
      rw [hP_eq_S]
      refine le_sInf fun I hI ↦ ?_
      exact Finset.inf_le (f := id) (hS_fin.mem_toFinset.mpr hI)
    obtain ⟨I, hIF, hIP⟩ := isPrime_le_of_finset_inf_le hP hS_fin.toFinset hinf_le
    have hIS : I ∈ S := hS_fin.mem_toFinset.mp hIF
    have hPI : P = I := le_antisymm (hP_eq_S ▸ sInf_le hIS) hIP
    exact hPI ▸ hS_max I hIS
  -- Step 3: Pick a maximal ideal `m` and a `K`-point `φ : A →ₐ[K] K` with `ker φ = m`
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have : m.IsMaximal := hm
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal m
  -- Step 4: Construct a nonzero `K`-derivation `D : Derivation K A K` from `Ω[A/K]` (rank `d ≥ 1`)
  let : Algebra A K := φ.toRingHom.toAlgebra
  have : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq (fun c ↦ (φ.commutes c).symm)
  have : Module.Free A (KaehlerDifferential K A) := inferInstance
  have hrank : Module.rank A (KaehlerDifferential K A) = d :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d
  let b := Module.Free.chooseBasis A (KaehlerDifferential K A)
  have hcard_pos : (0 : Cardinal) < Cardinal.mk (Module.Free.ChooseBasisIndex A
      (KaehlerDifferential K A)) := by
    rw [b.mk_eq_rank'', hrank]
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hne_idx : Nonempty (Module.Free.ChooseBasisIndex A (KaehlerDifferential K A)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Cardinal.mk_eq_zero] at hcard_pos
    exact lt_irrefl 0 hcard_pos
  obtain ⟨i₀⟩ := hne_idx
  let L : KaehlerDifferential K A →ₗ[A] K :=
    b.constr A (fun i ↦ if i = i₀ then (1 : K) else 0)
  have hL_ne : L (b i₀) ≠ 0 := by
    simp [L]
  let D : Derivation K A K := L.compDer (KaehlerDifferential.D K A)
  have hD_exists : ∃ a : A, D a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hL_zero : L = 0 := by
      have hle : (⊤ : Submodule A (KaehlerDifferential K A)) ≤ LinearMap.ker L := by
        rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact hall a
      exact LinearMap.ext fun w ↦ hle trivial
    apply hL_ne
    rw [hL_zero]
    rfl
  obtain ⟨a, haD⟩ := hD_exists
  let a₀ : A := a - algebraMap K A (φ a)
  have ha₀_ker : φ a₀ = 0 := by
    dsimp only [a₀]
    rw [map_sub, φ.commutes]
    exact sub_self (φ a)
  have ha₀_mem : a₀ ∈ m := by
    rw [← hφ, RingHom.mem_ker]
    exact ha₀_ker
  have ha₀_D : D a₀ ≠ 0 := by
    have hEq : D a₀ = D a := by
      dsimp only [a₀]
      rw [map_sub, D.map_algebraMap, sub_zero]
    rwa [hEq]
  -- Step 5: Every prime of `A` is maximal, so `a₀` is nilpotent in `Localization.AtPrime m`
  let R := Localization.AtPrime m
  have ha₀_nilp_loc : algebraMap A R a₀ ∈ nilradical R := by
    rw [nilradical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun Q hQ ↦ ?_
    have hcomap_prime : (Q.comap (algebraMap A R)).IsPrime := hQ.comap (algebraMap A R)
    have hcomap_le : Q.comap (algebraMap A R) ≤ m := by
      intro x hx
      by_contra hxm
      have hu : IsUnit (algebraMap A R x) := IsLocalization.map_units R (⟨x, hxm⟩ : m.primeCompl)
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hu)
    have hcomap_eq : Q.comap (algebraMap A R) = m :=
      (hprime_max _ hcomap_prime).eq_of_le hm.ne_top hcomap_le
    have : a₀ ∈ Q.comap (algebraMap A R) := hcomap_eq.symm ▸ ha₀_mem
    exact this
  obtain ⟨k, hk_loc⟩ := ha₀_nilp_loc
  rw [← map_pow] at hk_loc
  obtain ⟨⟨s, hs_not_mem⟩, hs_eq⟩ :=
    (IsLocalization.map_eq_zero_iff m.primeCompl R (a₀ ^ k)).mp hk_loc
  change s * a₀ ^ k = 0 at hs_eq
  have hs_phi : φ s ≠ 0 := by
    intro h0
    have hs_mem : s ∈ m := by
      rw [← hφ, RingHom.mem_ker]
      exact h0
    exact hs_not_mem hs_mem
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, mul_one] at hs_eq
    apply hs_phi
    rw [hs_eq, map_zero]
  -- Step 6: Lift `f₁ : A →ₐ[K] K[X]/(X²)` to `g : A →ₐ[K] K[X]/(X^{k+1})` by formal smoothness
  let I2 : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 2}
  let Ik : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ (k + 1)}
  have hIk_le : Ik ≤ I2 := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow Polynomial.X (by omega)
  let B := Polynomial K ⧸ Ik
  let C := Polynomial K ⧸ I2
  let f₁ : A →ₐ[K] C :=
    { toFun := fun x ↦ Ideal.Quotient.mk I2 (Polynomial.C (φ x) + Polynomial.C (D x) * Polynomial.X)
      map_one' := by
        simp [Derivation.map_one_eq_zero]
      map_mul' := fun x y ↦ by
        rw [← map_mul, Ideal.Quotient.eq]
        have hleib : D (x * y) = φ x * D y + φ y * D x := by
          rw [D.leibniz]
          change φ x * D y + φ y * D x = _
          rfl
        have hdiff :
            (Polynomial.C (φ (x * y)) + Polynomial.C (D (x * y)) * Polynomial.X) -
              (Polynomial.C (φ x) + Polynomial.C (D x) * Polynomial.X) *
                (Polynomial.C (φ y) + Polynomial.C (D y) * Polynomial.X) =
            -(Polynomial.C (D x * D y)) * Polynomial.X ^ 2 := by
          rw [map_mul φ, hleib, map_add, map_mul, map_mul, map_mul, map_mul]
          ring
        rw [hdiff, Ideal.mem_span_singleton]
        exact ⟨-(Polynomial.C (D x * D y)), mul_comm _ _⟩
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        rw [map_add, map_add, map_add, map_add]
        ring
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk I2 (Polynomial.C (φ (algebraMap K A c)) +
          Polynomial.C (D (algebraMap K A c)) * Polynomial.X) =
          Ideal.Quotient.mk I2 (Polynomial.C c)
        rw [φ.commutes c, D.map_algebraMap, map_zero, zero_mul, add_zero]
        rfl }
  let π : B →ₐ[K] C := Ideal.Quotient.factorₐ K hIk_le
  have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective hIk_le
  have hπ_nilp : IsNilpotent (RingHom.ker (π : B →+* C)) := by
    refine ⟨k + 1, ?_⟩
    have hker_le : RingHom.ker (π : B →+* C) ≤ Ideal.span {Ideal.Quotient.mk Ik Polynomial.X} := by
      intro y hy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [RingHom.mem_ker] at hy
      have hpI2 : p ∈ I2 := Ideal.Quotient.eq_zero_iff_mem.mp hy
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hpI2
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk Ik (Polynomial.X * r), ?_⟩
      rw [← map_mul, hr]
      congr 1
      ring
    have hpow_le := Ideal.pow_right_mono hker_le (k + 1)
    rw [Ideal.span_singleton_pow, ← map_pow] at hpow_le
    have hXk : Ideal.Quotient.mk Ik (Polynomial.X ^ (k + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hXk, Ideal.span_singleton_eq_bot.mpr rfl] at hpow_le
    exact le_bot_iff.mp hpow_le
  let g : A →ₐ[K] B := Algebra.FormallySmooth.liftOfSurjective f₁ π hπ_surj hπ_nilp
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (g s)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (g a₀)
  have hp_mod : p - (Polynomial.C (φ s) + Polynomial.C (D s) * Polynomial.X) ∈ I2 := by
    rw [← Ideal.Quotient.eq]
    have h1 := Algebra.FormallySmooth.liftOfSurjective_apply f₁ π hπ_surj hπ_nilp s
    change π (g s) = f₁ s at h1
    rw [← hp] at h1
    exact h1
  have hq_mod : q - (Polynomial.C (φ a₀) + Polynomial.C (D a₀) * Polynomial.X) ∈ I2 := by
    rw [← Ideal.Quotient.eq]
    have h1 := Algebra.FormallySmooth.liftOfSurjective_apply f₁ π hπ_surj hπ_nilp a₀
    change π (g a₀) = f₁ a₀ at h1
    rw [← hq] at h1
    exact h1
  have hp0 : p.coeff 0 = φ s := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hp_mod
    have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff 0) hr
    have hX2 : (Polynomial.X ^ 2 * r).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    rw [hX2, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_mul_X_zero, add_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff
  have hq0 : q.coeff 0 = 0 := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hq_mod
    have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff 0) hr
    have hX2 : (Polynomial.X ^ 2 * r).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    rw [hX2, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_mul_X_zero, add_zero, ha₀_ker] at hcoeff
    exact sub_eq_zero.mp hcoeff
  have hq1 : q.coeff 1 = D a₀ := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hq_mod
    have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff 1) hr
    have hX2 : (Polynomial.X ^ 2 * r).coeff 1 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    rw [hX2, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff
  -- Compare `k`-th coefficient of `p * q ^ k` against `g(s * a₀ ^ k) = 0`
  have hprod_zero : Ideal.Quotient.mk Ik (p * q ^ k) = 0 := by
    rw [map_mul, map_pow, hp, hq, ← map_pow, ← map_mul, hs_eq, map_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hprod_zero)
  have hcoeff_k_zero : (p * q ^ k).coeff k = 0 := by
    rw [hr, Polynomial.coeff_X_pow_mul']
    simp
  have hcoeff_k_ne : (p * q ^ k).coeff k ≠ 0 := by
    rw [polynomial_mul_pow_coeff_eq p q hq0 k, hp0, hq1]
    exact mul_ne_zero hs_phi (pow_ne_zero k ha₀_D)
  exact hcoeff_k_ne hcoeff_k_zero

/-- Local-to-global injection from `ULift ℂ`-algebra homomorphisms on an affine chart `V ⊆ X`
into global complex points `ComplexPoints toSpecC`. -/
private lemma exists_affine_smooth_chart_data {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    {d : ℕ} [SmoothOfRelativeDimension d toSpecC] (x₀ : X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra (ULift.{u} ℂ) A)
      (_ : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) A)
      (ι : (A →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) → ComplexPoints toSpecC),
      Function.Injective ι := by
  obtain ⟨U, hU, V, hV, hx₀V, hle, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := toSpecC) x₀
  have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
    have hpt : pt = toSpecC.base x₀ := Subsingleton.elim pt _
    rw [hpt]
    exact hle hx₀V
  subst hU_top
  let eTop : Γ(SpecComplex.{u}, ⊤) ≅ CommRingCat.of (ULift.{u} ℂ) :=
    Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  let algHom : ULift.{u} ℂ →+* Γ(X, V) :=
    (eTop.inv ≫ toSpecC.appLE ⊤ V hle).hom
  let : Algebra (ULift.{u} ℂ) Γ(X, V) := algHom.toAlgebra
  have hNontriv : Nontrivial Γ(X, V) := by
    have hne : Nonempty (PrimeSpectrum Γ(X, V)) :=
      ⟨hV.isoSpec.hom.base ⟨x₀, hx₀V⟩⟩
    obtain ⟨P⟩ := hne
    exact ⟨⟨0, 1, fun h01 ↦
      P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ zero_mem _) isUnit_one)⟩⟩
  have hsm_alg : Algebra.IsStandardSmoothOfRelativeDimension d (ULift.{u} ℂ) Γ(X, V) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    change RingHom.IsStandardSmoothOfRelativeDimension d
      ((toSpecC.appLE ⊤ V hle).hom.comp eTop.symm.commRingCatIsoToRingEquiv.toRingHom)
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
      eTop.symm.commRingCatIsoToRingEquiv hsm
  let ι : (Γ(X, V) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) → ComplexPoints toSpecC := fun φ ↦
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec, by
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec toSpecC hU hV hle,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
      have hcomp :
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫ toSpecC.appLE ⊤ V hle) ≫
            CommRingCat.ofHom φ.toRingHom = 𝟙 (CommRingCat.of (ULift.{u} ℂ)) := by
        apply CommRingCat.hom_ext
        ext c
        exact congrArg ULift.down (φ.commutes c)
      rw [hcomp, Spec.map_id]⟩
  have hι_inj : Function.Injective ι := by
    intro φ₁ φ₂ h12
    have hval : Spec.map (CommRingCat.ofHom φ₁.toRingHom) ≫ hV.fromSpec =
        Spec.map (CommRingCat.ofHom φ₂.toRingHom) ≫ hV.fromSpec :=
      congrArg Subtype.val h12
    have hspec : Spec.map (CommRingCat.ofHom φ₁.toRingHom) =
        Spec.map (CommRingCat.ofHom φ₂.toRingHom) :=
      (cancel_mono hV.fromSpec).mp hval
    have hhom : CommRingCat.ofHom φ₁.toRingHom = CommRingCat.ofHom φ₂.toRingHom :=
      Spec.map_injective hspec
    ext a
    exact congrArg (fun f ↦ (f.hom a).down) hhom
  exact ⟨Γ(X, V), inferInstance, hNontriv, inferInstance, hsm_alg, ι, hι_inj⟩

/-- **Existence of Complex Points (Scheme Nullstellensatz)**:
Every nonempty smooth `Spec ℂ`-scheme has at least one `ℂ`-point
(`Nonempty (ComplexPoints toSpecC)`). -/
theorem nonempty_complexPoints_of_smooth {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    {d : ℕ} [Nonempty X] [SmoothOfRelativeDimension d toSpecC] :
    Nonempty (ComplexPoints toSpecC) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨A, _, _, _, _, ι, _⟩ := exists_affine_smooth_chart_data (toSpecC := toSpecC) (d := d) x₀
  have : Algebra.IsStandardSmooth (ULift.{u} ℂ) A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.FinitePresentation (ULift.{u} ℂ) A := inferInstance
  have : Algebra.FiniteType (ULift.{u} ℂ) A := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have : m.IsMaximal := hm
  obtain ⟨φ, _⟩ := exists_algHom_ker_eq_of_isMaximal m
  exact ⟨ι φ⟩

/-- **General Infinitude Theorem for Positive-Dimensional Smooth Complex Schemes**:
Every nonempty smooth `Spec ℂ`-scheme of relative dimension `d ≥ 1` has **infinitely many**
`ℂ`-points (`Infinite (ComplexPoints toSpecC)`). -/
theorem infinite_complexPoints_of_smooth {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    {d : ℕ} (hd : 1 ≤ d) [Nonempty X] [SmoothOfRelativeDimension d toSpecC] :
    Infinite (ComplexPoints toSpecC) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨A, _, _, _, _, ι, hι⟩ := exists_affine_smooth_chart_data (toSpecC := toSpecC) (d := d) x₀
  have : Infinite (A →ₐ[ULift.{u} ℂ] ULift.{u} ℂ) :=
    infinite_algHom_of_isStandardSmooth_pos (A := A) hd
  exact Infinite.of_injective ι hι

/-- **Universal Anti-Discrete-Topology Theorem for ALL Smooth Projective Varieties (`dim ≥ 1`)**:
For **EVERY** nonempty smooth projective `Spec ℂ`-scheme of relative dimension `d ≥ 1`, its
canonical complex analytic topology `canonicalAnalyticTopology toSpecC` is compact and infinite,
hence **NEVER** discrete (`¬ DiscreteTopology (ComplexPoints toSpecC)`). -/
theorem not_discreteTopology_of_smooth_projective {X : Scheme.{u}} (toSpecC : X ⟶ SpecComplex.{u})
    {d : ℕ} (hd : 1 ≤ d) [Nonempty X] [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    ¬ DiscreteTopology (ComplexPoints toSpecC) := by
  intro hdisc
  have hfin : Finite (ComplexPoints toSpecC) := finite_of_compact_of_discrete
  have hinf : Infinite (ComplexPoints toSpecC) := infinite_complexPoints_of_smooth toSpecC hd
  exact not_finite_iff_infinite.mpr hinf hfin

end HodgeConjecture.Cycles
