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
# Algebraic Cycle Degree Maps, Hyperplane Iteration, and `Spec ℂ` Singular Cohomology

This module provides the cycle-degree and base-point singular cohomology primitives supporting the
official zero-free-field Clay Millennium Hodge Conjecture pipeline:

1. **Rational `AlgebraicCycle.degree` Linear Maps**:
   `rationalDegreeLinearMap` and `codimDegreeLinearMap` promoting Mathlib's
   `AlgebraicCycle.degree f` to `ℚ`-linear maps.
2. **Iterated Cycle Hyperplane Intersection (`hyperplaneIntersectToTopOf`)**:
   Codimension casts (`cycleCast`) and iterated step-by-step cycle intersection from codimension `p`
   to top codimension `d`.
3. **Concrete `Spec ℂ` (`dim = 0`) Singular Cohomology & Unit 0-Cycle**:
   - `specComplexBasePoint`, `instUniqueComplexPointsSpecComplex`, `pointTop`,
   - `pointH0Iso`, `pointH0LinearEquiv`, `pointCohom0LinearEquiv`,
   - `pointHomology_subsingleton_of_ne_zero`, `pointCohom_subsingleton_of_ne_zero`,
   - `pointHodgePiece`, `pointHodge_isInternal`, `pointHodge_symmetry`,
   - `specComplexUnitCycle` and `specComplexUnitCycle_degree`.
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

-- === BÖLÜM 2: Eşboyut Dönüştürme ve Yinelemeli Hiperdüzlem Kesişimi ===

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

-- === BÖLÜM 3: Spec ℂ (dim = 0) İçin ℂ-Noktaları, singularHomologyFunctor & degree ===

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
induced by the isomorphism `Spec ℂ ≅ ℙ⁰_ℂ`. -/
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

end HodgeConjecture.Cycles
