/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FiniteCohomologyAndPoincare

/-!
# Phase 23, Module 23A: Relative Cohomology, Excision, Compactly Supported Cohomology,
# Oriented Compact Integration, & Compactly Supported Mayer–Vietoris Sequences

This module constructs the foundational relative and compactly supported cohomology machinery
across ALL THREE cohomology theories (rational singular `ℚ`, smooth singular `ℂ`, and `C^∞`
de Rham `ℂ`) on arbitrary real `C^∞` and complex manifolds (without requiring compactness):

1. **Relative Cochains, Pair Long Exact Sequence & Relative Homotopy Invariance**:
   - `SimplexFamily.simplexRange`, `SimplexFamily.RelativeCochains`,
     `SimplexFamily.relativeCochainComplex`, `SimplexFamily.RelativeCohomology`,
     `SimplexFamily.subsetCochainComplex`, `SimplexFamily.relativePairSES`,
     `SimplexFamilyMap.relativePairSESMorphism`, and `relativePair_homotopy_bijective`.
2. **Universal Excision Theorem (`SimplexFamily.excision_bijective` / `excisionEquiv`)**:
   - Proves `H^k(M, Cᶜ; K) ≃ₗ[K] H^k(U, U \ C; K)` for ANY `SimplexFamily F`, ANY field `K`,
     open `U : Opens M`, and closed `C ⊆ U` via `smallRestrictCohom_bijective` and the Five Lemma.
3. **Compactly Supported Singular & Smooth-Singular Cohomology (`H*_c`) & `j_*`**:
   - `SimplexFamily.CompactCochains`, `SimplexFamily.CompactCohomology`,
     `SimplexFamily.compactCohomologyEquivOfCompact`, `SimplexFamily.relativeToCompact`,
     `SimplexFamily.compactExtendByZero`, `RationalCompactCohomology`,
     `RealSmoothCompactCohomology`, and `compactSingularToSmoothSingular`.
4. **Compactly Supported `C^∞` de Rham Cohomology, Oriented Integral & Comparison Map**:
   - `CompactCInfForm`, `compactCInfDeRhamComplex`, `CompactCInfDeRhamCohomology`,
     `compactCInfExtendByZero`, `compactManifoldIntegral`, Compact Stokes' Theorem,
     `compactDeRhamTraceTop`, and `compactDeRhamToSmoothSingular`.
5. **Compactly Supported Mayer–Vietoris Long Exact Sequences & Five Lemma (All 3 Theories)**:
   - `compactDeRhamMVSES`, `SimplexFamily.compactMV_i`, `compactMV_p`, `compactMV_δ` with full
     exactness, `compactMV_fiveLemma_deRham`, `compactMV_fiveLemma_singular`,
     `compactMV_subsingleton_of_sides`, and `compactMV_surjective_of_inter_subsingleton`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix Simplicial TensorProduct
open MeasureTheory Set HodgeConjecture.Cycles CategoryTheory Convexity Opposite TopologicalSpace

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Relative Cochains, Relative Long Exact Sequence & Relative Homotopy Invariance ===

namespace SimplexFamily

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)

/-- Image `Set.range σ ⊆ M` of a simplex `σ : F.Simplex k`. -/
def simplexRange {k : ℕ} (σ : F.Simplex k) : Set M :=
  Set.range (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val)

lemma simplexRange_nonempty {k : ℕ} (σ : F.Simplex k) : (F.simplexRange σ).Nonempty :=
  ⟨(TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val) (StdSimplex.single 0),
    StdSimplex.single 0, rfl⟩

lemma mem_simplexRange_iff {k : ℕ} (σ : F.Simplex k) {A : Set M} :
    F.simplexRange σ ⊆ A ↔
      ∀ z : StdSimplex ℝ (Fin (k + 1)),
        (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val) z ∈ A := by
  constructor
  · intro h z; exact h ⟨z, rfl⟩
  · rintro h _ ⟨z, rfl⟩; exact h z

lemma simplexRange_face_subset {k : ℕ} (i : Fin (k + 2)) (σ : F.Simplex (k + 1)) :
    F.simplexRange (F.face i σ) ⊆ F.simplexRange σ := by
  rintro _ ⟨z, rfl⟩
  refine ⟨StdSimplex.map (SimplexCategory.δ i).toOrderHom z, rfl⟩

/-- Subtype of `k`-simplices in `F` whose image lies inside a subset `A : Set M`. -/
abbrev SubsetSimplex (A : Set M) (k : ℕ) : Type u :=
  { σ : F.Simplex k // F.simplexRange σ ⊆ A }

/-- Face map on `F.SubsetSimplex A`. -/
def subsetFace {A : Set M} {k : ℕ} (i : Fin (k + 2)) (σ : F.SubsetSimplex A (k + 1)) :
    F.SubsetSimplex A k :=
  ⟨F.face i σ.val, (F.simplexRange_face_subset i σ.val).trans σ.prop⟩

section RelativeTheory

variable (K : Type*) [Field K]

/-- `K`-valued cochains on simplices of `F` landing in `A : Set M`. -/
abbrev SubsetCochain (A : Set M) (k : ℕ) : Type _ := F.SubsetSimplex A k → K

/-- Coboundary operator on `F.SubsetCochain K A`. -/
def subsetCoboundary (A : Set M) (k : ℕ) :
    F.SubsetCochain K A k →ₗ[K] F.SubsetCochain K A (k + 1) where
  toFun φ σ := ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F.subsetFace i σ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Restriction of global cochains on `F` to simplices landing in `A`. -/
def subsetRestrict (A : Set M) (k : ℕ) : F.Cochain K k →ₗ[K] F.SubsetCochain K A k where
  toFun φ σ := φ σ.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma subsetRestrict_coboundary (A : Set M) (k : ℕ) (φ : F.Cochain K k) :
    F.subsetRestrict K A (k + 1) (F.coboundary K k φ) =
      F.subsetCoboundary K A k (F.subsetRestrict K A k φ) := rfl

lemma subsetRestrict_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (F.subsetRestrict K A k) := by
  intro ψ
  open Classical in
  refine ⟨fun σ ↦ if h : F.simplexRange σ ⊆ A then ψ ⟨σ, h⟩ else 0, funext fun σ ↦ ?_⟩
  simp [subsetRestrict, σ.prop]

lemma subsetCoboundary_sq (A : Set M) (k : ℕ) (φ : F.SubsetCochain K A k) :
    F.subsetCoboundary K A (k + 1) (F.subsetCoboundary K A k φ) = 0 := by
  obtain ⟨ψ, rfl⟩ := F.subsetRestrict_surjective K A k φ
  rw [← subsetRestrict_coboundary, ← subsetRestrict_coboundary, coboundary_sq, map_zero]

/-- `SimpleCochainComplex K` of cochains on simplices landing in `A : Set M`. -/
def subsetCochainComplex (A : Set M) : SimpleCochainComplex K where
  obj k := F.SubsetCochain K A k
  d k := F.subsetCoboundary K A k
  d_comp_d k φ := F.subsetCoboundary_sq K A k φ

/-- Relative `k`-cochains `C^k(M, A; K) ≤ C^k(M; K)`: cochains vanishing on all simplices in `A`. -/
def RelativeCochains (A : Set M) (k : ℕ) : Submodule K (F.Cochain K k) where
  carrier := { φ | ∀ σ : F.Simplex k, F.simplexRange σ ⊆ A → φ σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} hφ hψ σ hσ := by
    change φ σ + ψ σ = 0
    rw [hφ σ hσ, hψ σ hσ, add_zero]
  smul_mem' c {φ} hφ σ hσ := by
    change c * φ σ = 0
    rw [hφ σ hσ, mul_zero]

/-- Coboundary operator on relative cochains `C^k(M, A; K) →ₗ[K] C^{k+1}(M, A; K)`. -/
def relativeCoboundary (A : Set M) (k : ℕ) :
    F.RelativeCochains K A k →ₗ[K] F.RelativeCochains K A (k + 1) where
  toFun φ := ⟨F.coboundary K k φ.val, fun σ hσ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.face i σ) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [φ.prop (F.face i σ) ((F.simplexRange_face_subset i σ).trans hσ), mul_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (F.coboundary K k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (F.coboundary K k) _ _)

lemma relativeCoboundary_sq (A : Set M) (k : ℕ) (φ : F.RelativeCochains K A k) :
    F.relativeCoboundary K A (k + 1) (F.relativeCoboundary K A k φ) = 0 :=
  Subtype.ext (F.coboundary_sq K k φ.val)

/-- Relative cochain complex `C^*(M, A; K)` of the pair `(M, A)`. -/
def relativeCochainComplex (A : Set M) : SimpleCochainComplex K where
  obj k := F.RelativeCochains K A k
  d k := F.relativeCoboundary K A k
  d_comp_d k φ := F.relativeCoboundary_sq K A k φ

/-- Relative cohomology `H^k(M, A; K)` of the pair `(M, A)`. -/
abbrev RelativeCohomology (A : Set M) (k : ℕ) : Type _ :=
  (F.relativeCochainComplex K A).H k

/-- Monotonicity cochain inclusion `C^*(M, A₂; K) → C^*(M, A₁; K)` for `A₁ ⊆ A₂`. -/
def relativeMonoHom {A₁ A₂ : Set M} (hA : A₁ ⊆ A₂) :
    SimpleCochainHom (F.relativeCochainComplex K A₂) (F.relativeCochainComplex K A₁) where
  f _ :=
    { toFun := fun φ ↦ ⟨φ.val, fun σ hσ ↦ φ.prop σ (hσ.trans hA)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Induced monotonicity map `H^k(M, A₂; K) →ₗ[K] H^k(M, A₁; K)` for `A₁ ⊆ A₂`. -/
def relativeMono {A₁ A₂ : Set M} (hA : A₁ ⊆ A₂) (k : ℕ) :
    F.RelativeCohomology K A₂ k →ₗ[K] F.RelativeCohomology K A₁ k :=
  (F.relativeMonoHom K hA).cohom k

lemma relativeMono_id (A : Set M) (k : ℕ) (x : F.RelativeCohomology K A k) :
    F.relativeMono K (Subset.refl A) k x = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma relativeMono_comp {A₁ A₂ A₃ : Set M} (h₁₂ : A₁ ⊆ A₂) (h₂₃ : A₂ ⊆ A₃) (k : ℕ)
    (x : F.RelativeCohomology K A₃ k) :
    F.relativeMono K h₁₂ k (F.relativeMono K h₂₃ k x) =
      F.relativeMono K (h₁₂.trans h₂₃) k x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- **Relative Pair Short Exact Sequence**:
`0 → C^*(M, A; K) → C^*(M; K) → C^*(A; K) → 0`. -/
def relativePairSES (A : Set M) :
    SimpleCochainSES (F.relativeCochainComplex K A)
      (F.cochainComplex K) (F.subsetCochainComplex K A) where
  i :=
    { f := fun k ↦ (F.RelativeCochains K A k).subtype
      comm := fun _ _ ↦ rfl }
  p :=
    { f := fun k ↦ F.subsetRestrict K A k
      comm := fun _ _ ↦ rfl }
  i_inj _ := Subtype.val_injective
  p_surj k := F.subsetRestrict_surjective K A k
  exact k φ := by
    constructor
    · intro h0
      refine ⟨⟨φ, fun σ hσ ↦ congrFun h0 ⟨σ, hσ⟩⟩, rfl⟩
    · rintro ⟨ψ, rfl⟩
      funext σ
      exact ψ.prop σ.val σ.prop

/-- Canonical equivalence between simplices of `F` landing in an open `U : Opens M` and simplices
of `F.restrictOpens U`. -/
def subsetOpensSimplexEquiv (U : Opens M) (k : ℕ) :
    F.SubsetSimplex (U : Set M) k ≃ (F.restrictOpens U).Simplex k where
  toFun σ :=
    ⟨liftSimplexToOpens σ.val.val ((F.mem_simplexRange_iff σ.val).mp σ.prop), by
      change F.isMem k _
      rw [pushforward_liftSimplexToOpens]
      exact σ.val.prop⟩
  invFun τ :=
    ⟨⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌) τ.val,
      τ.prop⟩, (F.mem_simplexRange_iff _).mpr fun z ↦
      ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z).prop⟩
  left_inv σ := Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val _))
  right_inv τ := Subtype.ext (liftSimplexToOpens_pushforward τ.val _)

lemma subsetOpensSimplexEquiv_face (U : Opens M) {k : ℕ} (i : Fin (k + 2))
    (σ : F.SubsetSimplex (U : Set M) (k + 1)) :
    F.subsetOpensSimplexEquiv U k (F.subsetFace i σ) =
      (F.restrictOpens U).face i (F.subsetOpensSimplexEquiv U (k + 1) σ) := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
  ext (z : StdSimplex ℝ (Fin (k + 1)))
  change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
      (liftSimplexToOpens (F.face i σ.val).val _)) z).val = _
  dsimp only [liftSimplexToOpens]
  rw [Equiv.apply_symm_apply]
  change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (F.face i σ.val).val) z =
    ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k + 1⦌)
      (liftSimplexToOpens σ.val.val _)) (StdSimplex.map (SimplexCategory.δ i).toOrderHom z)).val
  dsimp only [liftSimplexToOpens]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Canonical cochain map `C^*(U; K) → C^*_{subset}(U; K)` for an open `U : Opens M`. -/
def opensToSubsetCochainHom (U : Opens M) :
    SimpleCochainHom ((F.restrictOpens U).cochainComplex K)
      (F.subsetCochainComplex K (U : Set M)) where
  f k :=
    { toFun := fun φ σ ↦ φ (F.subsetOpensSimplexEquiv U k σ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm k φ := funext fun σ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
        φ (F.subsetOpensSimplexEquiv U k (F.subsetFace i σ)) =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
        φ ((F.restrictOpens U).face i (F.subsetOpensSimplexEquiv U (k + 1) σ))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [F.subsetOpensSimplexEquiv_face U i σ]

/-- Canonical inverse cochain map `C^*_{subset}(U; K) → C^*(U; K)` for an open `U : Opens M`. -/
def subsetToOpensCochainHom (U : Opens M) :
    SimpleCochainHom (F.subsetCochainComplex K (U : Set M))
      ((F.restrictOpens U).cochainComplex K) where
  f k :=
    { toFun := fun φ τ ↦ φ ((F.subsetOpensSimplexEquiv U k).symm τ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm k φ := funext fun τ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
        φ ((F.subsetOpensSimplexEquiv U k).symm ((F.restrictOpens U).face i τ)) =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
        φ (F.subsetFace i ((F.subsetOpensSimplexEquiv U (k + 1)).symm τ))
    refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) rfl (congrArg φ ?_)
    exact (F.subsetOpensSimplexEquiv U k).injective (by
      rw [Equiv.apply_symm_apply, F.subsetOpensSimplexEquiv_face, Equiv.apply_symm_apply])

/-- Canonical `K`-linear equivalence `H^k_{subset}(U; K) ≃ₗ[K] H^k(F.restrictOpens U; K)`. -/
def subsetOpensCohomEquiv (U : Opens M) (k : ℕ) :
    (F.subsetCochainComplex K (U : Set M)).H k ≃ₗ[K]
      ((F.restrictOpens U).cochainComplex K).H k :=
  LinearEquiv.ofLinearMap
    ((F.subsetToOpensCochainHom K U).cohom k)
    ((F.opensToSubsetCochainHom K U).cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

end RelativeTheory

end SimplexFamily

/-- A continuous map `M₁ → M₂` sending simplices of `F₁` into `F₂`. Covers both arbitrary
continuous maps (`contSimplexFamily`) and real `C^∞` maps (`smoothSimplexFamily`). -/
structure SimplexFamilyMap {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (F₁ : SimplexFamily M₁) (F₂ : SimplexFamily M₂) where
  /-- Underlying continuous map `M₁ → M₂`. -/
  toFun : M₁ → M₂
  /-- Continuity of `toFun`. -/
  continuous : Continuous toFun
  /-- Pushforward preserves simplex membership. -/
  map_mem : ∀ {k : ℕ} {σ}, F₁.isMem k σ →
    F₂.isMem k ((TopCat.toSSet.map (TopCat.ofHom ⟨toFun, continuous⟩)).app (op ⦋k⦌) σ)

namespace SimplexFamilyMap

/-- Every continuous map induces a `SimplexFamilyMap` on `contSimplexFamily`. -/
def ofContinuous {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (f : M₁ → M₂) (hf : Continuous f) :
    SimplexFamilyMap (contSimplexFamily M₁) (contSimplexFamily M₂) where
  toFun := f
  continuous := hf
  map_mem _ := trivial

/-- Every `RealSmoothMap` induces a `SimplexFamilyMap` on `smoothSimplexFamily`. -/
def ofRealSmooth {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) :
    SimplexFamilyMap (smoothSimplexFamily E₁ M₁) (smoothSimplexFamily E₂ M₂) where
  toFun := f.toFun
  continuous := f.continuous
  map_mem hσ := isRealSmoothSimplex_pushforward f hσ

variable {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂]
  {F₁ : SimplexFamily M₁} {F₂ : SimplexFamily M₂}

/-- Pushforward of a `k`-simplex along a `SimplexFamilyMap`. -/
def mapSimplex (f : SimplexFamilyMap F₁ F₂) {k : ℕ} (σ : F₁.Simplex k) : F₂.Simplex k :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.continuous⟩)).app (op ⦋k⦌) σ.val,
    f.map_mem σ.prop⟩

lemma mapSimplex_face (f : SimplexFamilyMap F₁ F₂) {k : ℕ} (i : Fin (k + 2))
    (σ : F₁.Simplex (k + 1)) :
    f.mapSimplex (F₁.face i σ) = F₂.face i (f.mapSimplex σ) := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋k⦌)).injective
  ext _; rfl

lemma simplexRange_mapSimplex (f : SimplexFamilyMap F₁ F₂) {k : ℕ} (σ : F₁.Simplex k) :
    F₂.simplexRange (f.mapSimplex σ) = f.toFun '' F₁.simplexRange σ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋k⦌) σ.val) z, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩

/-- Pullback cochain map `C^*(F₂; K) → C^*(F₁; K)`. -/
def pullbackCochainHom (f : SimplexFamilyMap F₁ F₂) (K : Type*) [Field K] :
    SimpleCochainHom (F₂.cochainComplex K) (F₁.cochainComplex K) where
  f k :=
    { toFun := fun φ σ ↦ φ (f.mapSimplex σ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm k φ := funext fun σ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (f.mapSimplex (F₁.face i σ)) =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F₂.face i (f.mapSimplex σ))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [f.mapSimplex_face i σ]

/-- Pullback cochain map on subsets `C^*(A₂; K) → C^*(A₁; K)` for `f(A₁) ⊆ A₂`. -/
def pullbackSubsetHom (f : SimplexFamilyMap F₁ F₂) (K : Type*) [Field K]
    {A₁ : Set M₁} {A₂ : Set M₂} (hA : Set.MapsTo f.toFun A₁ A₂) :
    SimpleCochainHom (F₂.subsetCochainComplex K A₂) (F₁.subsetCochainComplex K A₁) where
  f k :=
    { toFun := fun φ σ ↦ φ ⟨f.mapSimplex σ.val, by
        rw [f.simplexRange_mapSimplex]; exact hA.image_subset.trans' (Set.image_mono σ.prop)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm k φ := funext fun σ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ ⟨f.mapSimplex (F₁.face i σ.val), _⟩ =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ ⟨F₂.face i (f.mapSimplex σ.val), _⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg₂ (· * ·) rfl (congrArg φ (Subtype.ext (f.mapSimplex_face i σ.val)))

/-- Pullback cochain map on relative pairs `C^*(M₂, A₂; K) → C^*(M₁, A₁; K)`. -/
def pullbackRelativeHom (f : SimplexFamilyMap F₁ F₂) (K : Type*) [Field K]
    {A₁ : Set M₁} {A₂ : Set M₂} (hA : Set.MapsTo f.toFun A₁ A₂) :
    SimpleCochainHom (F₂.relativeCochainComplex K A₂) (F₁.relativeCochainComplex K A₁) where
  f k :=
    { toFun := fun φ ↦ ⟨fun σ ↦ φ.val (f.mapSimplex σ), fun σ hσ ↦
        φ.prop (f.mapSimplex σ) (by
          rw [f.simplexRange_mapSimplex]; exact (Set.image_mono hσ).trans hA.image_subset)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm k φ := Subtype.ext (funext fun σ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (f.mapSimplex (F₁.face i σ)) =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F₂.face i (f.mapSimplex σ))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [f.mapSimplex_face i σ])

/-- Naturality morphism between relative pair short exact sequences. -/
def relativePairSESMorphism (f : SimplexFamilyMap F₁ F₂) (K : Type*) [Field K]
    {A₁ : Set M₁} {A₂ : Set M₂} (hA : Set.MapsTo f.toFun A₁ A₂) :
    SimpleCochainSESMorphism (F₂.relativePairSES K A₂) (F₁.relativePairSES K A₁) where
  α := f.pullbackRelativeHom K hA
  β := f.pullbackCochainHom K
  γ := f.pullbackSubsetHom K hA
  comm_i _ _ := rfl
  comm_p _ _ := rfl

/-- **Relative Homotopy Invariance (Five Lemma on Pair SES)**:
if a map of pairs `f : (M₁, A₁) → (M₂, A₂)` induces bijections on `H*(M)` and `H*(A)` in all
degrees, then it induces bijections on relative cohomology `H*(M₂, A₂) → H*(M₁, A₁)` in all
degrees! -/
theorem relativePair_homotopy_bijective (f : SimplexFamilyMap F₁ F₂) (K : Type*) [Field K]
    {A₁ : Set M₁} {A₂ : Set M₂} (hA : Set.MapsTo f.toFun A₁ A₂)
    (hM : ∀ k, Function.Bijective ((f.pullbackCochainHom K).cohom k))
    (hSub : ∀ k, Function.Bijective ((f.pullbackSubsetHom K hA).cohom k)) (k : ℕ) :
    Function.Bijective ((f.pullbackRelativeHom K hA).cohom k) :=
  (f.relativePairSESMorphism K hA).bijective_of_sides hM hSub k

end SimplexFamilyMap

-- === SECTION 2: Relative Excision Theorem (`SimplexFamily.excision_bijective`) ===

namespace SimplexFamily

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K]

/-- `(U, V)`-small `k`-cochains vanishing on all simplices landing in `V`. -/
def SmallRelativeCochains (U V : Opens M) (k : ℕ) : Submodule K (F.SmallCochain K U V k) where
  carrier := { φ | ∀ σ : F.SmallSimplex U V k, F.simplexRange σ.val ⊆ (V : Set M) → φ σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} hφ hψ σ hσ := by
    change φ σ + ψ σ = 0
    rw [hφ σ hσ, hψ σ hσ, add_zero]
  smul_mem' c {φ} hφ σ hσ := by
    change c * φ σ = 0
    rw [hφ σ hσ, mul_zero]

/-- Coboundary on `SmallRelativeCochains`. -/
def smallRelativeCoboundary (U V : Opens M) (k : ℕ) :
    F.SmallRelativeCochains K U V k →ₗ[K] F.SmallRelativeCochains K U V (k + 1) where
  toFun φ := ⟨F.smallCoboundary K U V k φ.val, fun σ hσ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.smallFace i σ) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [φ.prop (F.smallFace i σ) ((F.simplexRange_face_subset i σ.val).trans hσ), mul_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (F.smallCoboundary K U V k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (F.smallCoboundary K U V k) _ _)

/-- Cochain complex of `(U, V)`-small cochains relative to `V`. -/
def smallRelativeCochainComplex (U V : Opens M) : SimpleCochainComplex K where
  obj k := F.SmallRelativeCochains K U V k
  d k := F.smallRelativeCoboundary K U V k
  d_comp_d k φ := Subtype.ext (F.smallCoboundary_sq K U V k φ.val)

/-- Restriction from `(U, V)`-small cochains to `V`-simplices. -/
def smallToSubsetV (U V : Opens M) (k : ℕ) :
    F.SmallCochain K U V k →ₗ[K] F.SubsetCochain K (V : Set M) k where
  toFun φ σ := φ ⟨σ.val, Or.inr ((F.mem_simplexRange_iff σ.val).mp σ.prop)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Short exact sequence `0 → C^*_{small}(M, V) → C^*_{small}(M) → C^*(V) → 0`. -/
def smallRelativePairSES (U V : Opens M) :
    SimpleCochainSES (F.smallRelativeCochainComplex K U V)
      (F.smallCochainComplex K U V) (F.subsetCochainComplex K (V : Set M)) where
  i :=
    { f := fun k ↦ (F.SmallRelativeCochains K U V k).subtype
      comm := fun _ _ ↦ rfl }
  p :=
    { f := fun k ↦ F.smallToSubsetV K U V k
      comm := fun _ _ ↦ rfl }
  i_inj _ := Subtype.val_injective
  p_surj k ψ := by
    open Classical in
    refine ⟨fun σ ↦ if h : F.simplexRange σ.val ⊆ (V : Set M) then ψ ⟨σ.val, h⟩ else 0,
      funext fun σ ↦ ?_⟩
    change (if h : F.simplexRange σ.val ⊆ (V : Set M) then ψ ⟨σ.val, h⟩ else 0) = ψ σ
    rw [dite_eq_left_of_eq_true (eq_true σ.prop)]
  exact k φ := by
    constructor
    · intro h0
      refine ⟨⟨φ, fun σ hσ ↦ ?_⟩, rfl⟩
      have h := congrFun h0 ⟨σ.val, hσ⟩
      exact h
    · rintro ⟨ψ, rfl⟩
      funext σ
      exact ψ.prop ⟨σ.val, Or.inr ((F.mem_simplexRange_iff σ.val).mp σ.prop)⟩ σ.prop

/-- Restriction cochain map `C^*(M, V; K) → C^*_{small}(M, V; K)`. -/
def smallRelativeRestrictHom (U V : Opens M) :
    SimpleCochainHom (F.relativeCochainComplex K (V : Set M))
      (F.smallRelativeCochainComplex K U V) where
  f k :=
    { toFun := fun φ ↦ ⟨F.smallRestrict K U V k φ.val, fun σ hσ ↦ φ.prop σ.val hσ⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Restriction cochain map `C^*(M; K) → C^*_{small}(M; K)` as a `SimpleCochainHom`. -/
def smallRestrictCochainHom (U V : Opens M) :
    SimpleCochainHom (F.cochainComplex K) (F.smallCochainComplex K U V) where
  f k := F.smallRestrict K U V k
  comm _ _ := rfl

lemma smallRestrictCochainHom_cohom_bijective {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective ((F.smallRestrictCochainHom K U V).cohom k) :=
  F.smallRestrictCohom_bijective K hUV k

/-- SES morphism comparing `relativePairSES` and `smallRelativePairSES`. -/
def smallRelativeSESMorphism (U V : Opens M) :
    SimpleCochainSESMorphism (F.relativePairSES K (V : Set M))
      (F.smallRelativePairSES K U V) where
  α := F.smallRelativeRestrictHom K U V
  β := F.smallRestrictCochainHom K U V
  γ := { f := fun _ ↦ LinearMap.id, comm := fun _ _ ↦ rfl }
  comm_i _ _ := rfl
  comm_p _ _ := rfl

/-- `C^*(M, V; K) → C^*_{small}(M, V; K)` induces cohomology isomorphisms whenever `U ⊔ V = ⊤`. -/
theorem smallRelativeRestrict_bijective {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective ((F.smallRelativeRestrictHom K U V).cohom k) := by
  refine (F.smallRelativeSESMorphism K U V).bijective_of_sides
    (F.smallRestrictCochainHom_cohom_bijective K hUV) (fun m ↦ ?_) k
  have hid : (F.smallRelativeSESMorphism K U V).γ.cohom m = LinearMap.id := by
    apply LinearMap.ext; intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  rw [hid]
  exact Function.bijective_id

/-- Degreewise cochain map `C^*_{small}(M, V; K) → C^*(U, U ∩ V; K)`. -/
def excisionSmallToOpensHom (U V : Opens M) :
    SimpleCochainHom (F.smallRelativeCochainComplex K U V)
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (V : Set M))) where
  f k :=
    { toFun := fun φ ↦
        ⟨fun τ ↦ φ.val (F.pushLeftSmall U V τ), fun τ hτ ↦
          φ.prop (F.pushLeftSmall U V τ) (by
            rw [F.mem_simplexRange_iff]
            intro z
            exact hτ ⟨z, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

open Classical in
/-- Degreewise inverse cochain map `C^*(U, U ∩ V; K) → C^*_{small}(M, V; K)`. -/
def excisionOpensToSmallHom (U V : Opens M) :
    SimpleCochainHom
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (V : Set M)))
      (F.smallRelativeCochainComplex K U V) where
  f k :=
    { toFun := fun ψ ↦
        ⟨fun σ ↦
          if hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U then
            ψ.val ⟨liftSimplexToOpens σ.val.val hU, by
              change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
          else 0,
        fun σ hσ ↦ by
          dsimp only
          by_cases hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U
          · rw [dite_eq_left_of_eq_true (eq_true hU)]
            refine ψ.prop _ ?_
            rw [(F.restrictOpens U).mem_simplexRange_iff]
            intro z
            change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
              (liftSimplexToOpens σ.val.val hU)) z).val ∈ (V : Set M)
            dsimp only [liftSimplexToOpens]
            rw [Equiv.apply_symm_apply]
            exact hσ ⟨z, rfl⟩
          · rw [dite_eq_right_of_eq_false (eq_false hU)]⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (funext fun σ ↦ by
        change (if hU : _ then (ψ₁ + ψ₂).val _ else 0) =
          (if hU : _ then ψ₁.val _ else 0) + (if hU : _ then ψ₂.val _ else 0)
        by_cases hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U
        · rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU),
            dite_eq_left_of_eq_true (eq_true hU)]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false hU), dite_eq_right_of_eq_false (eq_false hU),
            dite_eq_right_of_eq_false (eq_false hU), add_zero])
      map_smul' := fun c ψ ↦ Subtype.ext (funext fun σ ↦ by
        change (if hU : _ then (c • ψ).val _ else 0) = c * (if hU : _ then ψ.val _ else 0)
        by_cases hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U
        · rw [dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hU)]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false hU), dite_eq_right_of_eq_false (eq_false hU),
            mul_zero]) }
  comm k ψ := Subtype.ext (funext fun σ ↦ by
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
        (if hUi : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
            (F.smallFace i σ).val.val) z ∈ U then
          ψ.val ⟨liftSimplexToOpens (F.smallFace i σ).val.val hUi, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]
            exact (F.smallFace i σ).val.prop⟩
        else 0) =
      if hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌) σ.val.val) z ∈ U then
        ((F.restrictOpens U).coboundary K k ψ.val)
          ⟨liftSimplexToOpens σ.val.val hU, by
            change F.isMem (k + 1) _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
      else 0
    by_cases hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌) σ.val.val) z ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hU)]
      dsimp only [SimplexFamily.coboundary]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hUi : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
          (F.smallFace i σ).val.val) z ∈ U := fun z ↦
        hU (StdSimplex.map (SimplexCategory.δ i).toOrderHom z)
      rw [dite_eq_left_of_eq_true (eq_true hUi)]
      refine congrArg₂ (· * ·) rfl (congrArg ψ.val (Subtype.ext ?_))
      apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
      ext (z : StdSimplex ℝ (Fin (k + 1)))
      dsimp only [liftSimplexToOpens]
      rw [Equiv.apply_symm_apply]
      change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (F.smallFace i σ).val.val) z =
        ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k + 1⦌)
          (liftSimplexToOpens σ.val.val hU))
          (StdSimplex.map (SimplexCategory.δ i).toOrderHom z)).val
      dsimp only [liftSimplexToOpens]
      rw [Equiv.apply_symm_apply]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hU)]
      have hV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌) σ.val.val) z ∈ V :=
        σ.prop.resolve_left hU
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hUi : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
          (F.smallFace i σ).val.val) z ∈ U
      · rw [dite_eq_left_of_eq_true (eq_true hUi)]
        have hVi : (F.restrictOpens U).simplexRange
            ⟨liftSimplexToOpens (F.smallFace i σ).val.val hUi, by
              change F.isMem k _; rw [pushforward_liftSimplexToOpens]
              exact (F.smallFace i σ).val.prop⟩ ⊆ Subtype.val ⁻¹' (V : Set M) := by
          rw [(F.restrictOpens U).mem_simplexRange_iff]
          intro z
          change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
            (liftSimplexToOpens (F.smallFace i σ).val.val hUi)) z).val ∈ (V : Set M)
          dsimp only [liftSimplexToOpens]
          rw [Equiv.apply_symm_apply]
          exact hV (StdSimplex.map (SimplexCategory.δ i).toOrderHom z)
        rw [ψ.prop _ hVi, mul_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hUi), mul_zero])

lemma excisionSmallToOpens_bijective (U V : Opens M) (k : ℕ) :
    Function.Bijective ((F.excisionSmallToOpensHom K U V).cohom k) := by
  open Classical in
  have hleft : Function.LeftInverse ((F.excisionOpensToSmallHom K U V).cohom k)
      ((F.excisionSmallToOpensHom K U V).cohom k) := fun x ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    change (if hU : _ then z.val.val (F.pushLeftSmall U V _) else 0) = z.val.val σ
    by_cases hU : ∀ z', (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z' ∈ U
    · rw [dite_eq_left_of_eq_true (eq_true hU)]
      exact congrArg z.val.val
        (Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val hU)))
    · rw [dite_eq_right_of_eq_false (eq_false hU)]
      have hV : F.simplexRange σ.val ⊆ (V : Set M) :=
        (F.mem_simplexRange_iff σ.val).mpr (σ.prop.resolve_left hU)
      exact (z.val.prop σ hV).symm
  have hright : Function.RightInverse ((F.excisionOpensToSmallHom K U V).cohom k)
      ((F.excisionSmallToOpensHom K U V).cohom k) := fun y ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext; apply Subtype.ext; funext τ
    have hU : ∀ z', (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
        (F.pushLeftSmall U V τ).val.val) z' ∈ U := fun z' ↦
      ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) τ.val) z').prop
    change (if h : _ then z.val.val _ else 0) = z.val.val τ
    rw [dite_eq_left_of_eq_true (eq_true hU)]
    exact congrArg z.val.val (Subtype.ext (liftSimplexToOpens_pushforward τ.val hU))
  exact ⟨hleft.injective, hright.surjective⟩

/-- Open-inclusion pullback cochain map `C^*(M, V; K) → C^*(U, Subtype.val ⁻¹' V; K)`. -/
def openPullbackRelativeHom (U : Opens M) (A : Set M) :
    SimpleCochainHom (F.relativeCochainComplex K A)
      ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' A)) where
  f k :=
    { toFun := fun φ ↦
        ⟨fun τ ↦ φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋k⦌) τ.val, τ.prop⟩,
        fun _ hτ ↦ φ.prop _ ((F.mem_simplexRange_iff _).mpr fun z ↦ hτ ⟨z, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Open-inclusion pullback on relative cohomology
`H^k(M, A; K) →ₗ[K] H^k(U, Subtype.val ⁻¹' A; K)`. -/
def openPullbackRelative (U : Opens M) (A : Set M) (k : ℕ) :
    F.RelativeCohomology K A k →ₗ[K]
      (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' A) k :=
  (F.openPullbackRelativeHom K U A).cohom k

/-- **Universal Excision Theorem (Open-Cover Form)**:
if `U, V : Opens M` satisfy `U ⊔ V = ⊤`, then the restriction map
`H^k(M, V; K) →ₗ[K] H^k(U, Subtype.val ⁻¹' V; K)` is bijective in ALL degrees! -/
theorem excisionOpens_bijective {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective (F.openPullbackRelative K U (V : Set M) k) := by
  have hfac : F.openPullbackRelative K U (V : Set M) k =
      ((F.excisionSmallToOpensHom K U V).cohom k).comp
        ((F.smallRelativeRestrictHom K U V).cohom k) := by
    apply LinearMap.ext; intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  rw [hfac]
  exact (F.excisionSmallToOpens_bijective K U V k).comp
    (F.smallRelativeRestrict_bijective K hUV k)

/-- Universal Excision linear equivalence for open cover `U ⊔ V = ⊤`. -/
def excisionOpensEquiv {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    F.RelativeCohomology K (V : Set M) k ≃ₗ[K]
      (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' (V : Set M)) k :=
  LinearEquiv.ofBijective (F.openPullbackRelative K U (V : Set M) k)
    (F.excisionOpens_bijective K hUV k)

/-- **Universal Excision Theorem (Closed-Subset Form)**:
for ANY `SimplexFamily F`, ANY field `K`, open `U : Opens M`, and closed `C ⊆ U`, the restriction
`H^k(M, Cᶜ; K) →ₗ[K] H^k(U, {x : U | x.val ∉ C}; K)` is bijective in ALL degrees! -/
theorem excision_bijective (U : Opens M) {C : Set M} (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (k : ℕ) :
    Function.Bijective (F.openPullbackRelative K U Cᶜ k) := by
  let V : Opens M := ⟨Cᶜ, hC.isOpen_compl⟩
  have hUV : U ⊔ V = ⊤ := by
    ext x
    change x ∈ (U : Set M) ∨ x ∈ Cᶜ ↔ True
    rw [iff_true]
    by_cases hx : x ∈ C
    · exact Or.inl (hCU hx)
    · exact Or.inr hx
  exact F.excisionOpens_bijective K hUV k

/-- **Universal Excision Linear Equivalence**:
`H^k(M, Cᶜ; K) ≃ₗ[K] H^k(U, {x : U | x.val ∉ C}; K)` for closed `C ⊆ U`. -/
def excisionEquiv (U : Opens M) {C : Set M} (hC : IsClosed C) (hCU : C ⊆ (U : Set M)) (k : ℕ) :
    F.RelativeCohomology K Cᶜ k ≃ₗ[K]
      (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' Cᶜ) k :=
  LinearEquiv.ofBijective (F.openPullbackRelative K U Cᶜ k)
    (F.excision_bijective K U hC hCU k)

lemma excisionEquiv_apply (U : Opens M) {C : Set M} (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (k : ℕ) (x : F.RelativeCohomology K Cᶜ k) :
    F.excisionEquiv K U hC hCU k x = F.openPullbackRelative K U Cᶜ k x := rfl

lemma openPullbackRelative_comp_mono (U : Opens M) {A₁ A₂ : Set M} (hA : A₁ ⊆ A₂) (k : ℕ)
    (x : F.RelativeCohomology K A₂ k) :
    F.openPullbackRelative K U A₁ k (F.relativeMono K hA k x) =
      (F.restrictOpens U).relativeMono K (Set.preimage_mono hA) k
        (F.openPullbackRelative K U A₂ k x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma excisionEquiv_symm_mono (U : Opens M) {C₁ C₂ : Set M}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hC₁U : C₁ ⊆ (U : Set M)) (hC₂U : C₂ ⊆ (U : Set M))
    (hsub : C₁ ⊆ C₂) (k : ℕ)
    (y : (F.restrictOpens U).RelativeCohomology K (Subtype.val ⁻¹' C₁ᶜ) k) :
    F.relativeMono K (Set.compl_subset_compl.mpr hsub) k
        ((F.excisionEquiv K U hC₁ hC₁U k).symm y) =
      (F.excisionEquiv K U hC₂ hC₂U k).symm
        ((F.restrictOpens U).relativeMono K
          (Set.preimage_mono (Set.compl_subset_compl.mpr hsub)) k y) := by
  apply (F.excisionEquiv K U hC₂ hC₂U k).injective
  rw [LinearEquiv.apply_symm_apply, excisionEquiv_apply,
    F.openPullbackRelative_comp_mono K U (Set.compl_subset_compl.mpr hsub) k]
  change (F.restrictOpens U).relativeMono K _ k
      (F.excisionEquiv K U hC₁ hC₁U k ((F.excisionEquiv K U hC₁ hC₁U k).symm y)) = _
  rw [LinearEquiv.apply_symm_apply]

-- === SECTION 3: Compactly Supported Singular & Smooth-Singular Cohomology (`H*_c`) and `j_*` ===

/-- Compactly supported `k`-cochains `C^k_c(F; K) ≤ C^k(F; K)`: cochains vanishing on all
simplices outside some compact subset `C ⊆ M`. -/
def CompactCochains (k : ℕ) : Submodule K (F.Cochain K k) where
  carrier := { φ | ∃ C : Set M, IsCompact C ∧ ∀ σ : F.Simplex k, F.simplexRange σ ⊆ Cᶜ → φ σ = 0 }
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro φ ψ ⟨C₁, hC₁, hφ⟩ ⟨C₂, hC₂, hψ⟩
    refine ⟨C₁ ∪ C₂, hC₁.union hC₂, fun σ hσ ↦ ?_⟩
    change φ σ + ψ σ = 0
    have h1 : F.simplexRange σ ⊆ C₁ᶜ := hσ.trans (Set.compl_subset_compl.mpr Set.subset_union_left)
    have h2 : F.simplexRange σ ⊆ C₂ᶜ := hσ.trans (Set.compl_subset_compl.mpr Set.subset_union_right)
    rw [hφ σ h1, hψ σ h2, add_zero]
  smul_mem' := by
    rintro c φ ⟨C, hC, hφ⟩
    refine ⟨C, hC, fun σ hσ ↦ ?_⟩
    change c * φ σ = 0
    rw [hφ σ hσ, mul_zero]

/-- Coboundary operator on compactly supported cochains. -/
def compactCoboundary (k : ℕ) :
    F.CompactCochains K k →ₗ[K] F.CompactCochains K (k + 1) where
  toFun φ := ⟨F.coboundary K k φ.val, by
    obtain ⟨C, hC, hφ⟩ := φ.prop
    refine ⟨C, hC, fun σ hσ ↦ ?_⟩
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.face i σ) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hφ (F.face i σ) ((F.simplexRange_face_subset i σ).trans hσ), mul_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (F.coboundary K k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (F.coboundary K k) _ _)

/-- Compactly supported cochain complex `C^*_c(F; K)`. -/
def compactCochainComplex : SimpleCochainComplex K where
  obj k := F.CompactCochains K k
  d k := F.compactCoboundary K k
  d_comp_d k φ := Subtype.ext (F.coboundary_sq K k φ.val)

/-- Compactly supported cohomology `H^k_c(F; K)` of a `SimplexFamily F`. -/
abbrev CompactCohomology (k : ℕ) : Type _ :=
  (F.compactCochainComplex K).H k

/-- Canonical inclusion `C^*_c(F; K) → C^*(F; K)`. -/
def compactToFullHom : SimpleCochainHom (F.compactCochainComplex K) (F.cochainComplex K) where
  f k := (F.CompactCochains K k).subtype
  comm _ _ := rfl

/-- Canonical map `H^k_c(F; K) →ₗ[K] H^k(F; K)`. -/
def compactToFull (k : ℕ) : F.CompactCohomology K k →ₗ[K] (F.cochainComplex K).H k :=
  (F.compactToFullHom K).cohom k

/-- When `M` is compact, every cochain has compact support (`C = univ`), giving a canonical
`K`-linear equivalence `H^k_c(F; K) ≃ₗ[K] H^k(F; K)`. -/
def compactCohomologyEquivOfCompact [CompactSpace M] (k : ℕ) :
    F.CompactCohomology K k ≃ₗ[K] (F.cochainComplex K).H k :=
  let invHom : SimpleCochainHom (F.cochainComplex K) (F.compactCochainComplex K) :=
    { f := fun m ↦
        { toFun := fun φ ↦ ⟨φ, Set.univ, isCompact_univ, fun σ hσ ↦ by
            obtain ⟨x, hx⟩ := F.simplexRange_nonempty σ
            exact (hσ hx (Set.mem_univ x)).elim⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (F.compactToFull K k) (invHom.cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- Cochain inclusion `C^*(M, Cᶜ; K) → C^*_c(M; K)` for a compact set `C : Set M`. -/
def relativeToCompactHom {C : Set M} (hC : IsCompact C) :
    SimpleCochainHom (F.relativeCochainComplex K Cᶜ) (F.compactCochainComplex K) where
  f _ :=
    { toFun := fun φ ↦ ⟨φ.val, C, hC, φ.prop⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- Canonical colimit map `H^k(M, Cᶜ; K) →ₗ[K] H^k_c(M; K)` for compact `C : Set M`. -/
def relativeToCompact {C : Set M} (hC : IsCompact C) (k : ℕ) :
    F.RelativeCohomology K Cᶜ k →ₗ[K] F.CompactCohomology K k :=
  (F.relativeToCompactHom K hC).cohom k

lemma relativeToCompact_comp_mono {C₁ C₂ : Set M} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂)
    (hsub : C₁ ⊆ C₂) (k : ℕ) (x : F.RelativeCohomology K C₁ᶜ k) :
    F.relativeToCompact K hC₂ k (F.relativeMono K (Set.compl_subset_compl.mpr hsub) k x) =
      F.relativeToCompact K hC₁ k x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Every compactly supported cohomology class comes from `H^k(M, Cᶜ; K)` for some compact `C`. -/
theorem exists_compact_representative (k : ℕ) (x : F.CompactCohomology K k) :
    ∃ (C : Set M) (hC : IsCompact C) (y : F.RelativeCohomology K Cᶜ k),
      F.relativeToCompact K hC k y = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨C, hC, hφ⟩ := z.val.prop
  have hz_val : F.coboundary K k z.val.val = 0 :=
    congrArg Subtype.val (show (F.compactCochainComplex K).d k z.val = 0 from z.prop)
  have hz : (F.relativeCochainComplex K Cᶜ).d k ⟨z.val.val, hφ⟩ = 0 :=
    Subtype.ext hz_val
  exact ⟨C, hC, (F.relativeCochainComplex K Cᶜ).mkClass ⟨z.val.val, hφ⟩ hz, rfl⟩

/-- Directed-colimit kernel criterion: `relativeToCompact C x = 0` iff `x` vanishes after
enlarging `C` to some compact `C' ⊇ C`. -/
theorem relativeToCompact_eq_zero_iff {C : Set M} (hC : IsCompact C) (k : ℕ)
    (x : F.RelativeCohomology K Cᶜ k) :
    F.relativeToCompact K hC k x = 0 ↔
      ∃ (C' : Set M) (_ : IsCompact C') (hsub : C ⊆ C'),
        F.relativeMono K (Set.compl_subset_compl.mpr hsub) k x = 0 := by
  constructor
  · intro h0
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [(F.relativeCochainComplex K Cᶜ).mk_eq_mkClass z] at h0 ⊢
    cases k with
    | zero =>
      rw [relativeToCompact, SimpleCochainHom.cohom_mk,
        (F.compactCochainComplex K).mkClass_eq_zero_zero] at h0
      have hval : z.val.val = 0 := congrArg Subtype.val h0
      refine ⟨C, hC, Subset.refl C, ?_⟩
      rw [relativeMono, SimpleCochainHom.cohom_mk,
        (F.relativeCochainComplex K Cᶜ).mkClass_eq_zero_zero]
      exact Subtype.ext hval
    | succ k' =>
      rw [relativeToCompact, SimpleCochainHom.cohom_mk,
        (F.compactCochainComplex K).mkClass_eq_zero_succ] at h0
      obtain ⟨η, hη⟩ := h0
      have hη_val : F.coboundary K k' η.val = z.val.val := congrArg Subtype.val hη
      obtain ⟨C₀, hC₀, hη_supp⟩ := η.prop
      refine ⟨C ∪ C₀, hC.union hC₀, Set.subset_union_left, ?_⟩
      rw [relativeMono, SimpleCochainHom.cohom_mk,
        (F.relativeCochainComplex K (C ∪ C₀)ᶜ).mkClass_eq_zero_succ]
      refine ⟨⟨η.val, fun σ hσ ↦
        hη_supp σ (hσ.trans (Set.compl_subset_compl.mpr Set.subset_union_right))⟩, ?_⟩
      exact Subtype.ext hη_val
  · rintro ⟨C', hC', hsub, h0⟩
    rw [← F.relativeToCompact_comp_mono K hC hC' hsub k x, h0, map_zero]

/-- Helper transport of relative cohomology along a set equality `A₁ = A₂`. -/
def relativeCast {A₁ A₂ : Set M} (h : A₁ = A₂) (k : ℕ) :
    F.RelativeCohomology K A₁ k ≃ₗ[K] F.RelativeCohomology K A₂ k :=
  LinearEquiv.ofLinearMap (F.relativeMono K h.superset k) (F.relativeMono K h.subset k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- Helper: extension-by-zero on a chosen compact set `C_U ⊆ U` via `excisionEquiv.symm`. -/
def compactExtendByZeroOn [T2Space M] (U : Opens M) {C_U : Set U} (hC_U : IsCompact C_U) (k : ℕ) :
    (F.restrictOpens U).RelativeCohomology K C_Uᶜ k →ₗ[K] F.CompactCohomology K k :=
  have hC : IsCompact ((Subtype.val : U → M) '' C_U) := hC_U.image continuous_subtypeVal
  have hCU : (Subtype.val : U → M) '' C_U ⊆ (U : Set M) := by
    rintro _ ⟨x, _, rfl⟩; exact x.prop
  have hpre : Subtype.val ⁻¹' ((Subtype.val : U → M) '' C_U)ᶜ = C_Uᶜ := by
    ext x; simp
  (F.relativeToCompact K hC k).comp
    ((F.excisionEquiv K U hC.isClosed hCU k).symm.toLinearMap.comp
      ((F.restrictOpens U).relativeCast K hpre.symm k).toLinearMap)

lemma compactExtendByZeroOn_mono [T2Space M] (U : Opens M) {C₁ C₂ : Set U}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hsub : C₁ ⊆ C₂) (k : ℕ)
    (y : (F.restrictOpens U).RelativeCohomology K C₁ᶜ k) :
    F.compactExtendByZeroOn K U hC₂ k
        ((F.restrictOpens U).relativeMono K (Set.compl_subset_compl.mpr hsub) k y) =
      F.compactExtendByZeroOn K U hC₁ k y := by
  have h1 : IsCompact ((Subtype.val : U → M) '' C₁) := hC₁.image continuous_subtypeVal
  have h2 : IsCompact ((Subtype.val : U → M) '' C₂) := hC₂.image continuous_subtypeVal
  have h1U : (Subtype.val : U → M) '' C₁ ⊆ (U : Set M) := by rintro _ ⟨x, _, rfl⟩; exact x.prop
  have h2U : (Subtype.val : U → M) '' C₂ ⊆ (U : Set M) := by rintro _ ⟨x, _, rfl⟩; exact x.prop
  have himg : (Subtype.val : U → M) '' C₁ ⊆ (Subtype.val : U → M) '' C₂ := Set.image_mono hsub
  have hpre1 : Subtype.val ⁻¹' ((Subtype.val : U → M) '' C₁)ᶜ = C₁ᶜ := by
    ext x; simp
  have hpre2 : Subtype.val ⁻¹' ((Subtype.val : U → M) '' C₂)ᶜ = C₂ᶜ := by
    ext x; simp
  dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← F.relativeToCompact_comp_mono K h1 h2 himg k]
  congr 1
  rw [F.excisionEquiv_symm_mono K U h1.isClosed h2.isClosed h1U h2U himg k]
  congr 1
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

lemma compactExtendByZeroOn_wellDefined [T2Space M] (U : Opens M) {C₁ C₂ : Set U}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (k : ℕ)
    {y₁ : (F.restrictOpens U).RelativeCohomology K C₁ᶜ k}
    {y₂ : (F.restrictOpens U).RelativeCohomology K C₂ᶜ k}
    (hEq : (F.restrictOpens U).relativeToCompact K hC₁ k y₁ =
      (F.restrictOpens U).relativeToCompact K hC₂ k y₂) :
    F.compactExtendByZeroOn K U hC₁ k y₁ = F.compactExtendByZeroOn K U hC₂ k y₂ := by
  let C₁₂ : Set U := C₁ ∪ C₂
  have hC₁₂ : IsCompact C₁₂ := hC₁.union hC₂
  have h1 : C₁ ⊆ C₁₂ := Set.subset_union_left
  have h2 : C₂ ⊆ C₁₂ := Set.subset_union_right
  let z₁ := (F.restrictOpens U).relativeMono K (Set.compl_subset_compl.mpr h1) k y₁
  let z₂ := (F.restrictOpens U).relativeMono K (Set.compl_subset_compl.mpr h2) k y₂
  have hdiff0 : (F.restrictOpens U).relativeToCompact K hC₁₂ k (z₁ - z₂) = 0 := by
    rw [map_sub, (F.restrictOpens U).relativeToCompact_comp_mono K hC₁ hC₁₂ h1,
      (F.restrictOpens U).relativeToCompact_comp_mono K hC₂ hC₁₂ h2, hEq, sub_self]
  obtain ⟨C₃, hC₃, hsub, hz0⟩ :=
    ((F.restrictOpens U).relativeToCompact_eq_zero_iff K hC₁₂ k (z₁ - z₂)).mp hdiff0
  rw [map_sub, sub_eq_zero] at hz0
  rw [← F.compactExtendByZeroOn_mono K U hC₁ hC₁₂ h1 k y₁,
    ← F.compactExtendByZeroOn_mono K U hC₂ hC₁₂ h2 k y₂,
    ← F.compactExtendByZeroOn_mono K U hC₁₂ hC₃ hsub k z₁,
    ← F.compactExtendByZeroOn_mono K U hC₁₂ hC₃ hsub k z₂, hz0]

/-- **Covariant Extension-by-Zero `j_* : H^k_c(U; K) →ₗ[K] H^k_c(M; K)`** for an open subset
`U : Opens M` of a Hausdorff space `M`, defined canonically via Excision on compact supports. -/
def compactExtendByZero [T2Space M] (U : Opens M) (k : ℕ) :
    (F.restrictOpens U).CompactCohomology K k →ₗ[K] F.CompactCohomology K k where
  toFun x :=
    let h := (F.restrictOpens U).exists_compact_representative K k x
    F.compactExtendByZeroOn K U (Classical.choose_spec h).choose k
      (Classical.choose_spec (Classical.choose_spec h)).choose
  map_add' x₁ x₂ := by
    obtain ⟨C₁, hC₁, y₁, rfl⟩ := (F.restrictOpens U).exists_compact_representative K k x₁
    obtain ⟨C₂, hC₂, y₂, rfl⟩ := (F.restrictOpens U).exists_compact_representative K k x₂
    let C₁₂ : Set U := C₁ ∪ C₂
    have hC₁₂ : IsCompact C₁₂ := hC₁.union hC₂
    have h1 : C₁ ⊆ C₁₂ := Set.subset_union_left
    have h2 : C₂ ⊆ C₁₂ := Set.subset_union_right
    let z₁ := (F.restrictOpens U).relativeMono K (Set.compl_subset_compl.mpr h1) k y₁
    let z₂ := (F.restrictOpens U).relativeMono K (Set.compl_subset_compl.mpr h2) k y₂
    have hsum : (F.restrictOpens U).relativeToCompact K hC₁ k y₁ +
        (F.restrictOpens U).relativeToCompact K hC₂ k y₂ =
        (F.restrictOpens U).relativeToCompact K hC₁₂ k (z₁ + z₂) := by
      rw [map_add, (F.restrictOpens U).relativeToCompact_comp_mono K hC₁ hC₁₂ h1,
        (F.restrictOpens U).relativeToCompact_comp_mono K hC₂ hC₁₂ h2]
    have hL := F.compactExtendByZeroOn_wellDefined K U _ hC₁₂ k
      ((Classical.choose_spec (Classical.choose_spec
        ((F.restrictOpens U).exists_compact_representative K k
          ((F.restrictOpens U).relativeToCompact K hC₁ k y₁ +
            (F.restrictOpens U).relativeToCompact K hC₂ k y₂)))).choose_spec.trans hsum)
    have hR1 := F.compactExtendByZeroOn_wellDefined K U _ hC₁ k
      (Classical.choose_spec (Classical.choose_spec
        ((F.restrictOpens U).exists_compact_representative K k
          ((F.restrictOpens U).relativeToCompact K hC₁ k y₁)))).choose_spec
    have hR2 := F.compactExtendByZeroOn_wellDefined K U _ hC₂ k
      (Classical.choose_spec (Classical.choose_spec
        ((F.restrictOpens U).exists_compact_representative K k
          ((F.restrictOpens U).relativeToCompact K hC₂ k y₂)))).choose_spec
    dsimp only
    rw [hL, hR1, hR2, map_add,
      F.compactExtendByZeroOn_mono K U hC₁ hC₁₂ h1 k y₁,
      F.compactExtendByZeroOn_mono K U hC₂ hC₁₂ h2 k y₂]
  map_smul' c x := by
    obtain ⟨C, hC, y, rfl⟩ := (F.restrictOpens U).exists_compact_representative K k x
    have hsm : c • (F.restrictOpens U).relativeToCompact K hC k y =
        (F.restrictOpens U).relativeToCompact K hC k (c • y) := (map_smul _ c y).symm
    have hL := F.compactExtendByZeroOn_wellDefined K U _ hC k
      ((Classical.choose_spec (Classical.choose_spec
        ((F.restrictOpens U).exists_compact_representative K k
          (c • (F.restrictOpens U).relativeToCompact K hC k y)))).choose_spec.trans hsm)
    have hR := F.compactExtendByZeroOn_wellDefined K U _ hC k
      (Classical.choose_spec (Classical.choose_spec
        ((F.restrictOpens U).exists_compact_representative K k
          ((F.restrictOpens U).relativeToCompact K hC k y)))).choose_spec
    dsimp only [RingHom.id_apply]
    rw [hL, hR, map_smul]

/-- Characteristic formula for `compactExtendByZero` on a compactly supported relative class. -/
theorem compactExtendByZero_relativeToCompact [T2Space M] (U : Opens M) {C_U : Set U}
    (hC_U : IsCompact C_U) (k : ℕ) (y : (F.restrictOpens U).RelativeCohomology K C_Uᶜ k) :
    F.compactExtendByZero K U k ((F.restrictOpens U).relativeToCompact K hC_U k y) =
      F.compactExtendByZeroOn K U hC_U k y :=
  F.compactExtendByZeroOn_wellDefined K U _ hC_U k
    (Classical.choose_spec (Classical.choose_spec
      ((F.restrictOpens U).exists_compact_representative K k _))).choose_spec

/-- Canonical equivalence between `((F.restrictOpens V).restrictOpens U')` and `F.restrictOpens U`
for `U ≤ V` (`U' = Subtype.val ⁻¹' U`). -/
def restrictOpensTransSimplexEquiv {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    let U' : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
    ((F.restrictOpens V).restrictOpens U').Simplex k ≃ (F.restrictOpens U).Simplex k :=
  let U' : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let toU : U' → U := fun x ↦ ⟨x.val.val, x.prop⟩
  let toU' : U → U' := fun x ↦ ⟨⟨x.val, hUV x.prop⟩, x.prop⟩
  have htoU : Continuous toU :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun x ↦ x.prop
  have htoU' : Continuous toU' :=
    (continuous_subtypeVal.subtype_mk fun x ↦ hUV x.prop).subtype_mk fun x ↦ x.prop
  { toFun := fun σ ↦
      ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨toU, htoU⟩)).app (op ⦋k⦌) σ.val, by
        have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋k⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨toU, htoU⟩)).app (op ⦋k⦌) σ.val) =
            (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
              ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
                σ.val) := by
          apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
          ext _; rfl
        change F.isMem k _; rw [hEq]; exact σ.prop⟩
    invFun := fun τ ↦
      ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨toU', htoU'⟩)).app (op ⦋k⦌) τ.val, by
        have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋k⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋k⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨toU', htoU'⟩)).app (op ⦋k⦌) τ.val)) =
            (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
              τ.val := by
          apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
          ext _; rfl
        change F.isMem k _; rw [hEq]; exact τ.prop⟩
    left_inv := fun σ ↦ by
      apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of U') (op ⦋k⦌)).injective
      ext _; rfl
    right_inv := fun τ ↦ by
      apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
      ext _; rfl }

/-- Covariant extension-by-zero `H^k_c(U; K) →ₗ[K] H^k_c(V; K)` for `U ≤ V` in `Opens M`. -/
def compactExtendByZeroLe [T2Space M] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    (F.restrictOpens U).CompactCohomology K k →ₗ[K]
      (F.restrictOpens V).CompactCohomology K k :=
  let U' : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let toU' : U → U' := fun x ↦ ⟨⟨x.val, hUV x.prop⟩, x.prop⟩
  have htoU' : Continuous toU' :=
    (continuous_subtypeVal.subtype_mk fun x ↦ hUV x.prop).subtype_mk fun x ↦ x.prop
  let toU : U' → U := fun x ↦ ⟨x.val.val, x.prop⟩
  let transferHom :
      SimpleCochainHom ((F.restrictOpens U).compactCochainComplex K)
        (((F.restrictOpens V).restrictOpens U').compactCochainComplex K) :=
    { f := fun m ↦
        { toFun := fun φ ↦
            ⟨fun σ ↦ φ.val (F.restrictOpensTransSimplexEquiv hUV m σ), by
              obtain ⟨C, hC, hφ⟩ := φ.prop
              refine ⟨toU' '' C, hC.image htoU', fun σ hσ ↦ hφ _ ?_⟩
              rw [(F.restrictOpens U).mem_simplexRange_iff]
              intro z hz
              have hmem := hσ ⟨z, rfl⟩
              exact hmem ⟨_, hz, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun m φ ↦ Subtype.ext (funext fun σ ↦ by
        change ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) *
            φ.val (F.restrictOpensTransSimplexEquiv hUV m
              (((F.restrictOpens V).restrictOpens U').face i σ)) =
          ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) *
            φ.val ((F.restrictOpens U).face i (F.restrictOpensTransSimplexEquiv hUV (m + 1) σ))
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine congrArg₂ (· * ·) rfl (congrArg φ.val (Subtype.ext ?_))
        apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋m⦌)).injective
        ext _; rfl) }
  ((F.restrictOpens V).compactExtendByZero K U' k).comp (transferHom.cohom k)

/-- **Functoriality of `compactExtendByZero`**: for `U ≤ V` in `Opens M`,
`j_{V → M} ∘ j_{U → V} = j_{U → M}`! -/
theorem compactExtendByZero_comp [T2Space M] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    (F.compactExtendByZero K V k).comp (F.compactExtendByZeroLe K hUV k) =
      F.compactExtendByZero K U k := by
  apply LinearMap.ext; intro x
  obtain ⟨C_U, hC_U, y, rfl⟩ := (F.restrictOpens U).exists_compact_representative K k x
  let U' : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let toU' : U → U' := fun p ↦ ⟨⟨p.val, hUV p.prop⟩, p.prop⟩
  have htoU' : Continuous toU' :=
    (continuous_subtypeVal.subtype_mk fun p ↦ hUV p.prop).subtype_mk fun p ↦ p.prop
  let C_U' : Set U' := toU' '' C_U
  have hC_U' : IsCompact C_U' := hC_U.image htoU'
  let C_V : Set V := Subtype.val '' C_U'
  have hC_V : IsCompact C_V := hC_U'.image continuous_subtypeVal
  have hC_VU' : C_V ⊆ (U' : Set V) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
  let C_M : Set M := Subtype.val '' C_U
  have hC_M : IsCompact C_M := hC_U.image continuous_subtypeVal
  have hC_MV : C_M ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact hUV p.prop
  have hC_MU : C_M ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
  have hCM_eq : (Subtype.val : V → M) '' C_V = C_M := by
    ext m; constructor
    · rintro ⟨_, ⟨⟨⟨m, hmV⟩, hmU⟩, ⟨p, hp, hpeq⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, congrArg (fun q : U' ↦ q.val.val) hpeq⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.val, hUV p.prop⟩, ⟨toU' p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  -- Pullback `y` from `H^k(M, C_Mᶜ)` along `M ⊇ V ⊇ U`:
  have hpreU : Subtype.val ⁻¹' C_Mᶜ = C_Uᶜ := by
    ext p; simp [C_M]
  let wM : F.RelativeCohomology K C_Mᶜ k :=
    (F.excisionEquiv K U hC_M.isClosed hC_MU k).symm
      ((F.restrictOpens U).relativeCast K hpreU.symm k y)
  have hwM_U : F.openPullbackRelative K U C_Mᶜ k wM =
      (F.restrictOpens U).relativeCast K hpreU.symm k y :=
    (F.excisionEquiv K U hC_M.isClosed hC_MU k).apply_symm_apply _
  -- Check that `compactExtendByZero U k` sends `[y]` to `relativeToCompact hC_M k wM`:
  have hRHS : F.compactExtendByZero K U k ((F.restrictOpens U).relativeToCompact K hC_U k y) =
      F.relativeToCompact K hC_M k wM := by
    rw [F.compactExtendByZero_relativeToCompact K U hC_U k y]
    rfl
  rw [LinearMap.comp_apply, hRHS]
  -- Now trace the LHS step by step via `wM`:
  have hpreV : Subtype.val ⁻¹' C_Mᶜ = C_Vᶜ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    constructor <;> intro h hmem
    · apply h; rw [← hCM_eq]; exact ⟨q, hmem, rfl⟩
    · rw [← hCM_eq] at hmem; obtain ⟨q', hq', heq⟩ := hmem
      exact h ((Subtype.ext heq) ▸ hq')
  let wV : (F.restrictOpens V).RelativeCohomology K C_Vᶜ k :=
    (F.restrictOpens V).relativeCast K hpreV k (F.openPullbackRelative K V C_Mᶜ k wM)
  have hpreU' : Subtype.val ⁻¹' C_Vᶜ = C_U'ᶜ := by
    ext p; simp [C_V]
  let transferRelHom :
      SimpleCochainHom ((F.restrictOpens U).relativeCochainComplex K C_Uᶜ)
        (((F.restrictOpens V).restrictOpens U').relativeCochainComplex K C_U'ᶜ) :=
    { f := fun m ↦
        { toFun := fun φ ↦
            ⟨fun σ ↦ φ.val (F.restrictOpensTransSimplexEquiv hUV m σ), fun σ hσ ↦ φ.prop _ (by
              rw [(F.restrictOpens U).mem_simplexRange_iff]
              intro z hz
              exact hσ ⟨z, rfl⟩ ⟨_, hz, rfl⟩)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun m φ ↦ Subtype.ext (funext fun σ ↦ by
        change ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) *
            φ.val (F.restrictOpensTransSimplexEquiv hUV m
              (((F.restrictOpens V).restrictOpens U').face i σ)) =
          ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) *
            φ.val ((F.restrictOpens U).face i (F.restrictOpensTransSimplexEquiv hUV (m + 1) σ))
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine congrArg₂ (· * ·) rfl (congrArg φ.val (Subtype.ext ?_))
        apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋m⦌)).injective
        ext _; rfl) }
  have hstep1 : F.compactExtendByZeroLe K hUV k
      ((F.restrictOpens U).relativeToCompact K hC_U k y) =
      (F.restrictOpens V).relativeToCompact K hC_V k wV := by
    have htr_rel : F.compactExtendByZeroLe K hUV k
        ((F.restrictOpens U).relativeToCompact K hC_U k y) =
        (F.restrictOpens V).compactExtendByZero K U' k
          (((F.restrictOpens V).restrictOpens U').relativeToCompact K hC_U' k
            (transferRelHom.cohom k y)) := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
    rw [htr_rel, (F.restrictOpens V).compactExtendByZero_relativeToCompact K U' hC_U' k]
    dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1
    apply ((F.restrictOpens V).excisionEquiv K U' hC_V.isClosed hC_VU' k).injective
    rw [LinearEquiv.apply_symm_apply, excisionEquiv_apply]
    have hpull_wM : (F.restrictOpens V).openPullbackRelative K U' C_Vᶜ k wV =
        ((F.restrictOpens V).restrictOpens U').relativeCast K hpreU'.symm k
          (transferRelHom.cohom k y) := by
      have hU_eq : F.openPullbackRelative K U C_Mᶜ k wM =
          (F.restrictOpens U).relativeCast K hpreU.symm k y := hwM_U
      obtain ⟨zM, hzM⟩ := Submodule.Quotient.mk_surjective _ wM
      dsimp only [wV]
      rw [← hzM] at hU_eq ⊢
      have htrans_comm :
          (F.restrictOpens V).openPullbackRelative K U' C_Vᶜ k
              ((F.restrictOpens V).relativeCast K hpreV k
                (F.openPullbackRelative K V C_Mᶜ k (Submodule.Quotient.mk zM))) =
            ((F.restrictOpens V).restrictOpens U').relativeCast K hpreU'.symm k
              (transferRelHom.cohom k
                ((F.restrictOpens U).relativeCast K hpreU k
                  (F.openPullbackRelative K U C_Mᶜ k (Submodule.Quotient.mk zM)))) := by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1
      rw [htrans_comm, hU_eq]
      congr 2
      exact ((F.restrictOpens U).relativeCast K hpreU k).apply_symm_apply y
    exact hpull_wM.symm
  rw [hstep1, F.compactExtendByZero_relativeToCompact K V hC_V k wV]
  have hC_V_img : IsCompact ((Subtype.val : V → M) '' C_V) := hC_V.image continuous_subtypeVal
  have hC_V_sub : (Subtype.val : V → M) '' C_V ⊆ (V : Set M) := by
    rintro _ ⟨q, _, rfl⟩; exact q.prop
  dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  obtain ⟨zM, hzM⟩ := Submodule.Quotient.mk_surjective _ wM
  have hcastM : F.relativeToCompact K hC_V_img k
      (F.relativeCast K (congrArg compl hCM_eq.symm) k wM) =
      F.relativeToCompact K hC_M k wM := by
    rw [← hzM]; rfl
  rw [← hcastM]
  congr 1
  apply (F.excisionEquiv K V hC_V_img.isClosed hC_V_sub k).injective
  rw [LinearEquiv.apply_symm_apply, excisionEquiv_apply]
  dsimp only [wV]
  rw [← hzM]
  rfl

/-- Canonical equivalence `(F.restrictOpens ⊤).CompactCohomology K k ≃ₗ[K] F.CompactCohomology K k`
agrees with `compactExtendByZero K ⊤ k`. -/
def restrictOpensTopCompactEquiv (k : ℕ) :
    (F.restrictOpens ⊤).CompactCohomology K k ≃ₗ[K] F.CompactCohomology K k :=
  let toM : (⊤ : Opens M) → M := Subtype.val
  let fromM : M → (⊤ : Opens M) := fun x ↦ ⟨x, trivial⟩
  have hfromM : Continuous fromM := continuous_id.subtype_mk fun _ ↦ trivial
  let fwdHom : SimpleCochainHom ((F.restrictOpens ⊤).compactCochainComplex K)
      (F.compactCochainComplex K) :=
    { f := fun m ↦
        { toFun := fun φ ↦
            ⟨fun σ ↦ φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app (op ⦋m⦌) σ.val,
              by
                have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨toM, continuous_subtypeVal⟩)).app
                    (op ⦋m⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app
                      (op ⦋m⦌) σ.val) = σ.val := by
                  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌)).injective; ext _; rfl
                change F.isMem m _; rw [hEq]; exact σ.prop⟩,
            by
              obtain ⟨C, hC, hφ⟩ := φ.prop
              refine ⟨toM '' C, hC.image continuous_subtypeVal, fun σ hσ ↦ hφ _ ?_⟩
              rw [(F.restrictOpens ⊤).mem_simplexRange_iff]
              intro z hz
              exact hσ ⟨z, rfl⟩ ⟨_, hz, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun m φ ↦ Subtype.ext (funext fun σ ↦ by
        change ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) * φ.val _ =
          ∑ i : Fin (m + 2), ((-1 : K) ^ i.val) * φ.val _
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine congrArg₂ (· * ·) rfl (congrArg φ.val (Subtype.ext ?_))
        apply (TopCat.toSSetObjEquiv (TopCat.of (⊤ : Opens M)) (op ⦋m⦌)).injective
        ext _; rfl) }
  let bwdHom : SimpleCochainHom (F.compactCochainComplex K)
      ((F.restrictOpens ⊤).compactCochainComplex K) :=
    { f := fun m ↦
        { toFun := fun φ ↦
            ⟨fun τ ↦ φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨toM, continuous_subtypeVal⟩)).app
                (op ⦋m⦌) τ.val, τ.prop⟩,
            by
              obtain ⟨C, hC, hφ⟩ := φ.prop
              refine ⟨fromM '' C, hC.image hfromM, fun τ hτ ↦ hφ _ ?_⟩
              rw [F.mem_simplexRange_iff]
              intro z hz
              exact hτ ⟨z, rfl⟩ ⟨_, hz, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (fwdHom.cohom k) (bwdHom.cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

theorem compactExtendByZero_top [T2Space M] (k : ℕ) :
    F.compactExtendByZero K ⊤ k = (F.restrictOpensTopCompactEquiv K k).toLinearMap := by
  apply LinearMap.ext; intro x
  obtain ⟨C, hC, y, rfl⟩ := (F.restrictOpens ⊤).exists_compact_representative K k x
  rw [F.compactExtendByZero_relativeToCompact K ⊤ hC k y]
  have hC_M : IsCompact ((Subtype.val : (⊤ : Opens M) → M) '' C) := hC.image continuous_subtypeVal
  have hC_top : (Subtype.val : (⊤ : Opens M) → M) '' C ⊆ ((⊤ : Opens M) : Set M) :=
    fun _ _ ↦ trivial
  have hpre : Subtype.val ⁻¹' ((Subtype.val : (⊤ : Opens M) → M) '' C)ᶜ = Cᶜ := by
    ext p; simp
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let fromM : M → (⊤ : Opens M) := fun p ↦ ⟨p, trivial⟩
  have hfromM : Continuous fromM := continuous_id.subtype_mk fun _ ↦ trivial
  let zM : (F.relativeCochainComplex K ((Subtype.val : (⊤ : Opens M) → M) '' C)ᶜ).obj k :=
    ⟨fun σ ↦ z.val.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app (op ⦋k⦌) σ.val, by
        have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋k⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app (op ⦋k⦌) σ.val) =
            σ.val := by
          apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective; ext _; rfl
        change F.isMem k _; rw [hEq]; exact σ.prop⟩,
    fun σ hσ ↦ z.val.prop _ (by
      rw [(F.restrictOpens ⊤).mem_simplexRange_iff]
      intro u hu
      exact hσ ⟨u, rfl⟩ ⟨_, hu, rfl⟩)⟩
  have hzM : (F.relativeCochainComplex K _).d k zM = 0 := by
    apply Subtype.ext; funext σ
    have h0 : (F.restrictOpens ⊤).coboundary K k z.val.val
        ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app (op ⦋k + 1⦌) σ.val, by
          have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋k + 1⦌) ((TopCat.toSSet.map (TopCat.ofHom ⟨fromM, hfromM⟩)).app
                (op ⦋k + 1⦌) σ.val) = σ.val := by
            apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌)).injective; ext _; rfl
          change F.isMem (k + 1) _; rw [hEq]; exact σ.prop⟩ = 0 :=
      congrFun (congrArg Subtype.val
        (show ((F.restrictOpens ⊤).relativeCochainComplex K Cᶜ).d k z.val = 0 from z.prop)) _
    change F.coboundary K k zM.val σ = 0
    rw [← h0]
    change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * z.val.val _ =
      ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * z.val.val _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine congrArg₂ (· * ·) rfl (congrArg z.val.val (Subtype.ext ?_))
    apply (TopCat.toSSetObjEquiv (TopCat.of (⊤ : Opens M)) (op ⦋k⦌)).injective
    ext _; rfl
  have hexc : F.excisionEquiv K ⊤ hC_M.isClosed hC_top k
      ((F.relativeCochainComplex K _).mkClass zM hzM) =
      (F.restrictOpens ⊤).relativeCast K hpre.symm k (Submodule.Quotient.mk z) := rfl
  dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← hexc, LinearEquiv.symm_apply_apply]
  rfl

end SimplexFamily

-- --- Specialization: Rational and Smooth-Singular Compactly Supported Cohomology ---

/-- Compactly supported rational singular cohomology `H^k_c(M, ℚ)`. -/
abbrev RationalCompactCohomology (M : Type u) [TopologicalSpace M] (k : ℕ) : Type u :=
  (contSimplexFamily M).CompactCohomology ℚ k

/-- Compactly supported smooth singular cohomology `H^k_c,sm(M, ℂ)` on a real `C^∞` manifold `M`. -/
abbrev RealSmoothCompactCohomology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Type u :=
  (smoothSimplexFamily E M).CompactCohomology ℂ k

/-- On a compact space `M`, `RationalCompactCohomology M k ≃ₗ[ℚ] RationalSingularCohomology M k`. -/
def rationalCompactCohomologyEquivOfCompact (M : Type u) [TopologicalSpace M] [CompactSpace M]
    (k : ℕ) :
    RationalCompactCohomology M k ≃ₗ[ℚ] RationalSingularCohomology (TopCat.of M) k :=
  ((contSimplexFamily M).compactCohomologyEquivOfCompact ℚ k).trans
    ((singularCohomologyGroupEquivFamily M k).symm.trans
      (singularCohomologyEquivRational (TopCat.of M) k))

/-- On a compact manifold `M`,
`RealSmoothCompactCohomology E M k ≃ₗ[ℂ] RealSmoothSingularCohomology E M k`. -/
def realSmoothCompactCohomologyEquivOfCompact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [CompactSpace M] (k : ℕ) :
    RealSmoothCompactCohomology E M k ≃ₗ[ℂ] RealSmoothSingularCohomology E M k :=
  ((smoothSimplexFamily E M).compactCohomologyEquivOfCompact ℂ k).trans
    (realSmoothSingularCohomologyEquivFamily E M k).symm

/-- Canonical identification of `((contSimplexFamily M).restrictOpens U).CompactCohomology ℚ k`
with `RationalCompactCohomology U k`. -/
def contRestrictOpensCompactEquiv {M : Type u} [TopologicalSpace M] (U : Opens M) (k : ℕ) :
    ((contSimplexFamily M).restrictOpens U).CompactCohomology ℚ k ≃ₗ[ℚ]
      RationalCompactCohomology U k :=
  LinearEquiv.refl ℚ _

/-- Canonical identification of `((smoothSimplexFamily E M).restrictOpens U).CompactCohomology ℂ k`
with `RealSmoothCompactCohomology E U k`. -/
def smoothRestrictOpensCompactEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U : Opens M) (k : ℕ) :
    ((smoothSimplexFamily E M).restrictOpens U).CompactCohomology ℂ k ≃ₗ[ℂ]
      RealSmoothCompactCohomology E U k :=
  let fwdHom :
      SimpleCochainHom (((smoothSimplexFamily E M).restrictOpens U).compactCochainComplex ℂ)
        ((smoothSimplexFamily E U).compactCochainComplex ℂ) :=
    { f := fun m ↦
        { toFun := fun φ ↦
            ⟨fun σ ↦ φ.val ((smoothRestrictOpensEquiv U m).symm σ), by
              obtain ⟨C, hC, hφ⟩ := φ.prop
              exact ⟨C, hC, fun σ hσ ↦ hφ ((smoothRestrictOpensEquiv U m).symm σ) hσ⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  let bwdHom :
      SimpleCochainHom ((smoothSimplexFamily E U).compactCochainComplex ℂ)
        (((smoothSimplexFamily E M).restrictOpens U).compactCochainComplex ℂ) :=
    { f := fun m ↦
        { toFun := fun ψ ↦
            ⟨fun σ ↦ ψ.val (smoothRestrictOpensEquiv U m σ), by
              obtain ⟨C, hC, hψ⟩ := ψ.prop
              exact ⟨C, hC, fun σ hσ ↦ hψ (smoothRestrictOpensEquiv U m σ) hσ⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (fwdHom.cohom k) (bwdHom.cohom k)
    (LinearMap.ext fun y ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- Covariant extension-by-zero `H^k_c(U, ℚ) →ₗ[ℚ] H^k_c(M, ℚ)`. -/
def rationalCompactExtendByZero {M : Type u} [TopologicalSpace M] [T2Space M]
    (U : Opens M) (k : ℕ) :
    RationalCompactCohomology U k →ₗ[ℚ] RationalCompactCohomology M k :=
  ((contSimplexFamily M).compactExtendByZero ℚ U k).comp
    (contRestrictOpensCompactEquiv U k).symm.toLinearMap

/-- Covariant extension-by-zero `H^k_{c,sm}(U, ℂ) →ₗ[ℂ] H^k_{c,sm}(M, ℂ)`. -/
def realSmoothCompactExtendByZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] (U : Opens M) (k : ℕ) :
    RealSmoothCompactCohomology E U k →ₗ[ℂ] RealSmoothCompactCohomology E M k :=
  ((smoothSimplexFamily E M).compactExtendByZero ℂ U k).comp
    (smoothRestrictOpensCompactEquiv E U k).symm.toLinearMap

/-- Helper lifting a `ℚ`-semilinear cochain map `A₁ → A₂` (`ℚ` to `ℂ`) to
`Complexification (A₁.H k) →ₗ[ℂ] A₂.H k`. -/
def liftRatCochainToComplex {A₁ : SimpleCochainComplex ℚ} {A₂ : SimpleCochainComplex ℂ}
    (g : ∀ m, A₁.obj m → A₂.obj m)
    (hg_add : ∀ m x y, g m (x + y) = g m x + g m y)
    (hg_smul : ∀ m (q : ℚ) x, g m (q • x) = (q : ℂ) • g m x)
    (hg_d : ∀ m x, A₂.d m (g m x) = g (m + 1) (A₁.d m x)) (k : ℕ) :
    Complexification (A₁.H k) →ₗ[ℂ] A₂.H k :=
  letI : Module ℚ (A₂.H k) := Module.compHom (A₂.H k) (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ (A₂.H k) :=
    { smul_assoc := fun q c v ↦ by
        rw [Algebra.smul_def]
        change (algebraMap ℚ ℂ q * c) • v = (algebraMap ℚ ℂ q) • (c • v)
        rw [mul_smul] }
  have hg0 : ∀ r, g r 0 = 0 := fun r ↦ by
    have h := hg_smul r 0 0; simpa using h
  let toQ : A₁.H k →ₗ[ℚ] A₂.H k :=
    let toZ : A₁.Z k →ₗ[ℚ] A₂.H k :=
      { toFun := fun z ↦ A₂.mkClass (g k z.val) (by
          rw [hg_d, show A₁.d k z.val = 0 from z.prop, hg0])
        map_add' := fun z₁ z₂ ↦ by
          change A₂.mkClass (g k (z₁.val + z₂.val)) _ = _
          simp_rw [hg_add]; rfl
        map_smul' := fun q z ↦ by
          change A₂.mkClass (g k (q • z.val)) _ =
            (algebraMap ℚ ℂ q) • A₂.mkClass (g k z.val) _
          simp_rw [hg_smul]; rfl }
    Submodule.liftQ (A₁.B k) toZ (by
      intro z hz
      cases k with
      | zero =>
        rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz
        change A₂.mkClass (g 0 0) (by rw [hg_d, map_zero, hg0]) = 0
        rw [A₂.mkClass_eq_zero_zero]; exact hg0 0
      | succ k' =>
        rcases hz with ⟨y, hy⟩
        change A₂.mkClass (g (k' + 1) z.val)
          (by rw [hg_d, show A₁.d (k' + 1) z.val = 0 from z.prop, hg0]) = 0
        rw [A₂.mkClass_eq_zero_succ]
        exact ⟨g k' y, by rw [hg_d, hy]; rfl⟩)
  let bilin : ℂ →ₗ[ℂ] (A₁.H k →ₗ[ℚ] A₂.H k) :=
    { toFun := fun c ↦
        { toFun := fun α ↦ c • toQ α
          map_add' := fun α β ↦ by rw [map_add, smul_add]
          map_smul' := fun q α ↦ by
            change c • toQ (q • α) = (algebraMap ℚ ℂ q) • (c • toQ α)
            rw [map_smul]
            exact smul_comm c (algebraMap ℚ ℂ q) (toQ α) }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun α ↦ add_smul c₁ c₂ (toQ α)
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun α ↦ mul_smul c₁ c₂ (toQ α) }
  let lifted := TensorProduct.lift (bilin.restrictScalars ℚ)
  { toFun := lifted
    map_add' := fun x y ↦ map_add lifted x y
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      induction x using TensorProduct.inductionOn with
      | tmul a α =>
        have hsm : c • (a ⊗ₜ[ℚ] α) = (c * a) ⊗ₜ[ℚ] α := rfl
        rw [hsm]; simp [lifted, bilin, mul_smul]
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

lemma liftRatCochainToComplex_tmul {A₁ : SimpleCochainComplex ℚ} {A₂ : SimpleCochainComplex ℂ}
    (g : ∀ m, A₁.obj m → A₂.obj m)
    (hg_add : ∀ m x y, g m (x + y) = g m x + g m y)
    (hg_smul : ∀ m (q : ℚ) x, g m (q • x) = (q : ℂ) • g m x)
    (hg_d : ∀ m x, A₂.d m (g m x) = g (m + 1) (A₁.d m x)) (k : ℕ)
    (c : ℂ) (x : A₁.obj k) (hx : A₁.d k x = 0) :
    liftRatCochainToComplex g hg_add hg_smul hg_d k (c ⊗ₜ[ℚ] A₁.mkClass x hx) =
      c • A₂.mkClass (g k x) (by
        rw [hg_d, hx]; have h := hg_smul (k + 1) 0 0; simpa using h) := rfl

/-- Helper: restrict a compactly supported rational cochain to a complex smooth cochain. -/
def compactRatToSmoothFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (m : ℕ) (φ : ((contSimplexFamily M).compactCochainComplex ℚ).obj m) :
    ((smoothSimplexFamily E M).compactCochainComplex ℂ).obj m :=
  ⟨fun σ ↦ (φ.val ⟨σ.val, trivial⟩ : ℂ), by
    obtain ⟨C, hC, hφ⟩ := φ.prop
    refine ⟨C, hC, fun σ hσ ↦ ?_⟩
    have h0 : φ.val ⟨σ.val, trivial⟩ = 0 := hφ ⟨σ.val, trivial⟩ hσ
    change ((φ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) = 0
    rw [h0, Rat.cast_zero]⟩

/-- **Canonical Comparison Map `compactSingularToSmoothSingular`**:
`Complexification (RationalCompactCohomology M k) →ₗ[ℂ] RealSmoothCompactCohomology E M k`. -/
def compactSingularToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ) :
    Complexification (RationalCompactCohomology M k) →ₗ[ℂ] RealSmoothCompactCohomology E M k :=
  liftRatCochainToComplex
    (A₁ := (contSimplexFamily M).compactCochainComplex ℚ)
    (A₂ := (smoothSimplexFamily E M).compactCochainComplex ℂ)
    (compactRatToSmoothFun E M)
    (fun _ φ ψ ↦ Subtype.ext (funext fun σ ↦ by
      change ((φ.val ⟨σ.val, trivial⟩ + ψ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) =
        (φ.val ⟨σ.val, trivial⟩ : ℂ) + (ψ.val ⟨σ.val, trivial⟩ : ℂ)
      exact Rat.cast_add _ _))
    (fun _ q φ ↦ Subtype.ext (funext fun σ ↦ by
      change ((q * φ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) = (q : ℂ) * (φ.val ⟨σ.val, trivial⟩ : ℂ)
      exact Rat.cast_mul _ _))
    (fun m φ ↦ Subtype.ext (funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ.val ((contSimplexFamily M).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      rfl))
    k

/-- Helper: restrict a relative rational cochain to a complex smooth relative cochain. -/
def relativeRatToSmoothFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (A : Set M) (m : ℕ) (φ : ((contSimplexFamily M).relativeCochainComplex ℚ A).obj m) :
    ((smoothSimplexFamily E M).relativeCochainComplex ℂ A).obj m :=
  ⟨fun σ ↦ (φ.val ⟨σ.val, trivial⟩ : ℂ), fun σ hσ ↦ by
    have h0 : φ.val ⟨σ.val, trivial⟩ = 0 := φ.prop ⟨σ.val, trivial⟩ hσ
    change ((φ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) = 0
    rw [h0, Rat.cast_zero]⟩

/-- Helper: relative singular-to-smooth-singular comparison map on any pair `(M, A)`. -/
def relativeSingularToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (A : Set M) (k : ℕ) :
    Complexification ((contSimplexFamily M).RelativeCohomology ℚ A k) →ₗ[ℂ]
      (smoothSimplexFamily E M).RelativeCohomology ℂ A k :=
  liftRatCochainToComplex
    (A₁ := (contSimplexFamily M).relativeCochainComplex ℚ A)
    (A₂ := (smoothSimplexFamily E M).relativeCochainComplex ℂ A)
    (relativeRatToSmoothFun E M A)
    (fun _ φ ψ ↦ Subtype.ext (funext fun σ ↦ by
      change ((φ.val ⟨σ.val, trivial⟩ + ψ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) =
        (φ.val ⟨σ.val, trivial⟩ : ℂ) + (ψ.val ⟨σ.val, trivial⟩ : ℂ)
      exact Rat.cast_add _ _))
    (fun _ q φ ↦ Subtype.ext (funext fun σ ↦ by
      change ((q * φ.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) = (q : ℂ) * (φ.val ⟨σ.val, trivial⟩ : ℂ)
      exact Rat.cast_mul _ _))
    (fun m φ ↦ Subtype.ext (funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ.val ((contSimplexFamily M).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      rfl))
    k

lemma compactSingularToSmoothSingular_tmul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ)
    (c : ℂ) (x : ((contSimplexFamily M).compactCochainComplex ℚ).obj k)
    (hx : ((contSimplexFamily M).compactCochainComplex ℚ).d k x = 0) :
    compactSingularToSmoothSingular E M k
        (c ⊗ₜ[ℚ] ((contSimplexFamily M).compactCochainComplex ℚ).mkClass x hx) =
      c • ((smoothSimplexFamily E M).compactCochainComplex ℂ).mkClass
        (compactRatToSmoothFun E M k x) (by
          apply Subtype.ext; funext σ
          have h0 : ((contSimplexFamily M).coboundary ℚ k x.val) ⟨σ.val, trivial⟩ = 0 :=
            congrFun (congrArg Subtype.val hx) ⟨σ.val, trivial⟩
          change (∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
              (x.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) = 0
          have hsum : (∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
              (x.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) =
              (((contSimplexFamily M).coboundary ℚ k x.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) := by
            change _ = Rat.cast (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) *
              x.val ((contSimplexFamily M).face i ⟨σ.val, trivial⟩))
            rw [Rat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]; rfl
          rw [hsum, h0, Rat.cast_zero]) := rfl

lemma relativeSingularToSmoothSingular_tmul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (A : Set M) (k : ℕ)
    (c : ℂ) (x : ((contSimplexFamily M).relativeCochainComplex ℚ A).obj k)
    (hx : ((contSimplexFamily M).relativeCochainComplex ℚ A).d k x = 0) :
    relativeSingularToSmoothSingular E M A k
        (c ⊗ₜ[ℚ] ((contSimplexFamily M).relativeCochainComplex ℚ A).mkClass x hx) =
      c • ((smoothSimplexFamily E M).relativeCochainComplex ℂ A).mkClass
        (relativeRatToSmoothFun E M A k x) (by
          apply Subtype.ext; funext σ
          have h0 : ((contSimplexFamily M).coboundary ℚ k x.val) ⟨σ.val, trivial⟩ = 0 :=
            congrFun (congrArg Subtype.val hx) ⟨σ.val, trivial⟩
          change (∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
              (x.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) = 0
          have hsum : (∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
              (x.val ⟨((smoothSimplexFamily E M).face i σ).val, trivial⟩ : ℂ)) =
              (((contSimplexFamily M).coboundary ℚ k x.val ⟨σ.val, trivial⟩ : ℚ) : ℂ) := by
            change _ = Rat.cast (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) *
              x.val ((contSimplexFamily M).face i ⟨σ.val, trivial⟩))
            rw [Rat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]; rfl
          rw [hsum, h0, Rat.cast_zero]) := rfl

/-- `compactSingularToSmoothSingular` commutes with `compactExtendByZero`! -/
theorem compactSingularToSmoothSingular_extendByZero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) (k : ℕ) :
    (realSmoothCompactExtendByZero E U k).comp (compactSingularToSmoothSingular E U k) =
      (compactSingularToSmoothSingular E M k).comp
        (LinearMap.baseChange ℂ (rationalCompactExtendByZero U k)) := by
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [LinearMap.comp_apply, map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul c α =>
    obtain ⟨C_U, hC_U, y, rfl⟩ := (contSimplexFamily U).exists_compact_representative ℚ k α
    have hC : IsCompact ((Subtype.val : U → M) '' C_U) := hC_U.image continuous_subtypeVal
    have hCU : (Subtype.val : U → M) '' C_U ⊆ (U : Set M) := by
      rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hpre : Subtype.val ⁻¹' ((Subtype.val : U → M) '' C_U)ᶜ = C_Uᶜ := by
      ext p; simp
    let wQ : (contSimplexFamily M).RelativeCohomology ℚ ((Subtype.val : U → M) '' C_U)ᶜ k :=
      ((contSimplexFamily M).excisionEquiv ℚ U hC.isClosed hCU k).symm
        (((contSimplexFamily M).restrictOpens U).relativeCast ℚ hpre.symm k y)
    have hwQ_U : (contSimplexFamily M).openPullbackRelative ℚ U _ k wQ =
        ((contSimplexFamily M).restrictOpens U).relativeCast ℚ hpre.symm k y :=
      ((contSimplexFamily M).excisionEquiv ℚ U hC.isClosed hCU k).apply_symm_apply _
    obtain ⟨zQ, hzQ⟩ := Submodule.Quotient.mk_surjective _ wQ
    have hRHS_val : rationalCompactExtendByZero U k
        ((contSimplexFamily U).relativeToCompact ℚ hC_U k y) =
        (contSimplexFamily M).relativeToCompact ℚ hC k (Submodule.Quotient.mk zQ) := by
      rw [hzQ]
      exact (contSimplexFamily M).compactExtendByZero_relativeToCompact ℚ U hC_U k y
    let zC : (smoothSimplexFamily E M).RelativeCohomology ℂ ((Subtype.val : U → M) '' C_U)ᶜ k :=
      relativeSingularToSmoothSingular E M _ k (c ⊗ₜ[ℚ] Submodule.Quotient.mk zQ)
    have hRHS : compactSingularToSmoothSingular E M k
        (LinearMap.baseChange ℂ (rationalCompactExtendByZero U k)
          (c ⊗ₜ[ℚ] (contSimplexFamily U).relativeToCompact ℚ hC_U k y)) =
        (smoothSimplexFamily E M).relativeToCompact ℂ hC k zC := by
      change compactSingularToSmoothSingular E M k (c ⊗ₜ[ℚ] rationalCompactExtendByZero U k _) = _
      rw [hRHS_val]
      dsimp only [zC]
      rw [((contSimplexFamily M).relativeCochainComplex ℚ _).mk_eq_mkClass zQ,
        SimplexFamily.relativeToCompact, SimpleCochainHom.cohom_mk,
        compactSingularToSmoothSingular_tmul, relativeSingularToSmoothSingular_tmul, map_smul]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hRHS]
    let yC : ((smoothSimplexFamily E M).restrictOpens U).RelativeCohomology ℂ C_Uᶜ k :=
      ((smoothSimplexFamily E M).restrictOpens U).relativeCast ℂ hpre k
        ((smoothSimplexFamily E M).openPullbackRelative ℂ U _ k zC)
    have hLHS_rel : (smoothRestrictOpensCompactEquiv E U k).symm
        (compactSingularToSmoothSingular E U k
          (c ⊗ₜ[ℚ] (contSimplexFamily U).relativeToCompact ℚ hC_U k y)) =
        ((smoothSimplexFamily E M).restrictOpens U).relativeToCompact ℂ hC_U k yC := by
      have hy_eq : y = ((contSimplexFamily M).restrictOpens U).relativeCast ℚ hpre k
          ((contSimplexFamily M).openPullbackRelative ℚ U _ k (Submodule.Quotient.mk zQ)) := by
        rw [hzQ, hwQ_U]
        exact (((contSimplexFamily M).restrictOpens U).relativeCast ℚ hpre k).apply_symm_apply y
          |>.symm
      rw [hy_eq]
      dsimp only [yC, zC]
      rw [((contSimplexFamily M).relativeCochainComplex ℚ _).mk_eq_mkClass zQ,
        relativeSingularToSmoothSingular_tmul, map_smul, map_smul, map_smul]
      let rU : ((contSimplexFamily U).relativeCochainComplex ℚ C_Uᶜ).obj k :=
        (((contSimplexFamily M).restrictOpens U).relativeMonoHom ℚ hpre.superset).f k
          (((contSimplexFamily M).openPullbackRelativeHom ℚ U _).f k zQ.val)
      have hrU : ((contSimplexFamily U).relativeCochainComplex ℚ C_Uᶜ).d k rU = 0 := by
        change (((contSimplexFamily M).restrictOpens U).relativeCochainComplex ℚ C_Uᶜ).d k
          ((((contSimplexFamily M).restrictOpens U).relativeMonoHom ℚ hpre.superset).f k
            (((contSimplexFamily M).openPullbackRelativeHom ℚ U _).f k zQ.val)) = 0
        rw [SimpleCochainHom.comm, SimpleCochainHom.comm,
          show ((contSimplexFamily M).relativeCochainComplex ℚ _).d k zQ.val = 0 from zQ.prop,
          map_zero, map_zero]
      let qU : ((contSimplexFamily U).compactCochainComplex ℚ).obj k :=
        ((contSimplexFamily U).relativeToCompactHom ℚ hC_U).f k rU
      have hqU : ((contSimplexFamily U).compactCochainComplex ℚ).d k qU = 0 := by
        dsimp only [qU]
        rw [SimpleCochainHom.comm, hrU, map_zero]
      change (smoothRestrictOpensCompactEquiv E U k).symm
          (compactSingularToSmoothSingular E U k
            (c ⊗ₜ[ℚ] ((contSimplexFamily U).compactCochainComplex ℚ).mkClass qU hqU)) = _
      rw [compactSingularToSmoothSingular_tmul, map_smul]
      rfl
    change (smoothSimplexFamily E M).compactExtendByZero ℂ U k
        ((smoothRestrictOpensCompactEquiv E U k).symm _) = _
    rw [hLHS_rel, (smoothSimplexFamily E M).compactExtendByZero_relativeToCompact ℂ U hC_U k yC]
    dsimp only [SimplexFamily.compactExtendByZeroOn, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    congr 1
    apply ((smoothSimplexFamily E M).excisionEquiv ℂ U hC.isClosed hCU k).injective
    rw [LinearEquiv.apply_symm_apply, SimplexFamily.excisionEquiv_apply]
    exact (((smoothSimplexFamily E M).restrictOpens U).relativeCast ℂ hpre k).symm_apply_apply _

/-- When `M` is compact, `compactSingularToSmoothSingular` agrees with
`realSingularToSmoothSingular`! -/
theorem compactSingularToSmoothSingular_eq_of_compact (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [CompactSpace M] (k : ℕ) :
    (realSmoothCompactCohomologyEquivOfCompact E M k).toLinearMap.comp
        (compactSingularToSmoothSingular E M k) =
      (realSingularToSmoothSingular E M k).comp
        (LinearMap.baseChange ℂ (rationalCompactCohomologyEquivOfCompact M k).toLinearMap) := by
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [LinearMap.comp_apply, map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul c α =>
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ α
    let φ : singularCocycles (TopCat.of M) k :=
      ⟨fun σ ↦ z.val.val ⟨σ, trivial⟩, by
        rw [singularCocycles, LinearMap.mem_ker]
        funext σ
        exact congrFun (congrArg Subtype.val
          (show ((contSimplexFamily M).compactCochainComplex ℚ).d k z.val = 0 from z.prop))
          ⟨σ, trivial⟩⟩
    have hrat : rationalCompactCohomologyEquivOfCompact M k (Submodule.Quotient.mk z) =
        singularCohomologyEquivRational (TopCat.of M) k (Submodule.Quotient.mk φ) := rfl
    change realSmoothCompactCohomologyEquivOfCompact E M k
        (compactSingularToSmoothSingular E M k (c ⊗ₜ[ℚ] Submodule.Quotient.mk z)) =
      realSingularToSmoothSingular E M k
        (c ⊗ₜ[ℚ] rationalCompactCohomologyEquivOfCompact M k (Submodule.Quotient.mk z))
    rw [hrat, realSingularToSmoothSingular_mk,
      ((contSimplexFamily M).compactCochainComplex ℚ).mk_eq_mkClass z,
      compactSingularToSmoothSingular_tmul, map_smul]
    rfl

-- === SECTION 4: Compactly Supported C^∞ de Rham Cohomology, Oriented Integral & Comparison ===

private lemma extDeriv_zero_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (x : E) : extDeriv (0 : E → (E [⋀^Fin k]→L[ℝ] ℂ)) x = 0 := by
  ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma isCompact_preimage_opens {M : Type*} [TopologicalSpace M] (U : Opens M)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U : Set M)) :
    IsCompact ((Subtype.val : U → M) ⁻¹' K) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hK using 1
  exact Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hKU)

private lemma integrableOn_finset_sum_loc {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {s : Set E}
    (t : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_loc {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {s : Set E}
    (t : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_loc t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Compactly supported `C^∞` differential `k`-forms `Ω^k_{c,C^∞}(M) ≤ Ω^k_{C^∞}(M)`:
forms vanishing outside some compact set `C ⊆ M`. -/
def CompactCInfForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Submodule ℂ (RealCInfForm E M k) where
  carrier :=
    { α | ∃ C : Set M, IsCompact C ∧
      ∀ x ∉ C, ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
        x ∈ e.source → α.inChart e he (e x) = 0 }
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro α β ⟨C₁, hC₁, hα⟩ ⟨C₂, hC₂, hβ⟩
    refine ⟨C₁ ∪ C₂, hC₁.union hC₂, fun x hx e he hxe ↦ ?_⟩
    rw [RealCInfForm.inChart_add, hα x (fun h ↦ hx (Or.inl h)) e he hxe,
      hβ x (fun h ↦ hx (Or.inr h)) e he hxe, add_zero]
  smul_mem' := by
    rintro c α ⟨C, hC, hα⟩
    refine ⟨C, hC, fun x hx e he hxe ↦ ?_⟩
    rw [RealCInfForm.inChart_smul, hα x hx e he hxe, smul_zero]

lemma CompactCInfForm.vanish_inChart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {k : ℕ}
    {α : RealCInfForm E M k} {C : Set M}
    (hα : ∀ x ∉ C, ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
      x ∈ e.source → α.inChart e he (e x) = 0)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) {w : E}
    (hw : w ∈ e.target) (hnot : e.symm w ∉ C) :
    α.inChart e he w = 0 := by
  have h1 := hα (e.symm w) hnot e he (e.map_target hw)
  rwa [e.right_inv hw] at h1

/-- Exterior derivative `d : Ω^k_{c,C^∞}(M) →ₗ[ℂ] Ω^{k+1}_{c,C^∞}(M)` on a Hausdorff real
`C^∞` manifold `M`. -/
def compactCInfExtDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] (k : ℕ) :
    CompactCInfForm E M k →ₗ[ℂ] CompactCInfForm E M (k + 1) where
  toFun α := ⟨realCInfExtDeriv E M k α.val, by
    obtain ⟨C, hC, hα⟩ := α.prop
    refine ⟨C, hC, fun x hx e he hxe ↦ ?_⟩
    have hwt : e x ∈ e.target := e.map_source hxe
    rw [realCInfExtDeriv_inChart_of_mem α.val e he hwt]
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Cᶜ) :=
      e.isOpen_inter_preimage_symm hC.isClosed.isOpen_compl
    have hx_not : e.symm (e x) ∉ C := by rwa [e.left_inv hxe]
    have hev : α.val.inChart e he =ᶠ[𝓝 (e x)] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hwt, hx_not⟩] with y hy
      exact CompactCInfForm.vanish_inChart hα e he hy.1 hy.2
    rw [hev.extDeriv_eq, extDeriv_zero_loc]⟩
  map_add' _ _ := Subtype.ext (map_add (realCInfExtDeriv E M k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (realCInfExtDeriv E M k) _ _)

/-- Compactly supported `C^∞` de Rham cochain complex `Ω^*_{c,C^∞}(M)`. -/
def compactCInfDeRhamComplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] : SimpleCochainComplex ℂ where
  obj k := CompactCInfForm E M k
  d k := compactCInfExtDeriv E M k
  d_comp_d _ α := Subtype.ext (realCInfExtDeriv_sq α.val)

/-- Compactly supported `C^∞` de Rham cohomology `H^k_{c,dR}(M, ℂ)`. -/
abbrev CompactCInfDeRhamCohomology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] (k : ℕ) : Type _ :=
  (compactCInfDeRhamComplex E M).H k

/-- Compactly supported `C^∞` de Rham cohomology class `[α]_c`. -/
def compactCInfDeRhamClass {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]
    {k : ℕ} (α : CompactCInfForm E M k) (hα : compactCInfExtDeriv E M k α = 0) :
    CompactCInfDeRhamCohomology E M k :=
  (compactCInfDeRhamComplex E M).mkClass α hα

private lemma compCLM_comp_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ξ : E [⋀^Fin k]→L[ℝ] ℂ) (A B : E →L[ℝ] E) :
    (ξ.compContinuousLinearMap A).compContinuousLinearMap B =
      ξ.compContinuousLinearMap (A.comp B) := by
  ext _; rfl

open Classical in
/-- Raw extension by zero of a compactly supported `RealCInfForm` on an open subset `U : Opens M`
to all of `M` (Hausdorff, NO partition of unity required!). -/
def compactCInfExtendByZeroRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) : RealCInfForm E M k where
  inChart e he w :=
    if hw : w ∈ e.target then
      if hu : e.symm w ∈ U then
        let x : U := ⟨e.symm w, hu⟩
        let eM := chartAt E x.val
        let eU := eM.subtypeRestr ⟨x⟩
        (α.val.inChart eU (chart_mem_atlas E x) (eU x)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ e.symm) w)
      else 0
    else 0
  zero_outside _ _ _ hw := by simp only [hw, ↓reduceDIte]
  contDiffOn e he w hw := by
    by_cases hu : e.symm w ∈ U
    · let x : U := ⟨e.symm w, hu⟩
      let eM := chartAt E x.val
      let heM : eM ∈ atlas E M := chart_mem_atlas E x.val
      let eU := eM.subtypeRestr ⟨x⟩
      let heU : eU ∈ atlas E U := chart_mem_atlas E x
      let W : Set E := e.target ∩ e.symm ⁻¹' ((U : Set M) ∩ eM.source)
      have hW_open : IsOpen W := e.isOpen_inter_preimage_symm (U.isOpen.inter eM.open_source)
      have hwW : w ∈ W := ⟨hw, hu, mem_chart_source E x.val⟩
      let φ : E → E := eM ∘ e.symm
      have hφ_cd : ContDiffOn ℝ ∞ φ W :=
        (realChartTransition_contDiffOn he heM).mono fun y hy ↦ ⟨hy.1, hy.2.2⟩
      have hφ_maps : Set.MapsTo φ W eU.target := fun y hy ↦ by
        have hyU : (⟨e.symm y, hy.2.1⟩ : U) ∈ eU.source := by
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy.2.2
        simpa [φ, eU] using eU.map_source hyU
      have hα_cd : ContDiffOn ℝ ∞ (fun y ↦ α.val.inChart eU heU (φ y)) W :=
        (α.val.contDiffOn eU heU).comp hφ_cd hφ_maps
      have hpb_cd : ContDiffOn ℝ ∞
          (fun y ↦ (α.val.inChart eU heU (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) W :=
        contDiffOn_compCLM_fderiv hW_open hφ_cd hα_cd
      have hev : (fun y ↦
          if hy : y ∈ e.target then
            if huy : e.symm y ∈ U then
              let xy : U := ⟨e.symm y, huy⟩
              let eMy := chartAt E xy.val
              let eUy := eMy.subtypeRestr ⟨xy⟩
              (α.val.inChart eUy (chart_mem_atlas E xy) (eUy xy)).compContinuousLinearMap
                (fderiv ℝ (eMy ∘ e.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w]
          (fun y ↦ (α.val.inChart eU heU (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        have huy : e.symm y ∈ U := hy.2.1
        simp only [hy.1, huy, ↓reduceDIte]
        let xy : U := ⟨e.symm y, huy⟩
        let eMy := chartAt E xy.val
        let eUy := eMy.subtypeRestr ⟨xy⟩
        have hsym : eU.symm (φ y) = xy := by
          apply Subtype.ext
          change (Subtype.val ∘ eU.symm) (φ y) = e.symm y
          rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hy)]
          exact eM.left_inv hy.2.2
        have hmem_tr : φ y ∈ (eU.symm.trans eUy).source := by
          refine ⟨hφ_maps hy, ?_⟩
          change eU.symm (φ y) ∈ eUy.source
          rw [hsym]; exact mem_chart_source E xy
        have hcompat := α.val.pullback_compat eU heU eUy (chart_mem_atlas E xy) (φ y) hmem_tr
        have heq_xy : (eU.symm.trans eUy) (φ y) = eUy xy := by
          change eUy (eU.symm (φ y)) = eUy xy; rw [hsym]
        have hcomp_deriv :
            fderiv ℝ (eMy ∘ e.symm) y =
              (fderiv ℝ (eU.symm.trans eUy) (φ y)).comp (fderiv ℝ φ y) := by
          have hd1 : DifferentiableAt ℝ (eU.symm.trans eUy) (φ y) :=
            ((realChartTransition_contDiffOn heU (chart_mem_atlas E xy)).contDiffAt
              ((eU.symm.trans eUy).open_source.mem_nhds hmem_tr)).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ φ y :=
            (hφ_cd.contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by simp)
          have hev_comp : (eMy ∘ e.symm) =ᶠ[𝓝 y] ((eU.symm.trans eUy) ∘ φ) := by
            filter_upwards [hW_open.mem_nhds hy] with z hz
            have hsymz : (eU.symm (φ z)).val = e.symm z := by
              change (Subtype.val ∘ eU.symm) (φ z) = _
              rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hz)]
              exact eM.left_inv hz.2.2
            change eMy (e.symm z) = eMy (eU.symm (φ z)).val; rw [hsymz]
          rw [hev_comp.fderiv_eq, fderiv_comp y hd1 hd2]
        rw [hcomp_deriv, ← compCLM_comp_loc, ← heq_xy, hcompat]
      exact ((hpb_cd.contDiffAt (hW_open.mem_nhds hwW)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · obtain ⟨C_U, hC_U, hα⟩ := α.prop
      let C : Set M := Subtype.val '' C_U
      have hC_comp : IsCompact C := hC_U.image continuous_subtypeVal
      have hw_notC : e.symm w ∉ C := by
        rintro ⟨p, _, hp⟩; exact hu (hp ▸ p.prop)
      let W : Set E := e.target ∩ e.symm ⁻¹' Cᶜ
      have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hC_comp.isClosed.isOpen_compl
      have hev : (fun y ↦
          if hy : y ∈ e.target then
            if huy : e.symm y ∈ U then
              let xy : U := ⟨e.symm y, huy⟩
              let eMy := chartAt E xy.val
              let eUy := eMy.subtypeRestr ⟨xy⟩
              (α.val.inChart eUy (chart_mem_atlas E xy) (eUy xy)).compContinuousLinearMap
                (fderiv ℝ (eMy ∘ e.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w] (fun _ ↦ 0) := by
        filter_upwards [hW_open.mem_nhds ⟨hw, hw_notC⟩] with y hy
        simp only [hy.1, ↓reduceDIte]
        by_cases huy : e.symm y ∈ U
        · simp only [huy, ↓reduceDIte]
          let xy : U := ⟨e.symm y, huy⟩
          have hxy_not : xy ∉ C_U := fun h ↦ hy.2 ⟨xy, h, rfl⟩
          have h0 := hα xy hxy_not ((chartAt E xy.val).subtypeRestr ⟨xy⟩)
            (chart_mem_atlas E xy) (mem_chart_source E xy)
          rw [h0]; ext _; rfl
        · simp only [huy, ↓reduceDIte]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym_eq : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceDIte]
    by_cases hu : e₁.symm w ∈ U
    · have hu2 : e₂.symm ((e₁.symm.trans e₂) w) ∈ U := by rwa [hsym_eq]
      simp only [hu, hu2, ↓reduceDIte]
      let x : U := ⟨e₁.symm w, hu⟩
      let eM := chartAt E x.val
      have hcongr_x : (⟨e₂.symm ((e₁.symm.trans e₂) w), hu2⟩ : U) = x := Subtype.ext hsym_eq
      have hd1 : DifferentiableAt ℝ (eM ∘ e₂.symm) ((e₁.symm.trans e₂) w) :=
        ((realChartTransition_contDiffOn he₂ (chart_mem_atlas E x.val)).contDiffAt
          ((e₂.symm.trans eM).open_source.mem_nhds
            ⟨hw2, by change e₂.symm ((e₁.symm.trans e₂) w) ∈ eM.source; rw [hsym_eq]
                     exact mem_chart_source E x.val⟩)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
        ((realChartTransition_contDiffOn he₁ he₂).contDiffAt
          ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
      have hev : ((eM ∘ e₂.symm) ∘ (e₁.symm.trans e₂)) =ᶠ[𝓝 w] (eM ∘ e₁.symm) := by
        filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
        change eM (e₂.symm (e₂ (e₁.symm y))) = eM (e₁.symm y)
        rw [e₂.left_inv (show e₁.symm y ∈ e₂.source from hy.2)]
      have hchart := congrArg (fun t : U ↦
        α.val.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
          (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hcongr_x
      have hderiv_eq := congrArg (fun t : U ↦
        fderiv ℝ (chartAt E t.val ∘ e₂.symm) ((e₁.symm.trans e₂) w)) hcongr_x
      rw [compCLM_comp_loc, hchart, hderiv_eq, ← fderiv_comp w hd1 hd2, hev.fderiv_eq]
    · have hu2 : e₂.symm ((e₁.symm.trans e₂) w) ∉ U := by rwa [hsym_eq]
      simp only [hu, hu2, ↓reduceDIte]
      ext _; rfl

/-- Covariant extension-by-zero linear map on compactly supported `C^∞` forms:
`Ω^k_{c,C^∞}(U) →ₗ[ℂ] Ω^k_{c,C^∞}(M)`. -/
def compactCInfExtendByZeroForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) (k : ℕ) :
    CompactCInfForm E U k →ₗ[ℂ] CompactCInfForm E M k where
  toFun α := ⟨compactCInfExtendByZeroRaw U α, by
    obtain ⟨C_U, hC_U, hα⟩ := α.prop
    refine ⟨Subtype.val '' C_U, hC_U.image continuous_subtypeVal, fun x hx e he hxe ↦ ?_⟩
    dsimp only [compactCInfExtendByZeroRaw]
    have hwt : e x ∈ e.target := e.map_source hxe
    have hsym : e.symm (e x) = x := e.left_inv hxe
    simp only [hwt, ↓reduceDIte]
    by_cases hu : e.symm (e x) ∈ U
    · simp only [hu, ↓reduceDIte]
      let xy : U := ⟨e.symm (e x), hu⟩
      have hnot : xy ∉ C_U := fun h ↦ hx ⟨xy, h, hsym⟩
      have h0 := hα xy hnot ((chartAt E xy.val).subtypeRestr ⟨xy⟩)
        (chart_mem_atlas E xy) (mem_chart_source E xy)
      rw [h0]; ext _; rfl
    · simp only [hu, ↓reduceDIte]⟩
  map_add' α β := Subtype.ext (RealCInfForm.ext fun e he w ↦ by
    change (compactCInfExtendByZeroRaw U (α + β)).inChart e he w =
      (compactCInfExtendByZeroRaw U α).inChart e he w +
        (compactCInfExtendByZeroRaw U β).inChart e he w
    dsimp only [compactCInfExtendByZeroRaw]
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceDIte]
      by_cases hu : e.symm w ∈ U
      · simp only [hu, ↓reduceDIte]; ext _; rfl
      · simp only [hu, ↓reduceDIte, add_zero]
    · simp only [hw, ↓reduceDIte, add_zero])
  map_smul' c α := Subtype.ext (RealCInfForm.ext fun e he w ↦ by
    change (compactCInfExtendByZeroRaw U (c • α)).inChart e he w =
      c • (compactCInfExtendByZeroRaw U α).inChart e he w
    dsimp only [compactCInfExtendByZeroRaw]
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceDIte]
      by_cases hu : e.symm w ∈ U
      · simp only [hu, ↓reduceDIte]; ext _; rfl
      · simp only [hu, ↓reduceDIte, smul_zero]
    · simp only [hw, ↓reduceDIte, smul_zero])

lemma compactCInfExtendByZeroForm_inChart_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {w : E} (hw : w ∈ e.target) (hu : e.symm w ∈ U) :
    (compactCInfExtendByZeroForm E U k α).val.inChart e he w =
      let x : U := ⟨e.symm w, hu⟩
      let eM := chartAt E x.val
      let eU := eM.subtypeRestr ⟨x⟩
      (α.val.inChart eU (chart_mem_atlas E x) (eU x)).compContinuousLinearMap
        (fderiv ℝ (eM ∘ e.symm) w) := by
  change (compactCInfExtendByZeroRaw U α).inChart e he w = _
  dsimp only [compactCInfExtendByZeroRaw]
  simp only [hw, hu, ↓reduceDIte]

lemma compactCInfExtendByZeroForm_vanish_of_notMem_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) {C_U : Set U}
    (hα : ∀ x ∉ C_U, ∀ (eU : OpenPartialHomeomorph U E) (heU : eU ∈ atlas E U),
      x ∈ eU.source → α.val.inChart eU heU (eU x) = 0)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {w : E} (hw : w ∈ e.target)
    (hnot : e.symm w ∉ (Subtype.val : U → M) '' C_U) :
    (compactCInfExtendByZeroForm E U k α).val.inChart e he w = 0 := by
  by_cases hu : e.symm w ∈ U
  · rw [compactCInfExtendByZeroForm_inChart_of_mem U α he hw hu]
    let xy : U := ⟨e.symm w, hu⟩
    have hnotU : xy ∉ C_U := fun h ↦ hnot ⟨xy, h, rfl⟩
    have h0 := hα xy hnotU ((chartAt E xy.val).subtypeRestr ⟨xy⟩)
      (chart_mem_atlas E xy) (mem_chart_source E xy)
    dsimp only
    rw [h0]; ext _; rfl
  · change (compactCInfExtendByZeroRaw U α).inChart e he w = 0
    dsimp only [compactCInfExtendByZeroRaw]
    simp only [hw, hu, ↓reduceDIte]

/-- Pulling back `compactCInfExtendByZeroForm U k α` to `U` recovers `α` identically! -/
theorem realCInfPullbackForm_compactCInfExtendByZeroForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) :
    realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k
        (compactCInfExtendByZeroForm E U k α).val = α.val := by
  apply RealCInfForm.ext
  intro eU heU w
  by_cases hw : w ∈ eU.target
  · let x : U := eU.symm w
    let eM := chartAt E x.val
    have heM : eM ∈ atlas E M := chart_mem_atlas E x.val
    have hx_src : x.val ∈ eM.source := mem_chart_source E x.val
    rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM hw hx_src]
    change ((compactCInfExtendByZeroRaw U α).inChart eM heM (eM x.val)).compContinuousLinearMap
        (fderiv ℝ (eM ∘ Subtype.val ∘ eU.symm) w) = _
    dsimp only [compactCInfExtendByZeroRaw]
    have hx_tgt : eM x.val ∈ eM.target := eM.map_source hx_src
    have hsym : eM.symm (eM x.val) = x.val := eM.left_inv hx_src
    have hu : eM.symm (eM x.val) ∈ U := by rw [hsym]; exact x.prop
    simp only [hx_tgt, hu, ↓reduceDIte]
    have hx_eq : (⟨eM.symm (eM x.val), hu⟩ : U) = x := Subtype.ext hsym
    let eU0 := eM.subtypeRestr ⟨x⟩
    have hcompat := α.val.pullback_compat eU heU eU0 (chart_mem_atlas E x) w
      ⟨hw, mem_chart_source E x⟩
    have hchart := congrArg (fun t : U ↦
      α.val.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
        (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hx_eq
    have hderiv_eq := congrArg (fun t : U ↦
      fderiv ℝ (chartAt E t.val ∘ eM.symm) (eM x.val)) hx_eq
    have hev_id : (eM ∘ eM.symm) =ᶠ[𝓝 (eM x.val)] id := by
      filter_upwards [eM.open_target.mem_nhds hx_tgt] with z hz; exact eM.right_inv hz
    have hev : (eM ∘ Subtype.val ∘ eU.symm) =ᶠ[𝓝 w] (eU.symm.trans eU0) := by
      filter_upwards [eU.open_target.mem_nhds hw] with _ _; rfl
    rw [← hcompat, compCLM_comp_loc, hchart, hderiv_eq, hev_id.fderiv_eq, fderiv_id,
      ContinuousLinearMap.id_comp, hev.fderiv_eq]; rfl
  · rw [(realCInfPullbackForm _ k _).zero_outside eU heU w hw, α.val.zero_outside eU heU w hw]

/-- `compactCInfExtendByZeroForm` is injective (left-inverted by pullback to `U`). -/
lemma compactCInfExtendByZeroForm_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) (k : ℕ) :
    Function.Injective (compactCInfExtendByZeroForm E U k) := by
  intro α β hEq
  apply Subtype.ext
  have h1 := congrArg (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k ∘
    Subtype.val) hEq
  simpa only [Function.comp_apply, realCInfPullbackForm_compactCInfExtendByZeroForm] using h1

/-- `compactCInfExtendByZeroForm` vanishes outside `U`. -/
lemma compactCInfExtendByZeroForm_inChart_of_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {w : E} (hnot : e.symm w ∉ U) :
    (compactCInfExtendByZeroForm E U k α).val.inChart e he w = 0 := by
  dsimp only [compactCInfExtendByZeroForm, LinearMap.coe_mk, AddHom.coe_mk,
    compactCInfExtendByZeroRaw]
  by_cases hw : w ∈ e.target <;> simp [hw, hnot]

/-- `compactCInfExtendByZeroForm` commutes with exterior derivative `d`! -/
theorem compactCInfExtDeriv_extendByZeroForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) {k : ℕ}
    (α : CompactCInfForm E U k) :
    compactCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α) =
      compactCInfExtendByZeroForm E U (k + 1) (compactCInfExtDeriv E U k α) := by
  apply Subtype.ext; apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · by_cases hu : e.symm w ∈ U
    · -- Inside `U`: both forms agree locally with `dα` via pullback to `U`!
      let x : U := ⟨e.symm w, hu⟩
      let eM := chartAt E x.val
      have heM : eM ∈ atlas E M := chart_mem_atlas E x.val
      let eU := eM.subtypeRestr ⟨x⟩
      have heU : eU ∈ atlas E U := chart_mem_atlas E x
      have hpb_d : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) (k + 1)
          (realCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α).val) =
          realCInfExtDeriv E U k α.val := by
        rw [← realCInfExtDeriv_pullbackForm, realCInfPullbackForm_compactCInfExtendByZeroForm]
      have hx_src : x ∈ eU.source := mem_chart_source E x
      have hx_tgt : eU x ∈ eU.target := eU.map_source hx_src
      have hsym_x : eU.symm (eU x) = x := eU.left_inv hx_src
      have hM_src : x.val ∈ eM.source := mem_chart_source E x.val
      have hEq_pt := congrArg (fun η ↦ η.inChart eU heU (eU x)) hpb_d
      rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM hx_tgt
        (by change (eU.symm (eU x)).val ∈ eM.source; rw [hsym_x]; exact hM_src)] at hEq_pt
      have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := E) U).toFun ∘ eU.symm) =ᶠ[𝓝 (eU x)]
          id := by
        filter_upwards [eU.open_target.mem_nhds hx_tgt] with z hz
        change eM (eU.symm z).val = z
        exact eU.right_inv hz
      rw [hev_id.fderiv_eq, fderiv_id, hsym_x] at hEq_pt
      have hdM_eq : (realCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α).val).inChart
          eM heM (eM x.val) = (realCInfExtDeriv E U k α.val).inChart eU heU (eU x) := by
        ext v
        exact congrArg (fun f ↦ f v) hEq_pt
      have hcompat :=
        (realCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α).val).pullback_compat
          e he eM heM w ⟨hw, hM_src⟩
      have htr_pt : (e.symm.trans eM) w = eM x.val := rfl
      change (realCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α).val).inChart e he w = _
      rw [← hcompat, htr_pt, hdM_eq, compactCInfExtendByZeroForm_inChart_of_mem U _ he hw hu]
      rfl
    · obtain ⟨C_U, hC_U, hα⟩ := α.prop
      let C : Set M := Subtype.val '' C_U
      have hC_comp : IsCompact C := hC_U.image continuous_subtypeVal
      have hw_notC : e.symm w ∉ C := by rintro ⟨p, _, hp⟩; exact hu (hp ▸ p.prop)
      change (realCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α).val).inChart e he w =
        (compactCInfExtendByZeroForm E U (k + 1) (compactCInfExtDeriv E U k α)).val.inChart e he w
      rw [compactCInfExtendByZeroForm_inChart_of_notMem U _ he hu,
        realCInfExtDeriv_inChart_of_mem _ e he hw]
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Cᶜ) :=
        e.isOpen_inter_preimage_symm hC_comp.isClosed.isOpen_compl
      have hev0 : (compactCInfExtendByZeroForm E U k α).val.inChart e he =ᶠ[𝓝 w] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hw, hw_notC⟩] with y hy
        exact compactCInfExtendByZeroForm_vanish_of_notMem_image U α hα he hy.1 hy.2
      rw [hev0.extDeriv_eq, extDeriv_zero_loc]
  · rw [(compactCInfExtDeriv E M k _).val.zero_outside e he w hw,
      (compactCInfExtendByZeroForm E U (k + 1) _).val.zero_outside e he w hw]

/-- Cochain map `compactCInfExtendByZeroHom : Ω^*_{c,C^∞}(U) → Ω^*_{c,C^∞}(M)`. -/
def compactCInfExtendByZeroHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) :
    SimpleCochainHom (compactCInfDeRhamComplex E U) (compactCInfDeRhamComplex E M) where
  f k := compactCInfExtendByZeroForm E U k
  comm _ α := compactCInfExtDeriv_extendByZeroForm U α

/-- Covariant extension-by-zero on compactly supported `C^∞` de Rham cohomology:
`j_* : H^k_{c,dR}(U, ℂ) →ₗ[ℂ] H^k_{c,dR}(M, ℂ)`. -/
def compactCInfExtendByZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) (k : ℕ) :
    CompactCInfDeRhamCohomology E U k →ₗ[ℂ] CompactCInfDeRhamCohomology E M k :=
  (compactCInfExtendByZeroHom E U).cohom k

/-- Covariant extension-by-zero on forms for `U ≤ V` in `Opens M`:
`Ω^k_{c,C^∞}(U) →ₗ[ℂ] Ω^k_{c,C^∞}(V)`. -/
def compactCInfExtendByZeroLeForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    CompactCInfForm E U k →ₗ[ℂ] CompactCInfForm E V k where
  toFun α := ⟨realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k
      (compactCInfExtendByZeroForm E U k α).val, by
    obtain ⟨C_U, hC_U, hα⟩ := α.prop
    let inc : U → V := Set.inclusion hUV
    refine ⟨inc '' C_U, hC_U.image (continuous_inclusion hUV), fun y hy eV heV hyeV ↦ ?_⟩
    have hwt : eV y ∈ eV.target := eV.map_source hyeV
    let eM := chartAt E y.val
    have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
    have hyM : y.val ∈ eM.source := mem_chart_source E y.val
    have hsym : eV.symm (eV y) = y := eV.left_inv hyeV
    rw [realCInfPullbackForm_inChart_of_mem _ _ heV heM hwt (by rwa [hsym])]
    have hnotU : (compactCInfExtendByZeroForm E U k α).val.inChart eM heM (eM y.val) = 0 := by
      have hMt : eM y.val ∈ eM.target := eM.map_source hyM
      have hMsym : eM.symm (eM y.val) = y.val := eM.left_inv hyM
      refine compactCInfExtendByZeroForm_vanish_of_notMem_image U α hα heM hMt ?_
      rw [hMsym]
      rintro ⟨p, hp, hpeq⟩
      exact hy ⟨p, hp, Subtype.ext hpeq⟩
    change ((compactCInfExtendByZeroForm E U k α).val.inChart eM heM
        (eM (eV.symm (eV y)).val)).compContinuousLinearMap _ = 0
    rw [hsym, hnotU]; ext _; rfl⟩
  map_add' α β := Subtype.ext (by
    change realCInfPullbackForm _ k (compactCInfExtendByZeroForm E U k (α + β)).val =
      realCInfPullbackForm _ k (compactCInfExtendByZeroForm E U k α).val +
      realCInfPullbackForm _ k (compactCInfExtendByZeroForm E U k β).val
    rw [map_add, Submodule.coe_add, map_add])
  map_smul' c α := Subtype.ext (by
    change realCInfPullbackForm _ k (compactCInfExtendByZeroForm E U k (c • α)).val =
      c • realCInfPullbackForm _ k (compactCInfExtendByZeroForm E U k α).val
    rw [map_smul, Submodule.coe_smul, map_smul])

/-- Functoriality at the form level: `j_{V → M} ∘ j_{U → V} = j_{U → M}`! -/
theorem compactCInfExtendByZeroForm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) {k : ℕ}
    (α : CompactCInfForm E U k) :
    compactCInfExtendByZeroForm E V k (compactCInfExtendByZeroLeForm E hUV k α) =
      compactCInfExtendByZeroForm E U k α := by
  apply Subtype.ext; apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · by_cases hv : e.symm w ∈ V
    · let y : V := ⟨e.symm w, hv⟩
      let eM := chartAt E y.val
      have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
      let eV := eM.subtypeRestr ⟨y⟩
      have heV : eV ∈ atlas E V := chart_mem_atlas E y
      have hy_src : y ∈ eV.source := mem_chart_source E y
      have hy_tgt : eV y ∈ eV.target := eV.map_source hy_src
      have hsym_y : eV.symm (eV y) = y := eV.left_inv hy_src
      have hyM_src : y.val ∈ eM.source := mem_chart_source E y.val
      have hpb := realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal (E := E) V)
        (compactCInfExtendByZeroForm E U k α).val heV heM hy_tgt
        (by change (eV.symm (eV y)).val ∈ eM.source; rw [hsym_y]; exact hyM_src)
      have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := E) V).toFun ∘ eV.symm) =ᶠ[𝓝 (eV y)]
          id := by
        filter_upwards [eV.open_target.mem_nhds hy_tgt] with z hz; exact eV.right_inv hz
      rw [hev_id.fderiv_eq, fderiv_id, hsym_y] at hpb
      have hV_eq : (compactCInfExtendByZeroLeForm E hUV k α).val.inChart eV heV (eV y) =
          (compactCInfExtendByZeroForm E U k α).val.inChart eM heM (eM y.val) := by
        ext v; exact congrArg (fun f ↦ f v) hpb
      have hcompat := (compactCInfExtendByZeroForm E U k α).val.pullback_compat e he eM heM w
        ⟨hw, hyM_src⟩
      rw [compactCInfExtendByZeroForm_inChart_of_mem V _ he hw hv]
      change ((compactCInfExtendByZeroLeForm E hUV k α).val.inChart eV heV
          (eV y)).compContinuousLinearMap (fderiv ℝ (eM ∘ e.symm) w) = _
      rw [hV_eq]
      exact hcompat
    · have hu : e.symm w ∉ U := fun h ↦ hv (hUV h)
      rw [compactCInfExtendByZeroForm_inChart_of_notMem V _ he hv,
        compactCInfExtendByZeroForm_inChart_of_notMem U _ he hu]
  · rw [(compactCInfExtendByZeroForm E V k _).val.zero_outside e he w hw,
      (compactCInfExtendByZeroForm E U k _).val.zero_outside e he w hw]

/-- `compactCInfExtendByZeroLeForm` commutes with `d`. -/
lemma compactCInfExtDeriv_extendByZeroLeForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) {k : ℕ}
    (α : CompactCInfForm E U k) :
    compactCInfExtDeriv E V k (compactCInfExtendByZeroLeForm E hUV k α) =
      compactCInfExtendByZeroLeForm E hUV (k + 1) (compactCInfExtDeriv E U k α) := by
  apply compactCInfExtendByZeroForm_injective V (k + 1)
  rw [← compactCInfExtDeriv_extendByZeroForm V, compactCInfExtendByZeroForm_comp,
    compactCInfExtDeriv_extendByZeroForm U, compactCInfExtendByZeroForm_comp]

/-- Cochain map `compactCInfExtendByZeroLeHom : Ω^*_{c,C^∞}(U) → Ω^*_{c,C^∞}(V)` for `U ≤ V`. -/
def compactCInfExtendByZeroLeHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) :
    SimpleCochainHom (compactCInfDeRhamComplex E U) (compactCInfDeRhamComplex E V) where
  f k := compactCInfExtendByZeroLeForm E hUV k
  comm _ α := compactCInfExtDeriv_extendByZeroLeForm hUV α

/-- Covariant extension-by-zero on cohomology for `U ≤ V`:
`H^k_{c,dR}(U, ℂ) →ₗ[ℂ] H^k_{c,dR}(V, ℂ)`. -/
def compactCInfExtendByZeroLe (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    CompactCInfDeRhamCohomology E U k →ₗ[ℂ] CompactCInfDeRhamCohomology E V k :=
  (compactCInfExtendByZeroLeHom E hUV).cohom k

theorem compactCInfExtendByZero_comp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] {U V : Opens M} (hUV : U ≤ V) (k : ℕ) :
    (compactCInfExtendByZero E V k).comp (compactCInfExtendByZeroLe E hUV k) =
      compactCInfExtendByZero E U k := by
  apply LinearMap.ext; intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact compactCInfExtendByZeroForm_comp hUV z.val

/-- When `U = ⊤`, `compactCInfExtendByZeroForm E ⊤ k` is a linear isomorphism
(inverse is pullback along `opensSubtypeVal ⊤`). -/
def compactCInfExtendByZeroTopEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (k : ℕ) :
    CompactCInfDeRhamCohomology E (⊤ : Opens M) k ≃ₗ[ℂ] CompactCInfDeRhamCohomology E M k :=
  let fromM : M → (⊤ : Opens M) := fun x ↦ ⟨x, trivial⟩
  have hfromM : Continuous fromM := continuous_id.subtype_mk fun _ ↦ trivial
  let pbHom : SimpleCochainHom (compactCInfDeRhamComplex E M)
      (compactCInfDeRhamComplex E (⊤ : Opens M)) :=
    { f := fun m ↦
        { toFun := fun α ↦
            ⟨realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) (⊤ : Opens M)) m α.val,
            by
              obtain ⟨C, hC, hα⟩ := α.prop
              refine ⟨fromM '' C, hC.image hfromM, fun y hy eT heT hyeT ↦ ?_⟩
              have hwt : eT y ∈ eT.target := eT.map_source hyeT
              let eM := chartAt E y.val
              have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
              have hsym : eT.symm (eT y) = y := eT.left_inv hyeT
              rw [realCInfPullbackForm_inChart_of_mem _ _ heT heM hwt
                (by rw [hsym]; exact mem_chart_source E y.val)]
              have hnotC : y.val ∉ C := fun h ↦ hy ⟨y.val, h, rfl⟩
              have h0 := hα y.val hnotC eM heM (mem_chart_source E y.val)
              change (α.val.inChart eM heM (eM (eT.symm (eT y)).val)).compContinuousLinearMap _ = 0
              rw [hsym, h0]; ext _; rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      comm := fun m α ↦ Subtype.ext (realCInfExtDeriv_pullbackForm _ m α.val) }
  LinearEquiv.ofLinearMap (compactCInfExtendByZero E ⊤ k) (pbHom.cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext; apply RealCInfForm.ext
      intro e he w
      let αT : CompactCInfForm E (⊤ : Opens M) k := pbHom.f k z.val
      by_cases hw : w ∈ e.target
      · let y : (⊤ : Opens M) := ⟨e.symm w, trivial⟩
        let eM := chartAt E y.val
        have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
        let eT := eM.subtypeRestr ⟨y⟩
        have heT : eT ∈ atlas E (⊤ : Opens M) := chart_mem_atlas E y
        have hy_src : y ∈ eT.source := mem_chart_source E y
        have hy_tgt : eT y ∈ eT.target := eT.map_source hy_src
        have hsym_y : eT.symm (eT y) = y := eT.left_inv hy_src
        have hpb := realCInfPullbackForm_inChart_of_mem
          (RealSmoothMap.opensSubtypeVal (E := E) (⊤ : Opens M)) z.val.val heT heM hy_tgt
          (by change (eT.symm (eT y)).val ∈ eM.source; rw [hsym_y]; exact mem_chart_source E y.val)
        have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := E) (⊤ : Opens M)).toFun ∘
            eT.symm) =ᶠ[𝓝 (eT y)] id := by
          filter_upwards [eT.open_target.mem_nhds hy_tgt] with u hu; exact eT.right_inv hu
        rw [hev_id.fderiv_eq, fderiv_id, hsym_y] at hpb
        have hT_eq : αT.val.inChart eT heT (eT y) =
            z.val.val.inChart eM heM (eM y.val) := by
          ext v; exact congrArg (fun f ↦ f v) hpb
        have hcompat := z.val.val.pullback_compat e he eM heM w ⟨hw, mem_chart_source E y.val⟩
        change (compactCInfExtendByZeroForm E ⊤ k αT).val.inChart e he w = _
        rw [compactCInfExtendByZeroForm_inChart_of_mem ⊤ αT he hw trivial]
        change (αT.val.inChart eT heT (eT y)).compContinuousLinearMap
            (fderiv ℝ (eM ∘ e.symm) w) = _
        rw [hT_eq]
        exact hcompat
      · change (compactCInfExtendByZeroForm E ⊤ k αT).val.inChart e he w = _
        rw [(compactCInfExtendByZeroForm E ⊤ k αT).val.zero_outside e he w hw,
          z.val.val.zero_outside e he w hw])
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact realCInfPullbackForm_compactCInfExtendByZeroForm ⊤ z.val)

/-- On a compact Hausdorff real `C^∞` manifold `M`,
`CompactCInfDeRhamCohomology E M k ≃ₗ[ℂ] RealCInfDeRhamCohomology E M k`. -/
def compactCInfDeRhamEquivOfCompact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] [CompactSpace M] (k : ℕ) :
    CompactCInfDeRhamCohomology E M k ≃ₗ[ℂ] RealCInfDeRhamCohomology E M k :=
  let fwdHom : SimpleCochainHom (compactCInfDeRhamComplex E M)
      { obj := RealCInfForm E M
        d := realCInfExtDeriv E M
        d_comp_d := fun _ ξ ↦ realCInfExtDeriv_sq ξ } :=
    { f := fun m ↦ (CompactCInfForm E M m).subtype
      comm := fun _ _ ↦ rfl }
  let bwdHom : SimpleCochainHom
      { obj := RealCInfForm E M
        d := realCInfExtDeriv E M
        d_comp_d := fun _ ξ ↦ realCInfExtDeriv_sq ξ }
      (compactCInfDeRhamComplex E M) :=
    { f := fun m ↦
        { toFun := fun α ↦ ⟨α, Set.univ, isCompact_univ, fun x hx ↦ (hx (Set.mem_univ x)).elim⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (fwdHom.cohom k) (bwdHom.cohom k)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

-- --- Oriented Compactly Supported Integral and Compact Stokes' Theorem (No Compactness Required!) ---

/-- Canonical `ℝ`-linear homeomorphism `EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ)`. -/
def eucCoordEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ) :=
  (EuclideanSpace.equiv (Fin (2 * n)) ℝ).toContinuousLinearEquiv.trans (realCoordEquiv n)

/-- A finite smooth partition of unity covering a compact subset `K ⊆ M` on ANY Hausdorff complex
`n`-manifold `M` (NOT requiring `[CompactSpace M]` or `[SigmaCompactSpace M]`), with each piece
supported inside a single holomorphic chart! -/
structure CompactChartPartitionOfUnity (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (K : Set M) where
  /-- Number of partition pieces. -/
  count : ℕ
  /-- Holomorphic chart containing the support of each piece. -/
  chart : Fin count → OpenPartialHomeomorph M (Fin n → ℂ)
  /-- Each chart belongs to the complex atlas of `M`. -/
  chart_mem : ∀ i, chart i ∈ atlas (Fin n → ℂ) M
  /-- Open neighborhood of `K` on which the partition sums to `1`. -/
  openHood : Set M
  /-- `openHood` is open. -/
  isOpen_hood : IsOpen openHood
  /-- `K ⊆ openHood`. -/
  subset_hood : K ⊆ openHood
  /-- Smooth partition functions `ρ_i : M → ℝ`. -/
  func : Fin count → M → ℝ
  /-- Each `ρ_i` is `C^∞` on `openHood` in every holomorphic chart. -/
  contDiffOn_chart : ∀ i e (_he : e ∈ atlas (Fin n → ℂ) M),
    ContDiffOn ℝ ∞ (func i ∘ e.symm) (e.target ∩ e.symm ⁻¹' openHood)
  /-- Non-negativity `0 ≤ ρ_i x`. -/
  nonneg : ∀ i x, 0 ≤ func i x
  /-- Each `ρ_i` vanishes outside a compact subset of `(chart i).source`. -/
  supp_compact : ∀ i, ∃ L : Set M,
    IsCompact L ∧ L ⊆ (chart i).source ∧ Function.support (func i) ⊆ L
  /-- Partition of unity identity on `openHood`. -/
  sum_eq_one : ∀ x ∈ openHood, ∑ i, func i x = 1

/-- Existence of a `CompactChartPartitionOfUnity n M K` for EVERY compact subset `K` of ANY
Hausdorff complex `n`-manifold `M` (constructed directly via `ContDiffBump`)! -/
theorem exists_compactChartPartitionOfUnity (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] {K : Set M} (hK : IsCompact K) :
    Nonempty (CompactChartPartitionOfUnity n M K) := by
  classical
  -- For each `x ∈ K`, construct a smooth nonnegative bump `g_x` supported in `chartAt x` and `> 0`
  -- on an open neighborhood `V_x` of `x`.
  have hlocal : ∀ x : M,
      ∃ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (_ : e ∈ atlas (Fin n → ℂ) M)
        (g : M → ℝ) (L : Set M) (V : Set M),
        IsCompact L ∧ L ⊆ e.source ∧ Function.support g ⊆ L ∧
        (∀ y, 0 ≤ g y) ∧
        (∀ e' ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (g ∘ e'.symm) e'.target) ∧
        IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, 0 < g y := by
    intro x
    let e := chartAt (Fin n → ℂ) x
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hx_src : x ∈ e.source := mem_chart_source _ _
    let x₀ : EuclideanSpace ℝ (Fin (2 * n)) := (eucCoordEquiv n).symm (e x)
    have hopen_pre : IsOpen ((eucCoordEquiv n) ⁻¹' e.target) :=
      e.open_target.preimage (eucCoordEquiv n).continuous
    have hx₀_mem : x₀ ∈ (eucCoordEquiv n) ⁻¹' e.target := by
      change (eucCoordEquiv n) ((eucCoordEquiv n).symm (e x)) ∈ e.target
      rw [(eucCoordEquiv n).apply_symm_apply]
      exact e.map_source hx_src
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre x₀ hx₀_mem
    let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let g : M → ℝ := fun y ↦ if y ∈ e.source then χ ((eucCoordEquiv n).symm (e y)) else 0
    let L : Set M := e.symm '' ((eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2))
    have hcb_sub : (eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2) ⊆ e.target := by
      rintro _ ⟨z, hz, rfl⟩
      apply hr_sub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      linarith
    have hL_comp : IsCompact L :=
      ((isCompact_closedBall x₀ (r / 2)).image (eucCoordEquiv n).continuous).image_of_continuousOn
        (e.continuousOn_symm.mono hcb_sub)
    have hL_sub : L ⊆ e.source := by
      rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hcb_sub hw)
    have hsupp_g : Function.support g ⊆ L := by
      intro y hy
      rw [Function.mem_support] at hy
      by_cases hys : y ∈ e.source
      · dsimp only [g] at hy
        simp only [hys, ↓reduceIte] at hy
        have hdist : dist ((eucCoordEquiv n).symm (e y)) x₀ ≤ r / 2 := by
          by_contra hlt
          push Not at hlt
          exact hy (χ.zero_of_le_dist (le_of_lt hlt))
        exact ⟨e y, ⟨(eucCoordEquiv n).symm (e y), Metric.mem_closedBall.mpr hdist,
          (eucCoordEquiv n).apply_symm_apply _⟩, e.left_inv hys⟩
      · dsimp only [g] at hy; simp [hys] at hy
    have hnonneg : ∀ y, 0 ≤ g y := fun y ↦ by
      dsimp only [g]; split_ifs
      · exact χ.nonneg
      · exact le_rfl
    have hcd : ∀ e' ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (g ∘ e'.symm) e'.target := by
      intro e' he' w hw
      by_cases hmem : w ∈ (e'.symm.trans e).source
      · have htr : ContDiffOn ℝ ∞ (e'.symm.trans e) (e'.symm.trans e).source :=
          (chartTransition_contDiffOn_real he' he).of_le (by simp)
        have hcd_loc := χ.contDiff.comp_contDiffOn
          ((eucCoordEquiv n).symm.contDiff.comp_contDiffOn htr)
        have hev : (g ∘ e'.symm) =ᶠ[𝓝 w]
            fun z ↦ χ ((eucCoordEquiv n).symm ((e'.symm.trans e) z)) := by
          filter_upwards [(e'.symm.trans e).open_source.mem_nhds hmem] with z hz
          have hzs : e'.symm z ∈ e.source := hz.2
          change (if e'.symm z ∈ e.source then _ else 0) = _
          simp only [hzs, ↓reduceIte]; rfl
        exact ((hcd_loc.contDiffAt
          ((e'.symm.trans e).open_source.mem_nhds hmem)).congr_of_eventuallyEq
          hev).contDiffWithinAt
      · have hnotL : e'.symm w ∉ L := fun hL ↦ hmem ⟨hw, hL_sub hL⟩
        have hopen_c : IsOpen (e'.target ∩ e'.symm ⁻¹' Lᶜ) :=
          e'.isOpen_inter_preimage_symm hL_comp.isClosed.isOpen_compl
        have hev : (g ∘ e'.symm) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hopen_c.mem_nhds ⟨hw, hnotL⟩] with z hz
          by_contra hne
          exact hz.2 (hsupp_g hne)
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    let V : Set M := e.source ∩ e ⁻¹' ((eucCoordEquiv n).symm ⁻¹' Metric.ball x₀ (r / 4))
    have hV_open : IsOpen V :=
      e.isOpen_inter_preimage (Metric.isOpen_ball.preimage (eucCoordEquiv n).symm.continuous)
    have hxV : x ∈ V := ⟨hx_src, by
      simpa [x₀, Metric.mem_ball] using (by positivity : (0 : ℝ) < r / 4)⟩
    have hpos : ∀ y ∈ V, 0 < g y := fun y hy ↦ by
      dsimp only [g]; simp only [hy.1, ↓reduceIte]
      have h1 : χ ((eucCoordEquiv n).symm (e y)) = 1 :=
        χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)
      rw [h1]; exact zero_lt_one
    exact ⟨e, he, g, L, V, hL_comp, hL_sub, hsupp_g, hnonneg, hcd, hV_open, hxV, hpos⟩
  choose e he g L V hL_comp hL_sub hsupp_g hnonneg hcd hV_open hxV hpos using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  let eIdx : Fin s.card ≃ { x : M // x ∈ s } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let S : M → ℝ := fun y ↦ ∑ i : Fin s.card, g (eIdx i).val y
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro y
    let e0 := chartAt (Fin n → ℂ) y
    have he0 : e0 ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hy0 : y ∈ e0.source := mem_chart_source _ _
    have hS_cd : ContDiffOn ℝ ∞ (S ∘ e0.symm) e0.target := by
      have hsum : (S ∘ e0.symm) = fun w ↦ ∑ i : Fin s.card, (g (eIdx i).val ∘ e0.symm) w :=
        funext fun _ ↦ rfl
      rw [hsum]
      exact ContDiffOn.sum fun i _ ↦ hcd (eIdx i).val e0 he0
    have hcomp : ContinuousAt ((S ∘ e0.symm) ∘ e0) y :=
      (hS_cd.contDiffAt (e0.open_target.mem_nhds (e0.map_source hy0))).continuousAt.comp
        (e0.continuousAt hy0)
    refine hcomp.congr ?_
    filter_upwards [e0.open_source.mem_nhds hy0] with z hz
    change S (e0.symm (e0 z)) = S z; rw [e0.left_inv hz]
  let W : Set M := { y | 0 < S y }
  have hW_open : IsOpen W := isOpen_lt continuous_const hS_cont
  have hKW : K ⊆ W := fun y hy ↦ by
    have hmem := hs hy
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx_s, hyV⟩ := hmem
    let i₀ : Fin s.card := eIdx.symm ⟨x, hx_s⟩
    have hi₀ : (eIdx i₀).val = x := congrArg Subtype.val (eIdx.apply_symm_apply ⟨x, hx_s⟩)
    change 0 < ∑ i : Fin s.card, g (eIdx i).val y
    exact Finset.sum_pos' (fun i _ ↦ hnonneg (eIdx i).val y)
      ⟨i₀, Finset.mem_univ i₀, by rw [hi₀]; exact hpos x y hyV⟩
  refine ⟨{
    count := s.card
    chart := fun i ↦ e (eIdx i).val
    chart_mem := fun i ↦ he (eIdx i).val
    openHood := W
    isOpen_hood := hW_open
    subset_hood := hKW
    func := fun i y ↦ g (eIdx i).val y / S y
    contDiffOn_chart := fun i e' he' ↦ by
      have hnum : ContDiffOn ℝ ∞ ((g (eIdx i).val) ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' W) :=
        (hcd (eIdx i).val e' he').mono Set.inter_subset_left
      have hden : ContDiffOn ℝ ∞ (S ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' W) := by
        have hsum : (S ∘ e'.symm) = fun w ↦ ∑ j : Fin s.card, (g (eIdx j).val ∘ e'.symm) w :=
          funext fun _ ↦ rfl
        rw [hsum]
        exact (ContDiffOn.sum fun j _ ↦ hcd (eIdx j).val e' he').mono Set.inter_subset_left
      exact hnum.div hden fun w hw ↦ ne_of_gt hw.2
    nonneg := fun i y ↦ div_nonneg (hnonneg (eIdx i).val y)
      (Finset.sum_nonneg fun j _ ↦ hnonneg (eIdx j).val y)
    supp_compact := fun i ↦
      ⟨L (eIdx i).val, hL_comp (eIdx i).val, hL_sub (eIdx i).val, fun y hy ↦ by
        rw [Function.mem_support] at hy
        exact hsupp_g (eIdx i).val (fun h0 ↦ hy (by simp [h0]))⟩
    sum_eq_one := fun y hy ↦ by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hy) }⟩

open Classical in
/-- Multiply a `CInfDifferentialForm` supported in compact `K` by a function `ρ : M → ℝ` that is
`C^∞` on an open neighborhood `W ⊇ K`, obtaining a globally `C^∞` form supported in `K`! -/
def compactCInfSmul {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    (ρ : M → ℝ) (W K : Set M) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hρ : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) (e.target ∩ e.symm ⁻¹' W))
    (α : CInfDifferentialForm n M k)
    (hα : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) :
    CInfDifferentialForm n M k where
  inChart e he w := if w ∈ e.target then (ρ (e.symm w) : ℂ) • α.inChart e he w else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e he w hw := by
    by_cases hwW : e.symm w ∈ W
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
      have hρ_cd : ContDiffOn ℝ ∞ (fun y ↦ (ρ (e.symm y) : ℂ)) (e.target ∩ e.symm ⁻¹' W) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ e he)
      have hprod := hρ_cd.smul ((α.contDiffOn e he).mono Set.inter_subset_left)
      have hev : (fun y ↦ if y ∈ e.target then (ρ (e.symm y) : ℂ) • α.inChart e he y else 0)
          =ᶠ[𝓝 w] (fun y ↦ (ρ (e.symm y) : ℂ) • α.inChart e he y) := by
        filter_upwards [hopen.mem_nhds ⟨hw, hwW⟩] with y hy; simp [hy.1]
      exact ((hprod.contDiffAt (hopen.mem_nhds ⟨hw, hwW⟩)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hw_notK : e.symm w ∉ K := fun h ↦ hwW (hKW h)
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Kᶜ) :=
        e.isOpen_inter_preimage_symm hK.isClosed.isOpen_compl
      have hev : (fun y ↦ if y ∈ e.target then (ρ (e.symm y) : ℂ) • α.inChart e he y else 0)
          =ᶠ[𝓝 w] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hw, hw_notK⟩] with y hy
        simp only [hy.1, ↓reduceIte, hα e he y hy.1 hy.2, smul_zero]; rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceIte, hsym]
    ext v
    change (ρ (e₁.symm w) : ℂ) *
        (α.inChart e₂ he₂ ((e₁.symm.trans e₂) w) (fderiv ℝ (e₁.symm.trans e₂) w ∘ v)) =
      (ρ (e₁.symm w) : ℂ) * (α.inChart e₁ he₁ w v)
    rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      α.pullback_compat e₁ he₁ e₂ he₂ w hw]

lemma compactCInfSmul_inChart_of_mem {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    {ρ : M → ℝ} {W K : Set M} {hW : IsOpen W} {hK : IsCompact K} {hKW : K ⊆ W}
    {hρ : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) (e.target ∩ e.symm ⁻¹' W)}
    {α : CInfDifferentialForm n M k}
    {hα : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0}
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} {he : e ∈ atlas (Fin n → ℂ) M}
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (compactCInfSmul ρ W K hW hK hKW hρ α hα).inChart e he w =
      (ρ (e.symm w) : ℂ) • α.inChart e he w := by
  classical
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

lemma integrableOn_chart_of_compact_support {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    (α : CInfDifferentialForm n M (2 * n))
    {K : Set M} (hK : IsCompact K) (hK_sub : K ⊆ e.source)
    (hα : ∀ w ∈ e.target, e.symm w ∉ K → α.inChart e he w = 0) :
    IntegrableOn (fun w ↦ α.inChart e he w (stdRealBasis n)) e.target volume := by
  let g : (Fin n → ℂ) → ℂ := fun w ↦ α.inChart e he w (stdRealBasis n)
  have hKe : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hK_sub)
  have hsupp_g : Function.support g ⊆ e '' K := by
    intro w hw
    by_cases hwt : w ∈ e.target
    · rw [Function.mem_support] at hw
      by_contra hnot
      have hnotK : e.symm w ∉ K := fun hx ↦ hnot ⟨e.symm w, hx, e.right_inv hwt⟩
      apply hw; dsimp [g]; rw [hα w hwt hnotK]; rfl
    · exfalso; apply hw; dsimp [g]; rw [α.zero_outside e he w hwt]; rfl
  have hcont_g : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hwt : w ∈ e.target
    · exact (((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
          (stdRealBasis n)).contDiff.comp_contDiffOn
        (α.contDiffOn e he)).contDiffAt (e.open_target.mem_nhds hwt)).continuousAt
    · have hnotKe : w ∉ e '' K := by
        rintro ⟨x, hx, rfl⟩; exact hwt (e.map_source (hK_sub hx))
      have hev : g =ᶠ[𝓝 w] 0 := by
        filter_upwards [(hKe.isClosed.isOpen_compl).mem_nhds hnotKe] with z hz
        by_contra hne; exact hz (hsupp_g hne)
      exact continuousAt_const.congr hev.symm
  exact (hcont_g.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hKe hsupp_g)).integrableOn

/-- Partition integral for a compactly supported top `(2n)`-form relative to a
`CompactChartPartitionOfUnity n M K`. -/
def compactPartitionIntegral {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] {K : Set M} (hK : IsCompact K)
    (P : CompactChartPartitionOfUnity n M K)
    (α : CInfDifferentialForm n M (2 * n))
    (hα : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) : ℂ :=
  ∑ i : Fin P.count,
    chartIntegral (P.chart i) (P.chart_mem i)
      (compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
        (P.contDiffOn_chart i) α hα)

/-- **Partition & Support Independence** for `compactPartitionIntegral`! -/
theorem compactPartitionIntegral_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (P₁ : CompactChartPartitionOfUnity n M K₁) (P₂ : CompactChartPartitionOfUnity n M K₂)
    (α : CInfDifferentialForm n M (2 * n))
    (hα₁ : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K₁ → α.inChart e he w = 0)
    (hα₂ : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K₂ → α.inChart e he w = 0) :
    compactPartitionIntegral hK₁ P₁ α hα₁ = compactPartitionIntegral hK₂ P₂ α hα₂ := by
  let K : Set M := K₁ ∩ K₂
  have hK : IsCompact K := hK₁.inter_right hK₂.isClosed
  let W : Set M := P₁.openHood ∩ P₂.openHood
  have hW : IsOpen W := P₁.isOpen_hood.inter P₂.isOpen_hood
  have hKW : K ⊆ W := fun x hx ↦ ⟨P₁.subset_hood hx.1, P₂.subset_hood hx.2⟩
  have hαK : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0 := by
    intro e he w hw hnot
    by_cases h1 : e.symm w ∈ K₁
    · exact hα₂ e he w hw (fun h2 ↦ hnot ⟨h1, h2⟩)
    · exact hα₁ e he w hw h1
  have hprod_cd : ∀ (i : Fin P₁.count) (j : Fin P₂.count) e (_he : e ∈ atlas (Fin n → ℂ) M),
      ContDiffOn ℝ ∞ ((fun x ↦ P₁.func i x * P₂.func j x) ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' W) := fun i j e he ↦ by
    have hsub1 : e.target ∩ e.symm ⁻¹' W ⊆ e.target ∩ e.symm ⁻¹' P₁.openHood :=
      fun _ hw ↦ ⟨hw.1, hw.2.1⟩
    have hsub2 : e.target ∩ e.symm ⁻¹' W ⊆ e.target ∩ e.symm ⁻¹' P₂.openHood :=
      fun _ hw ↦ ⟨hw.1, hw.2.2⟩
    exact ((P₁.contDiffOn_chart i e he).mono hsub1).mul ((P₂.contDiffOn_chart j e he).mono hsub2)
  let piece (i : Fin P₁.count) (j : Fin P₂.count) : CInfDifferentialForm n M (2 * n) :=
    compactCInfSmul (fun x ↦ P₁.func i x * P₂.func j x) W K hW hK hKW (hprod_cd i j) α hαK
  have hpiece_int1 : ∀ i j, IntegrableOn (fun w ↦ (piece i j).inChart (P₁.chart i) (P₁.chart_mem i)
      w (stdRealBasis n)) (P₁.chart i).target volume := fun i j ↦ by
    obtain ⟨L, hL_comp, hL_sub, hL_supp⟩ := P₁.supp_compact i
    refine integrableOn_chart_of_compact_support (P₁.chart_mem i) (piece i j) hL_comp hL_sub ?_
    intro w hw hnotL
    rw [compactCInfSmul_inChart_of_mem hw]
    have h0 : P₁.func i ((P₁.chart i).symm w) = 0 := by
      by_contra hne; exact hnotL (hL_supp hne)
    rw [h0, zero_mul, Complex.ofReal_zero, zero_smul]
  have hpiece_int2 : ∀ i j, IntegrableOn (fun w ↦ (piece i j).inChart (P₂.chart j) (P₂.chart_mem j)
      w (stdRealBasis n)) (P₂.chart j).target volume := fun i j ↦ by
    obtain ⟨L, hL_comp, hL_sub, hL_supp⟩ := P₂.supp_compact j
    refine integrableOn_chart_of_compact_support (P₂.chart_mem j) (piece i j) hL_comp hL_sub ?_
    intro w hw hnotL
    rw [compactCInfSmul_inChart_of_mem hw]
    have h0 : P₂.func j ((P₂.chart j).symm w) = 0 := by
      by_contra hne; exact hnotL (hL_supp hne)
    rw [h0, mul_zero, Complex.ofReal_zero, zero_smul]
  have hLHS : compactPartitionIntegral hK₁ P₁ α hα₁ =
      ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
        chartIntegral (P₁.chart i) (P₁.chart_mem i) (piece i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_form :
        compactCInfSmul (P₁.func i) P₁.openHood K₁ P₁.isOpen_hood hK₁ P₁.subset_hood
          (P₁.contDiffOn_chart i) α hα₁ = ∑ j : Fin P₂.count, piece i j :=
      CInfDifferentialForm.ext fun e he w ↦ by
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_sum, compactCInfSmul_inChart_of_mem hw]
          simp_rw [piece, compactCInfSmul_inChart_of_mem hw]
          rw [← Finset.sum_smul]
          by_cases h2 : e.symm w ∈ K₂
          · have h1 : (P₁.func i (e.symm w) : ℂ) =
                ∑ j : Fin P₂.count, ((P₁.func i (e.symm w) * P₂.func j (e.symm w) : ℝ) : ℂ) := by
              have := congrArg (fun r : ℝ ↦ ((P₁.func i (e.symm w) * r : ℝ) : ℂ))
                (P₂.sum_eq_one (e.symm w) (P₂.subset_hood h2))
              simpa [Finset.mul_sum, Complex.ofReal_sum] using this.symm
            rw [h1]
          · rw [hα₂ e he w hw h2, smul_zero, smul_zero]
        · rw [CInfDifferentialForm.inChart_sum,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw]
          symm
          exact Finset.sum_eq_zero fun j _ ↦ (piece i j).zero_outside e he w hw
    rw [hsum_form]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
    exact setIntegral_finset_sum_loc _ fun j _ ↦ hpiece_int1 i j
  have hRHS : compactPartitionIntegral hK₂ P₂ α hα₂ =
      ∑ j : Fin P₂.count, ∑ i : Fin P₁.count,
        chartIntegral (P₂.chart j) (P₂.chart_mem j) (piece i j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_form :
        compactCInfSmul (P₂.func j) P₂.openHood K₂ P₂.isOpen_hood hK₂ P₂.subset_hood
          (P₂.contDiffOn_chart j) α hα₂ = ∑ i : Fin P₁.count, piece i j :=
      CInfDifferentialForm.ext fun e he w ↦ by
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_sum, compactCInfSmul_inChart_of_mem hw]
          simp_rw [piece, compactCInfSmul_inChart_of_mem hw]
          rw [← Finset.sum_smul]
          by_cases h1 : e.symm w ∈ K₁
          · have h2 : (P₂.func j (e.symm w) : ℂ) =
                ∑ i : Fin P₁.count, ((P₁.func i (e.symm w) * P₂.func j (e.symm w) : ℝ) : ℂ) := by
              have := congrArg (fun r : ℝ ↦ ((r * P₂.func j (e.symm w) : ℝ) : ℂ))
                (P₁.sum_eq_one (e.symm w) (P₁.subset_hood h1))
              simpa [Finset.sum_mul, Complex.ofReal_sum] using this.symm
            rw [h2]
          · rw [hα₁ e he w hw h1, smul_zero, smul_zero]
        · rw [CInfDifferentialForm.inChart_sum,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw]
          symm
          exact Finset.sum_eq_zero fun i _ ↦ (piece i j).zero_outside e he w hw
    rw [hsum_form]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
    exact setIntegral_finset_sum_loc _ fun i _ ↦ hpiece_int2 i j
  rw [hLHS, hRHS]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine chartIntegral_eq_of_support_subset (P₁.chart_mem i) (P₂.chart_mem j) (piece i j) ?_ ?_
  · intro w hw hnot
    obtain ⟨L, _, hL_sub, hL_supp⟩ := P₂.supp_compact j
    rw [compactCInfSmul_inChart_of_mem hw]
    have h0 : P₂.func j ((P₁.chart i).symm w) = 0 := by
      by_contra hne; exact hnot (hL_sub (hL_supp hne))
    rw [h0, mul_zero, Complex.ofReal_zero, zero_smul]
  · intro y hy hnot
    obtain ⟨L, _, hL_sub, hL_supp⟩ := P₁.supp_compact i
    rw [compactCInfSmul_inChart_of_mem hy]
    have h0 : P₁.func i ((P₂.chart j).symm y) = 0 := by
      by_contra hne; exact hnot (hL_sub (hL_supp hne))
    rw [h0, zero_mul, Complex.ofReal_zero, zero_smul]

/-- **Oriented Compactly Supported Manifold Integral**
`compactManifoldIntegral n M : CompactCInfForm (Fin n → ℂ) M (2 * n) →ₗ[ℂ] ℂ`
on ANY Hausdorff complex `n`-manifold `M` (NOT requiring `[CompactSpace M]`)! -/
def compactManifoldIntegral (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] :
    letI := isManifold_real_infty n M
    CompactCInfForm (Fin n → ℂ) M (2 * n) →ₗ[ℂ] ℂ :=
  letI := isManifold_real_infty n M
  let valOf (α : CompactCInfForm (Fin n → ℂ) M (2 * n)) : ℂ :=
    let K := Classical.choose α.prop
    have hK := (Classical.choose_spec α.prop).1
    have hα_raw := (Classical.choose_spec α.prop).2
    let P := (exists_compactChartPartitionOfUnity n M hK).some
    compactPartitionIntegral hK P ((cinfFormEquivReal n M (2 * n)).symm α.val)
      (fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hα_raw e he hw hnot)
  have hval_eq : ∀ (α : CompactCInfForm (Fin n → ℂ) M (2 * n)) {K : Set M} (hK : IsCompact K)
      (P : CompactChartPartitionOfUnity n M K)
      (hα : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
        (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.val.inChart e he w = 0),
      valOf α = compactPartitionIntegral hK P ((cinfFormEquivReal n M (2 * n)).symm α.val) hα :=
    fun α _ hK P hα ↦
      compactPartitionIntegral_eq (Classical.choose_spec α.prop).1 hK _ P _ _ hα
  { toFun := valOf
    map_add' := fun α β ↦ by
      obtain ⟨K₁, hK₁, hα⟩ := α.prop
      obtain ⟨K₂, hK₂, hβ⟩ := β.prop
      let K := K₁ ∪ K₂
      have hK : IsCompact K := hK₁.union hK₂
      obtain ⟨P⟩ := exists_compactChartPartitionOfUnity n M hK
      have hαK : ∀ e he w, w ∈ e.target → e.symm w ∉ K →
          ((cinfFormEquivReal n M (2 * n)).symm α.val).inChart e he w = 0 :=
        fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hα e he hw (fun h ↦ hnot (Or.inl h))
      have hβK : ∀ e he w, w ∈ e.target → e.symm w ∉ K →
          ((cinfFormEquivReal n M (2 * n)).symm β.val).inChart e he w = 0 :=
        fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hβ e he hw (fun h ↦ hnot (Or.inr h))
      have hαβK : ∀ e he w, w ∈ e.target → e.symm w ∉ K →
          ((cinfFormEquivReal n M (2 * n)).symm (α + β).val).inChart e he w = 0 :=
        fun e he w hw hnot ↦ by
          change α.val.inChart e he w + β.val.inChart e he w = 0
          rw [show α.val.inChart e he w = 0 from hαK e he w hw hnot,
            show β.val.inChart e he w = 0 from hβK e he w hw hnot, add_zero]
      rw [hval_eq (α + β) hK P hαβK, hval_eq α hK P hαK, hval_eq β hK P hβK]
      dsimp only [compactPartitionIntegral]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadd_smul :
          compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm (α + β).val) hαβK =
          compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm α.val) hαK +
          compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm β.val) hβK := by
        apply CInfDifferentialForm.ext; intro e he w
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_add,
            compactCInfSmul_inChart_of_mem hw,
            compactCInfSmul_inChart_of_mem hw,
            compactCInfSmul_inChart_of_mem hw]
          exact smul_add _ _ _
        · rw [CInfDifferentialForm.inChart_add,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw, add_zero]
      rw [hadd_smul]
      obtain ⟨L, hL_comp, hL_sub, hL_supp⟩ := P.supp_compact i
      dsimp only [chartIntegral]
      simp_rw [CInfDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply]
      refine MeasureTheory.integral_add
        (integrableOn_chart_of_compact_support (P.chart_mem i) _ hL_comp hL_sub fun w hw hnotL ↦ ?_)
        (integrableOn_chart_of_compact_support (P.chart_mem i) _ hL_comp hL_sub fun w hw hnotL ↦ ?_)
      · rw [compactCInfSmul_inChart_of_mem hw]
        have h0 : P.func i ((P.chart i).symm w) = 0 := by
          by_contra hne; exact hnotL (hL_supp hne)
        rw [h0, Complex.ofReal_zero, zero_smul]
      · rw [compactCInfSmul_inChart_of_mem hw]
        have h0 : P.func i ((P.chart i).symm w) = 0 := by
          by_contra hne; exact hnotL (hL_supp hne)
        rw [h0, Complex.ofReal_zero, zero_smul]
    map_smul' := fun c α ↦ by
      obtain ⟨K, hK, hα⟩ := α.prop
      obtain ⟨P⟩ := exists_compactChartPartitionOfUnity n M hK
      have hαK : ∀ e he w, w ∈ e.target → e.symm w ∉ K →
          ((cinfFormEquivReal n M (2 * n)).symm α.val).inChart e he w = 0 :=
        fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hα e he hw hnot
      have hcαK : ∀ e he w, w ∈ e.target → e.symm w ∉ K →
          ((cinfFormEquivReal n M (2 * n)).symm (c • α).val).inChart e he w = 0 :=
        fun e he w hw hnot ↦ by
          change c • α.val.inChart e he w = 0
          rw [show α.val.inChart e he w = 0 from hαK e he w hw hnot, smul_zero]
      rw [hval_eq (c • α) hK P hcαK, hval_eq α hK P hαK]
      dsimp only [compactPartitionIntegral, RingHom.id_apply]
      change ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i) _ =
        c * ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i) _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm_form :
          compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm (c • α).val) hcαK =
          c • compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm α.val) hαK := by
        apply CInfDifferentialForm.ext; intro e he w
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_smul,
            compactCInfSmul_inChart_of_mem hw,
            compactCInfSmul_inChart_of_mem hw]
          exact smul_comm _ _ _
        · rw [CInfDifferentialForm.inChart_smul,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw,
            (compactCInfSmul _ _ _ _ _ _ _ _ _).zero_outside e he w hw, smul_zero]
      rw [hsm_form]
      dsimp only [chartIntegral]
      simp_rw [CInfDifferentialForm.inChart_smul, ContinuousAlternatingMap.smul_apply]
      exact MeasureTheory.integral_smul c _ }

theorem compactManifoldIntegral_eq_sum_of_partition {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    {K : Set M} (hK : IsCompact K) (P : CompactChartPartitionOfUnity n M K)
    (α : letI := isManifold_real_infty n M; CompactCInfForm (Fin n → ℂ) M (2 * n))
    (hα : letI := isManifold_real_infty n M
      ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
        (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → α.val.inChart e he w = 0) :
    letI := isManifold_real_infty n M
    compactManifoldIntegral n M α =
      compactPartitionIntegral hK P ((cinfFormEquivReal n M (2 * n)).symm α.val) hα :=
  compactPartitionIntegral_eq (Classical.choose_spec α.prop).1 hK _ P _ _ hα

/-- **Single-Chart Integral Formula** for compactly supported forms supported in one chart `e`! -/
theorem compactManifoldIntegral_eq_chartIntegral_of_support_subset {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    (α : letI := isManifold_real_infty n M; CompactCInfForm (Fin n → ℂ) M (2 * n))
    {K : Set M} (hK : IsCompact K) (hK_sub : K ⊆ e.source)
    (hα : letI := isManifold_real_infty n M
      ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
        (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ K → α.val.inChart e' he' w = 0) :
    letI := isManifold_real_infty n M
    compactManifoldIntegral n M α =
      chartIntegral e he ((cinfFormEquivReal n M (2 * n)).symm α.val) := by
  let _ := isManifold_real_infty n M
  obtain ⟨P⟩ := exists_compactChartPartitionOfUnity n M hK
  have hα' : ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ K →
      ((cinfFormEquivReal n M (2 * n)).symm α.val).inChart e' he' w = 0 := hα
  rw [compactManifoldIntegral_eq_sum_of_partition hK P α hα']
  dsimp only [compactPartitionIntegral]
  have hterm : ∀ i : Fin P.count,
      chartIntegral (P.chart i) (P.chart_mem i)
          (compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm α.val) hα') =
        chartIntegral e he
          (compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
            (P.contDiffOn_chart i) ((cinfFormEquivReal n M (2 * n)).symm α.val) hα') := by
    intro i
    refine chartIntegral_eq_of_support_subset (P.chart_mem i) he _ ?_ ?_
    · intro w hw hnot
      rw [compactCInfSmul_inChart_of_mem hw]
      have hnotK : (P.chart i).symm w ∉ K := fun h ↦ hnot (hK_sub h)
      rw [hα' (P.chart i) (P.chart_mem i) w hw hnotK, smul_zero]
    · intro y hy hnot
      obtain ⟨L, _, hL_sub, hL_supp⟩ := P.supp_compact i
      rw [compactCInfSmul_inChart_of_mem hy]
      have h0 : P.func i (e.symm y) = 0 := by
        by_contra hne; exact hnot (hL_sub (hL_supp hne))
      rw [h0, Complex.ofReal_zero, zero_smul]
  simp_rw [hterm]
  dsimp only [chartIntegral]
  rw [← setIntegral_finset_sum_loc]
  · refine MeasureTheory.setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
    rw [← ContinuousAlternatingMap.sum_apply]
    congr 1
    simp_rw [compactCInfSmul_inChart_of_mem hw]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
    by_cases hmem : e.symm w ∈ K
    · rw [P.sum_eq_one (e.symm w) (P.subset_hood hmem), Complex.ofReal_one, one_smul]
    · rw [hα' e he w hw hmem, smul_zero]
  · intro i _
    refine integrableOn_chart_of_compact_support he _ hK hK_sub fun w hw hnotK ↦ ?_
    rw [compactCInfSmul_inChart_of_mem hw, hα' e he w hw hnotK, smul_zero]

/-- **Compactly Supported Manifold Stokes' Theorem (`∫_M dη = 0`)**:
for `n ≥ 1`, ANY Hausdorff complex `n`-manifold `M` (NOT requiring compactness!), and ANY compactly
supported `C^∞` `(2n - 1)`-form `η`, `compactManifoldIntegral n M (d η) = 0`! -/
theorem compactManifoldIntegral_extDeriv_eq_zero {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    (η : letI := isManifold_real_infty n M; CompactCInfForm (Fin n → ℂ) M (2 * n - 1)) :
    letI := isManifold_real_infty n M
    compactManifoldIntegral n M
      ⟨cinfFormEquivReal n M (2 * n)
        (CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
          ((cinfFormEquivReal n M (2 * n - 1 + 1)).symm
            (compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).val)), by
        obtain ⟨K, hK, hη⟩ := (compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).prop
        refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
        change altDomCast (by omega : 2 * n - 1 + 1 = 2 * n)
          ((compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).val.inChart e he (e x)) = 0
        rw [hη x hx e he hxe, map_zero]⟩ = 0 := by
  let _ := isManifold_real_infty n M
  obtain ⟨K, hK, hη⟩ := η.prop
  obtain ⟨P⟩ := exists_compactChartPartitionOfUnity n M hK
  let ηCInf : CInfDifferentialForm n M (2 * n - 1) :=
    (cinfFormEquivReal n M (2 * n - 1)).symm η.val
  have hηK : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → ηCInf.inChart e he w = 0 :=
    fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hη e he hw hnot
  let piece (i : Fin P.count) : CInfDifferentialForm n M (2 * n - 1) :=
    compactCInfSmul (P.func i) P.openHood K P.isOpen_hood hK P.subset_hood
      (P.contDiffOn_chart i) ηCInf hηK
  have hη_sum : ηCInf = ∑ i : Fin P.count, piece i := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_sum]
      simp_rw [piece, compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ K
      · rw [P.sum_eq_one (e.symm w) (P.subset_hood hmem), Complex.ofReal_one, one_smul]
      · rw [hηK e he w hw hmem, smul_zero]
    · rw [CInfDifferentialForm.inChart_sum, ηCInf.zero_outside e he w hw]
      symm; exact Finset.sum_eq_zero fun i _ ↦ (piece i).zero_outside e he w hw
  let dpiece (i : Fin P.count) : CompactCInfForm (Fin n → ℂ) M (2 * n) :=
    ⟨cinfFormEquivReal n M (2 * n)
      (CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
        (cinfExtDeriv n M (2 * n - 1) (piece i))), by
      obtain ⟨L, hL_comp, _, hL_supp⟩ := P.supp_compact i
      refine ⟨K ∩ L, hK.inter_right hL_comp.isClosed, fun x hx e he hxe ↦ ?_⟩
      change altDomCast (by omega : 2 * n - 1 + 1 = 2 * n)
        ((cinfExtDeriv n M (2 * n - 1) (piece i)).inChart e he (e x)) = 0
      have hwt : e x ∈ e.target := e.map_source hxe
      rw [cinfExtDeriv_inChart_of_mem (piece i) e he hwt]
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (K ∩ L)ᶜ) :=
        e.isOpen_inter_preimage_symm (hK.inter_right hL_comp.isClosed).isClosed.isOpen_compl
      have hx_not : e.symm (e x) ∉ K ∩ L := by rwa [e.left_inv hxe]
      have hev0 : (piece i).inChart e he =ᶠ[𝓝 (e x)] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hwt, hx_not⟩] with z hz
        dsimp only [piece]
        rw [compactCInfSmul_inChart_of_mem hz.1]
        by_cases hzk : e.symm z ∈ K
        · have hzL : e.symm z ∉ L := fun h ↦ hz.2 ⟨hzk, h⟩
          have h0 : P.func i (e.symm z) = 0 := by
            by_contra hne; exact hzL (hL_supp hne)
          rw [h0, Complex.ofReal_zero, zero_smul]; rfl
        · rw [hηK e he z hz.1 hzk, smul_zero]; rfl
      rw [hev0.extDeriv_eq, extDeriv_zero_loc, map_zero]⟩
  have hsum_eq : ∀ (hmem : cinfFormEquivReal n M (2 * n)
      (CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
        ((cinfFormEquivReal n M (2 * n - 1 + 1)).symm
          (compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).val)) ∈
        CompactCInfForm (Fin n → ℂ) M (2 * n)),
      (⟨cinfFormEquivReal n M (2 * n)
        (CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
          ((cinfFormEquivReal n M (2 * n - 1 + 1)).symm
            (compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).val)), hmem⟩ :
        CompactCInfForm (Fin n → ℂ) M (2 * n)) = ∑ i : Fin P.count, dpiece i := by
    intro hmem
    apply Subtype.ext; apply (cinfFormEquivReal n M (2 * n)).symm.injective
    have hcd : (cinfFormEquivReal n M (2 * n - 1 + 1)).symm
        (compactCInfExtDeriv (Fin n → ℂ) M (2 * n - 1) η).val =
        cinfExtDeriv n M (2 * n - 1) ηCInf := by
      apply (cinfFormEquivReal n M (2 * n - 1 + 1)).injective
      rw [LinearEquiv.apply_symm_apply, cinfFormEquivReal_extDeriv]
      rfl
    have hsum_cinf : (cinfFormEquivReal n M (2 * n)).symm
        ((∑ i : Fin P.count, dpiece i : CompactCInfForm (Fin n → ℂ) M (2 * n)).val) =
        ∑ i : Fin P.count, CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
          (cinfExtDeriv n M (2 * n - 1) (piece i)) := by
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (cinfFormEquivReal n M (2 * n)).symm_apply_apply _
    rw [hsum_cinf, (cinfFormEquivReal n M (2 * n)).symm_apply_apply, hcd, hη_sum, map_sum, map_sum]
  rw [hsum_eq _, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨L, hL_comp, hL_sub, hL_supp⟩ := P.supp_compact i
  let Ki : Set M := K ∩ L
  have hKi_comp : IsCompact Ki := hK.inter_right hL_comp.isClosed
  have hKi_sub : Ki ⊆ (P.chart i).source := Set.inter_subset_right.trans hL_sub
  have hd_supp : ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ Ki → (dpiece i).val.inChart e' he' w = 0 := by
    intro e' he' w hw hnotKi
    change altDomCast (by omega : 2 * n - 1 + 1 = 2 * n)
      ((cinfExtDeriv n M (2 * n - 1) (piece i)).inChart e' he' w) = 0
    rw [cinfExtDeriv_inChart_of_mem (piece i) e' he' hw]
    have hopen : IsOpen (e'.target ∩ e'.symm ⁻¹' Kiᶜ) :=
      e'.isOpen_inter_preimage_symm hKi_comp.isClosed.isOpen_compl
    have hev0 : (piece i).inChart e' he' =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hw, hnotKi⟩] with z hz
      dsimp only [piece]
      rw [compactCInfSmul_inChart_of_mem hz.1]
      by_cases hzk : e'.symm z ∈ K
      · have hzL : e'.symm z ∉ L := fun h ↦ hz.2 ⟨hzk, h⟩
        have h0 : P.func i (e'.symm z) = 0 := by
          by_contra hne; exact hzL (hL_supp hne)
        rw [h0, Complex.ofReal_zero, zero_smul]; rfl
      · rw [hηK e' he' z hz.1 hzk, smul_zero]; rfl
    rw [hev0.extDeriv_eq, extDeriv_zero_loc, map_zero]
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset (P.chart_mem i) (dpiece i)
    hKi_comp hKi_sub hd_supp]
  let e := P.chart i
  have he : e ∈ atlas (Fin n → ℂ) M := P.chart_mem i
  let ζ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n - 1)]→L[ℝ] ℂ) := (piece i).inChart e he
  have hKie : IsCompact (e '' Ki) := hKi_comp.image_of_continuousOn (e.continuousOn.mono hKi_sub)
  have hζ_supp : Function.support ζ ⊆ e '' Ki := by
    intro w hw
    by_cases hwt : w ∈ e.target
    · rw [Function.mem_support] at hw
      by_contra hnot
      have hnotKi : e.symm w ∉ Ki := fun h ↦ hnot ⟨e.symm w, h, e.right_inv hwt⟩
      apply hw; dsimp only [ζ, piece]
      rw [compactCInfSmul_inChart_of_mem hwt]
      by_cases hwk : e.symm w ∈ K
      · have hwL : e.symm w ∉ L := fun h ↦ hnotKi ⟨hwk, h⟩
        have h0 : P.func i (e.symm w) = 0 := by by_contra hne; exact hwL (hL_supp hne)
        rw [h0, Complex.ofReal_zero, zero_smul]
      · rw [hηK e he w hwt hwk, smul_zero]
    · exfalso; exact hw ((piece i).zero_outside e he w hwt)
  have hζ_cs : HasCompactSupport ζ := HasCompactSupport.of_support_subset_isCompact hKie hζ_supp
  have hζ_cd : ContDiff ℝ ∞ ζ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hwt : w ∈ e.target
    · exact ((piece i).contDiffOn e he).contDiffAt (e.open_target.mem_nhds hwt)
    · have hnotKie : w ∉ e '' Ki := by rintro ⟨x, hx, rfl⟩; exact hwt (e.map_source (hKi_sub hx))
      have hev0 : ζ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(hKie.isClosed.isOpen_compl).mem_nhds hnotKie] with z hz
        by_contra hne; exact hz (hζ_supp hne)
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  dsimp only [chartIntegral]
  have hcongr :
      (∫ w in e.target,
        ((cinfFormEquivReal n M (2 * n)).symm (dpiece i).val).inChart e he w (stdRealBasis n)) =
      ∫ w in e.target,
        altDomCast (by omega : 2 * n - 1 + 1 = 2 * n) (extDeriv ζ w) (stdRealBasis n) := by
    refine setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
    change altDomCast (by omega : 2 * n - 1 + 1 = 2 * n)
      ((cinfExtDeriv n M (2 * n - 1) (piece i)).inChart e he w) (stdRealBasis n) = _
    rw [cinfExtDeriv_inChart_of_mem (piece i) e he hw]
  rw [hcongr]
  have hout0 : ∀ w ∉ e.target,
      altDomCast (by omega : 2 * n - 1 + 1 = 2 * n) (extDeriv ζ w) (stdRealBasis n) = 0 := by
    intro w hw
    have hnotKie : w ∉ e '' Ki := by rintro ⟨x, hx, rfl⟩; exact hw (e.map_source (hKi_sub hx))
    have hev0 : ζ =ᶠ[𝓝 w] 0 := by
      filter_upwards [(hKie.isClosed.isOpen_compl).mem_nhds hnotKie] with z hz
      by_contra hne; exact hz (hζ_supp hne)
    rw [hev0.extDeriv_eq, extDeriv_zero_loc, map_zero]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout0]
  exact euclidean_stokes_eq_zero hn ζ hζ_cd hζ_cs

/-- **Canonical Compactly Supported Top-Degree de Rham Orientation Trace**
`compactDeRhamTraceTop n M : H^{2n}_{c,dR}(M, ℂ) →ₗ[ℂ] ℂ` on ANY Hausdorff complex `n`-manifold
`M` (descending `compactManifoldIntegral` via Compact Stokes' Theorem)! -/
def compactDeRhamTraceTop (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] :
    letI := isManifold_real_infty n M
    CompactCInfDeRhamCohomology (Fin n → ℂ) M (2 * n) →ₗ[ℂ] ℂ :=
  letI := isManifold_real_infty n M
  Submodule.liftQ ((compactCInfDeRhamComplex (Fin n → ℂ) M).B (2 * n))
    ((compactManifoldIntegral n M).comp
      ((compactCInfDeRhamComplex (Fin n → ℂ) M).Z (2 * n)).subtype)
    (by
      intro α hα
      rcases n with _ | n
      · change α ∈ (⊥ : Submodule ℂ _) at hα
        rw [Submodule.mem_bot] at hα; rw [hα]; exact Submodule.zero_mem _
      · obtain ⟨η, hη⟩ := hα
        change compactManifoldIntegral (n + 1) M α.val = 0
        have hcast : α.val =
            ⟨cinfFormEquivReal (n + 1) M (2 * (n + 1))
              (CInfDifferentialForm.castDeg (by omega : 2 * (n + 1) - 1 + 1 = 2 * (n + 1))
                ((cinfFormEquivReal (n + 1) M (2 * (n + 1) - 1 + 1)).symm
                  (compactCInfExtDeriv (Fin (n + 1) → ℂ) M (2 * (n + 1) - 1) η).val)), by
              obtain ⟨K, hK, hηK⟩ :=
                (compactCInfExtDeriv (Fin (n + 1) → ℂ) M (2 * (n + 1) - 1) η).prop
              refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
              change altDomCast (by omega : 2 * (n + 1) - 1 + 1 = 2 * (n + 1))
                ((compactCInfExtDeriv (Fin (n + 1) → ℂ) M (2 * (n + 1) - 1) η).val.inChart e he
                  (e x)) = 0
              rw [hηK x hx e he hxe, map_zero]⟩ := by
          apply Subtype.ext; apply RealCInfForm.ext; intro e he w; ext v
          have h1 : (compactCInfExtDeriv (Fin (n + 1) → ℂ) M (2 * n + 1) η).val.inChart e he w =
              α.val.val.inChart e he w :=
            congrArg (fun f : CompactCInfForm (Fin (n + 1) → ℂ) M (2 * (n + 1)) ↦
              f.val.inChart e he w) hη
          change α.val.val.inChart e he w v =
            altDomCast (by omega : 2 * (n + 1) - 1 + 1 = 2 * (n + 1))
              ((compactCInfExtDeriv (Fin (n + 1) → ℂ) M (2 * (n + 1) - 1) η).val.inChart e he w) v
          rw [altDomCast_apply, ← h1]; rfl
        rw [hcast]
        exact compactManifoldIntegral_extDeriv_eq_zero (Nat.succ_pos n) η)

@[simp]
lemma compactDeRhamTraceTop_mkClass {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M]
    (α : letI := isManifold_real_infty n M; CompactCInfForm (Fin n → ℂ) M (2 * n))
    (hα : letI := isManifold_real_infty n M; compactCInfExtDeriv (Fin n → ℂ) M (2 * n) α = 0) :
    letI := isManifold_real_infty n M
    compactDeRhamTraceTop n M (compactCInfDeRhamClass α hα) = compactManifoldIntegral n M α := rfl

/-- **Extension-by-Zero Invariance of `compactManifoldIntegral`**:
for ANY open subset `U : Opens M` of a Hausdorff complex `n`-manifold `M`,
`∫_M j_* α = ∫_U α`! -/
theorem compactManifoldIntegral_extendByZero {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] (U : Opens M)
    (α : letI := isManifold_real_infty n U; CompactCInfForm (Fin n → ℂ) U (2 * n)) :
    letI := isManifold_real_infty n M
    compactManifoldIntegral n M (compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) α) =
      compactManifoldIntegral n U α := by
  let _ := isManifold_real_infty n M
  obtain ⟨K_U, hK_U, hα⟩ := α.prop
  obtain ⟨P⟩ := exists_compactChartPartitionOfUnity n U hK_U
  let αCInf : CInfDifferentialForm n U (2 * n) := (cinfFormEquivReal n U (2 * n)).symm α.val
  have hαK : ∀ (eU : OpenPartialHomeomorph U (Fin n → ℂ)) (heU : eU ∈ atlas (Fin n → ℂ) U)
      (w : Fin n → ℂ), w ∈ eU.target → eU.symm w ∉ K_U → αCInf.inChart eU heU w = 0 :=
    fun eU heU w hw hnot ↦ CompactCInfForm.vanish_inChart hα eU heU hw hnot
  let pieceU (i : Fin P.count) : CompactCInfForm (Fin n → ℂ) U (2 * n) :=
    ⟨cinfFormEquivReal n U (2 * n)
      (compactCInfSmul (P.func i) P.openHood K_U P.isOpen_hood hK_U P.subset_hood
        (P.contDiffOn_chart i) αCInf hαK), by
      obtain ⟨L, hL_comp, _, hL_supp⟩ := P.supp_compact i
      refine ⟨K_U ∩ L, hK_U.inter_right hL_comp.isClosed, fun x hx eU heU hxeU ↦ ?_⟩
      change (compactCInfSmul (P.func i) P.openHood K_U P.isOpen_hood hK_U P.subset_hood
        (P.contDiffOn_chart i) αCInf hαK).inChart eU heU (eU x) = 0
      rw [compactCInfSmul_inChart_of_mem (eU.map_source hxeU), eU.left_inv hxeU]
      by_cases hxK : x ∈ K_U
      · have hxL : x ∉ L := fun h ↦ hx ⟨hxK, h⟩
        have h0 : P.func i x = 0 := by by_contra hne; exact hxL (hL_supp hne)
        rw [h0, Complex.ofReal_zero, zero_smul]
      · rw [show αCInf.inChart eU heU (eU x) = 0 from hα x hxK eU heU hxeU, smul_zero]⟩
  have hsum_eval_gen : ∀ {ι : Type} (s : Finset ι)
      (f : ι → CompactCInfForm (Fin n → ℂ) U (2 * n))
      (eU : OpenPartialHomeomorph U (Fin n → ℂ)) (heU : eU ∈ atlas (Fin n → ℂ) U)
      (w : Fin n → ℂ),
      (∑ i ∈ s, f i).val.inChart eU heU w = ∑ i ∈ s, (f i).val.inChart eU heU w := by
    intro ι s f eU heU w
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, RealCInfForm.inChart_add,
        ih]
  have hα_sum : α = ∑ i : Fin P.count, pieceU i := by
    apply Subtype.ext; apply RealCInfForm.ext; intro eU heU w
    rw [hsum_eval_gen]
    by_cases hw : w ∈ eU.target
    · simp_rw [pieceU]
      change α.val.inChart eU heU w = ∑ i : Fin P.count,
        (compactCInfSmul (P.func i) P.openHood K_U P.isOpen_hood hK_U P.subset_hood
          (P.contDiffOn_chart i) αCInf hαK).inChart eU heU w
      simp_rw [compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : eU.symm w ∈ K_U
      · rw [P.sum_eq_one (eU.symm w) (P.subset_hood hmem), Complex.ofReal_one, one_smul]; rfl
      · rw [hαK eU heU w hw hmem, smul_zero]; exact hαK eU heU w hw hmem
    · rw [α.val.zero_outside eU heU w hw]
      symm; exact Finset.sum_eq_zero fun i _ ↦ (pieceU i).val.zero_outside eU heU w hw
  -- Single-chart invariance using `eU = (chartAt x₀.val).subtypeRestr ⟨x₀⟩`:
  have hsingle : ∀ (x₀ : U) (S : Set U) (hS_comp : IsCompact S)
      (hS_sub : (Subtype.val : U → M) '' S ⊆ (chartAt (Fin n → ℂ) x₀.val).source)
      (β : CompactCInfForm (Fin n → ℂ) U (2 * n))
      (hβ : ∀ x ∉ S, ∀ (eU : OpenPartialHomeomorph U (Fin n → ℂ)) (heU : eU ∈ atlas (Fin n → ℂ) U),
        x ∈ eU.source → β.val.inChart eU heU (eU x) = 0),
      compactManifoldIntegral n M (compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) β) =
        compactManifoldIntegral n U β := by
    intro x₀ S hS_comp hS_sub β hβ
    let eM := chartAt (Fin n → ℂ) x₀.val
    have heM : eM ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    let eU : OpenPartialHomeomorph U (Fin n → ℂ) := eM.subtypeRestr ⟨x₀⟩
    have heU : eU ∈ atlas (Fin n → ℂ) U := chart_mem_atlas _ x₀
    have hS_subU : S ⊆ eU.source := fun x hx ↦ by
      rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hS_sub ⟨x, hx, rfl⟩
    have hβ_chart : ∀ eU' heU' w, w ∈ eU'.target → eU'.symm w ∉ S →
        β.val.inChart eU' heU' w = 0 :=
      fun eU' heU' w hw hnot ↦ CompactCInfForm.vanish_inChart hβ eU' heU' hw hnot
    have hext_chart : ∀ eM' heM' w, w ∈ eM'.target → eM'.symm w ∉ Subtype.val '' S →
        (compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) β).val.inChart eM' heM' w = 0 :=
      fun eM' heM' w hw hnot ↦
        compactCInfExtendByZeroForm_vanish_of_notMem_image U β hβ heM' hw hnot
    rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset heM _
        (hS_comp.image continuous_subtypeVal) hS_sub hext_chart,
      compactManifoldIntegral_eq_chartIntegral_of_support_subset heU _ hS_comp hS_subU hβ_chart]
    dsimp only [chartIntegral]
    have hsub_tgt : eU.target ⊆ eM.target := fun w hw ↦ by
      have hsrc : eU.symm w ∈ eU.source := eU.map_target hw
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hsrc
      have heq : eM (eU.symm w).val = w := eU.right_inv hw
      rw [← heq]; exact eM.map_source hsrc
    have hzero_diff : ∀ w ∈ eM.target \ eU.target,
        ((cinfFormEquivReal n M (2 * n)).symm
          (compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) β).val).inChart eM heM w
          (stdRealBasis n) = 0 := by
      intro w ⟨hwM, hwNotU⟩
      have hnotU : eM.symm w ∉ U := by
        intro hU
        apply hwNotU
        have hx : (⟨eM.symm w, hU⟩ : U) ∈ eU.source := by
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact eM.map_target hwM
        simpa [eU, eM.right_inv hwM] using eU.map_source hx
      change (compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) β).val.inChart eM heM w
        (stdRealBasis n) = 0
      rw [compactCInfExtendByZeroForm_inChart_of_notMem U β heM hnotU]; rfl
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero eM.open_target.nullMeasurableSet hsub_tgt
      (Filter.Eventually.of_forall hzero_diff)]
    refine setIntegral_congr_fun eU.open_target.measurableSet fun w hw ↦ ?_
    have hpb := realCInfPullbackForm_compactCInfExtendByZeroForm (E := Fin n → ℂ) U β
    have hpb_pt := congrArg (fun η ↦ η.inChart eU heU w) hpb
    have hx_src : (eU.symm w).val ∈ eM.source := by
      have h := eU.map_target hw; rwa [OpenPartialHomeomorph.subtypeRestr_source] at h
    rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM hw hx_src] at hpb_pt
    have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin n → ℂ) U).toFun ∘ eU.symm)
        =ᶠ[𝓝 w] id := by
      filter_upwards [eU.open_target.mem_nhds hw] with z hz; exact eU.right_inv hz
    have hpt : eM (eU.symm w).val = w := eU.right_inv hw
    rw [hev_id.fderiv_eq, fderiv_id] at hpb_pt
    change ((compactCInfExtendByZeroForm (Fin n → ℂ) U (2 * n) β).val.inChart eM heM
        (eM (eU.symm w).val)).compContinuousLinearMap (ContinuousLinearMap.id ℝ (Fin n → ℂ)) = _
      at hpb_pt
    rw [hpt] at hpb_pt
    exact congrArg (fun f ↦ f (stdRealBasis n)) hpb_pt
  conv_lhs => rw [hα_sum, map_sum, map_sum]
  conv_rhs => rw [hα_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨L_i, hL_comp, _, hL_supp⟩ := P.supp_compact i
  let Ki : Set U := K_U ∩ L_i
  have hKi : IsCompact Ki := hK_U.inter_right hL_comp.isClosed
  have hpiece_suppU : ∀ (eU : OpenPartialHomeomorph U (Fin n → ℂ)) (heU : eU ∈ atlas (Fin n → ℂ) U)
      (w : Fin n → ℂ), w ∈ eU.target → eU.symm w ∉ Ki →
      ((cinfFormEquivReal n U (2 * n)).symm (pieceU i).val).inChart eU heU w = 0 := by
    intro eU heU w hw hnotKi
    change (compactCInfSmul (P.func i) P.openHood K_U P.isOpen_hood hK_U P.subset_hood
      (P.contDiffOn_chart i) αCInf hαK).inChart eU heU w = 0
    rw [compactCInfSmul_inChart_of_mem hw]
    by_cases hwk : eU.symm w ∈ K_U
    · have hwL : eU.symm w ∉ L_i := fun h ↦ hnotKi ⟨hwk, h⟩
      have h0 : P.func i (eU.symm w) = 0 := by by_contra hne; exact hwL (hL_supp hne)
      rw [h0, Complex.ofReal_zero, zero_smul]
    · rw [hαK eU heU w hw hwk, smul_zero]
  have hchart_cov : ∀ x : U,
      ∃ (g : U → ℝ) (L : Set U) (V : Set U),
        IsCompact L ∧ (Subtype.val : U → M) '' L ⊆ (chartAt (Fin n → ℂ) x.val).source ∧
        Function.support g ⊆ L ∧ (∀ y, 0 ≤ g y) ∧
        (∀ eU ∈ atlas (Fin n → ℂ) U, ContDiffOn ℝ ∞ (g ∘ eU.symm) eU.target) ∧
        IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, 0 < g y := by
    classical
    intro x
    let eU := chartAt (Fin n → ℂ) x
    have heU : eU ∈ atlas (Fin n → ℂ) U := chart_mem_atlas _ _
    have hx_src : x ∈ eU.source := mem_chart_source _ _
    let x₀ : EuclideanSpace ℝ (Fin (2 * n)) := (eucCoordEquiv n).symm (eU x)
    have hopen_pre : IsOpen ((eucCoordEquiv n) ⁻¹' eU.target) :=
      eU.open_target.preimage (eucCoordEquiv n).continuous
    have hx₀_mem : x₀ ∈ (eucCoordEquiv n) ⁻¹' eU.target := by
      change (eucCoordEquiv n) ((eucCoordEquiv n).symm (eU x)) ∈ eU.target
      rw [(eucCoordEquiv n).apply_symm_apply]; exact eU.map_source hx_src
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre x₀ hx₀_mem
    let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let g : U → ℝ := fun y ↦ if y ∈ eU.source then χ ((eucCoordEquiv n).symm (eU y)) else 0
    let L : Set U := eU.symm '' ((eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2))
    have hcb_sub : (eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2) ⊆ eU.target := by
      rintro _ ⟨z, hz, rfl⟩
      apply hr_sub; rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz; linarith
    have hL_comp : IsCompact L :=
      ((isCompact_closedBall x₀ (r / 2)).image (eucCoordEquiv n).continuous).image_of_continuousOn
        (eU.continuousOn_symm.mono hcb_sub)
    have hL_subU : L ⊆ eU.source := by rintro _ ⟨w, hw, rfl⟩; exact eU.map_target (hcb_sub hw)
    have hL_subM : (Subtype.val : U → M) '' L ⊆ (chartAt (Fin n → ℂ) x.val).source := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hL_subU hy
      rwa [show eU = (chartAt (Fin n → ℂ) x.val).subtypeRestr ⟨x⟩ from rfl,
        OpenPartialHomeomorph.subtypeRestr_source] at hy'
    have hsupp_g : Function.support g ⊆ L := by
      intro y hy; rw [Function.mem_support] at hy
      by_cases hys : y ∈ eU.source
      · dsimp only [g] at hy; simp only [hys, ↓reduceIte] at hy
        have hdist : dist ((eucCoordEquiv n).symm (eU y)) x₀ ≤ r / 2 := by
          by_contra hlt; push Not at hlt; exact hy (χ.zero_of_le_dist (le_of_lt hlt))
        exact ⟨eU y, ⟨(eucCoordEquiv n).symm (eU y), Metric.mem_closedBall.mpr hdist,
          (eucCoordEquiv n).apply_symm_apply _⟩, eU.left_inv hys⟩
      · dsimp only [g] at hy; simp [hys] at hy
    have hnonneg : ∀ y, 0 ≤ g y := fun y ↦ by dsimp only [g]; split_ifs; exacts [χ.nonneg, le_rfl]
    have hcd : ∀ e' ∈ atlas (Fin n → ℂ) U, ContDiffOn ℝ ∞ (g ∘ e'.symm) e'.target := by
      intro e' he' w hw
      by_cases hmem : w ∈ (e'.symm.trans eU).source
      · have htr : ContDiffOn ℝ ∞ (e'.symm.trans eU) (e'.symm.trans eU).source :=
          (chartTransition_contDiffOn_real he' heU).of_le (by simp)
        have hcd_loc := χ.contDiff.comp_contDiffOn
          ((eucCoordEquiv n).symm.contDiff.comp_contDiffOn htr)
        have hev : (g ∘ e'.symm) =ᶠ[𝓝 w]
            fun z ↦ χ ((eucCoordEquiv n).symm ((e'.symm.trans eU) z)) := by
          filter_upwards [(e'.symm.trans eU).open_source.mem_nhds hmem] with z hz
          have hzs : e'.symm z ∈ eU.source := hz.2
          change (if e'.symm z ∈ eU.source then _ else 0) = _
          simp only [hzs, ↓reduceIte]; rfl
        exact ((hcd_loc.contDiffAt ((e'.symm.trans eU).open_source.mem_nhds
          hmem)).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hnotL : e'.symm w ∉ L := fun hL ↦ hmem ⟨hw, hL_subU hL⟩
        have hopen_c : IsOpen (e'.target ∩ e'.symm ⁻¹' Lᶜ) :=
          e'.isOpen_inter_preimage_symm hL_comp.isClosed.isOpen_compl
        have hev : (g ∘ e'.symm) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hopen_c.mem_nhds ⟨hw, hnotL⟩] with z hz
          by_contra hne; exact hz.2 (hsupp_g hne)
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    let V : Set U := eU.source ∩ eU ⁻¹' ((eucCoordEquiv n).symm ⁻¹' Metric.ball x₀ (r / 4))
    have hV_open : IsOpen V :=
      eU.isOpen_inter_preimage (Metric.isOpen_ball.preimage (eucCoordEquiv n).symm.continuous)
    have hxV : x ∈ V := ⟨hx_src, by
      simpa [x₀, Metric.mem_ball] using (by positivity : (0 : ℝ) < r / 4)⟩
    have hpos : ∀ y ∈ V, 0 < g y := fun y hy ↦ by
      dsimp only [g]; simp only [hy.1, ↓reduceIte]
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)]; exact zero_lt_one
    exact ⟨g, L, V, hL_comp, hL_subM, hsupp_g, hnonneg, hcd, hV_open, hxV, hpos⟩
  choose g Lg Vg hLg_comp hLg_subM hsupp_g hnonneg_g hcd_g hVg_open hxVg hpos_g using hchart_cov
  obtain ⟨s, hs⟩ := hKi.elim_finite_subcover Vg hVg_open (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxVg x⟩)
  let eIdx : Fin s.card ≃ { x : U // x ∈ s } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let S : U → ℝ := fun y ↦ ∑ j : Fin s.card, g (eIdx j).val y
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]; intro y
    let e0 := chartAt (Fin n → ℂ) y
    have hS_cd : ContDiffOn ℝ ∞ (S ∘ e0.symm) e0.target := by
      have hsum : (S ∘ e0.symm) = fun w ↦ ∑ j : Fin s.card, (g (eIdx j).val ∘ e0.symm) w := rfl
      rw [hsum]; exact ContDiffOn.sum fun j _ ↦ hcd_g (eIdx j).val e0 (chart_mem_atlas _ _)
    have hcomp : ContinuousAt ((S ∘ e0.symm) ∘ e0) y :=
      (hS_cd.contDiffAt (e0.open_target.mem_nhds
        (e0.map_source (mem_chart_source _ _)))).continuousAt.comp
        (e0.continuousAt (mem_chart_source _ _))
    refine hcomp.congr ?_
    filter_upwards [e0.open_source.mem_nhds (mem_chart_source _ _)] with z hz
    change S (e0.symm (e0 z)) = S z; rw [e0.left_inv hz]
  let WU : Set U := { y | 0 < S y }
  have hWU : IsOpen WU := isOpen_lt continuous_const hS_cont
  have hKiWU : Ki ⊆ WU := fun y hy ↦ by
    have hmem := hs hy; rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx_s, hyV⟩ := hmem
    let j₀ : Fin s.card := eIdx.symm ⟨x, hx_s⟩
    have hj₀ : (eIdx j₀).val = x := congrArg Subtype.val (eIdx.apply_symm_apply ⟨x, hx_s⟩)
    exact Finset.sum_pos' (fun j _ ↦ hnonneg_g (eIdx j).val y)
      ⟨j₀, Finset.mem_univ j₀, by rw [hj₀]; exact hpos_g x y hyV⟩
  let ρU (j : Fin s.card) : U → ℝ := fun y ↦ g (eIdx j).val y / S y
  have hρU_cd : ∀ j eU (_ : eU ∈ atlas (Fin n → ℂ) U),
      ContDiffOn ℝ ∞ (ρU j ∘ eU.symm) (eU.target ∩ eU.symm ⁻¹' WU) := by
    intro j eU heU
    have hnum : ContDiffOn ℝ ∞ (g (eIdx j).val ∘ eU.symm) (eU.target ∩ eU.symm ⁻¹' WU) :=
      (hcd_g (eIdx j).val eU heU).mono Set.inter_subset_left
    have hden : ContDiffOn ℝ ∞ (S ∘ eU.symm) (eU.target ∩ eU.symm ⁻¹' WU) := by
      have hsum : (S ∘ eU.symm) = fun w ↦ ∑ r : Fin s.card, (g (eIdx r).val ∘ eU.symm) w := rfl
      rw [hsum]
      exact (ContDiffOn.sum fun r _ ↦ hcd_g (eIdx r).val eU heU).mono Set.inter_subset_left
    exact hnum.div hden fun _ hw ↦ ne_of_gt hw.2
  let subPiece (j : Fin s.card) : CompactCInfForm (Fin n → ℂ) U (2 * n) :=
    ⟨cinfFormEquivReal n U (2 * n)
      (compactCInfSmul (ρU j) WU Ki hWU hKi hKiWU (hρU_cd j)
        ((cinfFormEquivReal n U (2 * n)).symm (pieceU i).val) hpiece_suppU), by
      refine ⟨Ki ∩ Lg (eIdx j).val, hKi.inter_right (hLg_comp (eIdx j).val).isClosed,
        fun x hx eU heU hxeU ↦ ?_⟩
      change (compactCInfSmul (ρU j) WU Ki hWU hKi hKiWU (hρU_cd j) _ hpiece_suppU).inChart eU heU
        (eU x) = 0
      rw [compactCInfSmul_inChart_of_mem (eU.map_source hxeU), eU.left_inv hxeU]
      by_cases hxK : x ∈ Ki
      · have hxL : x ∉ Lg (eIdx j).val := fun h ↦ hx ⟨hxK, h⟩
        have h0 : g (eIdx j).val x = 0 := by by_contra hne; exact hxL (hsupp_g (eIdx j).val hne)
        have hρ0 : ρU j x = 0 := by simp [ρU, h0]
        rw [hρ0, Complex.ofReal_zero, zero_smul]
      · rw [hpiece_suppU eU heU (eU x) (eU.map_source hxeU) (by rwa [eU.left_inv hxeU]),
          smul_zero]⟩
  have hpiece_sum : pieceU i = ∑ j : Fin s.card, subPiece j := by
    apply Subtype.ext; apply RealCInfForm.ext; intro eU heU w
    rw [hsum_eval_gen]
    by_cases hw : w ∈ eU.target
    · simp_rw [subPiece]
      change (pieceU i).val.inChart eU heU w = ∑ j : Fin s.card,
        (compactCInfSmul (ρU j) WU Ki hWU hKi hKiWU (hρU_cd j) _ hpiece_suppU).inChart eU heU w
      simp_rw [compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : eU.symm w ∈ Ki
      · have hsum1 : ∑ j : Fin s.card, ρU j (eU.symm w) = 1 := by
          dsimp only [ρU]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (hKiWU hmem))
        rw [hsum1, Complex.ofReal_one, one_smul]; rfl
      · rw [hpiece_suppU eU heU w hw hmem, smul_zero]; exact hpiece_suppU eU heU w hw hmem
    · rw [(pieceU i).val.zero_outside eU heU w hw]
      symm; exact Finset.sum_eq_zero fun j _ ↦ (subPiece j).val.zero_outside eU heU w hw
  rw [hpiece_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine hsingle (eIdx j).val (Ki ∩ Lg (eIdx j).val)
    (hKi.inter_right (hLg_comp (eIdx j).val).isClosed)
    ((Set.image_mono Set.inter_subset_right).trans (hLg_subM (eIdx j).val)) (subPiece j) ?_
  intro x hx eU heU hxeU
  change (compactCInfSmul (ρU j) WU Ki hWU hKi hKiWU (hρU_cd j) _ hpiece_suppU).inChart eU heU
    (eU x) = 0
  rw [compactCInfSmul_inChart_of_mem (eU.map_source hxeU), eU.left_inv hxeU]
  by_cases hxK : x ∈ Ki
  · have hxL : x ∉ Lg (eIdx j).val := fun h ↦ hx ⟨hxK, h⟩
    have h0 : g (eIdx j).val x = 0 := by by_contra hne; exact hxL (hsupp_g (eIdx j).val hne)
    have hρ0 : ρU j x = 0 := by simp [ρU, h0]
    rw [hρ0, Complex.ofReal_zero, zero_smul]
  · rw [hpiece_suppU eU heU (eU x) (eU.map_source hxeU) (by rwa [eU.left_inv hxeU]), smul_zero]

/-- **Extension-by-Zero Invariance of `compactDeRhamTraceTop`**:
`compactDeRhamTraceTop n M ∘ compactCInfExtendByZero = compactDeRhamTraceTop n U`! -/
theorem compactDeRhamTraceTop_extendByZero {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] (U : Opens M) :
    letI := isManifold_real_infty n M
    (compactDeRhamTraceTop n M).comp (compactCInfExtendByZero (Fin n → ℂ) U (2 * n)) =
      compactDeRhamTraceTop n U := by
  let _ := isManifold_real_infty n M
  apply LinearMap.ext; intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact compactManifoldIntegral_extendByZero U z.val

/-- When `M` is compact, `compactManifoldIntegral n M` agrees with `manifoldIntegral`! -/
theorem compactManifoldIntegral_eq_manifoldIntegral_of_compact {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : letI := isManifold_real_infty n M; CompactCInfForm (Fin n → ℂ) M (2 * n)) :
    letI := isManifold_real_infty n M
    compactManifoldIntegral n M α =
      manifoldIntegral n M ((cinfFormEquivReal n M (2 * n)).symm α.val) := by
  let _ := isManifold_real_infty n M
  obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity n M
  let P' : CompactChartPartitionOfUnity n M Set.univ :=
    { count := P.count
      chart := P.chart
      chart_mem := P.chart_mem
      openHood := Set.univ
      isOpen_hood := isOpen_univ
      subset_hood := Subset.refl _
      func := P.func
      contDiffOn_chart := fun i e he ↦ (P.contDiffOn_chart i e he).mono Set.inter_subset_left
      nonneg := P.nonneg
      supp_compact := fun i ↦
        ⟨tsupport (P.func i), (isClosed_tsupport _).isCompact, P.tsupport_subset i,
          subset_tsupport _⟩
      sum_eq_one := fun x _ ↦ P.sum_eq_one x }
  rw [compactManifoldIntegral_eq_sum_of_partition isCompact_univ P' α
      (fun _ _ _ _ h ↦ (h (Set.mem_univ _)).elim),
    manifoldIntegral_eq_sum_of_partition P]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1

/-- When `M` is compact, `compactDeRhamTraceTop` agrees with `cinfDeRhamTraceTop`! -/
theorem compactDeRhamTraceTop_eq_cinfDeRhamTraceTop_of_compact (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    letI := isManifold_real_infty n M
    compactDeRhamTraceTop n M =
      (cinfDeRhamTraceTop n M).comp
        ((cinfDeRhamEquivReal n M (2 * n)).symm.toLinearMap.comp
          (compactCInfDeRhamEquivOfCompact (Fin n → ℂ) M (2 * n)).toLinearMap) := by
  let _ := isManifold_real_infty n M
  apply LinearMap.ext; intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact compactManifoldIntegral_eq_manifoldIntegral_of_compact z.val

-- --- Compactly Supported de Rham → Smooth Singular Comparison Map ---

/-- Integration of a compactly supported `C^∞` `k`-form vanishes on every smooth simplex outside
its compact support! -/
lemma realCInfSimplexIntegral_eq_zero_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {k : ℕ}
    (α : RealCInfForm E M k) {C : Set M}
    (hα : ∀ x ∉ C, ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
      x ∈ e.source → α.inChart e he (e x) = 0)
    (σ : (smoothSimplexFamily E M).Simplex k)
    (hσ : (smoothSimplexFamily E M).simplexRange σ ⊆ Cᶜ) :
    realCInfSimplexIntegral E M k σ α = 0 := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := σ.prop
  rw [realCInfSimplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd α]
  have hpb0 : ∀ x ∈ stdEuclideanSimplex k, realPullbackAlongSmoothMap E M k k U g α x = 0 := by
    intro x hx
    have hgx_notC : g x ∉ C := by
      have hmem : g x ∈ (smoothSimplexFamily E M).simplexRange σ :=
        ⟨simplexEmbedToStd k ⟨x, hx⟩, (hagree x hx).symm⟩
      exact hσ hmem
    rw [realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α
      (chart_mem_atlas E (g x)) (hsub hx) (mem_chart_source E (g x))]
    rw [hα (g x) hgx_notC (chartAt E (g x)) (chart_mem_atlas E (g x)) (mem_chart_source E (g x))]
    ext _; rfl
  cases k with
  | zero =>
    dsimp only [euclideanSimplexIntegral]
    rw [hpb0 0 ⟨fun j ↦ j.elim0, by simp⟩]; rfl
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hpb0 x hx]; rfl

/-- Cochain map `Ω^*_{c,C^∞}(M) → C^*_{c,sm}(M, ℂ)`. -/
def compactDeRhamToSmoothCochainHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] :
    SimpleCochainHom (compactCInfDeRhamComplex E M)
      ((smoothSimplexFamily E M).compactCochainComplex ℂ) where
  f k :=
    { toFun := fun α ↦ ⟨realCInfDeRhamCochainMap E M k α.val, by
        obtain ⟨C, hC, hα⟩ := α.prop
        exact ⟨C, hC, fun σ hσ ↦ realCInfSimplexIntegral_eq_zero_of_disjoint α.val hα σ hσ⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (realCInfDeRhamCochainMap E M k) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (realCInfDeRhamCochainMap E M k) _ _) }
  comm k α := Subtype.ext (realSmoothSingularCoboundary_deRhamCochainMap α.val)

/-- **Canonical Compactly Supported de Rham-to-Smooth-Singular Comparison Map**:
`CompactCInfDeRhamCohomology E M k →ₗ[ℂ] RealSmoothCompactCohomology E M k`. -/
def compactDeRhamToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (k : ℕ) :
    CompactCInfDeRhamCohomology E M k →ₗ[ℂ] RealSmoothCompactCohomology E M k :=
  (compactDeRhamToSmoothCochainHom E M).cohom k

/-- `compactDeRhamToSmoothSingular` commutes strictly with extension-by-zero `j_*`! -/
theorem compactDeRhamToSmoothSingular_extendByZero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (U : Opens M) (k : ℕ) :
    (realSmoothCompactExtendByZero E U k).comp (compactDeRhamToSmoothSingular E U k) =
      (compactDeRhamToSmoothSingular E M k).comp (compactCInfExtendByZero E U k) := by
  apply LinearMap.ext; intro x
  obtain ⟨⟨α, hαd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨C_U, hC_U, hαC⟩ := α.prop
  have hC : IsCompact ((Subtype.val : U → M) '' C_U) := hC_U.image continuous_subtypeVal
  have hCU : (Subtype.val : U → M) '' C_U ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
  have hpre : Subtype.val ⁻¹' ((Subtype.val : U → M) '' C_U)ᶜ = C_Uᶜ := by ext p; simp
  let αM : CompactCInfForm E M k := compactCInfExtendByZeroForm E U k α
  have hαM_supp : ∀ y ∉ (Subtype.val : U → M) '' C_U,
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
        y ∈ e.source → αM.val.inChart e he (e y) = 0 := fun y hy e he hye ↦
    compactCInfExtendByZeroForm_vanish_of_notMem_image U α hαC he (e.map_source hye)
      (by rwa [e.left_inv hye])
  let φM : ((smoothSimplexFamily E M).relativeCochainComplex ℂ
      ((Subtype.val : U → M) '' C_U)ᶜ).obj k :=
    ⟨realCInfDeRhamCochainMap E M k αM.val, fun σ hσ ↦
      realCInfSimplexIntegral_eq_zero_of_disjoint αM.val hαM_supp σ hσ⟩
  have hφM_d : ((smoothSimplexFamily E M).relativeCochainComplex ℂ
      ((Subtype.val : U → M) '' C_U)ᶜ).d k φM = 0 := by
    apply Subtype.ext
    change realSmoothSingularCoboundary E M k (realCInfDeRhamCochainMap E M k αM.val) = 0
    rw [realSmoothSingularCoboundary_deRhamCochainMap]
    have hd0 : realCInfExtDeriv E M k αM.val = 0 := by
      have h := compactCInfExtDeriv_extendByZeroForm U α
      have h0 : compactCInfExtDeriv E U k α = 0 := hαd
      rw [h0, map_zero] at h
      exact congrArg Subtype.val h
    rw [hd0, map_zero]
  let wM : (smoothSimplexFamily E M).RelativeCohomology ℂ ((Subtype.val : U → M) '' C_U)ᶜ k :=
    ((smoothSimplexFamily E M).relativeCochainComplex ℂ _).mkClass φM hφM_d
  let φU : (((smoothSimplexFamily E M).restrictOpens U).relativeCochainComplex ℂ C_Uᶜ).obj k :=
    ⟨fun σ ↦ realCInfDeRhamCochainMap E U k α.val (smoothRestrictOpensEquiv U k σ), fun σ hσ ↦
      realCInfSimplexIntegral_eq_zero_of_disjoint α.val hαC (smoothRestrictOpensEquiv U k σ) hσ⟩
  have hφU_d : (((smoothSimplexFamily E M).restrictOpens U).relativeCochainComplex ℂ C_Uᶜ).d k φU =
      0 := by
    apply Subtype.ext; funext σ
    have h0 := congrFun (realSmoothSingularCoboundary_deRhamCochainMap α.val)
      (smoothRestrictOpensEquiv U (k + 1) σ)
    have hd0 : realCInfExtDeriv E U k α.val = 0 := congrArg Subtype.val hαd
    rw [hd0, map_zero] at h0
    exact h0
  let yU : ((smoothSimplexFamily E M).restrictOpens U).RelativeCohomology ℂ C_Uᶜ k :=
    (((smoothSimplexFamily E M).restrictOpens U).relativeCochainComplex ℂ C_Uᶜ).mkClass φU hφU_d
  have hexc : (smoothSimplexFamily E M).excisionEquiv ℂ U hC.isClosed hCU k wM =
      ((smoothSimplexFamily E M).restrictOpens U).relativeCast ℂ hpre.symm k yU := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    let σU : (RealSmoothSingularSet E U) _⦋k⦌ := smoothRestrictOpensEquiv U k σ
    have hpush : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
        (op ⦋k⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋k⦌) =
        (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) U)).app (op ⦋k⦌) σU :=
      Subtype.ext rfl
    change realCInfSimplexIntegral E M k
        (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋k⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋k⦌) αM.val =
      realCInfSimplexIntegral E U k σU α.val
    dsimp only [αM]
    rw [hpush, ← realCInfSimplexIntegral_pullbackForm]
    exact congrArg (realCInfSimplexIntegral E U k σU)
      (realCInfPullbackForm_compactCInfExtendByZeroForm U α)
  have hLHS_in : (smoothRestrictOpensCompactEquiv E U k).symm
      (compactDeRhamToSmoothSingular E U k (Submodule.Quotient.mk ⟨α, hαd⟩)) =
      ((smoothSimplexFamily E M).restrictOpens U).relativeToCompact ℂ hC_U k yU := rfl
  change (smoothSimplexFamily E M).compactExtendByZero ℂ U k
      ((smoothRestrictOpensCompactEquiv E U k).symm
        (compactDeRhamToSmoothSingular E U k (Submodule.Quotient.mk ⟨α, hαd⟩))) =
    (smoothSimplexFamily E M).relativeToCompact ℂ hC k wM
  rw [hLHS_in, (smoothSimplexFamily E M).compactExtendByZero_relativeToCompact ℂ U hC_U k yU]
  dsimp only [SimplexFamily.compactExtendByZeroOn, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  congr 1
  rw [← hexc, LinearEquiv.symm_apply_apply]

/-- When `M` is compact, `compactDeRhamToSmoothSingular` agrees with
`realCInfDeRhamToSmoothSingular`! -/
theorem compactDeRhamToSmoothSingular_eq_of_compact (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [CompactSpace M] (k : ℕ) :
    (realSmoothCompactCohomologyEquivOfCompact E M k).toLinearMap.comp
        (compactDeRhamToSmoothSingular E M k) =
      (realCInfDeRhamToSmoothSingular E M k).comp
        (compactCInfDeRhamEquivOfCompact E M k).toLinearMap := by
  apply LinearMap.ext; intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

-- === SECTION 5: Compactly Supported Mayer–Vietoris Long Exact Sequences & Five Lemma ===

/-- On a locally compact space covered by two open sets `U ⊔ V = ⊤`, every compact subset `K` can
be covered by `K_U ∪ K_V` with `K_U ⊆ U` and `K_V ⊆ V` compact. -/
theorem isCompact_cover_split {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) {K : Set M} (hK : IsCompact K) :
    ∃ K_U K_V : Set M, IsCompact K_U ∧ IsCompact K_V ∧
      K_U ⊆ (U : Set M) ∧ K_V ⊆ (V : Set M) ∧ K ⊆ K_U ∪ K_V := by
  classical
  have hpt : ∀ x : M, ∃ N : Set M,
      IsCompact N ∧ N ∈ 𝓝 x ∧ (N ⊆ (U : Set M) ∨ N ⊆ (V : Set M)) := by
    intro x
    have hmem : x ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
    rcases hmem with hxU | hxV
    · obtain ⟨N, hN_nhds, hN_sub, hN_comp⟩ :=
        LocallyCompactSpace.local_compact_nhds x (U : Set M) (U.isOpen.mem_nhds hxU)
      exact ⟨N, hN_comp, hN_nhds, Or.inl hN_sub⟩
    · obtain ⟨N, hN_nhds, hN_sub, hN_comp⟩ :=
        LocallyCompactSpace.local_compact_nhds x (V : Set M) (V.isOpen.mem_nhds hxV)
      exact ⟨N, hN_comp, hN_nhds, Or.inr hN_sub⟩
  choose N hN_comp hN_nhds hN_sub using hpt
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ interior (N x))
    (fun _ ↦ isOpen_interior)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hN_nhds x)⟩)
  let sU := s.filter fun x ↦ N x ⊆ (U : Set M)
  let sV := s.filter fun x ↦ ¬(N x ⊆ (U : Set M))
  refine ⟨⋃ x ∈ sU, N x, ⋃ x ∈ sV, N x,
    sU.isCompact_biUnion fun x _ ↦ hN_comp x,
    sV.isCompact_biUnion fun x _ ↦ hN_comp x,
    Set.iUnion₂_subset fun x hx ↦ (Finset.mem_filter.mp hx).2,
    Set.iUnion₂_subset fun x hx ↦ (hN_sub x).resolve_left (Finset.mem_filter.mp hx).2, ?_⟩
  intro y hy
  have hy_cov := hs hy
  rw [Set.mem_iUnion₂] at hy_cov
  obtain ⟨x, hx_s, hy_int⟩ := hy_cov
  have hyN : y ∈ N x := interior_subset hy_int
  by_cases hU : N x ⊆ (U : Set M)
  · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hx_s, hU⟩) hyN)
  · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hx_s, hU⟩) hyN)

-- --- 5A: Compactly Supported C^∞ de Rham Mayer–Vietoris Short Exact Sequence ---

open Classical in
/-- Multiply a `RealCInfForm` by a globally `C^∞` real function `ρ : M → ℝ`. -/
def realCInfSmulFun {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (ρ : M → ℝ) (hρ : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    {k : ℕ} (α : RealCInfForm E M k) : RealCInfForm E M k where
  inChart e he w := if w ∈ e.target then (ρ (e.symm w) : ℂ) • α.inChart e he w else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e he := by
    have hρC : ContDiffOn ℝ ∞ (fun w ↦ (ρ (e.symm w) : ℂ)) e.target :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ e he)
    exact (hρC.smul (α.contDiffOn e he)).congr fun w hw ↦ by simp [hw]
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceIte, hsym]
    ext v
    change (ρ (e₁.symm w) : ℂ) *
        (α.inChart e₂ he₂ ((e₁.symm.trans e₂) w) (fderiv ℝ (e₁.symm.trans e₂) w ∘ v)) =
      (ρ (e₁.symm w) : ℂ) * (α.inChart e₁ he₁ w v)
    rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      α.pullback_compat e₁ he₁ e₂ he₂ w hw]

lemma realCInfSmulFun_inChart_of_mem {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {ρ : M → ℝ} (hρ : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    {k : ℕ} (α : RealCInfForm E M k) (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M)
    {w : E} (hw : w ∈ e.target) :
    (realCInfSmulFun ρ hρ α).inChart e he w = (ρ (e.symm w) : ℂ) • α.inChart e he w := by
  classical
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

/-- Helper: restrict a compactly supported form on `M` whose compact support `C` lies inside an open
set `W : Opens M` to a `CompactCInfForm E W k` whose extension-by-zero recovers the original! -/
def restrictCompactCInfForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (W : Opens M) {k : ℕ}
    (α : RealCInfForm E M k) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ (W : Set M))
    (hα : ∀ x ∉ C, ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
      x ∈ e.source → α.inChart e he (e x) = 0) :
    CompactCInfForm E W k :=
  ⟨realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) W) k α, by
    let C_W : Set W := Subtype.val ⁻¹' C
    have hC_W : IsCompact C_W := isCompact_preimage_opens W hC hCW
    refine ⟨C_W, hC_W, fun y hy eW heW hyeW ↦ ?_⟩
    have hwt : eW y ∈ eW.target := eW.map_source hyeW
    let eM := chartAt E y.val
    have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
    have hsym : eW.symm (eW y) = y := eW.left_inv hyeW
    rw [realCInfPullbackForm_inChart_of_mem _ _ heW heM hwt
      (by rw [hsym]; exact mem_chart_source E y.val)]
    have h0 := hα y.val hy eM heM (mem_chart_source E y.val)
    change (α.inChart eM heM (eM (eW.symm (eW y)).val)).compContinuousLinearMap _ = 0
    rw [hsym, h0]; ext _; rfl⟩

lemma extendByZero_restrictCompactCInfForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] (W : Opens M) {k : ℕ}
    (α : RealCInfForm E M k) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ (W : Set M))
    (hα : ∀ x ∉ C, ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
      x ∈ e.source → α.inChart e he (e x) = 0) :
    (compactCInfExtendByZeroForm E W k
      (restrictCompactCInfForm W α hC hCW hα)).val = α := by
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · by_cases hu : e.symm w ∈ W
    · let y : W := ⟨e.symm w, hu⟩
      let eM := chartAt E y.val
      have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
      let eW := eM.subtypeRestr ⟨y⟩
      have heW : eW ∈ atlas E W := chart_mem_atlas E y
      have hy_src : y ∈ eW.source := mem_chart_source E y
      have hy_tgt : eW y ∈ eW.target := eW.map_source hy_src
      have hsym_y : eW.symm (eW y) = y := eW.left_inv hy_src
      have hpb := realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal (E := E) W)
        α heW heM hy_tgt
        (by change (eW.symm (eW y)).val ∈ eM.source; rw [hsym_y]; exact mem_chart_source E y.val)
      have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := E) W).toFun ∘ eW.symm)
          =ᶠ[𝓝 (eW y)] id := by
        filter_upwards [eW.open_target.mem_nhds hy_tgt] with z hz; exact eW.right_inv hz
      rw [hev_id.fderiv_eq, fderiv_id, hsym_y] at hpb
      have hW_eq : (restrictCompactCInfForm W α hC hCW hα).val.inChart eW heW (eW y) =
          α.inChart eM heM (eM y.val) := by
        ext v; exact congrArg (fun f ↦ f v) hpb
      have hcompat := α.pullback_compat e he eM heM w ⟨hw, mem_chart_source E y.val⟩
      rw [compactCInfExtendByZeroForm_inChart_of_mem W _ he hw hu]
      change ((restrictCompactCInfForm W α hC hCW hα).val.inChart eW heW
          (eW y)).compContinuousLinearMap (fderiv ℝ (eM ∘ e.symm) w) = _
      rw [hW_eq]
      exact hcompat
    · rw [compactCInfExtendByZeroForm_inChart_of_notMem W _ he hu]
      have hnotC : e.symm w ∉ C := fun h ↦ hu (hCW h)
      exact (CompactCInfForm.vanish_inChart hα e he hw hnotC).symm
  · rw [(compactCInfExtendByZeroForm E W k _).val.zero_outside e he w hw, α.zero_outside e he w hw]

/-- **Compactly Supported `C^∞` de Rham Mayer–Vietoris Short Exact Sequence**:
`0 → Ω^*_{c,C^∞}(U ⊓ V) → Ω^*_{c,C^∞}(U) × Ω^*_{c,C^∞}(V) → Ω^*_{c,C^∞}(M) → 0`
for any open cover `U ⊔ V = ⊤` on a Hausdorff σ-compact real `C^∞` manifold `M`. -/
def compactDeRhamMVSES (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {U V : Opens M} (hUV : U ⊔ V = ⊤) :
    SimpleCochainSES (compactCInfDeRhamComplex E (U ⊓ V : Opens M))
      ((compactCInfDeRhamComplex E U).prod (compactCInfDeRhamComplex E V))
      (compactCInfDeRhamComplex E M) where
  i :=
    { f := fun k ↦
        (compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) k).prod
          (compactCInfExtendByZeroLeForm E (inf_le_right : U ⊓ V ≤ V) k)
      comm := fun _ γ ↦ Prod.ext
        (compactCInfExtDeriv_extendByZeroLeForm inf_le_left γ)
        (compactCInfExtDeriv_extendByZeroLeForm inf_le_right γ) }
  p :=
    { f := fun k ↦
        (compactCInfExtendByZeroForm E U k).comp
            (LinearMap.fst ℂ (CompactCInfForm E U k) (CompactCInfForm E V k)) -
          (compactCInfExtendByZeroForm E V k).comp
            (LinearMap.snd ℂ (CompactCInfForm E U k) (CompactCInfForm E V k))
      comm := fun k ⟨α, β⟩ ↦ by
        let α' : CompactCInfForm E U k := α
        let β' : CompactCInfForm E V k := β
        change compactCInfExtDeriv E M k (compactCInfExtendByZeroForm E U k α' -
            compactCInfExtendByZeroForm E V k β') =
          compactCInfExtendByZeroForm E U (k + 1) (compactCInfExtDeriv E U k α') -
            compactCInfExtendByZeroForm E V (k + 1) (compactCInfExtDeriv E V k β')
        rw [map_sub, compactCInfExtDeriv_extendByZeroForm, compactCInfExtDeriv_extendByZeroForm] }
  i_inj := fun k γ₁ γ₂ hEq ↦ by
    let γ₁' : CompactCInfForm E (U ⊓ V : Opens M) k := γ₁
    let γ₂' : CompactCInfForm E (U ⊓ V : Opens M) k := γ₂
    have hL : compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) k γ₁' =
        compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) k γ₂' := congrArg Prod.fst hEq
    apply compactCInfExtendByZeroForm_injective (U ⊓ V) k
    change compactCInfExtendByZeroForm E (U ⊓ V) k γ₁' =
      compactCInfExtendByZeroForm E (U ⊓ V) k γ₂'
    rw [← compactCInfExtendByZeroForm_comp (inf_le_left : U ⊓ V ≤ U),
      ← compactCInfExtendByZeroForm_comp (inf_le_left : U ⊓ V ≤ U), hL]
  p_surj := fun k ξ ↦ by
    obtain ⟨ρU, ρV, hρU_cd, hρV_cd, hρU_supp, hρV_supp, hsum⟩ :=
      exists_two_smooth_partition_of_unity (E := E) hUV
    obtain ⟨C, hC, hξ⟩ := ξ.prop
    let ξU := realCInfSmulFun ρU hρU_cd ξ.val
    let ξV := realCInfSmulFun ρV hρV_cd ξ.val
    let C_U : Set M := C ∩ tsupport ρU
    let C_V : Set M := C ∩ tsupport ρV
    have hCU_comp : IsCompact C_U := hC.inter_right (isClosed_tsupport ρU)
    have hCV_comp : IsCompact C_V := hC.inter_right (isClosed_tsupport ρV)
    have hCU_sub : C_U ⊆ (U : Set M) := Set.inter_subset_right.trans hρU_supp
    have hCV_sub : C_V ⊆ (V : Set M) := Set.inter_subset_right.trans hρV_supp
    have hξU_supp : ∀ x ∉ C_U, ∀ e he, x ∈ e.source → ξU.inChart e he (e x) = 0 := by
      intro x hx e he hxe
      rw [realCInfSmulFun_inChart_of_mem hρU_cd ξ.val e he (e.map_source hxe), e.left_inv hxe]
      by_cases hxC : x ∈ C
      · have hxρ : x ∉ tsupport ρU := fun h ↦ hx ⟨hxC, h⟩
        rw [image_eq_zero_of_notMem_tsupport hxρ, Complex.ofReal_zero, zero_smul]
      · rw [hξ x hxC e he hxe, smul_zero]
    have hξV_supp : ∀ x ∉ C_V, ∀ e he, x ∈ e.source → ξV.inChart e he (e x) = 0 := by
      intro x hx e he hxe
      rw [realCInfSmulFun_inChart_of_mem hρV_cd ξ.val e he (e.map_source hxe), e.left_inv hxe]
      by_cases hxC : x ∈ C
      · have hxρ : x ∉ tsupport ρV := fun h ↦ hx ⟨hxC, h⟩
        rw [image_eq_zero_of_notMem_tsupport hxρ, Complex.ofReal_zero, zero_smul]
      · rw [hξ x hxC e he hxe, smul_zero]
    let α : CompactCInfForm E U k := restrictCompactCInfForm U ξU hCU_comp hCU_sub hξU_supp
    let β : CompactCInfForm E V k := -(restrictCompactCInfForm V ξV hCV_comp hCV_sub hξV_supp)
    refine ⟨(α, β), Subtype.ext (RealCInfForm.ext fun e he w ↦ ?_)⟩
    change (compactCInfExtendByZeroForm E U k α).val.inChart e he w -
        (compactCInfExtendByZeroForm E V k β).val.inChart e he w = ξ.val.inChart e he w
    have hβ_neg : compactCInfExtendByZeroForm E V k β =
        -(compactCInfExtendByZeroForm E V k
          (restrictCompactCInfForm V ξV hCV_comp hCV_sub hξV_supp)) :=
      map_neg _ _
    rw [hβ_neg, Submodule.coe_neg, RealCInfForm.inChart_neg, sub_neg_eq_add,
      extendByZero_restrictCompactCInfForm, extendByZero_restrictCompactCInfForm]
    by_cases hw : w ∈ e.target
    · rw [realCInfSmulFun_inChart_of_mem hρU_cd ξ.val e he hw,
        realCInfSmulFun_inChart_of_mem hρV_cd ξ.val e he hw, ← add_smul, ← Complex.ofReal_add,
        hsum (e.symm w), Complex.ofReal_one, one_smul]
    · rw [ξU.zero_outside e he w hw, ξV.zero_outside e he w hw, add_zero,
        ξ.val.zero_outside e he w hw]
  exact := fun k ⟨α, β⟩ ↦ by
    constructor
    · intro h0
      have hEq : compactCInfExtendByZeroForm E U k α = compactCInfExtendByZeroForm E V k β :=
        sub_eq_zero.mp h0
      obtain ⟨K_U, hK_U, hα⟩ := α.prop
      obtain ⟨K_V, hK_V, hβ⟩ := β.prop
      let K : Set M := ((Subtype.val : U → M) '' K_U) ∩ ((Subtype.val : V → M) '' K_V)
      have hK_comp : IsCompact K :=
        (hK_U.image continuous_subtypeVal).inter_right (hK_V.image continuous_subtypeVal).isClosed
      have hK_sub : K ⊆ ((U ⊓ V : Opens M) : Set M) := by
        rintro _ ⟨⟨x, _, rfl⟩, ⟨y, _, hy⟩⟩; exact ⟨x.prop, hy ▸ y.prop⟩
      have hsupp_M : ∀ x ∉ K, ∀ e he, x ∈ e.source →
          (compactCInfExtendByZeroForm E U k α).val.inChart e he (e x) = 0 := by
        intro x hx e he hxe
        by_cases hxU : x ∈ (Subtype.val : U → M) '' K_U
        · have hxV : x ∉ (Subtype.val : V → M) '' K_V := fun h ↦ hx ⟨hxU, h⟩
          rw [hEq]
          exact compactCInfExtendByZeroForm_vanish_of_notMem_image V β hβ he (e.map_source hxe)
            (by rwa [e.left_inv hxe])
        · exact compactCInfExtendByZeroForm_vanish_of_notMem_image U α hα he (e.map_source hxe)
            (by rwa [e.left_inv hxe])
      let γ : CompactCInfForm E (U ⊓ V : Opens M) k :=
        restrictCompactCInfForm (U ⊓ V) (compactCInfExtendByZeroForm E U k α).val
          hK_comp hK_sub hsupp_M
      have hγM : compactCInfExtendByZeroForm E (U ⊓ V) k γ =
          compactCInfExtendByZeroForm E U k α :=
        Subtype.ext (extendByZero_restrictCompactCInfForm (U ⊓ V) _ hK_comp hK_sub hsupp_M)
      refine ⟨γ, Prod.ext ?_ ?_⟩
      · apply compactCInfExtendByZeroForm_injective U k
        change compactCInfExtendByZeroForm E U k
            (compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) k γ) =
          compactCInfExtendByZeroForm E U k α
        rw [compactCInfExtendByZeroForm_comp, hγM]
      · apply compactCInfExtendByZeroForm_injective V k
        change compactCInfExtendByZeroForm E V k
            (compactCInfExtendByZeroLeForm E (inf_le_right : U ⊓ V ≤ V) k γ) =
          compactCInfExtendByZeroForm E V k β
        rw [compactCInfExtendByZeroForm_comp, hγM, hEq]
    · rintro ⟨γ, hγ⟩
      let γ' : CompactCInfForm E (U ⊓ V : Opens M) k := γ
      have h1 : compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) k γ' = α :=
        congrArg Prod.fst hγ
      have h2 : compactCInfExtendByZeroLeForm E (inf_le_right : U ⊓ V ≤ V) k γ' = β :=
        congrArg Prod.snd hγ
      change compactCInfExtendByZeroForm E U k α - compactCInfExtendByZeroForm E V k β = 0
      rw [← h1, ← h2, compactCInfExtendByZeroForm_comp, compactCInfExtendByZeroForm_comp, sub_self]

-- --- 5B: Tekil & Pürüzsüz-Tekil Kompakt Destekli Mayer–Vietoris Uzun Tam Dizisi ---

namespace SimplexFamily

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M) (K : Type*) [Field K]

/-- Cochains vanishing on every `(A, B)`-small simplex (i.e. simplices in `A` AND simplices in `B`).
-/
def SmallUnionRelativeCochains (A B : Opens M) (k : ℕ) : Submodule K (F.Cochain K k) where
  carrier := { φ | ∀ σ : F.Simplex k,
    F.simplexRange σ ⊆ (A : Set M) ∨ F.simplexRange σ ⊆ (B : Set M) → φ σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' {φ ψ} hφ hψ σ hσ := by
    change φ σ + ψ σ = 0
    rw [hφ σ hσ, hψ σ hσ, add_zero]
  smul_mem' c {φ} hφ σ hσ := by
    change c * φ σ = 0
    rw [hφ σ hσ, mul_zero]

/-- Cochain complex `C^*(M, Small(A, B); K)`. -/
def smallUnionRelativeComplex (A B : Opens M) : SimpleCochainComplex K where
  obj k := F.SmallUnionRelativeCochains K A B k
  d k :=
    { toFun := fun φ ↦ ⟨F.coboundary K k φ.val, fun σ hσ ↦ by
        change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.face i σ) = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hfi : F.simplexRange (F.face i σ) ⊆ (A : Set M) ∨
            F.simplexRange (F.face i σ) ⊆ (B : Set M) :=
          hσ.imp (fun h ↦ (F.simplexRange_face_subset i σ).trans h)
            (fun h ↦ (F.simplexRange_face_subset i σ).trans h)
        rw [φ.prop (F.face i σ) hfi, mul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (F.coboundary K k) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (F.coboundary K k) _ _) }
  d_comp_d k φ := Subtype.ext (F.coboundary_sq K k φ.val)

/-- Inclusion cochain map `C^*(M, A ∪ B; K) → C^*(M, Small(A, B); K)`. -/
def relUnionToSmallHom (A B : Opens M) :
    SimpleCochainHom (F.relativeCochainComplex K ((A ⊔ B : Opens M) : Set M))
      (F.smallUnionRelativeComplex K A B) where
  f _ :=
    { toFun := fun φ ↦ ⟨φ.val, fun σ hσ ↦
        φ.prop σ (hσ.elim (fun h ↦ h.trans Set.subset_union_left)
          (fun h ↦ h.trans Set.subset_union_right))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm _ _ := rfl

/-- **Small-Union Relative Cohomology Isomorphism**:
for ANY two open sets `A, B : Opens M`, the inclusion
`H^k(M, A ∪ B; K) →ₗ[K] H^k(M, Small(A, B); K)` is bijective in ALL degrees! -/
theorem relUnionToSmall_bijective (A B : Opens M) (k : ℕ) :
    Function.Bijective ((F.relUnionToSmallHom K A B).cohom k) := by
  let W : Opens M := A ⊔ B
  let A' : Opens W := ⟨Subtype.val ⁻¹' (A : Set M), A.isOpen.preimage continuous_subtypeVal⟩
  let B' : Opens W := ⟨Subtype.val ⁻¹' (B : Set M), B.isOpen.preimage continuous_subtypeVal⟩
  have hA'B' : A' ⊔ B' = ⊤ := by
    ext ⟨x, hx⟩
    change x ∈ (A : Set M) ∨ x ∈ (B : Set M) ↔ True
    exact iff_true_intro hx
  -- Build SES `0 → C^*(M, Small(A, B)) → C^*(M) → C^*_{small(A', B')}(W) → 0`:
  let pSmall : SimpleCochainHom (F.cochainComplex K)
      ((F.restrictOpens W).smallCochainComplex K A' B') :=
    { f := fun m ↦
        { toFun := fun φ σ ↦
            φ ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋m⦌) σ.val.val, σ.val.prop⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  let sesSmall : SimpleCochainSES (F.smallUnionRelativeComplex K A B) (F.cochainComplex K)
      ((F.restrictOpens W).smallCochainComplex K A' B') :=
    { i := { f := fun m ↦ (F.SmallUnionRelativeCochains K A B m).subtype, comm := fun _ _ ↦ rfl }
      p := pSmall
      i_inj := fun _ ↦ Subtype.val_injective
      p_surj := fun m ψ ↦ by
        open Classical in
        refine ⟨fun σ ↦
          if hW : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ.val) z ∈ W then
            let τ : (F.restrictOpens W).Simplex m :=
              ⟨liftSimplexToOpens σ.val hW, by
                change F.isMem m _; rw [pushforward_liftSimplexToOpens]; exact σ.prop⟩
            if hsm : IsSmallSimplex A' B' τ.val then ψ ⟨τ, hsm⟩ else 0
          else 0, funext fun σ ↦ ?_⟩
        have hW : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌)
            ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋m⦌) σ.val.val)) z ∈ W := fun z ↦
          ((TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌) σ.val.val) z).prop
        change (if h : _ then _ else 0) = ψ σ
        rw [dite_eq_left_of_eq_true (eq_true hW)]
        have hlift : (⟨liftSimplexToOpens _ hW, by
            change F.isMem m _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩ :
            (F.restrictOpens W).Simplex m) = σ.val :=
          Subtype.ext (liftSimplexToOpens_pushforward σ.val.val hW)
        have hsm : IsSmallSimplex A' B' (liftSimplexToOpens _ hW) := by
          rw [liftSimplexToOpens_pushforward]; exact σ.prop
        rw [dite_eq_left_of_eq_true (eq_true hsm)]
        exact congrArg ψ (Subtype.ext hlift)
      exact := fun m φ ↦ by
        constructor
        · intro h0
          refine ⟨⟨φ, fun σ hσ ↦ ?_⟩, rfl⟩
          have hW : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ.val) z ∈ W := fun z ↦
            hσ.elim (fun hA ↦ Or.inl (hA ⟨z, rfl⟩)) (fun hB ↦ Or.inr (hB ⟨z, rfl⟩))
          let τ : (F.restrictOpens W).Simplex m :=
            ⟨liftSimplexToOpens σ.val hW, by
              change F.isMem m _; rw [pushforward_liftSimplexToOpens]; exact σ.prop⟩
          have hsm : IsSmallSimplex A' B' τ.val := by
            rcases hσ with hA | hB
            · refine Or.inl fun z ↦ ?_
              change ((TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)
                (liftSimplexToOpens σ.val hW)) z).val ∈ (A : Set M)
              dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hA ⟨z, rfl⟩
            · refine Or.inr fun z ↦ ?_
              change ((TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)
                (liftSimplexToOpens σ.val hW)) z).val ∈ (B : Set M)
              dsimp only [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; exact hB ⟨z, rfl⟩
          have h := congrFun h0 ⟨τ, hsm⟩
          have hEq : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋m⦌) τ.val, τ.prop⟩ : F.Simplex m) = σ :=
            Subtype.ext (pushforward_liftSimplexToOpens σ.val hW)
          have hval : pSmall.f m φ ⟨τ, hsm⟩ = φ σ := congrArg φ hEq
          rw [← hval]; exact h
        · rintro ⟨ψ, rfl⟩
          funext σ
          refine ψ.prop _ ?_
          rcases σ.prop with hA' | hB'
          · exact Or.inl ((F.mem_simplexRange_iff _).mpr hA')
          · exact Or.inr ((F.mem_simplexRange_iff _).mpr hB') }
  -- Compare `F.relativePairSES K (W : Set M)` with `sesSmall`:
  let γHom : SimpleCochainHom (F.subsetCochainComplex K (W : Set M))
      ((F.restrictOpens W).smallCochainComplex K A' B') :=
    { f := fun m ↦
        ((F.restrictOpens W).smallRestrict K A' B' m).comp
          ((F.subsetToOpensCochainHom K W).f m)
      comm := fun m φ ↦ by
        exact congrArg ((F.restrictOpens W).smallRestrict K A' B' (m + 1))
          ((F.subsetToOpensCochainHom K W).comm m φ) }
  let mor : SimpleCochainSESMorphism (F.relativePairSES K (W : Set M)) sesSmall :=
    { α := F.relUnionToSmallHom K A B
      β := { f := fun _ ↦ LinearMap.id, comm := fun _ _ ↦ rfl }
      γ := γHom
      comm_i := fun _ _ ↦ rfl
      comm_p := fun m φ ↦ funext fun σ ↦ by
        change φ _ = φ ((F.subsetOpensSimplexEquiv W m).symm σ.val).val
        rfl }
  refine mor.bijective_of_sides (fun m ↦ ?_) (fun m ↦ ?_) k
  · have hid : mor.β.cohom m = LinearMap.id := by
      apply LinearMap.ext; intro x; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    rw [hid]; exact Function.bijective_id
  · have hfac : mor.γ.cohom m =
        ((F.restrictOpens W).smallRestrictCohom K A' B' m).comp
          (F.subsetOpensCohomEquiv K W m).toLinearMap := by
      apply LinearMap.ext; intro x; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    rw [hfac]
    exact ((F.restrictOpens W).smallRestrictCohom_bijective K hA'B' m).comp
      (F.subsetOpensCohomEquiv K W m).bijective

/-- Linear equivalence `H^k(M, A ∪ B; K) ≃ₗ[K] H^k(M, Small(A, B); K)`. -/
def relUnionToSmallEquiv (A B : Opens M) (k : ℕ) :
    F.RelativeCohomology K ((A ⊔ B : Opens M) : Set M) k ≃ₗ[K]
      (F.smallUnionRelativeComplex K A B).H k :=
  LinearEquiv.ofBijective ((F.relUnionToSmallHom K A B).cohom k)
    (F.relUnionToSmall_bijective K A B k)

/-- **Relative Mayer–Vietoris Short Exact Sequence**:
`0 → C^*(M, Small(A, B); K) → C^*(M, A; K) × C^*(M, B; K) → C^*(M, A ∩ B; K) → 0`. -/
def relativeMVSES (A B : Opens M) :
    SimpleCochainSES (F.smallUnionRelativeComplex K A B)
      ((F.relativeCochainComplex K (A : Set M)).prod (F.relativeCochainComplex K (B : Set M)))
      (F.relativeCochainComplex K ((A ⊓ B : Opens M) : Set M)) where
  i :=
    { f := fun _ ↦
        { toFun := fun φ ↦
            (⟨φ.val, fun σ hσ ↦ φ.prop σ (Or.inl hσ)⟩,
             ⟨φ.val, fun σ hσ ↦ φ.prop σ (Or.inr hσ)⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  p :=
    { f := fun _ ↦
        { toFun := fun ⟨φ, ψ⟩ ↦
            ⟨φ.val - ψ.val, fun σ hσ ↦ by
              change φ.val σ - ψ.val σ = 0
              rw [φ.prop σ (hσ.trans Set.inter_subset_left),
                ψ.prop σ (hσ.trans Set.inter_subset_right), sub_self]⟩
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Subtype.ext (funext fun σ ↦ by
            change (a₁.val σ + a₂.val σ) - (b₁.val σ + b₂.val σ) =
              (a₁.val σ - b₁.val σ) + (a₂.val σ - b₂.val σ); ring)
          map_smul' := fun c ⟨a, b⟩ ↦ Subtype.ext (funext fun σ ↦ by
            change c * a.val σ - c * b.val σ = c * (a.val σ - b.val σ); ring) }
      comm := fun k ⟨φ, ψ⟩ ↦ Subtype.ext (funext fun σ ↦ by
        change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * (φ.val (F.face i σ) - ψ.val (F.face i σ)) =
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ.val (F.face i σ)) -
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * ψ.val (F.face i σ))
        simp_rw [mul_sub, Finset.sum_sub_distrib]) }
  i_inj := fun _ φ₁ φ₂ hEq ↦ Subtype.ext (congrArg (fun p ↦ p.1.val) hEq)
  p_surj := fun k η ↦ by
    open Classical in
    let φ : F.RelativeCochains K (A : Set M) k :=
      ⟨fun σ ↦ if F.simplexRange σ ⊆ (A : Set M) then 0 else η.val σ,
       fun σ hσ ↦ by simp [hσ]⟩
    let ψ : F.RelativeCochains K (B : Set M) k :=
      ⟨fun σ ↦ if F.simplexRange σ ⊆ (A : Set M) then -η.val σ else 0,
       fun σ hσ ↦ by
         by_cases hA : F.simplexRange σ ⊆ (A : Set M)
         · simp only [hA, ↓reduceIte]
           rw [η.prop σ (Set.subset_inter hA hσ), neg_zero]
         · simp only [hA, ↓reduceIte]⟩
    refine ⟨(φ, ψ), Subtype.ext (funext fun σ ↦ ?_)⟩
    change φ.val σ - ψ.val σ = η.val σ
    dsimp only [φ, ψ]
    by_cases hA : F.simplexRange σ ⊆ (A : Set M)
    · simp [hA]
    · simp [hA]
  exact := fun k ⟨φ, ψ⟩ ↦ by
    constructor
    · intro h0
      have hEq : φ.val = ψ.val := sub_eq_zero.mp (congrArg Subtype.val h0)
      refine ⟨⟨φ.val, fun σ hσ ↦ hσ.elim (φ.prop σ) (fun hB ↦ hEq ▸ ψ.prop σ hB)⟩,
        Prod.ext rfl (Subtype.ext hEq)⟩
    · rintro ⟨γ, hγ⟩
      have h1 : γ.val = φ.val := congrArg (fun p ↦ p.1.val) hγ
      have h2 : γ.val = ψ.val := congrArg (fun p ↦ p.2.val) hγ
      apply Subtype.ext
      change φ.val - ψ.val = 0
      rw [← h1, ← h2, sub_self]

/-- Helper: monotonicity SES morphism `relativeMVSES A₁ B₁ → relativeMVSES A₂ B₂` when
`A₂ ≤ A₁` and `B₂ ≤ B₁`. -/
def relativeMVSESMono {A₁ B₁ A₂ B₂ : Opens M} (hA : A₂ ≤ A₁) (hB : B₂ ≤ B₁) :
    SimpleCochainSESMorphism (F.relativeMVSES K A₁ B₁) (F.relativeMVSES K A₂ B₂) where
  α :=
    { f := fun _ ↦
        { toFun := fun φ ↦ ⟨φ.val, fun σ hσ ↦
            φ.prop σ (hσ.imp (fun h ↦ h.trans hA) (fun h ↦ h.trans hB))⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  β :=
    { f := fun m ↦ LinearMap.prodMap ((F.relativeMonoHom K hA).f m) ((F.relativeMonoHom K hB).f m)
      comm := fun _ _ ↦ rfl }
  γ := F.relativeMonoHom K (Set.inter_subset_inter hA hB)
  comm_i _ _ := rfl
  comm_p _ _ := rfl

/-- Compactly supported Mayer–Vietoris map
`i_c : H^k_c(U ⊓ V; K) →ₗ[K] H^k_c(U; K) × H^k_c(V; K)`. -/
def compactMV_i [T2Space M] (U V : Opens M) (k : ℕ) :
    (F.restrictOpens (U ⊓ V)).CompactCohomology K k →ₗ[K]
      (F.restrictOpens U).CompactCohomology K k × (F.restrictOpens V).CompactCohomology K k :=
  (F.compactExtendByZeroLe K (inf_le_left : U ⊓ V ≤ U) k).prod
    (F.compactExtendByZeroLe K (inf_le_right : U ⊓ V ≤ V) k)

/-- Compactly supported Mayer–Vietoris map
`p_c : H^k_c(U; K) × H^k_c(V; K) →ₗ[K] H^k_c(M; K)`. -/
def compactMV_p [T2Space M] (U V : Opens M) (k : ℕ) :
    (F.restrictOpens U).CompactCohomology K k × (F.restrictOpens V).CompactCohomology K k →ₗ[K]
      F.CompactCohomology K k where
  toFun p := F.compactExtendByZero K U k p.1 - F.compactExtendByZero K V k p.2
  map_add' p q := by
    change F.compactExtendByZero K U k (p.1 + q.1) - F.compactExtendByZero K V k (p.2 + q.2) = _
    rw [map_add, map_add]; abel
  map_smul' c p := by
    change F.compactExtendByZero K U k (c • p.1) - F.compactExtendByZero K V k (c • p.2) = _
    rw [map_smul, map_smul, RingHom.id_apply, smul_sub]

/-- Helper: connecting homomorphism `δ` on a specific compact cover pair `(K_U, K_V)` with
`K_U ⊆ U` and `K_V ⊆ V` compact. -/
def compactMV_δOn [T2Space M] (U V : Opens M) {K_U K_V : Set M}
    (hK_U : IsCompact K_U) (hK_V : IsCompact K_V)
    (hKU_sub : K_U ⊆ (U : Set M)) (hKV_sub : K_V ⊆ (V : Set M)) (k : ℕ) :
    F.RelativeCohomology K (K_U ∪ K_V)ᶜ k →ₗ[K]
      (F.restrictOpens (U ⊓ V)).CompactCohomology K (k + 1) :=
  let A : Opens M := ⟨K_Uᶜ, hK_U.isClosed.isOpen_compl⟩
  let B : Opens M := ⟨K_Vᶜ, hK_V.isClosed.isOpen_compl⟩
  have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext x; simp [A, B]
  have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext x; simp [A, B]
  have hKUV_comp : IsCompact (K_U ∩ K_V) := hK_U.inter_right hK_V.isClosed
  have hKUV_sub : K_U ∩ K_V ⊆ ((U ⊓ V : Opens M) : Set M) :=
    Set.subset_inter (Set.inter_subset_left.trans hKU_sub) (Set.inter_subset_right.trans hKV_sub)
  let C_UV : Set (U ⊓ V : Opens M) := Subtype.val ⁻¹' (K_U ∩ K_V)
  have hC_UV : IsCompact C_UV := isCompact_preimage_opens (U ⊓ V) hKUV_comp hKUV_sub
  have hpre : Subtype.val ⁻¹' (K_U ∩ K_V)ᶜ = C_UVᶜ := rfl
  ((F.restrictOpens (U ⊓ V)).relativeToCompact K hC_UV (k + 1)).comp
    (((F.restrictOpens (U ⊓ V)).relativeCast K hpre (k + 1)).toLinearMap.comp
      ((F.excisionEquiv K (U ⊓ V) hKUV_comp.isClosed hKUV_sub (k + 1)).toLinearMap.comp
        ((F.relativeCast K hAB_sup (k + 1)).toLinearMap.comp
          ((F.relUnionToSmallEquiv K A B (k + 1)).symm.toLinearMap.comp
            (((F.relativeMVSES K A B).δ k).comp
              (F.relativeCast K hAB_inf.symm k).toLinearMap)))))

lemma compactMV_δOn_mono [T2Space M] (U V : Opens M)
    {K_U₁ K_V₁ K_U₂ K_V₂ : Set M}
    (hU₁ : IsCompact K_U₁) (hV₁ : IsCompact K_V₁) (hU₂ : IsCompact K_U₂) (hV₂ : IsCompact K_V₂)
    (hU₁_sub : K_U₁ ⊆ (U : Set M)) (hV₁_sub : K_V₁ ⊆ (V : Set M))
    (hU₂_sub : K_U₂ ⊆ (U : Set M)) (hV₂_sub : K_V₂ ⊆ (V : Set M))
    (hsubU : K_U₁ ⊆ K_U₂) (hsubV : K_V₁ ⊆ K_V₂) (k : ℕ)
    (y : F.RelativeCohomology K (K_U₁ ∪ K_V₁)ᶜ k) :
    F.compactMV_δOn K U V hU₂ hV₂ hU₂_sub hV₂_sub k
        (F.relativeMono K
          (Set.compl_subset_compl.mpr (Set.union_subset_union hsubU hsubV)) k y) =
      F.compactMV_δOn K U V hU₁ hV₁ hU₁_sub hV₁_sub k y := by
  let A₁ : Opens M := ⟨K_U₁ᶜ, hU₁.isClosed.isOpen_compl⟩
  let B₁ : Opens M := ⟨K_V₁ᶜ, hV₁.isClosed.isOpen_compl⟩
  let A₂ : Opens M := ⟨K_U₂ᶜ, hU₂.isClosed.isOpen_compl⟩
  let B₂ : Opens M := ⟨K_V₂ᶜ, hV₂.isClosed.isOpen_compl⟩
  have hA : A₂ ≤ A₁ := Set.compl_subset_compl.mpr hsubU
  have hB : B₂ ≤ B₁ := Set.compl_subset_compl.mpr hsubV
  let mor := F.relativeMVSESMono K hA hB
  have hAB1_inf : ((A₁ ⊓ B₁ : Opens M) : Set M) = (K_U₁ ∪ K_V₁)ᶜ := by ext x; simp [A₁, B₁]
  have hAB2_inf : ((A₂ ⊓ B₂ : Opens M) : Set M) = (K_U₂ ∪ K_V₂)ᶜ := by ext x; simp [A₂, B₂]
  have hAB1_sup : ((A₁ ⊔ B₁ : Opens M) : Set M) = (K_U₁ ∩ K_V₁)ᶜ := by ext x; simp [A₁, B₁]
  have hAB2_sup : ((A₂ ⊔ B₂ : Opens M) : Set M) = (K_U₂ ∩ K_V₂)ᶜ := by ext x; simp [A₂, B₂]
  have hK12 : K_U₁ ∩ K_V₁ ⊆ K_U₂ ∩ K_V₂ := Set.inter_subset_inter hsubU hsubV
  have hδ_comm := mor.cohom_comm_δ k (F.relativeCast K hAB1_inf.symm k y)
  have hγ_eq : mor.γ.cohom k (F.relativeCast K hAB1_inf.symm k y) =
      F.relativeCast K hAB2_inf.symm k
        (F.relativeMono K
          (Set.compl_subset_compl.mpr (Set.union_subset_union hsubU hsubV)) k y) := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
  rw [hγ_eq] at hδ_comm
  have hα_comm : ∀ w,
      (F.relUnionToSmallEquiv K A₂ B₂ (k + 1)).symm (mor.α.cohom (k + 1) w) =
        F.relativeMono K (sup_le_sup hA hB) (k + 1)
          ((F.relUnionToSmallEquiv K A₁ B₁ (k + 1)).symm w) := by
    intro w
    apply (F.relUnionToSmallEquiv K A₂ B₂ (k + 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    let u := (F.relUnionToSmallEquiv K A₁ B₁ (k + 1)).symm w
    have hu : (F.relUnionToSmallEquiv K A₁ B₁ (k + 1)) u = w :=
      (F.relUnionToSmallEquiv K A₁ B₁ (k + 1)).apply_symm_apply w
    rw [← hu]
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ u
    rw [← hz, LinearEquiv.symm_apply_apply]; rfl
  dsimp only [compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← hδ_comm, hα_comm, F.excisionEquiv_apply, F.excisionEquiv_apply]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    ((F.relUnionToSmallEquiv K A₁ B₁ (k + 1)).symm
      ((F.relativeMVSES K A₁ B₁).δ k (F.relativeCast K hAB1_inf.symm k y)))
  rw [← hz]; rfl

lemma compactMV_δOn_wellDefined [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) {K_U₁ K_V₁ K_U₂ K_V₂ : Set M}
    (hU₁ : IsCompact K_U₁) (hV₁ : IsCompact K_V₁) (hU₂ : IsCompact K_U₂) (hV₂ : IsCompact K_V₂)
    (hU₁_sub : K_U₁ ⊆ (U : Set M)) (hV₁_sub : K_V₁ ⊆ (V : Set M))
    (hU₂_sub : K_U₂ ⊆ (U : Set M)) (hV₂_sub : K_V₂ ⊆ (V : Set M)) (k : ℕ)
    {y₁ : F.RelativeCohomology K (K_U₁ ∪ K_V₁)ᶜ k}
    {y₂ : F.RelativeCohomology K (K_U₂ ∪ K_V₂)ᶜ k}
    (hEq : F.relativeToCompact K (hU₁.union hV₁) k y₁ =
      F.relativeToCompact K (hU₂.union hV₂) k y₂) :
    F.compactMV_δOn K U V hU₁ hV₁ hU₁_sub hV₁_sub k y₁ =
      F.compactMV_δOn K U V hU₂ hV₂ hU₂_sub hV₂_sub k y₂ := by
  let KU12 := K_U₁ ∪ K_U₂
  let KV12 := K_V₁ ∪ K_V₂
  have hKU12 : IsCompact KU12 := hU₁.union hU₂
  have hKV12 : IsCompact KV12 := hV₁.union hV₂
  have hKU12_sub : KU12 ⊆ (U : Set M) := Set.union_subset hU₁_sub hU₂_sub
  have hKV12_sub : KV12 ⊆ (V : Set M) := Set.union_subset hV₁_sub hV₂_sub
  have h1 : K_U₁ ∪ K_V₁ ⊆ KU12 ∪ KV12 :=
    Set.union_subset_union Set.subset_union_left Set.subset_union_left
  have h2 : K_U₂ ∪ K_V₂ ⊆ KU12 ∪ KV12 :=
    Set.union_subset_union Set.subset_union_right Set.subset_union_right
  let z₁ := F.relativeMono K (Set.compl_subset_compl.mpr h1) k y₁
  let z₂ := F.relativeMono K (Set.compl_subset_compl.mpr h2) k y₂
  have hdiff0 : F.relativeToCompact K (hKU12.union hKV12) k (z₁ - z₂) = 0 := by
    rw [map_sub, F.relativeToCompact_comp_mono K (hU₁.union hV₁) (hKU12.union hKV12) h1,
      F.relativeToCompact_comp_mono K (hU₂.union hV₂) (hKU12.union hKV12) h2, hEq, sub_self]
  obtain ⟨C₃, hC₃, hsub3, hz0⟩ :=
    (F.relativeToCompact_eq_zero_iff K (hKU12.union hKV12) k (z₁ - z₂)).mp hdiff0
  obtain ⟨K_U₃, K_V₃, hU₃, hV₃, hU₃_sub, hV₃_sub, hC₃_cov⟩ := isCompact_cover_split hUV hC₃
  let KU' := KU12 ∪ K_U₃
  let KV' := KV12 ∪ K_V₃
  have hKU' : IsCompact KU' := hKU12.union hU₃
  have hKV' : IsCompact KV' := hKV12.union hV₃
  have hKU'_sub : KU' ⊆ (U : Set M) := Set.union_subset hKU12_sub hU₃_sub
  have hKV'_sub : KV' ⊆ (V : Set M) := Set.union_subset hKV12_sub hV₃_sub
  have hC₃_le : C₃ ⊆ KU' ∪ KV' :=
    hC₃_cov.trans (Set.union_subset_union Set.subset_union_right Set.subset_union_right)
  have hz0' : F.relativeMono K
      (Set.compl_subset_compl.mpr (Set.union_subset_union
        (Set.subset_union_left : KU12 ⊆ KU') (Set.subset_union_left : KV12 ⊆ KV'))) k
      (z₁ - z₂) = 0 := by
    have hfac : Set.compl_subset_compl.mpr (Set.union_subset_union
        (Set.subset_union_left : KU12 ⊆ KU') (Set.subset_union_left : KV12 ⊆ KV')) =
        (Set.compl_subset_compl.mpr hC₃_le).trans (Set.compl_subset_compl.mpr hsub3) := rfl
    rw [hfac, ← F.relativeMono_comp K (Set.compl_subset_compl.mpr hC₃_le)
      (Set.compl_subset_compl.mpr hsub3) k, hz0, map_zero]
  rw [map_sub, sub_eq_zero] at hz0'
  rw [← F.compactMV_δOn_mono K U V hU₁ hV₁ hKU12 hKV12 hU₁_sub hV₁_sub hKU12_sub hKV12_sub
      Set.subset_union_left Set.subset_union_left k y₁,
    ← F.compactMV_δOn_mono K U V hU₂ hV₂ hKU12 hKV12 hU₂_sub hV₂_sub hKU12_sub hKV12_sub
      Set.subset_union_right Set.subset_union_right k y₂,
    ← F.compactMV_δOn_mono K U V hKU12 hKV12 hKU' hKV' hKU12_sub hKV12_sub hKU'_sub hKV'_sub
      Set.subset_union_left Set.subset_union_left k z₁,
    ← F.compactMV_δOn_mono K U V hKU12 hKV12 hKU' hKV' hKU12_sub hKV12_sub hKU'_sub hKV'_sub
      Set.subset_union_left Set.subset_union_left k z₂, hz0']

/-- Bundled split compact representative of a class `x : F.CompactCohomology K k` relative to an
open cover `U ⊔ V = ⊤`. -/
structure SplitCompactRep (U V : Opens M) (k : ℕ) (x : F.CompactCohomology K k) where
  KU : Set M
  KV : Set M
  hKU : IsCompact KU
  hKV : IsCompact KV
  hKU_sub : KU ⊆ (U : Set M)
  hKV_sub : KV ⊆ (V : Set M)
  y : F.RelativeCohomology K (KU ∪ KV)ᶜ k
  hrep : F.relativeToCompact K (hKU.union hKV) k y = x

/-- Every compactly supported class on `M = U ⊔ V` admits a `SplitCompactRep`. -/
lemma exists_split_compact_rep [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) (x : F.CompactCohomology K k) :
    Nonempty (F.SplitCompactRep K U V k x) := by
  obtain ⟨C, hC, y, rfl⟩ := F.exists_compact_representative K k x
  obtain ⟨K_U, K_V, hU, hV, hU_sub, hV_sub, hcov⟩ := isCompact_cover_split hUV hC
  exact ⟨⟨K_U, K_V, hU, hV, hU_sub, hV_sub,
    F.relativeMono K (Set.compl_subset_compl.mpr hcov) k y,
    F.relativeToCompact_comp_mono K hC (hU.union hV) hcov k y⟩⟩

/-- Every compactly supported class on `M = U ⊔ V` is represented on `K_U ∪ K_V` with
`K_U ⊆ U`, `K_V ⊆ V` compact. -/
lemma exists_split_compact_representative [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) (x : F.CompactCohomology K k) :
    ∃ (K_U K_V : Set M) (hU : IsCompact K_U) (hV : IsCompact K_V)
      (_ : K_U ⊆ (U : Set M)) (_ : K_V ⊆ (V : Set M))
      (y : F.RelativeCohomology K (K_U ∪ K_V)ᶜ k),
      F.relativeToCompact K (hU.union hV) k y = x := by
  obtain ⟨r⟩ := F.exists_split_compact_rep K hUV k x
  exact ⟨r.KU, r.KV, r.hKU, r.hKV, r.hKU_sub, r.hKV_sub, r.y, r.hrep⟩

/-- **Compactly Supported Mayer–Vietoris Connecting Homomorphism**:
`δ_c : H^k_c(M; K) →ₗ[K] H^{k+1}_c(U ⊓ V; K)` for `U ⊔ V = ⊤` on a locally compact Hausdorff
space `M`! -/
def compactMV_δ [T2Space M] [LocallyCompactSpace M] {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    F.CompactCohomology K k →ₗ[K] (F.restrictOpens (U ⊓ V)).CompactCohomology K (k + 1) where
  toFun x :=
    let r := (F.exists_split_compact_rep K hUV k x).some
    F.compactMV_δOn K U V r.hKU r.hKV r.hKU_sub r.hKV_sub k r.y
  map_add' x₁ x₂ := by
    obtain ⟨KU₁, KV₁, hU₁, hV₁, hU₁_sub, hV₁_sub, y₁, rfl⟩ :=
      F.exists_split_compact_representative K hUV k x₁
    obtain ⟨KU₂, KV₂, hU₂, hV₂, hU₂_sub, hV₂_sub, y₂, rfl⟩ :=
      F.exists_split_compact_representative K hUV k x₂
    let KU := KU₁ ∪ KU₂
    let KV := KV₁ ∪ KV₂
    have hKU : IsCompact KU := hU₁.union hU₂
    have hKV : IsCompact KV := hV₁.union hV₂
    have hKU_sub : KU ⊆ (U : Set M) := Set.union_subset hU₁_sub hU₂_sub
    have hKV_sub : KV ⊆ (V : Set M) := Set.union_subset hV₁_sub hV₂_sub
    have h1 : KU₁ ∪ KV₁ ⊆ KU ∪ KV :=
      Set.union_subset_union Set.subset_union_left Set.subset_union_left
    have h2 : KU₂ ∪ KV₂ ⊆ KU ∪ KV :=
      Set.union_subset_union Set.subset_union_right Set.subset_union_right
    let z₁ := F.relativeMono K (Set.compl_subset_compl.mpr h1) k y₁
    let z₂ := F.relativeMono K (Set.compl_subset_compl.mpr h2) k y₂
    have hsum : F.relativeToCompact K (hU₁.union hV₁) k y₁ +
        F.relativeToCompact K (hU₂.union hV₂) k y₂ =
        F.relativeToCompact K (hKU.union hKV) k (z₁ + z₂) := by
      rw [map_add, F.relativeToCompact_comp_mono K (hU₁.union hV₁) (hKU.union hKV) h1,
        F.relativeToCompact_comp_mono K (hU₂.union hV₂) (hKU.union hKV) h2]
    let rL := (F.exists_split_compact_rep K hUV k
      (F.relativeToCompact K (hU₁.union hV₁) k y₁ +
        F.relativeToCompact K (hU₂.union hV₂) k y₂)).some
    let r1 := (F.exists_split_compact_rep K hUV k
      (F.relativeToCompact K (hU₁.union hV₁) k y₁)).some
    let r2 := (F.exists_split_compact_rep K hUV k
      (F.relativeToCompact K (hU₂.union hV₂) k y₂)).some
    have hL := F.compactMV_δOn_wellDefined K hUV rL.hKU rL.hKV hKU hKV
      rL.hKU_sub rL.hKV_sub hKU_sub hKV_sub k (rL.hrep.trans hsum)
    have hR1 := F.compactMV_δOn_wellDefined K hUV r1.hKU r1.hKV hU₁ hV₁
      r1.hKU_sub r1.hKV_sub hU₁_sub hV₁_sub k r1.hrep
    have hR2 := F.compactMV_δOn_wellDefined K hUV r2.hKU r2.hKV hU₂ hV₂
      r2.hKU_sub r2.hKV_sub hU₂_sub hV₂_sub k r2.hrep
    change F.compactMV_δOn K U V rL.hKU rL.hKV rL.hKU_sub rL.hKV_sub k rL.y =
      F.compactMV_δOn K U V r1.hKU r1.hKV r1.hKU_sub r1.hKV_sub k r1.y +
      F.compactMV_δOn K U V r2.hKU r2.hKV r2.hKU_sub r2.hKV_sub k r2.y
    rw [hL, hR1, hR2, map_add,
      F.compactMV_δOn_mono K U V hU₁ hV₁ hKU hKV hU₁_sub hV₁_sub hKU_sub hKV_sub
        Set.subset_union_left Set.subset_union_left k y₁,
      F.compactMV_δOn_mono K U V hU₂ hV₂ hKU hKV hU₂_sub hV₂_sub hKU_sub hKV_sub
        Set.subset_union_right Set.subset_union_right k y₂]
  map_smul' c x := by
    obtain ⟨KU, KV, hU, hV, hU_sub, hV_sub, y, rfl⟩ :=
      F.exists_split_compact_representative K hUV k x
    have hsm : c • F.relativeToCompact K (hU.union hV) k y =
        F.relativeToCompact K (hU.union hV) k (c • y) := (map_smul _ c y).symm
    let rL := (F.exists_split_compact_rep K hUV k
      (c • F.relativeToCompact K (hU.union hV) k y)).some
    let rR := (F.exists_split_compact_rep K hUV k
      (F.relativeToCompact K (hU.union hV) k y)).some
    have hL := F.compactMV_δOn_wellDefined K hUV rL.hKU rL.hKV hU hV
      rL.hKU_sub rL.hKV_sub hU_sub hV_sub k (rL.hrep.trans hsm)
    have hR := F.compactMV_δOn_wellDefined K hUV rR.hKU rR.hKV hU hV
      rR.hKU_sub rR.hKV_sub hU_sub hV_sub k rR.hrep
    change F.compactMV_δOn K U V rL.hKU rL.hKV rL.hKU_sub rL.hKV_sub k rL.y =
      c • F.compactMV_δOn K U V rR.hKU rR.hKV rR.hKU_sub rR.hKV_sub k rR.y
    rw [hL, hR, map_smul]

/-- Characteristic formula for `compactMV_δ` on a split compact representative. -/
theorem compactMV_δ_relativeToCompact [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) {K_U K_V : Set M} (hU : IsCompact K_U) (hV : IsCompact K_V)
    (hU_sub : K_U ⊆ (U : Set M)) (hV_sub : K_V ⊆ (V : Set M)) (k : ℕ)
    (y : F.RelativeCohomology K (K_U ∪ K_V)ᶜ k) :
    F.compactMV_δ K hUV k (F.relativeToCompact K (hU.union hV) k y) =
      F.compactMV_δOn K U V hU hV hU_sub hV_sub k y := by
  let r := (F.exists_split_compact_rep K hUV k
    (F.relativeToCompact K (hU.union hV) k y)).some
  exact F.compactMV_δOn_wellDefined K hUV r.hKU r.hKV hU hV
    r.hKU_sub r.hKV_sub hU_sub hV_sub k r.hrep

/-- Helper: relates `compactExtendByZero` on `K_U ⊆ U` to `relativeToCompact` on `M`. -/
lemma compactExtendByZero_eq_of_excision [T2Space M] (U : Opens M) {K_U : Set M}
    (hKU : IsCompact K_U) (hKU_sub : K_U ⊆ (U : Set M)) (k : ℕ)
    (w : F.RelativeCohomology K K_Uᶜ k) :
    let C_U : Set U := Subtype.val ⁻¹' K_U
    have hC_U : IsCompact C_U := isCompact_preimage_opens U hKU hKU_sub
    F.compactExtendByZero K U k
        ((F.restrictOpens U).relativeToCompact K hC_U k
          (F.excisionEquiv K U hKU.isClosed hKU_sub k w)) =
      F.relativeToCompact K hKU k w := by
  intro C_U hC_U
  rw [F.compactExtendByZero_relativeToCompact K U hC_U k]
  have himg : (Subtype.val : U → M) '' C_U = K_U :=
    Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hKU_sub)
  have hKU_img : IsCompact ((Subtype.val : U → M) '' C_U) := hC_U.image continuous_subtypeVal
  have hKU_img_sub : (Subtype.val : U → M) '' C_U ⊆ (U : Set M) := by
    rintro _ ⟨p, _, rfl⟩; exact p.prop
  dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hcast : F.relativeToCompact K hKU_img k
      (F.relativeCast K (congrArg compl himg.symm) k (Submodule.Quotient.mk z)) =
      F.relativeToCompact K hKU k (Submodule.Quotient.mk z) := rfl
  rw [← hcast]
  congr 1
  apply (F.excisionEquiv K U hKU_img.isClosed hKU_img_sub k).injective
  rw [LinearEquiv.apply_symm_apply, excisionEquiv_apply]
  rfl

/-- Helper: relates `compactExtendByZeroLe` (`U ≤ V`) on compact `C ⊆ U` to `excisionEquiv`. -/
lemma compactExtendByZeroLe_eq_of_excision [T2Space M] {U V : Opens M} (hUV : U ≤ V)
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ (U : Set M)) (k : ℕ)
    (w : F.RelativeCohomology K Cᶜ k) :
    let C_U : Set U := Subtype.val ⁻¹' C
    let C_V : Set V := Subtype.val ⁻¹' C
    have hC_U : IsCompact C_U := isCompact_preimage_opens U hC hCU
    have hC_V : IsCompact C_V := isCompact_preimage_opens V hC
      (Set.Subset.trans hCU (show (U : Set M) ⊆ (V : Set M) from hUV))
    F.compactExtendByZeroLe K hUV k
        ((F.restrictOpens U).relativeToCompact K hC_U k
          (F.excisionEquiv K U hC.isClosed hCU k w)) =
      (F.restrictOpens V).relativeToCompact K hC_V k
        (F.excisionEquiv K V hC.isClosed
          (Set.Subset.trans hCU (show (U : Set M) ⊆ (V : Set M) from hUV)) k w) := by
  intro C_U C_V hC_U hC_V
  let U' : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let toU' : U → U' := fun p ↦ ⟨⟨p.val, hUV p.prop⟩, p.prop⟩
  have htoU' : Continuous toU' :=
    (continuous_subtypeVal.subtype_mk fun p ↦ hUV p.prop).subtype_mk fun p ↦ p.prop
  let C_U' : Set U' := toU' '' C_U
  have hC_U' : IsCompact C_U' := hC_U.image htoU'
  have hC_V_eq : (Subtype.val : U' → V) '' C_U' = C_V := by
    ext q; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hp
    · intro hq
      have hqU : q.val ∈ U := hCU hq
      exact ⟨toU' ⟨q.val, hqU⟩, ⟨⟨q.val, hqU⟩, hq, rfl⟩, rfl⟩
  have hC_V_img : IsCompact ((Subtype.val : U' → V) '' C_U') := hC_U'.image continuous_subtypeVal
  have hC_V_sub : (Subtype.val : U' → V) '' C_U' ⊆ (U' : Set V) := by
    rintro _ ⟨p, _, rfl⟩; exact p.prop
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hCV_sub : C ⊆ (V : Set M) := Set.Subset.trans hCU (show (U : Set M) ⊆ (V : Set M) from hUV)
  have hstep : F.compactExtendByZeroLe K hUV k
      ((F.restrictOpens U).relativeToCompact K hC_U k
        (F.excisionEquiv K U hC.isClosed hCU k (Submodule.Quotient.mk z))) =
      (F.restrictOpens V).compactExtendByZero K U' k
        (((F.restrictOpens V).restrictOpens U').relativeToCompact K hC_U' k
          (((F.restrictOpens V).restrictOpens U').relativeCast K
            (show Subtype.val ⁻¹' ((Subtype.val : U' → V) '' C_U')ᶜ = C_U'ᶜ by ext p; simp) k
            ((F.restrictOpens V).openPullbackRelative K U' _ k
              ((F.restrictOpens V).relativeCast K (congrArg compl hC_V_eq.symm) k
                (F.excisionEquiv K V hC.isClosed hCV_sub k
                  (Submodule.Quotient.mk z)))))) := by
    change (F.restrictOpens V).compactExtendByZero K U' k _ =
      (F.restrictOpens V).compactExtendByZero K U' k _
    congr 1
  rw [hstep, (F.restrictOpens V).compactExtendByZero_relativeToCompact K U' hC_U' k]
  dsimp only [compactExtendByZeroOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hcastV : (F.restrictOpens V).relativeToCompact K hC_V_img k
      ((F.restrictOpens V).relativeCast K (congrArg compl hC_V_eq.symm) k
        (F.excisionEquiv K V hC.isClosed hCV_sub k (Submodule.Quotient.mk z))) =
      (F.restrictOpens V).relativeToCompact K hC_V k
        (F.excisionEquiv K V hC.isClosed hCV_sub k (Submodule.Quotient.mk z)) :=
    rfl
  rw [← hcastV]
  congr 1
  apply ((F.restrictOpens V).excisionEquiv K U' hC_V_img.isClosed hC_V_sub k).injective
  rw [LinearEquiv.apply_symm_apply, excisionEquiv_apply]
  exact (((F.restrictOpens V).restrictOpens U').relativeCast K _ k).symm_apply_apply _

/-- **Exactness at `H^k_c(U) × H^k_c(V)`**: `ker p_c = im i_c`. -/
theorem compactMV_exact_i_p [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (F.compactMV_i K U V k) (F.compactMV_p K U V k) := by
  rintro ⟨x, y⟩
  constructor
  · intro hp0
    obtain ⟨C_U, hC_U, x', rfl⟩ := (F.restrictOpens U).exists_compact_representative K k x
    obtain ⟨C_V, hC_V, y', rfl⟩ := (F.restrictOpens V).exists_compact_representative K k y
    let K_U : Set M := Subtype.val '' C_U
    let K_V : Set M := Subtype.val '' C_V
    have hKU : IsCompact K_U := hC_U.image continuous_subtypeVal
    have hKV : IsCompact K_V := hC_V.image continuous_subtypeVal
    have hKU_sub : K_U ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKV_sub : K_V ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hpreU : Subtype.val ⁻¹' K_Uᶜ = C_Uᶜ := by ext p; simp [K_U]
    have hpreV : Subtype.val ⁻¹' K_Vᶜ = C_Vᶜ := by ext p; simp [K_V]
    let wU : F.RelativeCohomology K K_Uᶜ k :=
      (F.excisionEquiv K U hKU.isClosed hKU_sub k).symm
        ((F.restrictOpens U).relativeCast K hpreU.symm k x')
    let wV : F.RelativeCohomology K K_Vᶜ k :=
      (F.excisionEquiv K V hKV.isClosed hKV_sub k).symm
        ((F.restrictOpens V).relativeCast K hpreV.symm k y')
    have hp_val : F.relativeToCompact K (hKU.union hKV) k
        (F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wU -
          F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_right) k wV) = 0 := by
      rw [map_sub, F.relativeToCompact_comp_mono K hKU (hKU.union hKV) Set.subset_union_left,
        F.relativeToCompact_comp_mono K hKV (hKU.union hKV) Set.subset_union_right]
      change F.compactExtendByZeroOn K U hC_U k x' - F.compactExtendByZeroOn K V hC_V k y' = 0
      rw [← F.compactExtendByZero_relativeToCompact K U hC_U k x',
        ← F.compactExtendByZero_relativeToCompact K V hC_V k y']
      exact hp0
    obtain ⟨C, hC, hsubC, h0C⟩ := (F.relativeToCompact_eq_zero_iff K (hKU.union hKV) k _).mp hp_val
    obtain ⟨K_U', K_V', hKU', hKV', hKU'_sub, hKV'_sub, hC_cov⟩ := isCompact_cover_split hUV hC
    let KU := K_U ∪ K_U'
    let KV := K_V ∪ K_V'
    have hKU_big : IsCompact KU := hKU.union hKU'
    have hKV_big : IsCompact KV := hKV.union hKV'
    have hKU_big_sub : KU ⊆ (U : Set M) := Set.union_subset hKU_sub hKU'_sub
    have hKV_big_sub : KV ⊆ (V : Set M) := Set.union_subset hKV_sub hKV'_sub
    let A : Opens M := ⟨KUᶜ, hKU_big.isClosed.isOpen_compl⟩
    let B : Opens M := ⟨KVᶜ, hKV_big.isClosed.isOpen_compl⟩
    let wU' : F.RelativeCohomology K (A : Set M) k :=
      F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wU
    let wV' : F.RelativeCohomology K (B : Set M) k :=
      F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wV
    have hp_rel0 : (F.relativeMVSES K A B).p.cohom k
        (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
          (F.relativeCochainComplex K (B : Set M)) k).symm (wU', wV')) = 0 := by
      have hsub_all : C ⊆ KU ∪ KV :=
        hC_cov.trans (Set.union_subset_union Set.subset_union_right Set.subset_union_right)
      have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (KU ∪ KV)ᶜ := by ext p; simp [A, B]
      have hmono0 : F.relativeMono K (hAB_inf.subset.trans (Set.compl_subset_compl.mpr hsub_all)) k
          (F.relativeMono K (Set.compl_subset_compl.mpr hsubC) k
            (F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wU -
              F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_right) k wV)) = 0 := by
        rw [h0C, map_zero]
      rw [← hmono0]
      obtain ⟨zU, hzU⟩ := Submodule.Quotient.mk_surjective _ wU
      obtain ⟨zV, hzV⟩ := Submodule.Quotient.mk_surjective _ wV
      dsimp only [wU', wV']
      rw [← hzU, ← hzV]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      change (zU.val.val σ + 0) - (0 + zV.val.val σ) = zU.val.val σ - zV.val.val σ
      simp
    obtain ⟨wSm, hwSm⟩ := ((F.relativeMVSES K A B).exact_i_p k _).mp hp_rel0
    let wAB : F.RelativeCohomology K ((A ⊔ B : Opens M) : Set M) k :=
      (F.relUnionToSmallEquiv K A B k).symm wSm
    have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (KU ∩ KV)ᶜ := by ext p; simp [A, B]
    have hKUV : IsCompact (KU ∩ KV) := hKU_big.inter_right hKV_big.isClosed
    have hKUV_sub : KU ∩ KV ⊆ ((U ⊓ V : Opens M) : Set M) :=
      fun _ hp ↦ ⟨hKU_big_sub hp.1, hKV_big_sub hp.2⟩
    let wM : F.RelativeCohomology K (KU ∩ KV)ᶜ k := F.relativeCast K hAB_sup k wAB
    let C_UV : Set (U ⊓ V : Opens M) := Subtype.val ⁻¹' (KU ∩ KV)
    have hC_UV : IsCompact C_UV := isCompact_preimage_opens (U ⊓ V) hKUV hKUV_sub
    let zUV : (F.restrictOpens (U ⊓ V)).CompactCohomology K k :=
      (F.restrictOpens (U ⊓ V)).relativeToCompact K hC_UV k
        (F.excisionEquiv K (U ⊓ V) hKUV.isClosed hKUV_sub k wM)
    have hwSm_eq : (F.relUnionToSmallEquiv K A B k) wAB = wSm :=
      (F.relUnionToSmallEquiv K A B k).apply_symm_apply wSm
    have hi_pair := congrArg (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
      (F.relativeCochainComplex K (B : Set M)) k)) hwSm
    rw [LinearEquiv.apply_symm_apply] at hi_pair
    have hi_left :
        F.relativeMono K (Set.compl_subset_compl.mpr Set.inter_subset_left) k wM = wU' := by
      have h1 := congrArg Prod.fst hi_pair
      rw [← hwSm_eq] at h1
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ wAB
      dsimp only [wM]; rw [← hz] at h1 ⊢; exact h1
    have hi_right :
        F.relativeMono K (Set.compl_subset_compl.mpr Set.inter_subset_right) k wM = wV' := by
      have h2 := congrArg Prod.snd hi_pair
      rw [← hwSm_eq] at h2
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ wAB
      dsimp only [wM]; rw [← hz] at h2 ⊢; exact h2
    refine ⟨zUV, Prod.ext ?_ ?_⟩
    · change F.compactExtendByZeroLe K (inf_le_left : U ⊓ V ≤ U) k zUV = _
      rw [F.compactExtendByZeroLe_eq_of_excision K (inf_le_left : U ⊓ V ≤ U) hKUV hKUV_sub k wM]
      let C_U_big : Set U := Subtype.val ⁻¹' KU
      have hC_U_big : IsCompact C_U_big := isCompact_preimage_opens U hKU_big hKU_big_sub
      rw [← (F.restrictOpens U).relativeToCompact_comp_mono K _ hC_U_big
          (Set.preimage_mono Set.inter_subset_left) k,
        F.excisionEquiv_apply,
        ← F.openPullbackRelative_comp_mono K U
          (Set.compl_subset_compl.mpr Set.inter_subset_left) k,
        hi_left]
      dsimp only [wU']
      rw [F.openPullbackRelative_comp_mono K U (Set.compl_subset_compl.mpr Set.subset_union_left) k,
        (F.restrictOpens U).relativeToCompact_comp_mono K
          (isCompact_preimage_opens U hKU hKU_sub) hC_U_big
          (Set.preimage_mono Set.subset_union_left) k,
        ← F.excisionEquiv_apply K U hKU.isClosed hKU_sub]
      dsimp only [wU]; rw [LinearEquiv.apply_symm_apply]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x'; rfl
    · change F.compactExtendByZeroLe K (inf_le_right : U ⊓ V ≤ V) k zUV = _
      rw [F.compactExtendByZeroLe_eq_of_excision K (inf_le_right : U ⊓ V ≤ V) hKUV hKUV_sub k wM]
      let C_V_big : Set V := Subtype.val ⁻¹' KV
      have hC_V_big : IsCompact C_V_big := isCompact_preimage_opens V hKV_big hKV_big_sub
      rw [← (F.restrictOpens V).relativeToCompact_comp_mono K _ hC_V_big
          (Set.preimage_mono Set.inter_subset_right) k,
        F.excisionEquiv_apply,
        ← F.openPullbackRelative_comp_mono K V
          (Set.compl_subset_compl.mpr Set.inter_subset_right) k,
        hi_right]
      dsimp only [wV']
      rw [F.openPullbackRelative_comp_mono K V (Set.compl_subset_compl.mpr Set.subset_union_left) k,
        (F.restrictOpens V).relativeToCompact_comp_mono K
          (isCompact_preimage_opens V hKV hKV_sub) hC_V_big
          (Set.preimage_mono Set.subset_union_left) k,
        ← F.excisionEquiv_apply K V hKV.isClosed hKV_sub]
      dsimp only [wV]; rw [LinearEquiv.apply_symm_apply]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y'; rfl
  · rintro ⟨z, hz⟩
    have hx : F.compactExtendByZeroLe K (inf_le_left : U ⊓ V ≤ U) k z = x := congrArg Prod.fst hz
    have hy : F.compactExtendByZeroLe K (inf_le_right : U ⊓ V ≤ V) k z = y := congrArg Prod.snd hz
    change F.compactExtendByZero K U k x - F.compactExtendByZero K V k y = 0
    rw [← hx, ← hy]
    have h1 := LinearMap.congr_fun (F.compactExtendByZero_comp K (inf_le_left : U ⊓ V ≤ U) k) z
    have h2 := LinearMap.congr_fun (F.compactExtendByZero_comp K (inf_le_right : U ⊓ V ≤ V) k) z
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, sub_self]

/-- **Exactness at `H^k_c(M)`**: `ker δ_c = im p_c`. -/
theorem compactMV_exact_p_δ [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (F.compactMV_p K U V k) (F.compactMV_δ K hUV k) := by
  intro x
  constructor
  · intro hδ0
    obtain ⟨K_U, K_V, hKU, hKV, hKU_sub, hKV_sub, y, rfl⟩ :=
      F.exists_split_compact_representative K hUV k x
    rw [F.compactMV_δ_relativeToCompact K hUV hKU hKV hKU_sub hKV_sub k y] at hδ0
    dsimp only [compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hδ0
    obtain ⟨C_UV', hC_UV', hsub_UV, h0_UV⟩ :=
      ((F.restrictOpens (U ⊓ V)).relativeToCompact_eq_zero_iff K _ (k + 1) _).mp hδ0
    let K_UV' : Set M := Subtype.val '' C_UV'
    have hKUV' : IsCompact K_UV' := hC_UV'.image continuous_subtypeVal
    have hKUV'_U : K_UV' ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop.1
    have hKUV'_V : K_UV' ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop.2
    let KU := K_U ∪ K_UV'
    let KV := K_V ∪ K_UV'
    have hKU' : IsCompact KU := hKU.union hKUV'
    have hKV' : IsCompact KV := hKV.union hKUV'
    have hKU'_sub : KU ⊆ (U : Set M) := Set.union_subset hKU_sub hKUV'_U
    have hKV'_sub : KV ⊆ (V : Set M) := Set.union_subset hKV_sub hKUV'_V
    let A' : Opens M := ⟨KUᶜ, hKU'.isClosed.isOpen_compl⟩
    let B' : Opens M := ⟨KVᶜ, hKV'.isClosed.isOpen_compl⟩
    have hAB'_inf : ((A' ⊓ B' : Opens M) : Set M) = (KU ∪ KV)ᶜ := by ext p; simp [A', B']
    have hAB'_sup : ((A' ⊔ B' : Opens M) : Set M) = (KU ∩ KV)ᶜ := by ext p; simp [A', B']
    let y' : F.RelativeCohomology K (KU ∪ KV)ᶜ k :=
      F.relativeMono K (Set.compl_subset_compl.mpr
        (Set.union_subset_union Set.subset_union_left Set.subset_union_left)) k y
    have hδ_rel0 : (F.relativeMVSES K A' B').δ k (F.relativeCast K hAB'_inf.symm k y') = 0 := by
      have hKU_inter : K_UV' ⊆ KU ∩ KV :=
        Set.subset_inter Set.subset_union_right Set.subset_union_right
      have hK_inter : K_U ∩ K_V ⊆ K_UV' := fun m hm ↦
        ⟨⟨m, hKU_sub hm.1, hKV_sub hm.2⟩, hsub_UV hm, rfl⟩
      have hKUV_comp : IsCompact (KU ∩ KV) := hKU'.inter_right hKV'.isClosed
      have hKUV_sub : KU ∩ KV ⊆ ((U ⊓ V : Opens M) : Set M) :=
        fun _ hm ↦ ⟨hKU'_sub hm.1, hKV'_sub hm.2⟩
      apply (F.relUnionToSmallEquiv K A' B' (k + 1)).symm.injective
      rw [map_zero]
      apply (F.relativeCast K hAB'_sup (k + 1)).injective
      rw [map_zero]
      apply (F.excisionEquiv K (U ⊓ V) hKUV_comp.isClosed hKUV_sub (k + 1)).injective
      rw [map_zero]
      let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
      let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
      have hA_le : A' ≤ A := Set.compl_subset_compl.mpr Set.subset_union_left
      have hB_le : B' ≤ B := Set.compl_subset_compl.mpr Set.subset_union_left
      let mor := F.relativeMVSESMono K hA_le hB_le
      have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
      have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext p; simp [A, B]
      have hδ_c := mor.cohom_comm_δ k (F.relativeCast K hAB_inf.symm k y)
      have hγ_c : mor.γ.cohom k (F.relativeCast K hAB_inf.symm k y) =
          F.relativeCast K hAB'_inf.symm k y' := by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      rw [hγ_c] at hδ_c
      rw [← hδ_c]
      have hsup_le : ((A' ⊔ B' : Opens M) : Set M) ⊆ ((A ⊔ B : Opens M) : Set M) :=
        sup_le_sup hA_le hB_le
      have hα_c : ∀ w, (F.relUnionToSmallEquiv K A' B' (k + 1)).symm (mor.α.cohom (k + 1) w) =
          F.relativeMono K hsup_le (k + 1)
            ((F.relUnionToSmallEquiv K A B (k + 1)).symm w) := by
        intro w
        apply (F.relUnionToSmallEquiv K A' B' (k + 1)).injective
        rw [LinearEquiv.apply_symm_apply]
        let u := (F.relUnionToSmallEquiv K A B (k + 1)).symm w
        have hu : (F.relUnionToSmallEquiv K A B (k + 1)) u = w :=
          (F.relUnionToSmallEquiv K A B (k + 1)).apply_symm_apply w
        rw [← hu]
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ u
        rw [← hz, LinearEquiv.symm_apply_apply]; rfl
      rw [hα_c]
      have hsub_pre : C_UV' ⊆ Subtype.val ⁻¹' (KU ∩ KV) := fun p hp ↦
        hKU_inter ⟨p, hp, rfl⟩
      have h0_push := congrArg ((F.restrictOpens (U ⊓ V)).relativeMono K
        (Set.compl_subset_compl.mpr hsub_pre) (k + 1)) h0_UV
      rw [map_zero] at h0_push
      rw [← h0_push]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
        ((F.relUnionToSmallEquiv K A B (k + 1)).symm
          ((F.relativeMVSES K A B).δ k (F.relativeCast K hAB_inf.symm k y)))
      rw [← hz]; rfl
    obtain ⟨b, hb⟩ := ((F.relativeMVSES K A' B').exact_p_δ k _).mp hδ_rel0
    let pair := ((F.relativeCochainComplex K (A' : Set M)).prodCohomEquiv
      (F.relativeCochainComplex K (B' : Set M)) k) b
    let C_U : Set U := Subtype.val ⁻¹' KU
    let C_V : Set V := Subtype.val ⁻¹' KV
    have hC_U : IsCompact C_U := isCompact_preimage_opens U hKU' hKU'_sub
    have hC_V : IsCompact C_V := isCompact_preimage_opens V hKV' hKV'_sub
    let xU : (F.restrictOpens U).CompactCohomology K k :=
      (F.restrictOpens U).relativeToCompact K hC_U k
        (F.excisionEquiv K U hKU'.isClosed hKU'_sub k pair.1)
    let xV : (F.restrictOpens V).CompactCohomology K k :=
      (F.restrictOpens V).relativeToCompact K hC_V k
        (F.excisionEquiv K V hKV'.isClosed hKV'_sub k pair.2)
    refine ⟨(xU, xV), ?_⟩
    change F.compactExtendByZero K U k xU - F.compactExtendByZero K V k xV = _
    rw [F.compactExtendByZero_eq_of_excision K U hKU' hKU'_sub k pair.1,
      F.compactExtendByZero_eq_of_excision K V hKV' hKV'_sub k pair.2]
    rw [← F.relativeToCompact_comp_mono K (hKU.union hKV) (hKU'.union hKV')
      (Set.union_subset_union Set.subset_union_left Set.subset_union_left) k y]
    have hp_eq : F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k pair.1 -
        F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_right) k pair.2 = y' := by
      have hb' := congrArg (F.relativeCast K hAB'_inf k) hb
      have hcast_id : F.relativeCast K hAB'_inf k (F.relativeCast K hAB'_inf.symm k y') = y' := by
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ y'; rw [← hz]; rfl
      rw [hcast_id] at hb'
      rw [← hb']
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_sub]; rfl
    change _ = F.relativeToCompact K (hKU'.union hKV') k y'
    rw [← hp_eq, map_sub,
      F.relativeToCompact_comp_mono K hKU' (hKU'.union hKV') Set.subset_union_left,
      F.relativeToCompact_comp_mono K hKV' (hKU'.union hKV') Set.subset_union_right]
  · rintro ⟨⟨xU, xV⟩, rfl⟩
    obtain ⟨C_U, hC_U, u', rfl⟩ := (F.restrictOpens U).exists_compact_representative K k xU
    obtain ⟨C_V, hC_V, v', rfl⟩ := (F.restrictOpens V).exists_compact_representative K k xV
    let K_U : Set M := Subtype.val '' C_U
    let K_V : Set M := Subtype.val '' C_V
    have hKU : IsCompact K_U := hC_U.image continuous_subtypeVal
    have hKV : IsCompact K_V := hC_V.image continuous_subtypeVal
    have hKU_sub : K_U ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKV_sub : K_V ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hpreU : Subtype.val ⁻¹' K_Uᶜ = C_Uᶜ := by ext p; simp [K_U]
    have hpreV : Subtype.val ⁻¹' K_Vᶜ = C_Vᶜ := by ext p; simp [K_V]
    let wU : F.RelativeCohomology K K_Uᶜ k :=
      (F.excisionEquiv K U hKU.isClosed hKU_sub k).symm
        ((F.restrictOpens U).relativeCast K hpreU.symm k u')
    let wV : F.RelativeCohomology K K_Vᶜ k :=
      (F.excisionEquiv K V hKV.isClosed hKV_sub k).symm
        ((F.restrictOpens V).relativeCast K hpreV.symm k v')
    have hp_val : F.compactMV_p K U V k
        ((F.restrictOpens U).relativeToCompact K hC_U k u',
         (F.restrictOpens V).relativeToCompact K hC_V k v') =
        F.relativeToCompact K (hKU.union hKV) k
          (F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wU -
            F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_right) k wV) := by
      change F.compactExtendByZero K U k _ - F.compactExtendByZero K V k _ = _
      rw [F.compactExtendByZero_relativeToCompact K U hC_U k u',
        F.compactExtendByZero_relativeToCompact K V hC_V k v',
        map_sub, F.relativeToCompact_comp_mono K hKU (hKU.union hKV) Set.subset_union_left,
        F.relativeToCompact_comp_mono K hKV (hKU.union hKV) Set.subset_union_right]
      rfl
    rw [hp_val, F.compactMV_δ_relativeToCompact K hUV hKU hKV hKU_sub hKV_sub k]
    dsimp only [compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
    let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
    have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
    have hmem_im : F.relativeCast K hAB_inf.symm k
        (F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_left) k wU -
          F.relativeMono K (Set.compl_subset_compl.mpr Set.subset_union_right) k wV) =
        (F.relativeMVSES K A B).p.cohom k
          (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
            (F.relativeCochainComplex K (B : Set M)) k).symm (wU, wV)) := by
      obtain ⟨zU, hzU⟩ := Submodule.Quotient.mk_surjective _ wU
      obtain ⟨zV, hzV⟩ := Submodule.Quotient.mk_surjective _ wV
      rw [← hzU, ← hzV]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      change zU.val.val σ - zV.val.val σ = (zU.val.val σ + 0) - (0 + zV.val.val σ)
      simp
    rw [hmem_im, ((F.relativeMVSES K A B).exact_p_δ k _).mpr ⟨_, rfl⟩,
      map_zero, map_zero, map_zero, map_zero, map_zero]

/-- **Exactness at `H^{k+1}_c(U ⊓ V)`**: `ker i_c = im δ_c`. -/
theorem compactMV_exact_δ_i [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (F.compactMV_δ K hUV k) (F.compactMV_i K U V (k + 1)) := by
  intro w
  constructor
  · intro hi0
    obtain ⟨C_UV, hC_UV, w', rfl⟩ :=
      (F.restrictOpens (U ⊓ V)).exists_compact_representative K (k + 1) w
    let K_UV : Set M := Subtype.val '' C_UV
    have hKUV : IsCompact K_UV := hC_UV.image continuous_subtypeVal
    have hKUV_sub : K_UV ⊆ ((U ⊓ V : Opens M) : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKUV_U : K_UV ⊆ (U : Set M) := fun _ hp ↦ (hKUV_sub hp).1
    have hKUV_V : K_UV ⊆ (V : Set M) := fun _ hp ↦ (hKUV_sub hp).2
    have hpreUV : Subtype.val ⁻¹' K_UVᶜ = C_UVᶜ := by ext p; simp [K_UV]
    let wM : F.RelativeCohomology K K_UVᶜ (k + 1) :=
      (F.excisionEquiv K (U ⊓ V) hKUV.isClosed hKUV_sub (k + 1)).symm
        ((F.restrictOpens (U ⊓ V)).relativeCast K hpreUV.symm (k + 1) w')
    have hw_eq : (F.restrictOpens (U ⊓ V)).relativeToCompact K hC_UV (k + 1) w' =
        (F.restrictOpens (U ⊓ V)).relativeToCompact K
          (isCompact_preimage_opens (U ⊓ V) hKUV hKUV_sub) (k + 1)
          (F.excisionEquiv K (U ⊓ V) hKUV.isClosed hKUV_sub (k + 1) wM) := by
      dsimp only [wM]; rw [LinearEquiv.apply_symm_apply]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w'; rfl
    have hL0 : F.compactExtendByZeroLe K (inf_le_left : U ⊓ V ≤ U) (k + 1)
        ((F.restrictOpens (U ⊓ V)).relativeToCompact K hC_UV (k + 1) w') = 0 :=
      congrArg Prod.fst hi0
    have hR0 : F.compactExtendByZeroLe K (inf_le_right : U ⊓ V ≤ V) (k + 1)
        ((F.restrictOpens (U ⊓ V)).relativeToCompact K hC_UV (k + 1) w') = 0 :=
      congrArg Prod.snd hi0
    rw [hw_eq, F.compactExtendByZeroLe_eq_of_excision K (inf_le_left : U ⊓ V ≤ U)
      hKUV hKUV_sub (k + 1) wM] at hL0
    rw [hw_eq, F.compactExtendByZeroLe_eq_of_excision K (inf_le_right : U ⊓ V ≤ V)
      hKUV hKUV_sub (k + 1) wM] at hR0
    obtain ⟨C_U, hC_U, hsubU, h0U⟩ :=
      ((F.restrictOpens U).relativeToCompact_eq_zero_iff K _ (k + 1) _).mp hL0
    obtain ⟨C_V, hC_V, hsubV, h0V⟩ :=
      ((F.restrictOpens V).relativeToCompact_eq_zero_iff K _ (k + 1) _).mp hR0
    let K_U : Set M := Subtype.val '' C_U
    let K_V : Set M := Subtype.val '' C_V
    have hKU : IsCompact K_U := hC_U.image continuous_subtypeVal
    have hKV : IsCompact K_V := hC_V.image continuous_subtypeVal
    have hKU_sub : K_U ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKV_sub : K_V ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKUV_le_U : K_UV ⊆ K_U := fun m hm ↦ ⟨⟨m, hKUV_U hm⟩, hsubU hm, rfl⟩
    have hKUV_le_V : K_UV ⊆ K_V := fun m hm ↦ ⟨⟨m, hKUV_V hm⟩, hsubV hm, rfl⟩
    let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
    let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
    have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
    have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext p; simp [A, B]
    let wM' : F.RelativeCohomology K (K_U ∩ K_V)ᶜ (k + 1) :=
      F.relativeMono K (Set.compl_subset_compl.mpr (Set.subset_inter hKUV_le_U hKUV_le_V))
        (k + 1) wM
    let wSm : (F.smallUnionRelativeComplex K A B).H (k + 1) :=
      F.relUnionToSmallEquiv K A B (k + 1) (F.relativeCast K hAB_sup.symm (k + 1) wM')
    have hi_rel0 : (F.relativeMVSES K A B).i.cohom (k + 1) wSm = 0 := by
      apply ((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
        (F.relativeCochainComplex K (B : Set M)) (k + 1)).injective
      rw [map_zero]
      refine Prod.ext ?_ ?_
      · apply (F.excisionEquiv K U hKU.isClosed hKU_sub (k + 1)).injective
        simp only [Prod.fst_zero, map_zero, excisionEquiv_apply]
        have hpreU : Subtype.val ⁻¹' K_Uᶜ = C_Uᶜ := by ext p; simp [K_U]
        have hEq : F.openPullbackRelative K U K_Uᶜ (k + 1)
            (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
              (F.relativeCochainComplex K (B : Set M)) (k + 1))
              ((F.relativeMVSES K A B).i.cohom (k + 1) wSm)).1 =
            (F.restrictOpens U).relativeCast K hpreU.symm (k + 1)
              ((F.restrictOpens U).relativeMono K
                (Set.compl_subset_compl.mpr hsubU) (k + 1)
                (F.excisionEquiv K U hKUV.isClosed hKUV_U (k + 1) wM)) := by
          obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ wM
          dsimp only [wSm, wM']; rw [← hz]; rfl
        rw [hEq, h0U, map_zero]
      · apply (F.excisionEquiv K V hKV.isClosed hKV_sub (k + 1)).injective
        simp only [Prod.snd_zero, map_zero, excisionEquiv_apply]
        have hpreV : Subtype.val ⁻¹' K_Vᶜ = C_Vᶜ := by ext p; simp [K_V]
        have hEq : F.openPullbackRelative K V K_Vᶜ (k + 1)
            (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
              (F.relativeCochainComplex K (B : Set M)) (k + 1))
              ((F.relativeMVSES K A B).i.cohom (k + 1) wSm)).2 =
            (F.restrictOpens V).relativeCast K hpreV.symm (k + 1)
              ((F.restrictOpens V).relativeMono K
                (Set.compl_subset_compl.mpr hsubV) (k + 1)
                (F.excisionEquiv K V hKUV.isClosed hKUV_V (k + 1) wM)) := by
          obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ wM
          dsimp only [wSm, wM']; rw [← hz]; rfl
        rw [hEq, h0V, map_zero]
    obtain ⟨z, hz⟩ := ((F.relativeMVSES K A B).exact_δ_i k wSm).mp hi_rel0
    refine ⟨F.relativeToCompact K (hKU.union hKV) k (F.relativeCast K hAB_inf k z), ?_⟩
    rw [F.compactMV_δ_relativeToCompact K hUV hKU hKV hKU_sub hKV_sub k]
    dsimp only [compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hcast1 : F.relativeCast K hAB_inf.symm k (F.relativeCast K hAB_inf k z) = z := by
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
    have hcast2 : ∀ u, F.relativeCast K hAB_sup (k + 1)
        (F.relativeCast K hAB_sup.symm (k + 1) u) = u := fun u ↦ by
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ u; rfl
    rw [hcast1, hz]
    dsimp only [wSm]
    rw [LinearEquiv.symm_apply_apply, hcast2, hw_eq]
    have hsub_inter : (Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' K_UV ⊆
        (Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' (K_U ∩ K_V) :=
      Set.preimage_mono (Set.subset_inter hKUV_le_U hKUV_le_V)
    have hC_UV_inter : IsCompact ((Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' (K_U ∩ K_V)) :=
      isCompact_preimage_opens (U ⊓ V) (hKU.inter_right hKV.isClosed)
        (Set.subset_inter (Set.inter_subset_left.trans hKU_sub)
          (Set.inter_subset_right.trans hKV_sub))
    rw [← (F.restrictOpens (U ⊓ V)).relativeToCompact_comp_mono K
      (isCompact_preimage_opens (U ⊓ V) hKUV hKUV_sub) hC_UV_inter hsub_inter (k + 1)]
    congr 1
    obtain ⟨zM, hzM⟩ := Submodule.Quotient.mk_surjective _ wM
    dsimp only [wM']; rw [← hzM]; rfl
  · rintro ⟨x, rfl⟩
    obtain ⟨K_U, K_V, hKU, hKV, hKU_sub, hKV_sub, y, rfl⟩ :=
      F.exists_split_compact_representative K hUV k x
    rw [F.compactMV_δ_relativeToCompact K hUV hKU hKV hKU_sub hKV_sub k y]
    let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
    let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
    have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
    have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext p; simp [A, B]
    have hKUV : IsCompact (K_U ∩ K_V) := hKU.inter_right hKV.isClosed
    have hKUV_sub : K_U ∩ K_V ⊆ ((U ⊓ V : Opens M) : Set M) :=
      Set.subset_inter (Set.inter_subset_left.trans hKU_sub) (Set.inter_subset_right.trans hKV_sub)
    let wSm := (F.relativeMVSES K A B).δ k (F.relativeCast K hAB_inf.symm k y)
    have hi0 : (F.relativeMVSES K A B).i.cohom (k + 1) wSm = 0 :=
      ((F.relativeMVSES K A B).exact_δ_i k wSm).mpr ⟨_, rfl⟩
    let wM : F.RelativeCohomology K (K_U ∩ K_V)ᶜ (k + 1) :=
      F.relativeCast K hAB_sup (k + 1) ((F.relUnionToSmallEquiv K A B (k + 1)).symm wSm)
    have hmonoL : F.relativeMono K (Set.compl_subset_compl.mpr Set.inter_subset_left) (k + 1) wM =
        0 := by
      have h1 := congrArg (fun p ↦ (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
        (F.relativeCochainComplex K (B : Set M)) (k + 1)) p).1) hi0
      rw [map_zero, Prod.fst_zero] at h1
      rw [← h1]
      let u := (F.relUnionToSmallEquiv K A B (k + 1)).symm wSm
      have hu : F.relUnionToSmallEquiv K A B (k + 1) u = wSm :=
        (F.relUnionToSmallEquiv K A B (k + 1)).apply_symm_apply wSm
      dsimp only [wM]; rw [← hu]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ u
      rw [← hz, LinearEquiv.symm_apply_apply]; rfl
    have hmonoR : F.relativeMono K (Set.compl_subset_compl.mpr Set.inter_subset_right) (k + 1) wM =
        0 := by
      have h2 := congrArg (fun p ↦ (((F.relativeCochainComplex K (A : Set M)).prodCohomEquiv
        (F.relativeCochainComplex K (B : Set M)) (k + 1)) p).2) hi0
      rw [map_zero, Prod.snd_zero] at h2
      rw [← h2]
      let u := (F.relUnionToSmallEquiv K A B (k + 1)).symm wSm
      have hu : F.relUnionToSmallEquiv K A B (k + 1) u = wSm :=
        (F.relUnionToSmallEquiv K A B (k + 1)).apply_symm_apply wSm
      dsimp only [wM]; rw [← hu]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ u
      rw [← hz, LinearEquiv.symm_apply_apply]; rfl
    have hδ_eq : F.compactMV_δOn K U V hKU hKV hKU_sub hKV_sub k y =
        (F.restrictOpens (U ⊓ V)).relativeToCompact K
          (isCompact_preimage_opens (U ⊓ V) hKUV hKUV_sub) (k + 1)
          (F.excisionEquiv K (U ⊓ V) hKUV.isClosed hKUV_sub (k + 1) wM) := by
      dsimp only [compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
        (F.excisionEquiv K (U ⊓ V) hKUV.isClosed hKUV_sub (k + 1) wM)
      dsimp only [wM, wSm] at hz ⊢
      rw [← hz]; rfl
    refine Prod.ext ?_ ?_
    · change F.compactExtendByZeroLe K (inf_le_left : U ⊓ V ≤ U) (k + 1) _ = 0
      rw [hδ_eq, F.compactExtendByZeroLe_eq_of_excision K (inf_le_left : U ⊓ V ≤ U)
        hKUV hKUV_sub (k + 1) wM]
      rw [← (F.restrictOpens U).relativeToCompact_comp_mono K _
          (isCompact_preimage_opens U hKU hKU_sub)
          (Set.preimage_mono Set.inter_subset_left) (k + 1),
        F.excisionEquiv_apply,
        ← F.openPullbackRelative_comp_mono K U (Set.compl_subset_compl.mpr Set.inter_subset_left)
          (k + 1), hmonoL, map_zero, map_zero]
    · change F.compactExtendByZeroLe K (inf_le_right : U ⊓ V ≤ V) (k + 1) _ = 0
      rw [hδ_eq, F.compactExtendByZeroLe_eq_of_excision K (inf_le_right : U ⊓ V ≤ V)
        hKUV hKUV_sub (k + 1) wM]
      rw [← (F.restrictOpens V).relativeToCompact_comp_mono K _
          (isCompact_preimage_opens V hKV hKV_sub)
          (Set.preimage_mono Set.inter_subset_right) (k + 1),
        F.excisionEquiv_apply,
        ← F.openPullbackRelative_comp_mono K V (Set.compl_subset_compl.mpr Set.inter_subset_right)
          (k + 1), hmonoR, map_zero, map_zero]

/-- **Top-Degree Vanishing Step**: if `H^k_c(U)`, `H^k_c(V)`, and `H^{k+1}_c(U ⊓ V)` are
`Subsingleton`, then `H^k_c(M)` is `Subsingleton`! -/
theorem compactMV_subsingleton_of_sides [T2Space M] [LocallyCompactSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ)
    [Subsingleton ((F.restrictOpens U).CompactCohomology K k)]
    [Subsingleton ((F.restrictOpens V).CompactCohomology K k)]
    [Subsingleton ((F.restrictOpens (U ⊓ V)).CompactCohomology K (k + 1))] :
    Subsingleton (F.CompactCohomology K k) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  have hδ0 : F.compactMV_δ K hUV k x = 0 := Subsingleton.elim _ _
  obtain ⟨⟨a, b⟩, hab⟩ := (F.compactMV_exact_p_δ K hUV k x).mp hδ0
  rw [← hab, Subsingleton.elim a 0, Subsingleton.elim b 0]
  exact map_zero _

/-- **Top-Degree Surjectivity Step**: if `H^{k+1}_c(U ⊓ V)` is `Subsingleton`, then
`p_c : H^k_c(U) × H^k_c(V) →ₗ[K] H^k_c(M)` is SURJECTIVE! -/
theorem compactMV_surjective_of_inter_subsingleton [T2Space M] [LocallyCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    [Subsingleton ((F.restrictOpens (U ⊓ V)).CompactCohomology K (k + 1))] :
    Function.Surjective (F.compactMV_p K U V k) := fun x ↦
  (F.compactMV_exact_p_δ K hUV k x).mp (Subsingleton.elim _ _)

end SimplexFamily

-- --- 5C: Compactly Supported Mayer–Vietoris Five Lemmas (de Rham & Singular Comparison) ---

/-- **Compactly Supported Mayer–Vietoris Five Lemma for `C^∞` de Rham vs Smooth Singular**:
if `U ⊔ V = ⊤` on a Hausdorff σ-compact real `C^∞` manifold `M` and `compactDeRhamToSmoothSingular`
is bijective on `U`, `V`, and `U ⊓ V` in all degrees, then it is bijective on `M` in all degrees! -/
theorem compactMV_fiveLemma_deRham {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU : ∀ k, Function.Bijective (compactDeRhamToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (compactDeRhamToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (compactDeRhamToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (compactDeRhamToSmoothSingular E M k) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let S := compactDeRhamMVSES E hUV
  let F := smoothSimplexFamily E M
  -- Unwrap the de Rham MV long exact sequence maps:
  let eProd (m : ℕ) :=
    (compactCInfDeRhamComplex E U).prodCohomEquiv (compactCInfDeRhamComplex E V) m
  let i_dR (m : ℕ) : CompactCInfDeRhamCohomology E (U ⊓ V : Opens M) m →ₗ[ℂ]
      CompactCInfDeRhamCohomology E U m × CompactCInfDeRhamCohomology E V m :=
    (eProd m).toLinearMap.comp (S.i.cohom m)
  let p_dR (m : ℕ) : CompactCInfDeRhamCohomology E U m × CompactCInfDeRhamCohomology E V m →ₗ[ℂ]
      CompactCInfDeRhamCohomology E M m :=
    (S.p.cohom m).comp (eProd m).symm.toLinearMap
  let δ_dR (m : ℕ) : CompactCInfDeRhamCohomology E M m →ₗ[ℂ]
      CompactCInfDeRhamCohomology E (U ⊓ V : Opens M) (m + 1) := S.δ m
  -- Smooth-singular comparison maps on `U ⊓ V`, `U × V`, and `M`:
  let hUV_map (m : ℕ) : CompactCInfDeRhamCohomology E (U ⊓ V : Opens M) m →ₗ[ℂ]
      (F.restrictOpens (U ⊓ V)).CompactCohomology ℂ m :=
    (smoothRestrictOpensCompactEquiv E (U ⊓ V) m).symm.toLinearMap.comp
      (compactDeRhamToSmoothSingular E (U ⊓ V : Opens M) m)
  let hProd_map (m : ℕ) :
      CompactCInfDeRhamCohomology E U m × CompactCInfDeRhamCohomology E V m →ₗ[ℂ]
        (F.restrictOpens U).CompactCohomology ℂ m × (F.restrictOpens V).CompactCohomology ℂ m :=
    LinearMap.prodMap
      ((smoothRestrictOpensCompactEquiv E U m).symm.toLinearMap.comp
        (compactDeRhamToSmoothSingular E U m))
      ((smoothRestrictOpensCompactEquiv E V m).symm.toLinearMap.comp
        (compactDeRhamToSmoothSingular E V m))
  let hM_map (m : ℕ) : CompactCInfDeRhamCohomology E M m →ₗ[ℂ] F.CompactCohomology ℂ m :=
    compactDeRhamToSmoothSingular E M m
  -- Exactness of the unwrapped de Rham MV sequence:
  have hex_dR_ip : ∀ m, Function.Exact (i_dR m) (p_dR m) := fun m x ↦ by
    have h := S.exact_i_p m ((eProd m).symm x)
    constructor
    · intro h0
      obtain ⟨a, ha⟩ := h.mp h0
      exact ⟨a, by
        change eProd m (S.i.cohom m a) = x
        rw [ha, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact h.mpr ⟨a, by
        change S.i.cohom m a = (eProd m).symm (eProd m (S.i.cohom m a))
        rw [LinearEquiv.symm_apply_apply]⟩
  have hex_dR_pδ : ∀ m, Function.Exact (p_dR m) (δ_dR m) := fun m x ↦ by
    have h := S.exact_p_δ m x
    constructor
    · intro h0
      obtain ⟨b, hb⟩ := h.mp h0
      exact ⟨eProd m b, by
        change S.p.cohom m ((eProd m).symm (eProd m b)) = x
        rwa [LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨p, rfl⟩
      exact h.mpr ⟨(eProd m).symm p, rfl⟩
  have hex_dR_δi : ∀ m, Function.Exact (δ_dR m) (i_dR (m + 1)) := fun m x ↦ by
    have h := S.exact_δ_i m x
    constructor
    · intro h0; exact h.mp ((eProd (m + 1)).injective (by rwa [map_zero]))
    · rintro ⟨a, rfl⟩
      change eProd (m + 1) (S.i.cohom (m + 1) (S.δ m a)) = 0
      rw [h.mpr ⟨a, rfl⟩, map_zero]
  -- Commutativity of `i_c`, `p_c`, `δ_c`:
  have hcomm_p : ∀ m p, F.compactMV_p ℂ U V m (hProd_map m p) = hM_map m (p_dR m p) := by
    rintro m ⟨a, b⟩
    have h1 := LinearMap.congr_fun (compactDeRhamToSmoothSingular_extendByZero E U m) a
    have h2 := LinearMap.congr_fun (compactDeRhamToSmoothSingular_extendByZero E V m) b
    simp only [LinearMap.comp_apply] at h1 h2
    have hp_val : p_dR m (a, b) =
        compactCInfExtendByZero E U m a - compactCInfExtendByZero E V m b := by
      obtain ⟨zU, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨zV, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      let a0 : CompactCInfForm E U m := zU.val
      let b0 : CompactCInfForm E V m := zV.val
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_sub]; congr 1; apply Subtype.ext
      dsimp only [S, compactDeRhamMVSES]
      change compactCInfExtendByZeroForm E U m (a0 + 0) -
          compactCInfExtendByZeroForm E V m (0 + b0) =
        compactCInfExtendByZeroForm E U m a0 - compactCInfExtendByZeroForm E V m b0
      rw [add_zero, zero_add]
    rw [hp_val, map_sub]
    exact congrArg₂ (· - ·) h1 h2
  have hcomm_i : ∀ m x, F.compactMV_i ℂ U V m (hUV_map m x) = hProd_map m (i_dR m x) := by
    intro m x
    have hside : ∀ (W : Opens M) (hW : U ⊓ V ≤ W),
        F.compactExtendByZeroLe ℂ hW m (hUV_map m x) =
          (smoothRestrictOpensCompactEquiv E W m).symm
            (compactDeRhamToSmoothSingular E W m (compactCInfExtendByZeroLe E hW m x)) := by
      intro W hW
      obtain ⟨⟨γ, hγd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨C_UV, hC_UV, hγC⟩ := γ.prop
      let C : Set M := Subtype.val '' C_UV
      have hC : IsCompact C := hC_UV.image continuous_subtypeVal
      have hC_UV_sub : C ⊆ ((U ⊓ V : Opens M) : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
      let γM : CompactCInfForm E M m := compactCInfExtendByZeroForm E (U ⊓ V) m γ
      have hγM_supp : ∀ y ∉ C, ∀ e he, y ∈ e.source → γM.val.inChart e he (e y) = 0 :=
        fun y hy e he hye ↦ compactCInfExtendByZeroForm_vanish_of_notMem_image (U ⊓ V) γ hγC he
          (e.map_source hye) (by rwa [e.left_inv hye])
      let φM : (F.relativeCochainComplex ℂ Cᶜ).obj m :=
        ⟨realCInfDeRhamCochainMap E M m γM.val, fun σ hσ ↦
          realCInfSimplexIntegral_eq_zero_of_disjoint γM.val hγM_supp σ hσ⟩
      have hφM_d : (F.relativeCochainComplex ℂ Cᶜ).d m φM = 0 := by
        apply Subtype.ext
        change realSmoothSingularCoboundary E M m (realCInfDeRhamCochainMap E M m γM.val) = 0
        rw [realSmoothSingularCoboundary_deRhamCochainMap]
        have hd0 : compactCInfExtDeriv E (U ⊓ V : Opens M) m γ = 0 := hγd
        have h := compactCInfExtDeriv_extendByZeroForm (U ⊓ V) γ
        rw [hd0, map_zero] at h
        rw [show realCInfExtDeriv E M m γM.val = 0 from congrArg Subtype.val h, map_zero]
      let wM : F.RelativeCohomology ℂ Cᶜ m := (F.relativeCochainComplex ℂ Cᶜ).mkClass φM hφM_d
      have hLHS_eq : hUV_map m (Submodule.Quotient.mk ⟨γ, hγd⟩) =
          (F.restrictOpens (U ⊓ V)).relativeToCompact ℂ
            (isCompact_preimage_opens (U ⊓ V) hC hC_UV_sub) m
            (F.excisionEquiv ℂ (U ⊓ V) hC.isClosed hC_UV_sub m wM) := by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
        let σUV : (RealSmoothSingularSet E (U ⊓ V : Opens M)) _⦋m⦌ :=
          smoothRestrictOpensEquiv (U ⊓ V) m σ
        have hpush : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋m⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m⦌) =
            (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) (U ⊓ V))).app
              (op ⦋m⦌) σUV := Subtype.ext rfl
        change realCInfSimplexIntegral E (U ⊓ V : Opens M) m σUV γ.val =
          realCInfSimplexIntegral E M m
            (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
              (op ⦋m⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m⦌) γM.val
        rw [hpush, ← realCInfSimplexIntegral_pullbackForm]
        exact (congrArg (realCInfSimplexIntegral E (U ⊓ V : Opens M) m σUV)
          (realCInfPullbackForm_compactCInfExtendByZeroForm (U ⊓ V) γ)).symm
      rw [hLHS_eq, F.compactExtendByZeroLe_eq_of_excision ℂ hW hC hC_UV_sub m wM]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      let σW : (RealSmoothSingularSet E W) _⦋m⦌ := smoothRestrictOpensEquiv W m σ
      have hpush : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋m⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m⦌) =
          (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) W)).app (op ⦋m⦌) σW :=
        Subtype.ext rfl
      change realCInfSimplexIntegral E M m
          (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
            (op ⦋m⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m⦌) γM.val =
        realCInfSimplexIntegral E W m σW (compactCInfExtendByZeroLeForm E hW m γ).val
      rw [hpush, ← realCInfSimplexIntegral_pullbackForm]
      rfl
    have hi_dR_eq : i_dR m x =
        (compactCInfExtendByZeroLe E (inf_le_left : U ⊓ V ≤ U) m x,
         compactCInfExtendByZeroLe E (inf_le_right : U ⊓ V ≤ V) m x) := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    rw [hi_dR_eq]
    exact Prod.ext (hside U inf_le_left) (hside V inf_le_right)
  have hcomm_δ : ∀ m x, F.compactMV_δ ℂ hUV m (hM_map m x) = hUV_map (m + 1) (δ_dR m x) := by
    intro m x
    obtain ⟨⟨ξ, hξd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨α, β⟩, hαβ⟩ := S.p_surj m ξ
    obtain ⟨γ, hγ_i, hγ_d⟩ := S.exists_snakeLift ξ hξd (α, β) hαβ
    have hδ_dR : δ_dR m (Submodule.Quotient.mk ⟨ξ, hξd⟩) =
        (compactCInfDeRhamComplex E (U ⊓ V : Opens M)).mkClass γ hγ_d :=
      S.δ_mk hξd hαβ hγ_i hγ_d
    rw [hδ_dR]
    let ξ' : CompactCInfForm E M m := ξ
    let α' : CompactCInfForm E U m := α
    let β' : CompactCInfForm E V m := β
    let γ' : CompactCInfForm E (U ⊓ V : Opens M) (m + 1) := γ
    obtain ⟨C_U, hC_U, hαC⟩ := α'.prop
    obtain ⟨C_V, hC_V, hβC⟩ := β'.prop
    let K_U : Set M := Subtype.val '' C_U
    let K_V : Set M := Subtype.val '' C_V
    have hKU : IsCompact K_U := hC_U.image continuous_subtypeVal
    have hKV : IsCompact K_V := hC_V.image continuous_subtypeVal
    have hKU_sub : K_U ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    have hKV_sub : K_V ⊆ (V : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
    let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
    have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
    have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext p; simp [A, B]
    have hKUV : IsCompact (K_U ∩ K_V) := hKU.inter_right hKV.isClosed
    have hKUV_sub : K_U ∩ K_V ⊆ ((U ⊓ V : Opens M) : Set M) :=
      fun _ hp ↦ ⟨hKU_sub hp.1, hKV_sub hp.2⟩
    let αM := compactCInfExtendByZeroForm E U m α'
    let βM := compactCInfExtendByZeroForm E V m β'
    let γM := compactCInfExtendByZeroForm E (U ⊓ V) (m + 1) γ'
    have hαM_supp : ∀ y ∉ K_U, ∀ e he, y ∈ e.source → αM.val.inChart e he (e y) = 0 :=
      fun y hy e he hye ↦ compactCInfExtendByZeroForm_vanish_of_notMem_image U α' hαC he
        (e.map_source hye) (by rwa [e.left_inv hye])
    have hβM_supp : ∀ y ∉ K_V, ∀ e he, y ∈ e.source → βM.val.inChart e he (e y) = 0 :=
      fun y hy e he hye ↦ compactCInfExtendByZeroForm_vanish_of_notMem_image V β' hβC he
        (e.map_source hye) (by rwa [e.left_inv hye])
    have hξ_eq : αM - βM = ξ' := hαβ
    have hξ_supp : ∀ y ∉ K_U ∪ K_V, ∀ e he, y ∈ e.source → ξ'.val.inChart e he (e y) = 0 := by
      intro y hy e he hye
      rw [← hξ_eq, Submodule.coe_sub, RealCInfForm.inChart_sub,
        hαM_supp y (fun h ↦ hy (Or.inl h)) e he hye,
        hβM_supp y (fun h ↦ hy (Or.inr h)) e he hye, sub_self]
    have hγM_dα : γM = compactCInfExtDeriv E M m αM := by
      have h1 : compactCInfExtendByZeroLeForm E (inf_le_left : U ⊓ V ≤ U) (m + 1) γ' =
          compactCInfExtDeriv E U m α' := congrArg Prod.fst hγ_i
      dsimp only [γM, αM]
      rw [← compactCInfExtendByZeroForm_comp (inf_le_left : U ⊓ V ≤ U), h1,
        compactCInfExtDeriv_extendByZeroForm]
    have hγM_dβ : γM = compactCInfExtDeriv E M m βM := by
      have h2 : compactCInfExtendByZeroLeForm E (inf_le_right : U ⊓ V ≤ V) (m + 1) γ' =
          compactCInfExtDeriv E V m β' := congrArg Prod.snd hγ_i
      dsimp only [γM, βM]
      rw [← compactCInfExtendByZeroForm_comp (inf_le_right : U ⊓ V ≤ V), h2,
        compactCInfExtDeriv_extendByZeroForm]
    have hγM_supp : ∀ y ∉ K_U ∩ K_V, ∀ e he, y ∈ e.source → γM.val.inChart e he (e y) = 0 := by
      intro y hy e he hye
      have hwt : e y ∈ e.target := e.map_source hye
      by_cases hyU : y ∈ K_U
      · have hyV : y ∉ K_V := fun h ↦ hy ⟨hyU, h⟩
        rw [hγM_dβ]
        change (realCInfExtDeriv E M m βM.val).inChart e he (e y) = 0
        rw [realCInfExtDeriv_inChart_of_mem βM.val e he hwt]
        have hopen : IsOpen (e.target ∩ e.symm ⁻¹' K_Vᶜ) :=
          e.isOpen_inter_preimage_symm hKV.isClosed.isOpen_compl
        have hev0 : βM.val.inChart e he =ᶠ[𝓝 (e y)] 0 := by
          filter_upwards [hopen.mem_nhds ⟨hwt, show e.symm (e y) ∉ K_V by rwa [e.left_inv hye]⟩]
            with z hz
          exact CompactCInfForm.vanish_inChart hβM_supp e he hz.1 hz.2
        rw [hev0.extDeriv_eq, extDeriv_zero_loc]
      · rw [hγM_dα]
        change (realCInfExtDeriv E M m αM.val).inChart e he (e y) = 0
        rw [realCInfExtDeriv_inChart_of_mem αM.val e he hwt]
        have hopen : IsOpen (e.target ∩ e.symm ⁻¹' K_Uᶜ) :=
          e.isOpen_inter_preimage_symm hKU.isClosed.isOpen_compl
        have hev0 : αM.val.inChart e he =ᶠ[𝓝 (e y)] 0 := by
          filter_upwards [hopen.mem_nhds ⟨hwt, show e.symm (e y) ∉ K_U by rwa [e.left_inv hye]⟩]
            with z hz
          exact CompactCInfForm.vanish_inChart hαM_supp e he hz.1 hz.2
        rw [hev0.extDeriv_eq, extDeriv_zero_loc]
    -- Lift `ξ` to `H^m(M, (K_U ∪ K_V)ᶜ)` and compute `compactMV_δ` via `relativeMVSES.δ_mk`!
    let cξ : (F.relativeCochainComplex ℂ (K_U ∪ K_V)ᶜ).obj m :=
      ⟨realCInfDeRhamCochainMap E M m ξ'.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint ξ'.val hξ_supp σ hσ⟩
    have hcξ_d : (F.relativeCochainComplex ℂ (K_U ∪ K_V)ᶜ).d m cξ = 0 := by
      apply Subtype.ext
      change realSmoothSingularCoboundary E M m (realCInfDeRhamCochainMap E M m ξ'.val) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap,
        show realCInfExtDeriv E M m ξ'.val = 0 from congrArg Subtype.val hξd, map_zero]
    let yξ : F.RelativeCohomology ℂ (K_U ∪ K_V)ᶜ m :=
      (F.relativeCochainComplex ℂ (K_U ∪ K_V)ᶜ).mkClass cξ hcξ_d
    have hM_eq : hM_map m (Submodule.Quotient.mk ⟨ξ, hξd⟩) =
        F.relativeToCompact ℂ (hKU.union hKV) m yξ := rfl
    rw [hM_eq, F.compactMV_δ_relativeToCompact ℂ hUV hKU hKV hKU_sub hKV_sub m yξ]
    dsimp only [SimplexFamily.compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    let bA : (F.relativeCochainComplex ℂ (A : Set M)).obj m :=
      ⟨realCInfDeRhamCochainMap E M m αM.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint αM.val hαM_supp σ hσ⟩
    let bB : (F.relativeCochainComplex ℂ (B : Set M)).obj m :=
      ⟨realCInfDeRhamCochainMap E M m βM.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint βM.val hβM_supp σ hσ⟩
    let aγ : (F.relativeCochainComplex ℂ ((A ⊔ B : Opens M) : Set M)).obj (m + 1) :=
      ⟨realCInfDeRhamCochainMap E M (m + 1) γM.val, fun σ hσ ↦
        realCInfSimplexIntegral_eq_zero_of_disjoint γM.val hγM_supp σ (hAB_sup ▸ hσ)⟩
    have haγ_d : (F.relativeCochainComplex ℂ ((A ⊔ B : Opens M) : Set M)).d (m + 1) aγ = 0 := by
      apply Subtype.ext
      change realSmoothSingularCoboundary E M (m + 1)
          (realCInfDeRhamCochainMap E M (m + 1) γM.val) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap]
      have hdγ : compactCInfExtDeriv E (U ⊓ V : Opens M) (m + 1) γ' = 0 := hγ_d
      have h := compactCInfExtDeriv_extendByZeroForm (U ⊓ V) γ'
      rw [hdγ, map_zero] at h
      rw [show realCInfExtDeriv E M (m + 1) γM.val = 0 from congrArg Subtype.val h, map_zero]
    let aSm : (F.smallUnionRelativeComplex ℂ A B).obj (m + 1) :=
      (F.relUnionToSmallHom ℂ A B).f (m + 1) aγ
    have haSm_d : (F.smallUnionRelativeComplex ℂ A B).d (m + 1) aSm = 0 := by
      rw [(F.relUnionToSmallHom ℂ A B).comm, haγ_d, map_zero]
    have hδ_val : (F.relativeMVSES ℂ A B).δ m (F.relativeCast ℂ hAB_inf.symm m yξ) =
        (F.smallUnionRelativeComplex ℂ A B).mkClass aSm haSm_d := by
      refine (F.relativeMVSES ℂ A B).δ_mk
        (hc := by
          change (F.relativeCochainComplex ℂ ((A ⊓ B : Opens M) : Set M)).d m
            ((F.relativeMonoHom ℂ hAB_inf.subset).f m cξ) = 0
          rw [(F.relativeMonoHom ℂ hAB_inf.subset).comm, hcξ_d, map_zero])
        (b := (bA, bB)) ?_ ?_ haSm_d
      · apply Subtype.ext
        change realCInfDeRhamCochainMap E M m αM.val - realCInfDeRhamCochainMap E M m βM.val =
          realCInfDeRhamCochainMap E M m ξ'.val
        rw [← map_sub, ← Submodule.coe_sub, hξ_eq]
      · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change realCInfDeRhamCochainMap E M (m + 1) γM.val =
            realSmoothSingularCoboundary E M m (realCInfDeRhamCochainMap E M m αM.val)
          rw [realSmoothSingularCoboundary_deRhamCochainMap, hγM_dα]; rfl
        · change realCInfDeRhamCochainMap E M (m + 1) γM.val =
            realSmoothSingularCoboundary E M m (realCInfDeRhamCochainMap E M m βM.val)
          rw [realSmoothSingularCoboundary_deRhamCochainMap, hγM_dβ]; rfl
    rw [hδ_val]
    have hsymm_eq : (F.relUnionToSmallEquiv ℂ A B (m + 1)).symm
        ((F.smallUnionRelativeComplex ℂ A B).mkClass aSm haSm_d) =
        (F.relativeCochainComplex ℂ ((A ⊔ B : Opens M) : Set M)).mkClass aγ haγ_d := by
      apply (F.relUnionToSmallEquiv ℂ A B (m + 1)).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hsymm_eq]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
    let σUV : (RealSmoothSingularSet E (U ⊓ V : Opens M)) _⦋m + 1⦌ :=
      smoothRestrictOpensEquiv (U ⊓ V) (m + 1) σ
    have hpush : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
        (op ⦋m + 1⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m + 1⦌) =
        (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) (U ⊓ V))).app
          (op ⦋m + 1⦌) σUV := Subtype.ext rfl
    change realCInfSimplexIntegral E M (m + 1)
        (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋m + 1⦌) σ.val, σ.prop⟩ : (RealSmoothSingularSet E M) _⦋m + 1⦌) γM.val =
      realCInfSimplexIntegral E (U ⊓ V : Opens M) (m + 1) σUV γ'.val
    rw [hpush, ← realCInfSimplexIntegral_pullbackForm]
    exact congrArg (realCInfSimplexIntegral E (U ⊓ V : Opens M) (m + 1) σUV)
      (realCInfPullbackForm_compactCInfExtendByZeroForm (U ⊓ V) γ')
  -- Apply the algebraic Five Lemma uniformly for ALL `k : ℕ`!
  have hUV_bij : ∀ m, Function.Bijective (hUV_map m) := fun m ↦
    (smoothRestrictOpensCompactEquiv E (U ⊓ V) m).symm.bijective.comp (hUV_inter m)
  have hProd_bij : ∀ m, Function.Bijective (hProd_map m) := fun m ↦
    Function.Bijective.prodMap
      ((smoothRestrictOpensCompactEquiv E U m).symm.bijective.comp (hU m))
      ((smoothRestrictOpensCompactEquiv E V m).symm.bijective.comp (hV m))
  exact five_lemma_bijective
    (hex_dR_ip k) (hex_dR_pδ k) (hex_dR_δi k)
    (F.compactMV_exact_i_p ℂ hUV k) (F.compactMV_exact_p_δ ℂ hUV k) (F.compactMV_exact_δ_i ℂ hUV k)
    (hcomm_i k) (hcomm_p k) (hcomm_δ k) (hcomm_i (k + 1))
    (hUV_bij k).2 (hProd_bij k) (hUV_bij (k + 1)) (hProd_bij (k + 1)).1

/-- **Compactly Supported Mayer–Vietoris Five Lemma for Rational Singular vs Smooth Singular**:
if `U ⊔ V = ⊤` on a Hausdorff real `C^∞` manifold `M` and `compactSingularToSmoothSingular` is
bijective on `U`, `V`, and `U ⊓ V` in all degrees, then it is bijective on `M` in all degrees! -/
theorem compactMV_fiveLemma_singular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU : ∀ k, Function.Bijective (compactSingularToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (compactSingularToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (compactSingularToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (compactSingularToSmoothSingular E M k) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : Module.Flat ℚ ℂ := Module.Flat.of_free
  let Fℚ := contSimplexFamily M
  let Fℂ := smoothSimplexFamily E M
  -- Base-changed rational compact MV sequence:
  let iC (m : ℕ) := (Fℚ.compactMV_i ℚ U V m).baseChange ℂ
  let pC (m : ℕ) := (Fℚ.compactMV_p ℚ U V m).baseChange ℂ
  let δC (m : ℕ) := (Fℚ.compactMV_δ ℚ hUV m).baseChange ℂ
  have hex_ip : ∀ m, Function.Exact (iC m) (pC m) := fun m ↦
    Module.Flat.lTensor_exact ℂ (Fℚ.compactMV_exact_i_p ℚ hUV m)
  have hex_pδ : ∀ m, Function.Exact (pC m) (δC m) := fun m ↦
    Module.Flat.lTensor_exact ℂ (Fℚ.compactMV_exact_p_δ ℚ hUV m)
  have hex_δi : ∀ m, Function.Exact (δC m) (iC (m + 1)) := fun m ↦
    Module.Flat.lTensor_exact ℂ (Fℚ.compactMV_exact_δ_i ℚ hUV m)
  -- Vertical comparison maps:
  let hUV_map (m : ℕ) :
      Complexification ((Fℚ.restrictOpens (U ⊓ V)).CompactCohomology ℚ m) →ₗ[ℂ]
        (Fℂ.restrictOpens (U ⊓ V)).CompactCohomology ℂ m :=
    (smoothRestrictOpensCompactEquiv E (U ⊓ V) m).symm.toLinearMap.comp
      ((compactSingularToSmoothSingular E (U ⊓ V : Opens M) m).comp
        (LinearMap.baseChange ℂ (contRestrictOpensCompactEquiv (U ⊓ V) m).toLinearMap))
  let hProd_map (m : ℕ) :
      Complexification ((Fℚ.restrictOpens U).CompactCohomology ℚ m ×
          (Fℚ.restrictOpens V).CompactCohomology ℚ m) →ₗ[ℂ]
        (Fℂ.restrictOpens U).CompactCohomology ℂ m × (Fℂ.restrictOpens V).CompactCohomology ℂ m :=
    (LinearMap.prodMap
      ((smoothRestrictOpensCompactEquiv E U m).symm.toLinearMap.comp
        ((compactSingularToSmoothSingular E U m).comp
          (LinearMap.baseChange ℂ (contRestrictOpensCompactEquiv U m).toLinearMap)))
      ((smoothRestrictOpensCompactEquiv E V m).symm.toLinearMap.comp
        ((compactSingularToSmoothSingular E V m).comp
          (LinearMap.baseChange ℂ (contRestrictOpensCompactEquiv V m).toLinearMap)))).comp
      (TensorProduct.prodRight ℚ ℂ ℂ _ _).toLinearMap
  let hM_map (m : ℕ) : Complexification (Fℚ.CompactCohomology ℚ m) →ₗ[ℂ] Fℂ.CompactCohomology ℂ m :=
    compactSingularToSmoothSingular E M m
  -- Commutativity of `p_c`, `i_c`, `δ_c`:
  have hcomm_p : ∀ m x, Fℂ.compactMV_p ℂ U V m (hProd_map m x) = hM_map m (pC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul c p =>
      rcases p with ⟨a, b⟩
      have h1 := LinearMap.congr_fun
        (compactSingularToSmoothSingular_extendByZero E U m) (c ⊗ₜ[ℚ] a)
      have h2 := LinearMap.congr_fun
        (compactSingularToSmoothSingular_extendByZero E V m) (c ⊗ₜ[ℚ] b)
      simp only [LinearMap.comp_apply] at h1 h2
      have hp_tmul : pC m (c ⊗ₜ[ℚ] (a, b)) =
          (LinearMap.baseChange ℂ (rationalCompactExtendByZero U m)) (c ⊗ₜ[ℚ] a) -
            (LinearMap.baseChange ℂ (rationalCompactExtendByZero V m)) (c ⊗ₜ[ℚ] b) := by
        change c ⊗ₜ[ℚ] (rationalCompactExtendByZero U m a - rationalCompactExtendByZero V m b) =
          c ⊗ₜ[ℚ] rationalCompactExtendByZero U m a - c ⊗ₜ[ℚ] rationalCompactExtendByZero V m b
        rw [TensorProduct.tmul_sub]
      rw [hp_tmul, map_sub]
      exact congrArg₂ (· - ·) h1 h2
  have hcomm_i : ∀ m x, Fℂ.compactMV_i ℂ U V m (hUV_map m x) = hProd_map m (iC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul c α =>
      have hside : ∀ (W : Opens M) (hW : U ⊓ V ≤ W),
          Fℂ.compactExtendByZeroLe ℂ hW m (hUV_map m (c ⊗ₜ[ℚ] α)) =
            (smoothRestrictOpensCompactEquiv E W m).symm
              (compactSingularToSmoothSingular E W m
                (c ⊗ₜ[ℚ] (contRestrictOpensCompactEquiv W m
                  (Fℚ.compactExtendByZeroLe ℚ hW m α)))) := by
        intro W hW
        obtain ⟨C_UV, hC_UV, y, rfl⟩ :=
          (Fℚ.restrictOpens (U ⊓ V)).exists_compact_representative ℚ m α
        let C : Set M := Subtype.val '' C_UV
        have hC : IsCompact C := hC_UV.image continuous_subtypeVal
        have hC_UV_sub : C ⊆ ((U ⊓ V : Opens M) : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
        have hC_UV_pre : IsCompact ((Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' C) :=
          isCompact_preimage_opens (U ⊓ V) hC hC_UV_sub
        have hC_W_sub : C ⊆ (W : Set M) :=
          Set.Subset.trans hC_UV_sub (show ((U ⊓ V : Opens M) : Set M) ⊆ (W : Set M) from hW)
        have hC_W_pre : IsCompact ((Subtype.val : W → M) ⁻¹' C) :=
          isCompact_preimage_opens W hC hC_W_sub
        have hpre : Subtype.val ⁻¹' Cᶜ = C_UVᶜ := by ext p; simp [C]
        let wQ : Fℚ.RelativeCohomology ℚ Cᶜ m :=
          (Fℚ.excisionEquiv ℚ (U ⊓ V) hC.isClosed hC_UV_sub m).symm
            ((Fℚ.restrictOpens (U ⊓ V)).relativeCast ℚ hpre.symm m y)
        obtain ⟨zQ, hzQ⟩ := Submodule.Quotient.mk_surjective _ wQ
        have hy_eq : (Fℚ.restrictOpens (U ⊓ V)).relativeToCompact ℚ hC_UV m y =
            (Fℚ.restrictOpens (U ⊓ V)).relativeToCompact ℚ hC_UV_pre m
              (Fℚ.excisionEquiv ℚ (U ⊓ V) hC.isClosed hC_UV_sub m (Submodule.Quotient.mk zQ)) := by
          rw [hzQ]; dsimp only [wQ]; rw [LinearEquiv.apply_symm_apply]
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
        let zC : Fℂ.RelativeCohomology ℂ Cᶜ m :=
          relativeSingularToSmoothSingular E M Cᶜ m (c ⊗ₜ[ℚ] Submodule.Quotient.mk zQ)
        rw [hy_eq, Fℚ.compactExtendByZeroLe_eq_of_excision ℚ hW hC hC_UV_sub m
          (Submodule.Quotient.mk zQ)]
        have hL_rel : hUV_map m (c ⊗ₜ[ℚ] (Fℚ.restrictOpens (U ⊓ V)).relativeToCompact ℚ hC_UV_pre m
            (Fℚ.excisionEquiv ℚ (U ⊓ V) hC.isClosed hC_UV_sub m (Submodule.Quotient.mk zQ))) =
            (Fℂ.restrictOpens (U ⊓ V)).relativeToCompact ℂ hC_UV_pre m
              (Fℂ.excisionEquiv ℂ (U ⊓ V) hC.isClosed hC_UV_sub m zC) := by
          dsimp only [hUV_map, zC, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [(Fℚ.relativeCochainComplex ℚ Cᶜ).mk_eq_mkClass zQ,
            relativeSingularToSmoothSingular_tmul, map_smul, map_smul,
            Fℚ.excisionEquiv_apply, Fℂ.excisionEquiv_apply]
          let qUV : ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).obj m :=
            ((contSimplexFamily (U ⊓ V : Opens M)).relativeToCompactHom ℚ hC_UV_pre).f m
              ((Fℚ.openPullbackRelativeHom ℚ (U ⊓ V) Cᶜ).f m zQ.val)
          have hqUV : ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).d m qUV =
              0 := by
            change ((Fℚ.restrictOpens (U ⊓ V)).compactCochainComplex ℚ).d m
              (((Fℚ.restrictOpens (U ⊓ V)).relativeToCompactHom ℚ hC_UV_pre).f m
                ((Fℚ.openPullbackRelativeHom ℚ (U ⊓ V) Cᶜ).f m zQ.val)) = 0
            rw [SimpleCochainHom.comm, SimpleCochainHom.comm,
              show (Fℚ.relativeCochainComplex ℚ Cᶜ).d m zQ.val = 0 from zQ.prop,
              map_zero, map_zero]
          change (smoothRestrictOpensCompactEquiv E (U ⊓ V) m).symm
              (compactSingularToSmoothSingular E (U ⊓ V : Opens M) m
                (c ⊗ₜ[ℚ] ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).mkClass
                  qUV hqUV)) = _
          rw [compactSingularToSmoothSingular_tmul, map_smul]; rfl
        rw [hL_rel, Fℂ.compactExtendByZeroLe_eq_of_excision ℂ hW hC hC_UV_sub m zC]
        dsimp only [zC]
        rw [(Fℚ.relativeCochainComplex ℚ Cᶜ).mk_eq_mkClass zQ,
          relativeSingularToSmoothSingular_tmul, map_smul, map_smul,
          Fℚ.excisionEquiv_apply, Fℂ.excisionEquiv_apply]
        let qW : ((contSimplexFamily W).compactCochainComplex ℚ).obj m :=
          ((contSimplexFamily W).relativeToCompactHom ℚ hC_W_pre).f m
            ((Fℚ.openPullbackRelativeHom ℚ W Cᶜ).f m zQ.val)
        have hqW : ((contSimplexFamily W).compactCochainComplex ℚ).d m qW = 0 := by
          change ((Fℚ.restrictOpens W).compactCochainComplex ℚ).d m
            (((Fℚ.restrictOpens W).relativeToCompactHom ℚ hC_W_pre).f m
              ((Fℚ.openPullbackRelativeHom ℚ W Cᶜ).f m zQ.val)) = 0
          rw [SimpleCochainHom.comm, SimpleCochainHom.comm,
            show (Fℚ.relativeCochainComplex ℚ Cᶜ).d m zQ.val = 0 from zQ.prop,
            map_zero, map_zero]
        change _ = (smoothRestrictOpensCompactEquiv E W m).symm
            (compactSingularToSmoothSingular E W m
              (c ⊗ₜ[ℚ] ((contSimplexFamily W).compactCochainComplex ℚ).mkClass qW hqW))
        rw [compactSingularToSmoothSingular_tmul, map_smul]; rfl
      refine Prod.ext (hside U inf_le_left) (hside V inf_le_right)
  have hcomm_δ : ∀ m x,
      Fℂ.compactMV_δ ℂ hUV m (hM_map m x) = hUV_map (m + 1) (δC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul c α =>
      obtain ⟨K_U, K_V, hKU, hKV, hKU_sub, hKV_sub, y, rfl⟩ :=
        Fℚ.exists_split_compact_representative ℚ hUV m α
      let A : Opens M := ⟨K_Uᶜ, hKU.isClosed.isOpen_compl⟩
      let B : Opens M := ⟨K_Vᶜ, hKV.isClosed.isOpen_compl⟩
      have hAB_inf : ((A ⊓ B : Opens M) : Set M) = (K_U ∪ K_V)ᶜ := by ext p; simp [A, B]
      have hAB_sup : ((A ⊔ B : Opens M) : Set M) = (K_U ∩ K_V)ᶜ := by ext p; simp [A, B]
      have hKUV : IsCompact (K_U ∩ K_V) := hKU.inter_right hKV.isClosed
      have hKUV_sub : K_U ∩ K_V ⊆ ((U ⊓ V : Opens M) : Set M) :=
        Set.subset_inter (Set.inter_subset_left.trans hKU_sub)
          (Set.inter_subset_right.trans hKV_sub)
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨⟨bA, bB⟩, hb⟩ := (Fℚ.relativeMVSES ℚ A B).p_surj m
        ((Fℚ.relativeCast ℚ hAB_inf.symm m (Submodule.Quotient.mk z)) |> fun _ ↦
          ⟨z.val.val, fun σ hσ ↦ z.val.prop σ (hAB_inf ▸ hσ)⟩)
      have hz_d : (Fℚ.relativeCochainComplex ℚ ((A ⊓ B : Opens M) : Set M)).d m
          ⟨z.val.val, fun σ hσ ↦ z.val.prop σ (hAB_inf ▸ hσ)⟩ = 0 :=
        Subtype.ext (funext fun σ ↦
          congrFun (congrArg Subtype.val
            (show (Fℚ.relativeCochainComplex ℚ (K_U ∪ K_V)ᶜ).d m z.val = 0 from z.prop)) σ)
      obtain ⟨aSm, haSm_i, haSm_d⟩ := (Fℚ.relativeMVSES ℚ A B).exists_snakeLift _ hz_d (bA, bB) hb
      -- Lift `[aSm]` back along `relUnionToSmallEquiv` to a `ℚ`-cocycle `zAB`:
      let wAB := (Fℚ.relUnionToSmallEquiv ℚ A B (m + 1)).symm
        ((Fℚ.smallUnionRelativeComplex ℚ A B).mkClass aSm haSm_d)
      obtain ⟨zAB, hzAB⟩ := Submodule.Quotient.mk_surjective _ wAB
      have hδQ : (Fℚ.relativeMVSES ℚ A B).δ m
          (Fℚ.relativeCast ℚ hAB_inf.symm m (Submodule.Quotient.mk z)) =
          (Fℚ.smallUnionRelativeComplex ℚ A B).mkClass aSm haSm_d :=
        (Fℚ.relativeMVSES ℚ A B).δ_mk hz_d hb haSm_i haSm_d
      -- Push `aSm`, `bA`, `bB` to `ℂ` via `Rat.cast`:
      let fSm (r : ℕ) (φ : (Fℚ.smallUnionRelativeComplex ℚ A B).obj r) :
          (Fℂ.smallUnionRelativeComplex ℂ A B).obj r :=
        ⟨fun σ ↦ (φ.val ⟨σ.val, trivial⟩ : ℂ), fun σ hσ ↦ by
          dsimp only
          rw [show φ.val ⟨σ.val, trivial⟩ = 0 from φ.prop ⟨σ.val, trivial⟩ hσ, Rat.cast_zero]⟩
      have hfSm_d : ∀ r φ, (Fℂ.smallUnionRelativeComplex ℂ A B).d r (fSm r φ) =
          fSm (r + 1) ((Fℚ.smallUnionRelativeComplex ℚ A B).d r φ) := fun r φ ↦
        Subtype.ext (funext fun σ ↦ by
          change (∑ i : Fin (r + 2), ((-1 : ℂ) ^ i.val) * (φ.val _ : ℂ)) =
            Rat.cast (∑ i : Fin (r + 2), ((-1 : ℚ) ^ i.val) * φ.val _)
          rw [Rat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]; rfl)
      have haSmC_d : (Fℂ.smallUnionRelativeComplex ℂ A B).d (m + 1) (fSm (m + 1) aSm) = 0 := by
        rw [hfSm_d, haSm_d]
        apply Subtype.ext; funext σ; exact Rat.cast_zero
      -- Relate `fSm (m + 1) aSm` and `relativeRatToSmoothFun zAB` in `H^{m+1}`:
      have haSm_eq_zAB : (Fℚ.relUnionToSmallHom ℚ A B).cohom (m + 1) (Submodule.Quotient.mk zAB) =
          (Fℚ.smallUnionRelativeComplex ℚ A B).mkClass aSm haSm_d := by
        rw [hzAB]; exact (Fℚ.relUnionToSmallEquiv ℚ A B (m + 1)).apply_symm_apply _
      have hC_rel : (Fℂ.relUnionToSmallEquiv ℂ A B (m + 1))
          (relativeSingularToSmoothSingular E M ((A ⊔ B : Opens M) : Set M) (m + 1)
            (c ⊗ₜ[ℚ] Submodule.Quotient.mk zAB)) =
          c • (Fℂ.smallUnionRelativeComplex ℂ A B).mkClass (fSm (m + 1) aSm) haSmC_d := by
        rw [(Fℚ.relativeCochainComplex ℚ _).mk_eq_mkClass zAB,
          relativeSingularToSmoothSingular_tmul, map_smul]
        congr 1
        rw [← sub_eq_zero]
        have hzAB_sm : (Fℚ.smallUnionRelativeComplex ℚ A B).d (m + 1)
            ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val) = 0 := by
          rw [(Fℚ.relUnionToSmallHom ℚ A B).comm,
            show (Fℚ.relativeCochainComplex ℚ ((A ⊔ B : Opens M) : Set M)).d (m + 1) zAB.val = 0
              from zAB.prop, map_zero]
        have hQ_sub : ((Fℚ.smallUnionRelativeComplex ℚ A B).mkClass
            ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val) hzAB_sm) -
            (Fℚ.smallUnionRelativeComplex ℚ A B).mkClass aSm haSm_d = 0 :=
          sub_eq_zero.mpr haSm_eq_zAB
        dsimp only [SimpleCochainComplex.mkClass] at hQ_sub
        rw [← Submodule.Quotient.mk_sub] at hQ_sub
        have hQ_sub_d : (Fℚ.smallUnionRelativeComplex ℚ A B).d (m + 1)
            ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val - aSm) = 0 := by
          rw [map_sub, hzAB_sm, haSm_d, sub_self]
        have hQ_sub' : (Fℚ.smallUnionRelativeComplex ℚ A B).mkClass
            ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val - aSm) hQ_sub_d = 0 := hQ_sub
        obtain ⟨η, hη⟩ :=
          ((Fℚ.smallUnionRelativeComplex ℚ A B).mkClass_eq_zero_succ hQ_sub_d).mp hQ_sub'
        have hsubC_d : (Fℂ.smallUnionRelativeComplex ℂ A B).d (m + 1)
            (fSm (m + 1) ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val) -
              fSm (m + 1) aSm) = 0 := by
          rw [map_sub, hfSm_d, hzAB_sm, haSmC_d, sub_zero]
          apply Subtype.ext; funext σ; exact Rat.cast_zero
        change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = 0
        rw [← Submodule.Quotient.mk_sub]
        change (Fℂ.smallUnionRelativeComplex ℂ A B).mkClass
            (fSm (m + 1) ((Fℚ.relUnionToSmallHom ℚ A B).f (m + 1) zAB.val) - fSm (m + 1) aSm)
            hsubC_d = 0
        rw [(Fℂ.smallUnionRelativeComplex ℂ A B).mkClass_eq_zero_succ]
        refine ⟨fSm m η, ?_⟩
        rw [hfSm_d, hη]
        apply Subtype.ext; funext σ
        exact Rat.cast_sub _ _
      -- Compute LHS (`compactMV_δ` on `c • [z]_ℂ`):
      have hLHS_in : hM_map m
          (c ⊗ₜ[ℚ] Fℚ.relativeToCompact ℚ (hKU.union hKV) m (Submodule.Quotient.mk z)) =
          Fℂ.relativeToCompact ℂ (hKU.union hKV) m
            (relativeSingularToSmoothSingular E M (K_U ∪ K_V)ᶜ m
              (c ⊗ₜ[ℚ] Submodule.Quotient.mk z)) := by
        dsimp only [hM_map]
        rw [(Fℚ.relativeCochainComplex ℚ _).mk_eq_mkClass z, SimplexFamily.relativeToCompact,
          SimpleCochainHom.cohom_mk, compactSingularToSmoothSingular_tmul,
          relativeSingularToSmoothSingular_tmul, map_smul]; rfl
      rw [hLHS_in, Fℂ.compactMV_δ_relativeToCompact ℂ hUV hKU hKV hKU_sub hKV_sub m]
      -- Compute `δC` on `c ⊗ₜ [z]`:
      have hδC_val : δC m
          (c ⊗ₜ[ℚ] Fℚ.relativeToCompact ℚ (hKU.union hKV) m (Submodule.Quotient.mk z)) =
          c ⊗ₜ[ℚ] Fℚ.compactMV_δOn ℚ U V hKU hKV hKU_sub hKV_sub m (Submodule.Quotient.mk z) := by
        change c ⊗ₜ[ℚ] Fℚ.compactMV_δ ℚ hUV m _ = _
        rw [Fℚ.compactMV_δ_relativeToCompact ℚ hUV hKU hKV hKU_sub hKV_sub m]
      rw [hδC_val]
      dsimp only [SimplexFamily.compactMV_δOn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      dsimp only [wAB, A, B] at hzAB hδQ
      rw [hδQ, ← hzAB]
      have hδ_C_eq : (Fℂ.relativeMVSES ℂ A B).δ m
          (Fℂ.relativeCast ℂ hAB_inf.symm m
            (relativeSingularToSmoothSingular E M (K_U ∪ K_V)ᶜ m
              (c ⊗ₜ[ℚ] Submodule.Quotient.mk z))) =
          c • (Fℂ.smallUnionRelativeComplex ℂ A B).mkClass (fSm (m + 1) aSm) haSmC_d := by
        rw [(Fℚ.relativeCochainComplex ℚ _).mk_eq_mkClass z,
          relativeSingularToSmoothSingular_tmul, map_smul, map_smul]
        congr 1
        refine (Fℂ.relativeMVSES ℂ A B).δ_mk
          (hc := by
            apply Subtype.ext; funext σ
            have h0 : ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
                z.val.val ⟨(Fℂ.face i σ).val, trivial⟩ = 0 :=
              congrFun (congrArg Subtype.val
                (show (Fℚ.relativeCochainComplex ℚ (K_U ∪ K_V)ᶜ).d m z.val = 0 from z.prop))
                ⟨σ.val, trivial⟩
            change ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
                (z.val.val ⟨(Fℂ.face i σ).val, trivial⟩ : ℂ) = 0
            have hcast : (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
                (z.val.val ⟨(Fℂ.face i σ).val, trivial⟩ : ℂ)) =
                Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
                  z.val.val ⟨(Fℂ.face i σ).val, trivial⟩) := by
              rw [Rat.cast_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
            rw [hcast, h0, Rat.cast_zero])
          (b := (relativeRatToSmoothFun E M (A : Set M) m bA,
                 relativeRatToSmoothFun E M (B : Set M) m bB)) ?_ ?_ haSmC_d
        · apply Subtype.ext; funext σ
          have h := congrFun (congrArg Subtype.val hb) ⟨σ.val, trivial⟩
          change (bA.val ⟨σ.val, trivial⟩ : ℂ) - (bB.val ⟨σ.val, trivial⟩ : ℂ) =
            (z.val.val ⟨σ.val, trivial⟩ : ℂ)
          rw [← Rat.cast_sub]; exact congrArg Rat.cast h
        · refine Prod.ext (Subtype.ext (funext fun σ ↦ ?_)) (Subtype.ext (funext fun σ ↦ ?_))
          · have h : aSm.val ⟨σ.val, trivial⟩ =
                ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) * bA.val ⟨(Fℂ.face i σ).val, trivial⟩ :=
              congrFun (congrArg (fun p ↦ p.1.val) haSm_i) ⟨σ.val, trivial⟩
            change (aSm.val ⟨σ.val, trivial⟩ : ℂ) =
              ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) * (bA.val ⟨(Fℂ.face i σ).val, trivial⟩ : ℂ)
            rw [h, Rat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
          · have h : aSm.val ⟨σ.val, trivial⟩ =
                ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) * bB.val ⟨(Fℂ.face i σ).val, trivial⟩ :=
              congrFun (congrArg (fun p ↦ p.2.val) haSm_i) ⟨σ.val, trivial⟩
            change (aSm.val ⟨σ.val, trivial⟩ : ℂ) =
              ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) * (bB.val ⟨(Fℂ.face i σ).val, trivial⟩ : ℂ)
            rw [h, Rat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      rw [hδ_C_eq, ← hC_rel, LinearEquiv.symm_apply_apply]
      dsimp only [hUV_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(Fℚ.relativeCochainComplex ℚ _).mk_eq_mkClass zAB,
        relativeSingularToSmoothSingular_tmul, map_smul, map_smul, map_smul, map_smul,
        Fℚ.excisionEquiv_apply, Fℂ.excisionEquiv_apply]
      have hC_UV_pre : IsCompact ((Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' (K_U ∩ K_V)) :=
        isCompact_preimage_opens (U ⊓ V) hKUV hKUV_sub
      let qUV : ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).obj (m + 1) :=
        ((contSimplexFamily (U ⊓ V : Opens M)).relativeToCompactHom ℚ hC_UV_pre).f (m + 1)
          ((Fℚ.openPullbackRelativeHom ℚ (U ⊓ V) (K_U ∩ K_V)ᶜ).f (m + 1)
            ((Fℚ.relativeMonoHom ℚ hAB_sup.superset).f (m + 1) zAB.val))
      have hqUV : ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).d (m + 1) qUV =
          0 := by
        change ((Fℚ.restrictOpens (U ⊓ V)).compactCochainComplex ℚ).d (m + 1)
          (((Fℚ.restrictOpens (U ⊓ V)).relativeToCompactHom ℚ hC_UV_pre).f (m + 1)
            ((Fℚ.openPullbackRelativeHom ℚ (U ⊓ V) (K_U ∩ K_V)ᶜ).f (m + 1)
              ((Fℚ.relativeMonoHom ℚ hAB_sup.superset).f (m + 1) zAB.val))) = 0
        rw [SimpleCochainHom.comm, SimpleCochainHom.comm, SimpleCochainHom.comm,
          show (Fℚ.relativeCochainComplex ℚ ((A ⊔ B : Opens M) : Set M)).d (m + 1) zAB.val = 0
            from zAB.prop, map_zero, map_zero, map_zero]
      change _ = (smoothRestrictOpensCompactEquiv E (U ⊓ V) (m + 1)).symm
          (compactSingularToSmoothSingular E (U ⊓ V : Opens M) (m + 1)
            (c ⊗ₜ[ℚ] ((contSimplexFamily (U ⊓ V : Opens M)).compactCochainComplex ℚ).mkClass
              qUV hqUV))
      rw [compactSingularToSmoothSingular_tmul, map_smul]; rfl
  -- Apply the algebraic Five Lemma uniformly for ALL `k : ℕ`!
  have hUV_bij : ∀ m, Function.Bijective (hUV_map m) := fun m ↦
    (smoothRestrictOpensCompactEquiv E (U ⊓ V) m).symm.bijective.comp
      ((hUV_inter m).comp
        (LinearEquiv.baseChange ℚ ℂ _ _ (contRestrictOpensCompactEquiv (U ⊓ V) m)).bijective)
  have hProd_bij : ∀ m, Function.Bijective (hProd_map m) := fun m ↦
    (Function.Bijective.prodMap
      ((smoothRestrictOpensCompactEquiv E U m).symm.bijective.comp
        ((hU m).comp
          (LinearEquiv.baseChange ℚ ℂ _ _ (contRestrictOpensCompactEquiv U m)).bijective))
      ((smoothRestrictOpensCompactEquiv E V m).symm.bijective.comp
        ((hV m).comp
          (LinearEquiv.baseChange ℚ ℂ _ _ (contRestrictOpensCompactEquiv V m)).bijective))).comp
      (TensorProduct.prodRight ℚ ℂ ℂ _ _).bijective
  exact five_lemma_bijective
    (hex_ip k) (hex_pδ k) (hex_δi k)
    (Fℂ.compactMV_exact_i_p ℂ hUV k) (Fℂ.compactMV_exact_p_δ ℂ hUV k)
    (Fℂ.compactMV_exact_δ_i ℂ hUV k)
    (hcomm_i k) (hcomm_p k) (hcomm_δ k) (hcomm_i (k + 1))
    (hUV_bij k).2 (hProd_bij k) (hUV_bij (k + 1)) (hProd_bij (k + 1)).1

/-- **Top-Degree Vanishing Step for Compactly Supported `C^∞` de Rham Cohomology**:
if `H^k_{c,dR}(U)`, `H^k_{c,dR}(V)`, and `H^{k+1}_{c,dR}(U ⊓ V)` are `Subsingleton`, then
`H^k_{c,dR}(M)` is `Subsingleton`! -/
theorem compactDeRhamMV_subsingleton_of_sides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    [Subsingleton (CompactCInfDeRhamCohomology E U k)]
    [Subsingleton (CompactCInfDeRhamCohomology E V k)]
    [Subsingleton (CompactCInfDeRhamCohomology E (U ⊓ V : Opens M) (k + 1))] :
    Subsingleton (CompactCInfDeRhamCohomology E M k) := by
  let S := compactDeRhamMVSES E hUV
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  have hδ0 : S.δ k x = 0 := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (S.exact_p_δ k x).mp hδ0
  have : Subsingleton
      (((compactCInfDeRhamComplex E U).prod (compactCInfDeRhamComplex E V)).H k) :=
    ((compactCInfDeRhamComplex E U).prodCohomEquiv
      (compactCInfDeRhamComplex E V) k).toEquiv.subsingleton
  rw [← hb, Subsingleton.elim b 0, map_zero]

/-- **Top-Degree Surjectivity Step for Compactly Supported `C^∞` de Rham Cohomology**:
if `H^{k+1}_{c,dR}(U ⊓ V)` is `Subsingleton`, then
`(x, y) ↦ j_{U*} x - j_{V*} y : H^k_{c,dR}(U) × H^k_{c,dR}(V) → H^k_{c,dR}(M)` is SURJECTIVE! -/
theorem compactDeRhamMV_surjective_of_inter_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    [Subsingleton (CompactCInfDeRhamCohomology E (U ⊓ V : Opens M) (k + 1))] :
    Function.Surjective (fun p : CompactCInfDeRhamCohomology E U k ×
        CompactCInfDeRhamCohomology E V k ↦
      compactCInfExtendByZero E U k p.1 - compactCInfExtendByZero E V k p.2) := by
  let S := compactDeRhamMVSES E hUV
  let eProd := (compactCInfDeRhamComplex E U).prodCohomEquiv (compactCInfDeRhamComplex E V) k
  intro x
  obtain ⟨b, hb⟩ := (S.exact_p_δ k x).mp (Subsingleton.elim _ _)
  refine ⟨eProd b, ?_⟩
  rw [← hb]
  obtain ⟨⟨⟨a, c⟩, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_sub]
  congr 1

end HodgeConjecture.Cohomology



