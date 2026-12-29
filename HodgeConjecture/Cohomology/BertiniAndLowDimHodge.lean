/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ChowHypersurfaceLefschetzOneOne

/-!
# Phase 26B (Module 26B-4): Bertini Smooth Hyperplane Section and Unconditional `p = d - 1`, `d ≤ 3`,
# `d ≥ 4` Counterexample Lower Bound & Unconditional Phantom Reduction

This module completes Phase 26B by building upon the unconditional Lefschetz `(1, 1)`
theorem (`clay_lefschetz_one_one_unconditional`) proved in `ChowHypersurfaceLefschetzOneOne.lean` and
the global Poincaré–Lelong formula (`poincare_lelong_global_section`):

1. **Singular Cohomology Unit `1_X` and Codimension-0 Decomposition**:
   - `singularCohomologyPullback_cupUnit`,
   - `rationalSingularCupUnit_eq_sum_codimZero`: `1_X = ∑_{η ∈ S₀(X)} cl_0([η])`.
2. **Bertini Transversality Theorem (`exists_smooth_hyperplane_coeffs`)**:
   - Proves that singular hyperplane coefficients on compact `X(ℂ)` have Lebesgue measure
     zero in `ℂ^{N+1}` (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`).
3. **Smooth Projective Bertini Hyperplane Section (`exists_smooth_hyperplane_section_bertini`)**:
   - For every irreducible smooth projective `(d'+1)`-dimensional `X / Spec ℂ` and embedding `e : X ↪ ℙ^N_ℂ`,
     constructs a smooth projective closed subscheme `i : Y ↪ X` (`SmoothOfRelativeDimension d'`,
     `IsProjectiveOverSpecC`) satisfying `i_*(1_Y) = e.hyperplaneClass`.
4. **Unconditional Official Clay Millennium Results (Zero Free Fields)**:
   - `satisfiesClayHodgeConjectureAt_pred_dim_unconditional` (`∀ d ≥ 1, p = d - 1`),
   - `clayHodgeConjecture_of_dim_le_three_unconditional` (`∀ d ≤ 3, ∀ p`),
   - `clay_counterexample_must_have_dim_ge_four_unconditional` (`d ≥ 4 ∧ 2 ≤ p ≤ d - 2`),
   - `clayMillennium_of_no_smoothMorphism_phantom_unconditional`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Statement HodgeConjecture.Cycles HodgeConjecture.Research
open CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Topology Simplicial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Singular Cohomology Unit `1_X` and Codimension-0 Cycle Decomposition ===

section CohomologyUnitAndCodimZero

/-- Pullback of `rationalSingularCupUnit` along any continuous map `f : T₁ ⟶ T₂` is
`rationalSingularCupUnit T₁`. -/
theorem singularCohomologyPullback_cupUnit {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) :
    singularCohomologyPullback f 0 (rationalSingularCupUnit T₂) = rationalSingularCupUnit T₁ := by
  dsimp only [rationalSingularCupUnit]
  rw [← singularCohomologyEquivRational_pullback]
  rfl

/-- Constant continuous `0`-simplex at a point `x : M`. -/
private def ptZeroSimplex' (M : Type u) [TopologicalSpace M] (x : M) :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0)) :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ x)

/-- Point value of a continuous `0`-simplex on `M`. -/
private def valOfZeroSimplex' {M : Type u} [TopologicalSpace M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0))) : M :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0)) σ)
    (Convexity.StdSimplex.single (0 : Fin 1))

private lemma zeroSimplex_eq_ptZeroSimplex' {M : Type u} [TopologicalSpace M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk 0))) :
    σ = ptZeroSimplex' M (valOfZeroSimplex' σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))).injective
  dsimp only [ptZeroSimplex', valOfZeroSimplex']
  rw [Equiv.apply_symm_apply]
  ext t
  have ht : t = Convexity.StdSimplex.single (0 : Fin 1) :=
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))) _ _
  rw [ht]; rfl

/-- Evaluation of a degree-`0` class `α ∈ RationalSingularCohomology (TopCat.of M) 0` at a point
`x : M`. -/
private def evalRationalCohomZero' {M : Type u} [TopologicalSpace M]
    (α : RationalSingularCohomology (TopCat.of M) 0) (x : M) : ℚ :=
  let z := ((contCohomEquivRationalSingular M 0).symm α).out
  z.val ⟨ptZeroSimplex' M x, trivial⟩

private lemma evalRationalCohomZero'_mk {M : Type u} [TopologicalSpace M]
    (z : ((contSimplexFamily M).cochainComplex ℚ).Z 0) (x : M) :
    evalRationalCohomZero' (contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk z)) x =
      z.val ⟨ptZeroSimplex' M x, trivial⟩ := by
  dsimp only [evalRationalCohomZero']
  rw [(contCohomEquivRationalSingular M 0).symm_apply_apply]
  have hEq : (Submodule.Quotient.mk z :
      ((contSimplexFamily M).cochainComplex ℚ).H 0).out = z := by
    have hq : (Submodule.Quotient.mk (Submodule.Quotient.mk z :
        ((contSimplexFamily M).cochainComplex ℚ).H 0).out :
        ((contSimplexFamily M).cochainComplex ℚ).H 0) = Submodule.Quotient.mk z :=
      Quotient.out_eq _
    rw [Submodule.Quotient.eq, SimpleCochainComplex.B, Submodule.mem_bot, sub_eq_zero] at hq
    exact hq
  rw [hEq]

private lemma evalRationalCohomZero'_ext {M : Type u} [TopologicalSpace M]
    {α β : RationalSingularCohomology (TopCat.of M) 0}
    (h : ∀ x : M, evalRationalCohomZero' α x = evalRationalCohomZero' β x) : α = β := by
  apply (contCohomEquivRationalSingular M 0).symm.injective
  obtain ⟨za, hza⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm α)
  obtain ⟨zb, hzb⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm β)
  have hα : α = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk za) := by
    rw [hza]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply α).symm
  have hβ : β = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk zb) := by
    rw [hzb]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply β).symm
  rw [← hza, ← hzb]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
  have hpt : σ = ⟨ptZeroSimplex' M (valOfZeroSimplex' σ.val), trivial⟩ :=
    Subtype.ext (zeroSimplex_eq_ptZeroSimplex' σ.val)
  rw [hpt]
  have hx := h (valOfZeroSimplex' σ.val)
  rw [hα, hβ, evalRationalCohomZero'_mk, evalRationalCohomZero'_mk] at hx
  exact hx

private lemma evalRationalCohomZero'_add {M : Type u} [TopologicalSpace M]
    (α β : RationalSingularCohomology (TopCat.of M) 0) (x : M) :
    evalRationalCohomZero' (α + β) x = evalRationalCohomZero' α x + evalRationalCohomZero' β x := by
  obtain ⟨za, hza⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm α)
  obtain ⟨zb, hzb⟩ := Submodule.Quotient.mk_surjective _
    ((contCohomEquivRationalSingular M 0).symm β)
  have hα : α = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk za) := by
    rw [hza]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply α).symm
  have hβ : β = contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk zb) := by
    rw [hzb]; exact ((contCohomEquivRationalSingular M 0).apply_symm_apply β).symm
  rw [hα, hβ, ← map_add, ← Submodule.Quotient.mk_add, evalRationalCohomZero'_mk,
    evalRationalCohomZero'_mk, evalRationalCohomZero'_mk]
  rfl

private lemma evalRationalCohomZero'_zero {M : Type u} [TopologicalSpace M] (x : M) :
    evalRationalCohomZero' (0 : RationalSingularCohomology (TopCat.of M) 0) x = 0 := by
  have h0 : (0 : RationalSingularCohomology (TopCat.of M) 0) =
      contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk 0) := by
    rw [Submodule.Quotient.mk_zero, map_zero]
  rw [h0, evalRationalCohomZero'_mk]; rfl

private lemma evalRationalCohomZero'_sum {M : Type u} [TopologicalSpace M]
    {ι : Type*} (s : Finset ι) (f : ι → RationalSingularCohomology (TopCat.of M) 0) (x : M) :
    evalRationalCohomZero' (∑ i ∈ s, f i) x = ∑ i ∈ s, evalRationalCohomZero' (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRationalCohomZero'_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalRationalCohomZero'_add, ih]

private lemma evalRationalCohomZero'_unit {M : Type u} [TopologicalSpace M] (x : M) :
    evalRationalCohomZero' (rationalSingularCupUnit (TopCat.of M)) x = 1 := by
  let z1 : ((contSimplexFamily M).cochainComplex ℚ).Z 0 :=
    ⟨fun _ ↦ (1 : ℚ), by
      funext σ
      change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
      rw [Fin.sum_univ_two]; norm_num⟩
  have heq : rationalSingularCupUnit (TopCat.of M) =
      contCohomEquivRationalSingular M 0 (Submodule.Quotient.mk z1) := by
    dsimp only [rationalSingularCupUnit, contCohomEquivRationalSingular]
    change _ = singularCohomologyEquivRational (TopCat.of M) 0
      ((singularCohomologyGroupEquivFamily M 0).symm (Submodule.Quotient.mk z1))
    refine congrArg (singularCohomologyEquivRational (TopCat.of M) 0) ?_
    apply (singularCohomologyGroupEquivFamily M 0).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [heq, evalRationalCohomZero'_mk]

open Classical in
private lemma evalRationalCohomZero'_irreducibleCycleClass
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (η : X) (hη : Order.coheight η = ((0 : ℕ) : ℕ∞))
    (hsm : SmoothOfRelativeDimension d (subvarietyToSpecC toSpecC η))
    (x : ComplexPoints toSpecC) :
    evalRationalCohomZero'
        (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) x =
      if x ∈ subvarietyComplexPoints toSpecC η then 1 else 0 := by
  let M := ComplexPoints toSpecC
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Z_pts := subvarietyComplexPoints toSpecC η
  have hsing_empty : subvarietySingSet (toSpecC := toSpecC) η = ∅ := by
    ext y
    simp only [subvarietySingSet, Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro z hz _
    have hsm_all : subvarietySmoothLocus (toSpecC := toSpecC) η = ⊤ :=
      Scheme.Hom.smoothLocus_eq_top_iff.mpr hsm.smooth
    rw [hsm_all] at hz
    exact hz trivial
  have hxU₀ : x ∈ U₀ := by
    change x.toSchemePoint ∉ subvarietySingSet (toSpecC := toSpecC) η
    rw [hsing_empty]; exact Set.notMem_empty _
  let xU : U₀ := ⟨x, hxU₀⟩
  let τ : (contSimplexFamily M).RelativeCohomology ℚ Z_ptsᶜ 0 :=
    subvarietyThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη
  let τ₀ : (contSimplexFamily U₀).RelativeCohomology ℚ (Subtype.val ⁻¹' Z_ptsᶜ) 0 :=
    subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη
  have hτ_pull :
      SimplexFamily.contRestrictOpensRelativeEquiv ℚ U₀ Z_ptsᶜ 0
        ((contSimplexFamily M).openPullbackRelative ℚ U₀ Z_ptsᶜ 0 τ) = τ₀ :=
    (subvariety_excision_singularLocus_equiv (d := d) (p := 0) (toSpecC := toSpecC)
      η hη).apply_symm_apply τ₀
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
  have hZ_open : IsOpen (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
    obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0) η hη y.val hy_sm
    refine ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source, fun y' hy' ↦ ?_,
      Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal, Φ.mem_source⟩
    exact (Φ.mem_subvariety_iff y'.val hy').mpr (Subsingleton.elim _ _)
  let U_Z : Opens U₀ := ⟨Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts, hZ_open⟩
  have hcov0 : U_Z ⊔ A₀ = ⊤ := by
    apply Opens.ext; ext y
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    exact Classical.em (y.val ∈ Z_pts)
  have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun p ↦ p.prop.2 p.prop.1⟩
  have : Subsingleton (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
    ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty ℚ _ 0
  let one_Z : ((contSimplexFamily U₀).restrictOpens U_Z).RelativeCohomology ℚ
      (Subtype.val ⁻¹' (A₀ : Set U₀)) 0 :=
    Submodule.Quotient.mk ⟨⟨fun _ ↦ 1, fun σ hσ ↦ by
      obtain ⟨q, hq⟩ := (((contSimplexFamily U₀).restrictOpens U_Z).simplexRange_nonempty σ)
      exact ((hσ hq) q.prop).elim⟩, by
      apply Subtype.ext; funext σ
      change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
      rw [Fin.sum_univ_two]; norm_num⟩
  have hτ₀_spec :
      (contSimplexFamily U₀).openPullbackRelative ℚ U_Z (A₀ : Set U₀) 0 τ₀ = one_Z ∧
      (contSimplexFamily U₀).openPullbackRelative ℚ A₀ (A₀ : Set U₀) 0 τ₀ = 0 := by
    dsimp only [τ₀, subvarietySmoothThomClass]
    exact ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
      one_Z 0 (Subsingleton.elim _ _)).choose_spec.1
  obtain ⟨z_rel, hz_rel⟩ := Submodule.Quotient.mk_surjective _ τ
  let z_fn : (contSimplexFamily M).RelativeCochains ℚ Z_ptsᶜ 0 := z_rel.val
  have hclass : irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη =
      contCohomEquivRationalSingular M 0
        (Submodule.Quotient.mk ⟨z_fn.val, by
          funext σ
          exact congrFun (congrArg Subtype.val z_rel.prop) σ⟩) := by
    change contCohomEquivRationalSingular M 0
      (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom 0 τ) = _
    rw [← hz_rel]; rfl
  rw [hclass, evalRationalCohomZero'_mk]
  by_cases hxZ : x ∈ subvarietyComplexPoints toSpecC η
  · simp only [hxZ, ↓reduceIte]
    have hpull_UZ :
        (contSimplexFamily U₀).openPullbackRelative ℚ U_Z (A₀ : Set U₀) 0
          (SimplexFamily.contRestrictOpensRelativeEquiv ℚ U₀ Z_ptsᶜ 0
            ((contSimplexFamily M).openPullbackRelative ℚ U₀ Z_ptsᶜ 0
              (Submodule.Quotient.mk z_rel))) = one_Z := by
      rw [hz_rel, hτ_pull]; exact hτ₀_spec.1
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hpull_UZ
    rw [Submodule.Quotient.eq, SimpleCochainComplex.B, Submodule.mem_bot, sub_eq_zero] at hpull_UZ
    let xZ : U_Z := ⟨xU, hxZ⟩
    let σUZ : ((contSimplexFamily U₀).restrictOpens U_Z).Simplex 0 :=
      ⟨ptZeroSimplex' U_Z xZ, trivial⟩
    exact congrFun (congrArg Subtype.val (congrArg Subtype.val hpull_UZ)) σUZ
  · simp only [hxZ, ↓reduceIte]
    exact z_fn.prop ⟨ptZeroSimplex' M x, trivial⟩ fun q hq ↦ by
      obtain ⟨t, rfl⟩ := hq
      exact hxZ

/-- **Fundamental-Class Decomposition of `1_X`**:
On ANY smooth complex projective variety `X / Spec ℂ` (not necessarily connected or irreducible),
`1_X = rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC))` equals the exact sum of the
codimension-`0` irreducible component fundamental classes `∑_{η ∈ S₀} cl_0([η])`! -/
theorem rationalSingularCupUnit_eq_sum_codimZero {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (S₀ : Finset X)
    (hS₀ : ∀ η : X, η ∈ S₀ ↔ Order.coheight η = ((0 : ℕ) : ℕ∞)) :
    rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC)) =
      ∑ η : S₀, irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
        η.val ((hS₀ η.val).mp η.prop) := by
  classical
  obtain ⟨_, huniq, _, hsmooth⟩ :=
    minimalPoints_partition_and_smooth (d := d) (toSpecC := toSpecC)
  symm
  apply evalRationalCohomZero'_ext; intro x
  rw [evalRationalCohomZero'_sum, evalRationalCohomZero'_unit]
  obtain ⟨η₀, ⟨hη₀M, hxη₀⟩, hη₀_uniq⟩ := huniq x.toSchemePoint
  have hη₀S : η₀ ∈ S₀ := (hS₀ η₀).mpr hη₀M
  rw [Finset.sum_eq_single (⟨η₀, hη₀S⟩ : S₀)]
  · rw [evalRationalCohomZero'_irreducibleCycleClass η₀ hη₀M (hsmooth η₀ hη₀M) x]
    have hxZ : x ∈ subvarietyComplexPoints toSpecC η₀ := by
      rw [subvarietyComplexPoints_eq_preimage]; exact hxη₀
    simp [hxZ]
  · intro η _ hne
    rw [evalRationalCohomZero'_irreducibleCycleClass η.val ((hS₀ η.val).mp η.prop)
      (hsmooth η.val ((hS₀ η.val).mp η.prop)) x]
    have hnot : x ∉ subvarietyComplexPoints toSpecC η.val := fun hmem ↦ by
      rw [subvarietyComplexPoints_eq_preimage] at hmem
      exact hne (Subtype.ext (hη₀_uniq η.val ⟨(hS₀ η.val).mp η.prop, hmem⟩))
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

end CohomologyUnitAndCodimZero

-- === SECTION 2: Bertini Transversality Theorem (Measure-Zero Argument) ===

section BertiniTransversality

/-- **Measure-Zero Bertini Transversality for Linear Hyperplane Sections**:
For EVERY smooth complex projective variety `X / Spec ℂ` of positive dimension `d' + 1` and EVERY
projective embedding `e : ProjectiveEmbedding toSpecC`, there exists a nonzero linear form
`a : Fin (e.ambientDim + 1) → ℂ` (`a ≠ 0`) whose global section
`s_a = linearHyperplaneSection e a ∈ H⁰(X(ℂ), 𝒪_X(1))` vanishes **transversely** at every point
of `X(ℂ)`: whenever `s_a.localVal i x = 0`, its complex derivative in every chart is nonzero! -/
private theorem exists_smooth_hyperplane_coeffs {X : Scheme.{u}} {d' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (d' + 1) toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace (d' + 1) toSpecC
    letI := smoothProjectiveIsManifold (d' + 1) toSpecC
    ∃ a : Fin (e.ambientDim + 1) → ℂ, a ≠ 0 ∧
      ∀ (x : ComplexPoints toSpecC) (i : Fin (e.ambientDim + 1))
        (_hi : x ∈ (HermHolLineBundle.hyperplane (d := d' + 1) e).cover i)
        (c : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin (d' + 1) → ℂ))
        (_hc : c ∈ atlas (Fin (d' + 1) → ℂ) (ComplexPoints toSpecC))
        (_hx : x ∈ c.source),
        (linearHyperplaneSection (d := d' + 1) e a).localVal i x = 0 →
        fderiv ℂ (fun w ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i (c.symm w))
          (c x) ≠ 0 := by
  classical
  let _ := smoothProjectiveChartedSpace (d' + 1) toSpecC
  let _ := smoothProjectiveIsManifold (d' + 1) toSpecC
  let M := ComplexPoints toSpecC
  let N := e.ambientDim
  let H := HermHolLineBundle.hyperplane (d := d' + 1) e
  let ι := e.holomorphicImmersion (d := d' + 1)
  let f := ι.toHolomorphicMap
  by_cases hM_emp : IsEmpty M
  · refine ⟨Pi.single 0 (1 : ℂ), ?_, fun x ↦ (hM_emp.false x).elim⟩
    intro h0
    have h1 := congrFun h0 0
    simp at h1
  rw [not_isEmpty_iff] at hM_emp
  -- Invariance of vanishing-with-zero-derivative across charts `(i, c)`:
  have hvan_invar : ∀ (a : Fin (N + 1) → ℂ) (x : M) (i₁ i₂ : Fin (N + 1))
      (hi₁ : x ∈ H.cover i₁) (hi₂ : x ∈ H.cover i₂)
      (c₁ c₂ : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ))
      (hc₁ : c₁ ∈ atlas (Fin (d' + 1) → ℂ) M) (hc₂ : c₂ ∈ atlas (Fin (d' + 1) → ℂ) M)
      (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source),
      (linearHyperplaneSection (d := d' + 1) e a).localVal i₁ x = 0 →
      fderiv ℂ (fun w ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i₁ (c₁.symm w))
        (c₁ x) = 0 →
      (linearHyperplaneSection (d := d' + 1) e a).localVal i₂ x = 0 ∧
      fderiv ℂ (fun w ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i₂ (c₂.symm w))
        (c₂ x) = 0 := by
    intro a x i₁ i₂ hi₁ hi₂ c₁ c₂ hc₁ hc₂ hx₁ hx₂ hval1 hfd1
    let s := linearHyperplaneSection (d := d' + 1) e a
    have hval2 : s.localVal i₂ x = 0 := by
      rw [s.compat i₂ i₁ hi₂ hi₁, hval1, mul_zero]
    refine ⟨hval2, ?_⟩
    let φ₁ : (Fin (d' + 1) → ℂ) → ℂ := fun w ↦ s.localVal i₁ (c₁.symm w)
    let φ₂ : (Fin (d' + 1) → ℂ) → ℂ := fun w ↦ s.localVal i₂ (c₂.symm w)
    let tr : (Fin (d' + 1) → ℂ) → ℂ := fun w ↦ H.trans i₂ i₁ (c₂.symm w)
    let ch := c₂.symm.trans c₁
    have hopen_c2 : IsOpen (c₂.target ∩ c₂.symm ⁻¹' ((H.cover i₂ : Set M) ∩ (H.cover i₁ : Set M) ∩
        c₁.source)) :=
      c₂.isOpen_inter_preimage_symm (((H.cover i₂).isOpen.inter (H.cover i₁).isOpen).inter
        c₁.open_source)
    have hx_mem : c₂ x ∈ c₂.target ∩ c₂.symm ⁻¹' ((H.cover i₂ : Set M) ∩ (H.cover i₁ : Set M) ∩
        c₁.source) :=
      ⟨c₂.map_source hx₂, by
        change c₂.symm (c₂ x) ∈ ((H.cover i₂ : Set M) ∩ (H.cover i₁ : Set M)) ∩ c₁.source
        rw [c₂.left_inv hx₂]; exact ⟨⟨hi₂, hi₁⟩, hx₁⟩⟩
    have hev : φ₂ =ᶠ[𝓝 (c₂ x)] fun w ↦ tr w * φ₁ (ch w) := by
      filter_upwards [hopen_c2.mem_nhds hx_mem] with w hw
      dsimp only [φ₂, φ₁, tr, ch]
      have hw_hi2 : c₂.symm w ∈ H.cover i₂ := hw.2.1.1
      have hw_hi1 : c₂.symm w ∈ H.cover i₁ := hw.2.1.2
      have hw_c1 : c₂.symm w ∈ c₁.source := hw.2.2
      have hsym : c₁.symm (c₁ (c₂.symm w)) = c₂.symm w := c₁.left_inv hw_c1
      change s.localVal i₂ (c₂.symm w) =
        H.trans i₂ i₁ (c₂.symm w) * s.localVal i₁ (c₁.symm (c₁ (c₂.symm w)))
      rw [hsym, s.compat i₂ i₁ hw_hi2 hw_hi1]
    have htr_diff : DifferentiableAt ℂ tr (c₂ x) :=
      ((H.trans_hol i₂ i₁ c₂ hc₂).contDiffAt
        ((c₂.isOpen_inter_preimage_symm ((H.cover i₂).isOpen.inter (H.cover i₁).isOpen)).mem_nhds
          ⟨c₂.map_source hx₂, by
            change c₂.symm (c₂ x) ∈ (H.cover i₂ : Set M) ∩ (H.cover i₁ : Set M)
            rw [c₂.left_inv hx₂]; exact ⟨hi₂, hi₁⟩⟩)).differentiableAt
        (by simp)
    have hch_diff : DifferentiableAt ℂ ch (c₂ x) := by
      have hcompat : ContDiffOn ℂ ω (c₁ ∘ c₂.symm) (c₂.target ∩ c₂.symm ⁻¹' c₁.source) := by
        intro t ht
        have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin (d' + 1) → ℂ))).compatible hc₂ hc₁).1 t
          ⟨ht, ⟨t, rfl⟩⟩
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
          Set.inter_univ] using hmem
      have hopen_tr : IsOpen (c₂.target ∩ c₂.symm ⁻¹' c₁.source) :=
        c₂.isOpen_inter_preimage_symm c₁.open_source
      exact (hcompat.contDiffAt (hopen_tr.mem_nhds
        ⟨c₂.map_source hx₂, by change c₂.symm (c₂ x) ∈ c₁.source; rwa [c₂.left_inv hx₂]⟩)
        ).differentiableAt (by simp)
    have hch_pt : ch (c₂ x) = c₁ x := by
      change c₁ (c₂.symm (c₂ x)) = c₁ x; rw [c₂.left_inv hx₂]
    have hφ₁_diff : DifferentiableAt ℂ φ₁ (ch (c₂ x)) := by
      rw [hch_pt]
      exact ((s.hol i₁ c₁ hc₁).contDiffAt
        ((c₁.isOpen_inter_preimage_symm (H.cover i₁).isOpen).mem_nhds
          ⟨c₁.map_source hx₁, by
            change c₁.symm (c₁ x) ∈ H.cover i₁; rwa [c₁.left_inv hx₁]⟩)).differentiableAt (by simp)
    have hcomp_fd : HasFDerivAt (𝕜 := ℂ) (fun w ↦ φ₁ (ch w)) 0 (c₂ x) := by
      have h1 := hφ₁_diff.hasFDerivAt.comp (c₂ x) hch_diff.hasFDerivAt
      rw [hch_pt, hfd1, ContinuousLinearMap.zero_comp] at h1
      exact h1
    have hmul_fd := htr_diff.hasFDerivAt.mul hcomp_fd
    have hφ₁_zero : φ₁ (ch (c₂ x)) = 0 := by
      rw [hch_pt]; dsimp only [φ₁]; rw [c₁.left_inv hx₁]; exact hval1
    rw [hφ₁_zero, smul_zero, zero_smul, add_zero] at hmul_fd
    exact (hmul_fd.congr_of_eventuallyEq hev).fderiv
  let badAt (W : Set M) : Set (Fin (N + 1) → ℂ) :=
    {a | ∃ (x : M) (_hxW : x ∈ W) (i : Fin (N + 1)) (_hi : x ∈ H.cover i)
      (c : OpenPartialHomeomorph M (Fin (d' + 1) → ℂ)) (_hc : c ∈ atlas (Fin (d' + 1) → ℂ) M)
      (_hx : x ∈ c.source),
      (linearHyperplaneSection (d := d' + 1) e a).localVal i x = 0 ∧
      fderiv ℂ (fun w ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i (c.symm w))
        (c x) = 0}
  -- Local measure-zero bad set around EVERY point `x₀ : M`:
  have hloc_null : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ volume (badAt W) = 0 := by
    intro x₀
    obtain ⟨i₀_raw, hi₀⟩ := H.covers x₀
    let i₀ : Fin (N + 1) := i₀_raw
    let c₀ := chartAt (Fin (d' + 1) → ℂ) x₀
    have hc₀ : c₀ ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ x₀
    let w₀ := c₀ x₀
    let U₀ : Set (Fin (d' + 1) → ℂ) := c₀.target ∩ c₀.symm ⁻¹' (H.cover i₀_raw : Set M)
    have hU₀_open : IsOpen U₀ := c₀.isOpen_inter_preimage_symm (H.cover i₀_raw).isOpen
    have hw₀_U₀ : w₀ ∈ U₀ := ⟨c₀.map_source (mem_chart_source _ x₀), by
      change c₀.symm (c₀ x₀) ∈ H.cover i₀_raw; rwa [c₀.left_inv (mem_chart_source _ x₀)]⟩
    let G : (Fin (d' + 1) → ℂ) → (Fin N → ℂ) :=
      fun w ↦ projSpaceOpenChart.{u} N i₀ (f.toFun (c₀.symm w))
    let F : (Fin (d' + 1) → ℂ) → (Fin (N + 1) → ℂ) :=
      fun w ↦ Fin.insertNth (α := fun _ ↦ ℂ) i₀ (1 : ℂ) (G w)
    have hG_cd : ContDiffOn ℂ ω G U₀ := f.contDiffOn_inCharts hc₀ ⟨i₀, rfl⟩
    have hF_cd : ContDiffOn ℂ ω F U₀ := by
      refine contDiffOn_pi.mpr fun m ↦ ?_
      refine Fin.succAboveCases i₀ ?_ ?_ m
      · have hEq : (fun w ↦ F w i₀) = fun _ ↦ (1 : ℂ) := funext fun w ↦ by simp [F]
        rw [hEq]; exact contDiffOn_const
      · intro k
        have hEq : (fun w ↦ F w (i₀.succAbove k)) = fun w ↦ G w k := funext fun w ↦ by simp [F]
        rw [hEq]; exact (contDiff_apply ℂ _ k).comp_contDiffOn hG_cd
    -- Define the `(N + 1) × (d' + 2)` column linear map `L₀` at `w₀` and prove injectivity!
    let col : (Fin (d' + 1) → ℂ) → Fin (d' + 2) → (Fin (N + 1) → ℂ) := fun w ↦
      Fin.cons (F w) (fun k : Fin (d' + 1) ↦ fderiv ℂ F w (Pi.single k (1 : ℂ)))
    let L₀ : (Fin (d' + 2) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
      (Pi.basisFun ℂ (Fin (d' + 2))).constr ℂ (col w₀)
    have hL₀_single : ∀ j : Fin (d' + 2), L₀ (Pi.single j 1) = col w₀ j := fun j ↦ by
      dsimp only [L₀]
      rw [← Pi.basisFun_apply (R := ℂ) (η := Fin (d' + 2)), Module.Basis.constr_basis]
    have hL₀_inj : Function.Injective L₀ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_sum : ∑ j : Fin (d' + 2), v j • col w₀ j = 0 := by
        have h1 : v = ∑ j : Fin (d' + 2), v j • Pi.single j (1 : ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [h1, map_sum] at hv
        simpa only [map_smul, hL₀_single] using hv
      rw [Fin.sum_univ_succ] at hv_sum
      have hFi_const : ∀ u : Fin (d' + 1) → ℂ, (fderiv ℂ F w₀ u) i₀ = 0 := fun u ↦ by
        have hcoord : HasFDerivAt (fun w ↦ F w i₀)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i₀).comp (fderiv ℂ F w₀)) w₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i₀).hasFDerivAt.comp w₀
            ((hF_cd.contDiffAt (hU₀_open.mem_nhds hw₀_U₀)).differentiableAt (by simp)).hasFDerivAt
        have hconst : HasFDerivAt (𝕜 := ℂ) (fun w ↦ F w i₀) 0 w₀ := by
          have hEq : (fun w ↦ F w i₀) = fun _ ↦ (1 : ℂ) := funext fun w ↦ by simp [F]
          rw [hEq]; exact hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) w₀
        have h0 := congrArg (fun L ↦ L u) (hcoord.unique hconst)
        exact h0
      have hv0 : v 0 = 0 := by
        have hi := congrFun hv_sum i₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
          col, Fin.cons_zero, Fin.cons_succ, hFi_const, mul_zero, Finset.sum_const_zero,
          add_zero] at hi
        have hF1 : F w₀ i₀ = 1 := by simp [F]
        rw [hF1, mul_one] at hi; exact hi
      have hlin : fderiv ℂ F w₀ (fun k ↦ v k.succ) = 0 := by
        rw [hv0, zero_smul, zero_add] at hv_sum
        have hdecomp : (fun k : Fin (d' + 1) ↦ v k.succ) =
            ∑ k : Fin (d' + 1), v k.succ • Pi.single k (1 : ℂ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        simpa only [map_smul, col, Fin.cons_succ] using hv_sum
      have hG0 : fderiv ℂ G w₀ (fun k ↦ v k.succ) = 0 := by
        funext r
        have hcoord : HasFDerivAt (fun w ↦ F w (i₀.succAbove r))
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (i₀.succAbove r)).comp
              (fderiv ℂ F w₀)) w₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (i₀.succAbove r)).hasFDerivAt.comp w₀
            ((hF_cd.contDiffAt (hU₀_open.mem_nhds hw₀_U₀)).differentiableAt (by simp)).hasFDerivAt
        have hGcoord : HasFDerivAt (fun w ↦ F w (i₀.succAbove r))
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) r).comp
              (fderiv ℂ G w₀)) w₀ := by
          have hEq : (fun w ↦ F w (i₀.succAbove r)) = fun w ↦ G w r := funext fun w ↦ by simp [F]
          rw [hEq]
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) r).hasFDerivAt.comp w₀
            ((hG_cd.contDiffAt (hU₀_open.mem_nhds hw₀_U₀)).differentiableAt (by simp)).hasFDerivAt
        have hEq := congrArg (fun L ↦ L (fun k ↦ v k.succ)) (hGcoord.unique hcoord)
        change (fderiv ℂ G w₀ (fun k ↦ v k.succ)) r =
          (fderiv ℂ F w₀ (fun k ↦ v k.succ)) (i₀.succAbove r) at hEq
        rw [hEq, hlin]; rfl
      have hG0R : fderiv ℝ G w₀ (fun k ↦ v k.succ) = 0 := by
        have hd := ((hG_cd.contDiffAt (hU₀_open.mem_nhds hw₀_U₀)).differentiableAt
          (by simp)).hasFDerivAt
        rw [(hd.restrictScalars ℝ).fderiv]
        exact hG0
      have hinjG := ι.fderiv_injective c₀ hc₀ (projSpaceOpenChart.{u} N i₀) ⟨i₀, rfl⟩ w₀
        (c₀.map_source (mem_chart_source _ x₀)) (by
          change f.toFun (c₀.symm (c₀ x₀)) ∈ (projSpaceOpenChart.{u} N i₀).source
          rw [c₀.left_inv (mem_chart_source _ x₀)]; exact hi₀)
      have hv_succ : (fun k : Fin (d' + 1) ↦ v k.succ) = 0 := hinjG (hG0R.trans (map_zero _).symm)
      funext j
      refine Fin.cases hv0 (fun k ↦ congrFun hv_succ k) j
    -- Extract invertible `(d' + 2) × (d' + 2)` submatrix:
    obtain ⟨hdN, e_row, hdet0⟩ := exists_row_equiv_of_injective_linearMap L₀ hL₀_inj
    let m_rem : ℕ := (N + 1) - (d' + 2)
    let A : (Fin (d' + 1) → ℂ) → Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℂ := fun w ↦
      Matrix.of fun j r ↦ col w j (e_row (Sum.inl r))
    let B : (Fin (d' + 1) → ℂ) → Matrix (Fin (d' + 2)) (Fin m_rem) ℂ := fun w ↦
      Matrix.of fun j s ↦ col w j (e_row (Sum.inr s))
    have hF_fd_cd : ContDiffOn ℂ ∞ (fderiv ℂ F) U₀ := fun w hw ↦
      ((hF_cd.contDiffAt (hU₀_open.mem_nhds hw)).fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ω)).contDiffWithinAt
    have hA_cd : ∀ j r, ContDiffOn ℂ ∞ (fun w ↦ A w j r) U₀ := fun j r ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact ((contDiff_apply ℂ _ (e_row (Sum.inl r))).comp_contDiffOn hF_cd).of_le (by simp)
      · have h2 : ContDiffOn ℂ ∞ (fun w ↦ fderiv ℂ F w (Pi.single k (1 : ℂ))) U₀ :=
          hF_fd_cd.clm_apply contDiffOn_const
        exact (contDiff_apply ℂ _ (e_row (Sum.inl r))).comp_contDiffOn h2
    have hB_cd : ∀ j s, ContDiffOn ℂ ∞ (fun w ↦ B w j s) U₀ := fun j s ↦ by
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact ((contDiff_apply ℂ _ (e_row (Sum.inr s))).comp_contDiffOn hF_cd).of_le (by simp)
      · have h2 : ContDiffOn ℂ ∞ (fun w ↦ fderiv ℂ F w (Pi.single k (1 : ℂ))) U₀ :=
          hF_fd_cd.clm_apply contDiffOn_const
        exact (contDiff_apply ℂ _ (e_row (Sum.inr s))).comp_contDiffOn h2
    have hfinset_prod_cd : ∀ {ι : Type} (s : Finset ι) (U : Set (Fin (d' + 1) → ℂ))
        (g : ι → (Fin (d' + 1) → ℂ) → ℂ), (∀ i ∈ s, ContDiffOn ℂ ∞ (g i) U) →
        ContDiffOn ℂ ∞ (fun w ↦ ∏ i ∈ s, g i w) U := by
      intro ι s U g hg
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert a t ha ih =>
        have hEq : (fun w ↦ ∏ i ∈ insert a t, g i w) = fun w ↦ g a w * ∏ i ∈ t, g i w :=
          funext fun w ↦ Finset.prod_insert ha
        rw [hEq]
        exact (hg a (Finset.mem_insert_self a t)).mul
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hAdet_cd : ContDiffOn ℂ ∞ (fun w ↦ (A w).det) U₀ := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.mul contDiffOn_const ?_
      exact hfinset_prod_cd Finset.univ U₀ (fun j w ↦ A w (σ j) j) fun j _ ↦ hA_cd (σ j) j
    have hA0_det : (A w₀).det ≠ 0 := by
      have hT : (A w₀)ᵀ = Matrix.of fun i j ↦ L₀ (Pi.single j 1) (e_row (Sum.inl i)) := by
        ext i j; simp [A, hL₀_single]
      rw [← Matrix.det_transpose, hT]; exact hdet0
    have hdet_open : IsOpen (U₀ ∩ {w | (A w).det ≠ 0}) := by
      have hcont := hAdet_cd.continuousOn
      exact hcont.isOpen_inter_preimage hU₀_open isOpen_ne
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.isOpen_iff.mp hdet_open w₀ ⟨hw₀_U₀, hA0_det⟩
    let B₀ : Set (Fin (d' + 1) → ℂ) := Metric.ball w₀ r_b
    let W : Set M := c₀.symm '' B₀
    have hB₀_U₀ : B₀ ⊆ U₀ := hr_b_sub.trans Set.inter_subset_left
    have hB₀_t : B₀ ⊆ c₀.target := hB₀_U₀.trans Set.inter_subset_left
    have hW_eq : W = c₀.source ∩ c₀ ⁻¹' B₀ := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨c₀.map_target (hB₀_t hw), by
          change c₀ (c₀.symm w) ∈ B₀; rwa [c₀.right_inv (hB₀_t hw)]⟩
      · rintro ⟨hy_s, hy_b⟩; exact ⟨c₀ y, hy_b, c₀.left_inv hy_s⟩
    have hW_open : IsOpen W := by
      rw [hW_eq]
      exact c₀.continuousOn_toFun.isOpen_inter_preimage c₀.open_source Metric.isOpen_ball
    have hx₀_W : x₀ ∈ W := ⟨w₀, Metric.mem_ball_self hr_b_pos, c₀.left_inv (mem_chart_source _ x₀)⟩
    refine ⟨W, hW_open, hx₀_W, ?_⟩
    -- Build the rank-deficient smooth parametrization `Ψ : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ)`!
    let e_dom : (Fin (d' + 1) ⊕ Fin m_rem) ⊕ Fin 1 ≃ Fin (N + 1) :=
      ((finSumFinEquiv.trans (finCongr (by omega : d' + 1 + m_rem = N))).sumCongr
        (Equiv.refl (Fin 1))).trans finSumFinEquiv
    let wOf : (Fin (N + 1) → ℂ) → (Fin (d' + 1) → ℂ) :=
      fun p k ↦ p (e_dom (Sum.inl (Sum.inl k)))
    let uOf : (Fin (N + 1) → ℂ) → (Fin m_rem → ℂ) :=
      fun p s ↦ p (e_dom (Sum.inl (Sum.inr s)))
    let S_dom : Set (Fin (N + 1) → ℂ) := {p | wOf p ∈ B₀}
    have hS_open : IsOpen S_dom :=
      Metric.isOpen_ball.preimage (continuous_pi fun k ↦ continuous_apply _)
    let Ainv : (Fin (d' + 1) → ℂ) → Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℂ :=
      fun w ↦ (A w).det⁻¹ • (A w).adjugate
    have hAinv_mul : ∀ w ∈ B₀, Ainv w * A w = 1 := fun w hw ↦ by
      dsimp only [Ainv]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
        inv_mul_cancel₀ (hr_b_sub hw).2, one_smul]
    have hAinv_cd : ∀ r j, ContDiffOn ℂ ∞ (fun w ↦ Ainv w r j) B₀ := fun r j ↦ by
      have hadj : ContDiffOn ℂ ∞ (fun w ↦ (A w).adjugate r j) B₀ := by
        simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.mul contDiffOn_const ?_
        refine hfinset_prod_cd Finset.univ B₀
          (fun l w ↦ (A w).updateRow j (Pi.single r 1) (σ l) l) fun l _ ↦ ?_
        by_cases hlj : σ l = j
        · simp only [Matrix.updateRow_apply, hlj, ↓reduceIte]
          exact contDiffOn_const
        · simp only [Matrix.updateRow_apply, hlj, ↓reduceIte]
          exact (hA_cd (σ l) l).mono hB₀_U₀
      exact ((hAdet_cd.mono hB₀_U₀).inv fun w hw ↦ (hr_b_sub hw).2).mul hadj
    let Ψ : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) := fun p m ↦
      match e_row.symm m with
      | Sum.inl r =>
        -∑ j : Fin (d' + 2), Ainv (wOf p) r j * ∑ s : Fin m_rem, B (wOf p) j s * uOf p s
      | Sum.inr s => uOf p s
    have hΨ_cd : ContDiffOn ℂ ∞ Ψ S_dom := by
      refine contDiffOn_pi.mpr fun m ↦ ?_
      dsimp only [Ψ]
      cases h : e_row.symm m with
      | inl r =>
        refine ContDiffOn.neg (ContDiffOn.sum fun j _ ↦ ?_)
        have hw_cd : ContDiff ℂ ∞ wOf := contDiff_pi.mpr fun k ↦ contDiff_apply ℂ _ _
        refine ((hAinv_cd r j).comp hw_cd.contDiffOn fun p hp ↦ hp).mul ?_
        refine ContDiffOn.sum fun s _ ↦ ?_
        exact (((hB_cd j s).mono hB₀_U₀).comp hw_cd.contDiffOn fun p hp ↦ hp).mul
          (contDiff_apply ℂ _ _).contDiffOn
      | inr s => exact (contDiff_apply ℂ _ _).contDiffOn
    -- Every bad `a` lies in `Ψ '' S_dom`!
    have hbad_sub : badAt W ⊆ Ψ '' S_dom := by
      rintro a ⟨x, hxW, i, hi, c, hc, hx, hval, hfd⟩
      rcases hxW with ⟨w, hwB₀, rfl⟩
      have hx_c0 : c₀.symm w ∈ c₀.source := c₀.map_target (hB₀_t hwB₀)
      have hx_hi0 : c₀.symm w ∈ H.cover i₀_raw := (hB₀_U₀ hwB₀).2
      have ⟨hval0, hfd0⟩ := hvan_invar a (c₀.symm w) i i₀ hi hx_hi0 c c₀ hc hc₀ hx hx_c0 hval hfd
      rw [c₀.right_inv (hB₀_t hwB₀)] at hfd0
      -- Express `hval0` and `hfd0` as `A w *ᵥ a_I + B w *ᵥ a_J = 0`!
      have heq_sys : ∀ j : Fin (d' + 2), ∑ m : Fin (N + 1), a m * col w j m = 0 := by
        intro j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · exact hval0
        · have hhas : HasFDerivAt
              (fun y ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i₀_raw (c₀.symm y))
              (∑ m : Fin (N + 1), a m •
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) m).comp
                  (fderiv ℂ F w))) w := by
            have hfun : (fun y ↦ (linearHyperplaneSection (d := d' + 1) e a).localVal i₀_raw
                (c₀.symm y)) = fun y ↦ ∑ m : Fin (N + 1), a m * F y m := rfl
            rw [hfun]
            refine HasFDerivAt.fun_sum fun m _ ↦ ?_
            have hm_fd := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) m).hasFDerivAt.comp w
              ((hF_cd.contDiffAt (hU₀_open.mem_nhds (hB₀_U₀ hwB₀))).differentiableAt
                (by simp)).hasFDerivAt
            exact hm_fd.const_smul (a m)
          have h1 := congrArg (fun L ↦ L (Pi.single k (1 : ℂ))) (hhas.fderiv.symm.trans hfd0)
          simpa only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply, col, Fin.cons_succ] using h1
      let aI : Fin (d' + 2) → ℂ := fun r ↦ a (e_row (Sum.inl r))
      let aJ : Fin m_rem → ℂ := fun s ↦ a (e_row (Sum.inr s))
      have hmat_eq : A w *ᵥ aI = -(B w *ᵥ aJ) := by
        funext j
        have h1 := heq_sys j
        rw [← Equiv.sum_comp e_row, Fintype.sum_sum_type] at h1
        have hsum1 : ∑ r : Fin (d' + 2), a (e_row (Sum.inl r)) * col w j (e_row (Sum.inl r)) =
            (A w *ᵥ aI) j := by
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, aI]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hsum2 : ∑ s : Fin m_rem, a (e_row (Sum.inr s)) * col w j (e_row (Sum.inr s)) =
            (B w *ᵥ aJ) j := by
          simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, aJ]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hsum1, hsum2] at h1
        exact eq_neg_of_add_eq_zero_left h1
      have haI_eq : aI = -(Ainv w *ᵥ (B w *ᵥ aJ)) := by
        calc aI = (1 : Matrix _ _ ℂ) *ᵥ aI := (Matrix.one_mulVec aI).symm
          _ = (Ainv w * A w) *ᵥ aI := by rw [hAinv_mul w hwB₀]
          _ = Ainv w *ᵥ (A w *ᵥ aI) := (Matrix.mulVec_mulVec aI (Ainv w) (A w)).symm
          _ = Ainv w *ᵥ -(B w *ᵥ aJ) := by rw [hmat_eq]
          _ = -(Ainv w *ᵥ (B w *ᵥ aJ)) := Matrix.mulVec_neg _ _
      let p : Fin (N + 1) → ℂ := fun idx ↦
        match e_dom.symm idx with
        | Sum.inl (Sum.inl k) => w k
        | Sum.inl (Sum.inr s) => aJ s
        | Sum.inr _ => 0
      have hwOf_p : wOf p = w := by
        funext k; dsimp only [wOf, p]; rw [e_dom.symm_apply_apply]
      have huOf_p : uOf p = aJ := by
        funext s; dsimp only [uOf, p]; rw [e_dom.symm_apply_apply]
      refine ⟨p, by change wOf p ∈ B₀; rwa [hwOf_p], ?_⟩
      funext m
      dsimp only [Ψ]
      rcases hm : e_row.symm m with r | s
      · have hm' : m = e_row (Sum.inl r) := by rw [← hm, e_row.apply_symm_apply]
        rw [hm', hwOf_p, huOf_p]
        exact (congrFun haI_eq r).symm
      · have hm' : m = e_row (Sum.inr s) := by rw [← hm, e_row.apply_symm_apply]
        rw [hm', huOf_p]
    -- Show `volume (Ψ '' S_dom) = 0` via `addHaar_image_le_lintegral_abs_det_fderiv`!
    have hnull : volume (Ψ '' S_dom) = 0 := by
      have hle := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume
        hS_open.measurableSet (f := Ψ) (f' := fun p ↦ fderiv ℝ Ψ p) (fun p hp ↦
          (((hΨ_cd.restrict_scalars ℝ).contDiffAt (hS_open.mem_nhds hp)).differentiableAt
            (by simp)).hasFDerivAt.hasFDerivWithinAt)
      have hdet_zero : ∀ p ∈ S_dom, (fderiv ℝ Ψ p).det = 0 := by
        intro p hp
        let e0 : Fin (N + 1) → ℂ := Pi.single (e_dom (Sum.inr 0)) (1 : ℂ)
        have he0_ne : e0 ≠ 0 := by
          intro h0; have := congrFun h0 (e_dom (Sum.inr 0)); simp [e0] at this
        have hker : fderiv ℝ Ψ p e0 = 0 := by
          have hconst : (fun t : ℝ ↦ Ψ (p + t • e0)) = fun _ ↦ Ψ p := by
            funext t
            have hw_eq : wOf (p + t • e0) = wOf p := by
              funext k; dsimp only [wOf, e0]
              have hne : e_dom (Sum.inl (Sum.inl k)) ≠ e_dom (Sum.inr 0) :=
                fun h ↦ Sum.inl_ne_inr (e_dom.injective h)
              simp [hne]
            have hu_eq : uOf (p + t • e0) = uOf p := by
              funext s; dsimp only [uOf, e0]
              have hne : e_dom (Sum.inl (Sum.inr s)) ≠ e_dom (Sum.inr 0) :=
                fun h ↦ Sum.inl_ne_inr (e_dom.injective h)
              simp [hne]
            funext m; dsimp only [Ψ]; rw [hw_eq, hu_eq]
          have hline : HasDerivAt (fun t : ℝ ↦ p + t • e0) e0 0 := by
            have hsm : HasDerivAt (fun t : ℝ ↦ t • e0) ((1 : ℝ) • e0) 0 :=
              (hasDerivAt_id (0 : ℝ)).smul_const e0
            simpa only [one_smul] using hsm.const_add p
          have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ p) (p + (0 : ℝ) • e0) := by
            simp only [zero_smul, add_zero]
            exact (((hΨ_cd.restrict_scalars ℝ).contDiffAt (hS_open.mem_nhds hp)).differentiableAt
              (by simp)).hasFDerivAt
          have hcomp := hΨ_fd.comp_hasDerivAt 0 hline
          change HasDerivAt (fun t : ℝ ↦ Ψ (p + t • e0)) _ 0 at hcomp
          rw [hconst] at hcomp
          exact hcomp.unique (hasDerivAt_const 0 (Ψ p))
        change LinearMap.det (fderiv ℝ Ψ p).toLinearMap = 0
        by_contra hne
        have hunit : IsUnit (fderiv ℝ Ψ p).toLinearMap :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
        rcases hunit with ⟨u, hu⟩
        have h1 : (↑u⁻¹ : Module.End ℝ (Fin (N + 1) → ℂ))
            ((fderiv ℝ Ψ p).toLinearMap e0) = e0 := by
          rw [← hu]
          exact LinearMap.congr_fun
            (show (↑u⁻¹ : Module.End ℝ _) * (↑u : Module.End ℝ _) = 1 from u.inv_mul) e0
        rw [show (fderiv ℝ Ψ p).toLinearMap e0 = 0 from hker, map_zero] at h1
        exact he0_ne h1.symm
      have hint0 : ∫⁻ p in S_dom, ENNReal.ofReal |(fderiv ℝ Ψ p).det| ∂volume = 0 := by
        rw [MeasureTheory.setLIntegral_congr_fun hS_open.measurableSet (fun p hp ↦ by
          rw [hdet_zero p hp, abs_zero, ENNReal.ofReal_zero])]
        simp
      rw [hint0, nonpos_iff_eq_zero] at hle
      exact hle
    exact measure_mono_null hbad_sub hnull
  -- Cover compact `M` by finitely many `W_j`, union null bad sets with `{0}`, and pick `a ∉ Bad`:
  choose W hW_open hxW hW_null using hloc_null
  obtain ⟨tM, htM_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  let Bad : Set (Fin (N + 1) → ℂ) := {0} ∪ ⋃ x ∈ tM, badAt (W x)
  have hBad_null : volume Bad = 0 := by
    have h0_null : volume ({0} : Set (Fin (N + 1) → ℂ)) = 0 := measure_singleton 0
    have hU_null : volume (⋃ x ∈ tM, badAt (W x)) = 0 :=
      (measure_biUnion_null_iff tM.countable_toSet).mpr fun x _ ↦ hW_null x
    exact measure_union_null h0_null hU_null
  have hne_univ : Bad ≠ Set.univ := fun huniv ↦ by
    have hpos : (0 : ENNReal) < volume (Metric.ball (0 : Fin (N + 1) → ℂ) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hle : volume (Metric.ball (0 : Fin (N + 1) → ℂ) 1) ≤ volume Bad :=
      measure_mono (huniv ▸ Set.subset_univ _)
    rw [hBad_null] at hle
    exact not_lt_of_ge hle hpos
  obtain ⟨a, ha_not⟩ : ∃ a : Fin (N + 1) → ℂ, a ∉ Bad := by
    by_contra hall; push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  refine ⟨a, fun h0 ↦ ha_not (Or.inl h0), fun x i hi c hc hx hval hfd ↦ ha_not (Or.inr ?_)⟩
  have hx_cov := htM_cov (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx_cov
  rcases hx_cov with ⟨x₀, hx₀_tM, hxW⟩
  exact Set.mem_iUnion₂.mpr ⟨x₀, hx₀_tM, x, hxW, i, hi, c, hc, hx, hval, hfd⟩

end BertiniTransversality

-- === SECTION 3: Smooth Projective Bertini Hyperplane Section and `i_*(1_Y) = e.hyperplaneClass` ===

section BertiniSmoothHyperplaneSection

/-- Helper: homogeneous linear polynomial `H_a = ∑_m a_m X_m ∈ ℂ[X₀,...,X_N]` has degree `1`. -/
private def linearHomPoly {N : ℕ} (a : Fin (N + 1) → ℂ) : ProjRing.{u} N :=
  ∑ m : Fin (N + 1), MvPolynomial.C (ULift.up (a m)) * MvPolynomial.X m

private lemma linearHomPoly_mem_grading {N : ℕ} (a : Fin (N + 1) → ℂ) :
    linearHomPoly.{u} a ∈ projGrading.{u} N 1 := by
  dsimp only [linearHomPoly]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hC : (MvPolynomial.C (ULift.up (a m)) : ProjRing.{u} N).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hX : (MvPolynomial.X m : ProjRing.{u} N).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  simpa using hC.mul hX

/-- The degree-0 rational function `H_a / X_i` on the `i`-th affine chart `D₊(X_i) ⊂ ℙ^N_ℂ`. -/
private def linearAwayElem {N : ℕ} (a : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    HomogeneousLocalization.Away (projGrading.{u} N) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (projGrading.{u} N) (mem_projGrading_X N i) 1
    (linearHomPoly.{u} a) (by simpa using linearHomPoly_mem_grading.{u} a)

private lemma linearAwayElem_eq_sum {N : ℕ} (a : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    linearAwayElem.{u} a i =
      ∑ m : Fin (N + 1), complexToAwayHom.{u} N i (ULift.up (a m)) * coordRatio.{u} N i m := by
  ext
  rw [linearAwayElem, HomogeneousLocalization.Away.val_mk, linearHomPoly]
  have hsum_val : ∀ s : Finset (Fin (N + 1)),
      (∑ m ∈ s, complexToAwayHom.{u} N i (ULift.up (a m)) * coordRatio.{u} N i m).val =
      Localization.mk (∑ m ∈ s, MvPolynomial.C (ULift.up (a m)) * MvPolynomial.X m)
        (⟨(MvPolynomial.X i) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, HomogeneousLocalization.val_zero]
      exact (Localization.mk_zero _).symm
    | insert b t hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, HomogeneousLocalization.val_add, ih,
        HomogeneousLocalization.val_mul]
      have hC_val : (complexToAwayHom.{u} N i (ULift.up (a b))).val =
          Localization.mk (MvPolynomial.C (ULift.up (a b)))
            (1 : Submonoid.powers (MvPolynomial.X i)) := by
        change (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
          (Submonoid.powers (MvPolynomial.X i))
          (degZeroRingEquiv.{u} N (ULift.up (a b)))).val = _
        rw [val_fromZeroRingHom]
        rfl
      rw [hC_val, coordRatio, HomogeneousLocalization.Away.val_mk, Localization.mk_mul, one_mul,
        Localization.add_mk_self]
  exact (hsum_val Finset.univ).symm

/-- **Unconditional Bertini Smooth Hyperplane Section Theorem**:
For EVERY irreducible smooth complex projective variety `X / Spec ℂ` of positive dimension
`d' + 1` and EVERY projective embedding `e : ProjectiveEmbedding toSpecC`, there exists a
**smooth projective** closed subscheme `i : Y ↪ X` of relative dimension `d'` over `Spec ℂ` whose
Gysin pushforward of the unit class `1_Y ∈ H⁰(Y(ℂ), ℚ)` equals the canonical hyperplane class
`e.hyperplaneClass ∈ H²(X(ℂ), ℚ)`! -/
theorem exists_smooth_hyperplane_section_bertini
    {X : Scheme.{u}} {d' : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (d' + 1) toSpecC] [hprojX : IsProjectiveOverSpecC toSpecC]
    [IrreducibleSpace X] (e : ProjectiveEmbedding toSpecC) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (_ : IsClosedImmersion i)
      (_ : SmoothOfRelativeDimension d' (i ≫ toSpecC))
      (_ : IsProjectiveOverSpecC (i ≫ toSpecC)),
      smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
          (toSpecX := i ≫ toSpecC) (toSpecY := toSpecC) i rfl
          (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecC)))) =
        e.hyperplaneClass := by
  classical
  let _ := smoothProjectiveChartedSpace (d' + 1) toSpecC
  let _ := smoothProjectiveIsManifold (d' + 1) toSpecC
  let _ := isManifold_real_infty (d' + 1) (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  let N := e.ambientDim
  let H := HermHolLineBundle.hyperplane (d := d' + 1) e
  -- Step 1: Choose Bertini-transverse linear hyperplane coefficients `a ≠ 0`!
  obtain ⟨a, ha_ne, ha_trans⟩ := exists_smooth_hyperplane_coeffs (d' := d') e
  let s_a := linearHyperplaneSection (d := d' + 1) e a
  let H_a : ProjRing.{u} N := linearHomPoly.{u} a
  -- Step 2: Define the Zariski-closed hyperplane section `Z_a = e⁻¹(V₊(H_a)) ⊆ X`!
  let Z_proj : Set (ProjSpaceComplex.{u} N) :=
    ProjectiveSpectrum.zeroLocus (projGrading.{u} N) {H_a}
  have hZproj_cl : IsClosed Z_proj :=
    ProjectiveSpectrum.isClosed_zeroLocus (projGrading.{u} N) {H_a}
  let Z_a : Set X := e.hom.base ⁻¹' Z_proj
  have hZa_cl : IsClosed Z_a := hZproj_cl.preimage e.hom.continuous
  let Z_a_closed : TopologicalSpace.Closeds X := ⟨Z_a, hZa_cl⟩
  let I_a : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z_a_closed
  let Y_a : Scheme.{u} := I_a.subscheme
  let i_a : Y_a ⟶ X := I_a.subschemeι
  have hi_a : IsClosedImmersion i_a := inferInstanceAs (IsClosedImmersion I_a.subschemeι)
  let toSpecY : Y_a ⟶ SpecComplex.{u} := i_a ≫ toSpecC
  have hprojY : IsProjectiveOverSpecC toSpecY :=
    ⟨⟨{ ambientDim := N
        hom := i_a ≫ e.hom
        isClosedImmersion := inferInstance
        comm := by rw [Category.assoc, e.comm] }⟩⟩
  -- Step 3: Exact complex-point evaluation of `linearAwayElem a i` equals `s_a.localVal i`!
  have haway_eval : ∀ (x : M) (i : Fin (N + 1))
      (hx : x.toSchemePoint ∈ e.hom ⁻¹ᵁ projBasicOpen.{u} N i),
      (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx
        (linearAwayElem.{u} a i)).down = s_a.localVal i x := by
    intro x i hx
    rw [linearAwayElem_eq_sum.{u} a i]
    change (ULift.ringEquiv.toRingHom.comp
        (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx))
      (∑ m : Fin (N + 1), complexToAwayHom.{u} N i (ULift.up (a m)) * coordRatio.{u} N i m) = _
    rw [map_sum]
    change ∑ m : Fin (N + 1),
        (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx
          (complexToAwayHom.{u} N i (ULift.up (a m)) * coordRatio.{u} N i m)).down = _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, ULift.mul_down]
    have hC : (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx
        (complexToAwayHom.{u} N i (ULift.up (a m)))).down = a m := by
      have hx' : (ComplexPoints.map e.hom e.comm x).toSchemePoint ∈
          Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := hx
      change (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx'
        (HomogeneousLocalization.fromZeroRingHom (projGrading.{u} N)
          (Submonoid.powers (MvPolynomial.X i))
          (degZeroRingEquiv.{u} N (ULift.up (a m))))).down = a m
      rw [projPointChartRingHom_fromZero]
      change ((degZeroRingEquiv.{u} N).symm (degZeroRingEquiv.{u} N (ULift.up (a m)))).down = a m
      rw [(degZeroRingEquiv.{u} N).symm_apply_apply]
    rw [hC]
    congr 1
    refine Fin.succAboveCases i ?_ ?_ m
    · rw [coordRatio_self, map_one, Fin.insertNth_apply_same]; rfl
    · intro k
      have hy_src : ComplexPoints.map e.hom e.comm x ∈ projChartSet.{u} N i := hx
      rw [Fin.insertNth_apply_succAbove]
      change (projPointChartRingHom (ComplexPoints.map e.hom e.comm x) i hx
        (coordRatio.{u} N i (i.succAbove k))).down =
        projSpaceOpenChart.{u} N i (ComplexPoints.map e.hom e.comm x) k
      rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hy_src]
      rfl
  -- Step 4: For EVERY affine open `U ≤ e⁻¹(D₊(X_i))`, identify `U ∩ Z_a` with `zeroLocus {f_a}`!
  have hpre_zero_aff : ∀ (i : Fin (N + 1)) (U : X.Opens) (hU : IsAffineOpen U)
      (hU_le : U ≤ e.hom ⁻¹ᵁ projBasicOpen.{u} N i),
      let Ui := projBasicOpen.{u} N i
      let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
      let f_a : Γ(X, U) := (eUi.hom ≫ e.hom.app Ui ≫ X.presheaf.map (homOfLE hU_le).op).hom
        (linearAwayElem.{u} a i)
      (hU.fromSpec ⁻¹' Z_a : Set (PrimeSpectrum Γ(X, U))) = PrimeSpectrum.zeroLocus {f_a} ∧
      I_a.ideal ⟨U, hU⟩ = (Ideal.span {f_a}).radical := by
    intro i U hU hU_le Ui eUi f_a
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    have hpre : (hU.fromSpec ⁻¹' Z_a : Set (PrimeSpectrum Γ(X, U))) =
        PrimeSpectrum.zeroLocus {f_a} := by
      ext q
      let qS : Spec Γ(X, U) := q
      let ptX : X := hU.fromSpec qS
      have hptX_U : ptX ∈ U := by
        have hm : ptX ∈ Set.range hU.fromSpec := ⟨qS, rfl⟩
        rwa [hU.range_fromSpec] at hm
      let ptUi : Ui := ⟨e.hom.base ptX, hU_le hptX_U⟩
      have hsq : Spec.map (e.hom.appLE Ui U hU_le) ≫ hUi_aff.fromSpec =
          hU.fromSpec ≫ e.hom :=
        IsAffineOpen.SpecMap_appLE_fromSpec e.hom hUi_aff hU hU_le
      let qUi : Spec Γ(ProjSpaceComplex.{u} N, Ui) := (Spec.map (e.hom.appLE Ui U hU_le)).base qS
      have hptUi_eq : hUi_aff.fromSpec qUi = ptUi.val :=
        congrArg (fun m : Spec Γ(X, U) ⟶ ProjSpaceComplex.{u} N ↦ m.base qS) hsq
      have hqUi_spec : Ui.toSpecΓ.base ptUi = qUi := by
        have h2 : hUi_aff.isoSpec.hom (hUi_aff.isoSpec.inv qUi) = qUi := by
          change (hUi_aff.isoSpec.inv ≫ hUi_aff.isoSpec.hom) qUi = qUi
          rw [hUi_aff.isoSpec.inv_hom_id]; rfl
        have hy_iso : ptUi = hUi_aff.isoSpec.inv qUi := Subtype.ext hptUi_eq.symm
        rw [hy_iso]; exact h2
      have htoSpec : (ProjectiveSpectrum.Proj.toSpec (projGrading.{u} N) (MvPolynomial.X i)).base
          ptUi = (Spec.map (eUi.hom ≫ e.hom.appLE Ui U hU_le)).base qS := by
        change (Spec.map eUi.hom).base (Ui.toSpecΓ.base ptUi) = _
        rw [hqUi_spec]
        have hcomp : Spec.map (eUi.hom ≫ e.hom.appLE Ui U hU_le) =
            Spec.map (e.hom.appLE Ui U hU_le) ≫ Spec.map eUi.hom := Spec.map_comp _ _
        rw [hcomp]; rfl
      have hmem_iff := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (projGrading.{u} N) ptUi
        ⟨1, ⟨H_a, linearHomPoly_mem_grading.{u} a⟩,
          ⟨(MvPolynomial.X i) ^ 1, by simpa using mem_projGrading_X N i⟩, ⟨1, rfl⟩⟩
      rw [htoSpec] at hmem_iff
      have hLHS : q ∈ (hU.fromSpec ⁻¹' Z_a : Set (PrimeSpectrum Γ(X, U))) ↔
          H_a ∈ ptUi.val.asHomogeneousIdeal := by
        let xP : ProjectiveSpectrum (projGrading.{u} N) := ptUi.val
        change xP ∈ ProjectiveSpectrum.zeroLocus (projGrading.{u} N) {H_a} ↔
          H_a ∈ xP.asHomogeneousIdeal
        rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]; rfl
      have hRHS : q ∈ PrimeSpectrum.zeroLocus {f_a} ↔ f_a ∈ q.asIdeal := by
        rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
      rw [hLHS, hRHS, ← hmem_iff]
      rfl
    refine ⟨hpre, ?_⟩
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' Z_a : Set (PrimeSpectrum Γ(X, U))) = _
    rw [hpre, ← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  -- Step 5: Exact complex-point characterization `x ∈ Z_a ↔ s_a.localVal i x = 0` & `Z_a ≠ univ`!
  have hx_mem_Za_iff : ∀ (x : M) (i : Fin (N + 1))
      (hx : x.toSchemePoint ∈ e.hom ⁻¹ᵁ projBasicOpen.{u} N i),
      x.toSchemePoint ∈ Z_a ↔ s_a.localVal i x = 0 := by
    intro x i hx
    let Ui := projBasicOpen.{u} N i
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    let W := e.hom ⁻¹ᵁ Ui
    have hW_aff : IsAffineOpen W := hUi_aff.preimage e.hom
    let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    let fW : Γ(X, W) := (eUi.hom ≫ e.hom.app Ui ≫ X.presheaf.map (homOfLE le_rfl).op).hom
      (linearAwayElem.{u} a i)
    have hfW_eval : (complexPointEval x W hx fW).down = s_a.localVal i x := by
      have hfW' : fW = (eUi.hom ≫ e.hom.app Ui).hom (linearAwayElem.{u} a i) := by
        change (X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op).hom
          ((eUi.hom ≫ e.hom.app Ui).hom (linearAwayElem.{u} a i)) = _
        rw [show homOfLE (le_rfl : W ≤ W) = 𝟙 W from rfl, op_id, X.presheaf.map_id]; rfl
      rw [hfW', ← complexPointEval_pullback_projChart x N i e.hom e.comm hx]
      exact haway_eval x i hx
    have hpre := (hpre_zero_aff i W hW_aff le_rfl).1
    let qx : PrimeSpectrum Γ(X, W) := hW_aff.primeIdealOf ⟨x.toSchemePoint, hx⟩
    have hqx_from : hW_aff.fromSpec qx = x.toSchemePoint := hW_aff.fromSpec_primeIdealOf ⟨_, hx⟩
    have hmem1 : x.toSchemePoint ∈ Z_a ↔ qx ∈ (hW_aff.fromSpec ⁻¹' Z_a :
        Set (PrimeSpectrum Γ(X, W))) := by
      change x.toSchemePoint ∈ Z_a ↔ hW_aff.fromSpec qx ∈ Z_a
      rw [hqx_from]
    rw [hmem1, hpre, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    have hnot_iff : fW ∉ qx.asIdeal ↔ x.toSchemePoint ∈ X.basicOpen fW := by
      have h1 : x.toSchemePoint ∈ X.basicOpen fW ↔
          x.toSchemePoint ∈ hW_aff.fromSpec ''ᵁ PrimeSpectrum.basicOpen fW := by
        rw [hW_aff.fromSpec_image_basicOpen fW]
      rw [h1]; constructor
      · intro hnot; exact ⟨qx, hnot, hqx_from⟩
      · rintro ⟨r, hr, hrx⟩
        have hrq : r = qx := hW_aff.fromSpec.isOpenEmbedding.injective (hrx.trans hqx_from.symm)
        exact hrq ▸ hr
    rw [← not_iff_not, hnot_iff, mem_basicOpen_iff_complexPointEval_ne_zero x hx fW]
    exact ⟨fun hne h0 ↦ hne (ULift.ext (hfW_eval.trans h0)),
      fun hne h0 ↦ hne (hfW_eval.symm.trans (congrArg ULift.down h0))⟩
  have hZa_sup : ∀ x : M, ¬ s_a.nonvanishingAt x → x.toSchemePoint ∈ Z_a := by
    intro x hnv
    obtain ⟨i, hi⟩ := H.covers x
    have hs0 : s_a.localVal i x = 0 := by
      by_contra hne; exact hnv ⟨i, hi, hne⟩
    exact (hx_mem_Za_iff x i hi).mpr hs0
  have hZa_ne : Z_a ≠ Set.univ := by
    intro huniv
    obtain ⟨x₀⟩ := nonempty_complexPoints_of_smooth toSpecC (d := d' + 1)
    obtain ⟨i₀, hi₀⟩ := H.covers x₀
    let c₀ := chartAt (Fin (d' + 1) → ℂ) x₀
    have hc₀ : c₀ ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ x₀
    have hx₀_c₀ : x₀ ∈ c₀.source := mem_chart_source _ x₀
    have hopen : IsOpen (c₀.target ∩ c₀.symm ⁻¹' (H.cover i₀ : Set M)) :=
      c₀.isOpen_inter_preimage_symm (H.cover i₀).isOpen
    have hmem : c₀ x₀ ∈ c₀.target ∩ c₀.symm ⁻¹' (H.cover i₀ : Set M) :=
      ⟨c₀.map_source hx₀_c₀, by
        change c₀.symm (c₀ x₀) ∈ H.cover i₀; rwa [c₀.left_inv hx₀_c₀]⟩
    have hev : (fun w ↦ s_a.localVal i₀ (c₀.symm w)) =ᶠ[𝓝 (c₀ x₀)] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hw_Z : (c₀.symm w).toSchemePoint ∈ Z_a := huniv.symm ▸ Set.mem_univ _
      exact (hx_mem_Za_iff (c₀.symm w) i₀ hw.2).mp hw_Z
    have hval0 : s_a.localVal i₀ x₀ = 0 :=
      (hx_mem_Za_iff x₀ i₀ hi₀).mp (huniv.symm ▸ Set.mem_univ _)
    have hfd0 : fderiv ℂ (fun w ↦ s_a.localVal i₀ (c₀.symm w)) (c₀ x₀) = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    exact ha_trans x₀ i₀ hi₀ c₀ hc₀ hx₀_c₀ hval0 hfd0
  -- Step 6: Local transversality + 1×1 Schur complement + `submersive_add_relations` on ANY
  -- `SmoothProjectiveAffineDatum (d' + 1) e x₀`!
  have hdatum_smooth : ∀ (x₀ : M) (D : SmoothProjectiveAffineDatum (d' + 1) e x₀),
      let i := D.chartIdx
      let Ui := projBasicOpen.{u} N i
      let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
      let f_a : Γ(X, D.U₀) := (eUi.hom ≫ e.hom.app Ui ≫ X.presheaf.map (homOfLE D.hU₀_le_W).op).hom
        (linearAwayElem.{u} a i)
      (∀ (x : M) (hxU₀ : x.toSchemePoint ∈ D.U₀), x.toSchemePoint ∈ Z_a →
        letI : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
        letI φ := complexPointEvalAlgHom x D.U₀ hxU₀
        letI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
        ∃ h_det : Γ(X, D.U₀),
          φ h_det ≠ 0 ∧
          Algebra.IsStandardSmoothOfRelativeDimension d' (ULift.{u} ℂ)
            (Localization.Away (Ideal.Quotient.mk (Ideal.span {f_a}) h_det)) ∧
          ((Ideal.span {f_a}).map
            (algebraMap Γ(X, D.U₀) (Localization.AtPrime (RingHom.ker φ.toRingHom)))).IsPrime) ∧
      I_a.ideal ⟨D.U₀, D.hU₀_aff⟩ = Ideal.span {f_a} := by
    intro x₀ D i Ui eUi f_a
    let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
    have hf_eval : ∀ (y : M) (hyU₀ : y.toSchemePoint ∈ D.U₀),
        (complexPointEval y D.U₀ hyU₀ f_a).down = s_a.localVal i y := by
      intro y hyU₀
      have h1 : f_a = (X.presheaf.map (homOfLE D.hU₀_le_W).op).hom
          ((eUi.hom ≫ e.hom.app Ui).hom (linearAwayElem.{u} a i)) := rfl
      rw [h1, complexPointEval_res y D.hU₀_le_W hyU₀,
        ← complexPointEval_pullback_projChart y N i e.hom e.comm (D.hU₀_le_W hyU₀)]
      exact haway_eval y i (D.hU₀_le_W hyU₀)
    have hpt : ∀ (x : M) (hxU₀ : x.toSchemePoint ∈ D.U₀), x.toSchemePoint ∈ Z_a →
        letI φ := complexPointEvalAlgHom x D.U₀ hxU₀
        letI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
        ∃ h_det : Γ(X, D.U₀),
          φ h_det ≠ 0 ∧
          Algebra.IsStandardSmoothOfRelativeDimension d' (ULift.{u} ℂ)
            (Localization.Away (Ideal.Quotient.mk (Ideal.span {f_a}) h_det)) ∧
          ((Ideal.span {f_a}).map
            (algebraMap Γ(X, D.U₀) (Localization.AtPrime (RingHom.ker φ.toRingHom)))).IsPrime := by
      intro x hxU₀ hxZa
      let φ := complexPointEvalAlgHom x D.U₀ hxU₀
      let : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
      let G_a : MvPolynomial D.ι (ULift.{u} ℂ) := D.pres.σ f_a
      have hGa : MvPolynomial.aeval D.pres.val G_a = f_a := D.pres.aeval_val_σ f_a
      have hφ_fa : φ f_a = 0 := by
        apply ULift.ext
        change (complexPointEval x D.U₀ hxU₀ f_a).down = 0
        rw [hf_eval x hxU₀]
        exact (hx_mem_Za_iff x i (D.hU₀_le_W hxU₀)).mp hxZa
      -- Construct implicit-function local chart `Cx` around `x` from datum `Dx := { D with hxU₀ }`!
      let Dx : SmoothProjectiveAffineDatum (d' + 1) e x := { D with hxU₀ := hxU₀ }
      have hgraph := exists_holomorphic_local_graph D.pres D.hdim φ
      let Cx : SmoothProjectiveChartData (d' + 1) e x :=
        { datum := Dx
          U₁ := hgraph.choose
          U₂ := hgraph.choose_spec.choose
          ψ := hgraph.choose_spec.choose_spec.choose
          hU₁_open := hgraph.choose_spec.choose_spec.choose_spec.1
          hu₀_mem := hgraph.choose_spec.choose_spec.choose_spec.2.1
          hU₂_open := hgraph.choose_spec.choose_spec.choose_spec.2.2.1
          hv₀_mem := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.1
          hψ_base := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.1
          hψ_contDiff := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
          hψ_mapsTo := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
          hψ_iff := hgraph.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }
      let c_e := Cx.toOpenPartialHomeomorph
      let u₀ : Fin (d' + 1) → ℂ := c_e x
      have hu₀_U₁ : u₀ ∈ Cx.U₁ := c_e.map_source Cx.mem_chartSource_self
      let zFun : (Fin (d' + 1) → ℂ) → (D.ι → ℂ) := fun w ↦ D.splitCLE (w, Cx.ψ w)
      have hzFun_cd : ContDiffOn ℂ ω zFun Cx.U₁ :=
        D.splitCLE.contDiff.comp_contDiffOn (contDiffOn_id.prodMk Cx.hψ_contDiff)
      have hzFun_u₀ : zFun u₀ = D.coord x hxU₀ := by
        have h1 := Cx.coord_symm hu₀_U₁
        have hsym : c_e.symm u₀ = x := c_e.left_inv Cx.mem_chartSource_self
        have hcongr : ∀ {y₁ y₂ : M} (h : y₁ = y₂)
            (h₁ : y₁.toSchemePoint ∈ D.U₀) (h₂ : y₂.toSchemePoint ∈ D.U₀),
            D.coord y₁ h₁ = D.coord y₂ h₂ := by rintro _ _ rfl _ _; rfl
        exact h1.symm.trans (hcongr hsym _ hxU₀)
      -- On `Cx.U₁`, `s_a.localVal i (c_e.symm w) = evalMvPolyC (zFun w) G_a`!
      have hsec_eq : ∀ w ∈ Cx.U₁, s_a.localVal i (c_e.symm w) = evalMvPolyC.{u} (zFun w) G_a := by
        intro w hw
        have hyU₀ : (c_e.symm w).toSchemePoint ∈ D.U₀ := (c_e.map_target hw).1
        rw [← hf_eval (c_e.symm w) hyU₀]
        have hcoord : D.coord (c_e.symm w) hyU₀ = zFun w := Cx.coord_symm hw
        rw [← hcoord]
        have hEq : D.coord (c_e.symm w) hyU₀ =
            fun b ↦ (complexPointEvalAlgHom (c_e.symm w) D.U₀ hyU₀ (D.pres.val b)).down := rfl
        rw [hEq, evalMvPolyC_of_algHom D.pres (complexPointEvalAlgHom (c_e.symm w) D.U₀ hyU₀), hGa]
        rfl
      -- Compare `c_e` with the canonical chart `c_can = chartAt x` to transfer `fderiv ≠ 0`!
      have hfd_ne : fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) G_a) u₀ ≠ 0 := by
        let e_can := Classical.choice hprojX.exists_closedImmersion
        let c_can := chartAt (Fin (d' + 1) → ℂ) x
        have hc_can : c_can ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ x
        have hx_can : x ∈ c_can.source := mem_chart_source _ x
        have hcan_ne : fderiv ℂ (fun w ↦ s_a.localVal i (c_can.symm w)) (c_can x) ≠ 0 :=
          ha_trans x i (D.hU₀_le_W hxU₀) c_can hc_can hx_can
            ((hx_mem_Za_iff x i (D.hU₀_le_W hxU₀)).mp hxZa)
        -- `c_e ∘ c_can.symm` is `ContDiffAt ℂ ω` at `c_can x` via `contMDiff_map_to_projSpace`!
        have htr_diff : DifferentiableAt ℂ (c_e ∘ c_can.symm) (c_can x) := by
          let f_hol := (e.holomorphicImmersion (d := d' + 1)).toHolomorphicMap
          let ch_i := projSpaceOpenChart.{u} N i
          have hcd_f := f_hol.contDiffOn_inCharts hc_can ⟨i, rfl⟩
          have hopen_f : IsOpen (c_can.target ∩ c_can.symm ⁻¹' (f_hol.toFun ⁻¹' ch_i.source)) :=
            c_can.isOpen_inter_preimage_symm (ch_i.open_source.preimage f_hol.contMDiff.continuous)
          have hmem_f : c_can x ∈ c_can.target ∩ c_can.symm ⁻¹' (f_hol.toFun ⁻¹' ch_i.source) :=
            ⟨c_can.map_source hx_can, by
              change ComplexPoints.map e.hom e.comm (c_can.symm (c_can x)) ∈ ch_i.source
              rw [c_can.left_inv hx_can]; exact ((D.mem_U₀_iff x).mp hxU₀).1⟩
          have hf_at : ContDiffAt ℂ ω (ch_i ∘ f_hol.toFun ∘ c_can.symm) (c_can x) :=
            hcd_f.contDiffAt (hopen_f.mem_nhds hmem_f)
          have hH_ne : evalMvPolyC.{u} ((ch_i ∘ f_hol.toFun ∘ c_can.symm) (c_can x)) D.H ≠ 0 := by
            change evalMvPolyC.{u} (ch_i (ComplexPoints.map e.hom e.comm (c_can.symm (c_can x))))
              D.H ≠ 0
            rw [c_can.left_inv hx_can]; exact ((D.mem_U₀_iff x).mp hxU₀).2
          let post : (Fin N → ℂ) → (Fin (d' + 1) → ℂ) := fun v ↦ (D.splitCLE.symm (D.R v)).1
          have hpost_cd : ContDiffAt ℂ ω post ((ch_i ∘ f_hol.toFun ∘ c_can.symm) (c_can x)) :=
            contDiffAt_fst.comp _ <| D.splitCLE.symm.contDiff.contDiffAt.comp _ <|
              D.contDiffOn_R.contDiffAt (D.isOpen_evalH_ne_zero.mem_nhds hH_ne)
          have hcomp_cd : ContDiffAt ℂ ω (post ∘ ch_i ∘ f_hol.toFun ∘ c_can.symm) (c_can x) :=
            hpost_cd.comp (c_can x) hf_at
          exact hcomp_cd.differentiableAt (by simp)
        have hg_diff : DifferentiableAt ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) G_a)
            ((c_e ∘ c_can.symm) (c_can x)) := by
          have hpt_eq : (c_e ∘ c_can.symm) (c_can x) = u₀ := by
            change c_e (c_can.symm (c_can x)) = c_e x; rw [c_can.left_inv hx_can]
          rw [hpt_eq]
          exact (((contDiff_evalMvPolyC G_a).comp_contDiffOn hzFun_cd).contDiffAt
            (Cx.hU₁_open.mem_nhds hu₀_U₁)).differentiableAt (by simp)
        have hev_can : (fun w ↦ s_a.localVal i (c_can.symm w)) =ᶠ[𝓝 (c_can x)]
            (fun w ↦ evalMvPolyC.{u} (zFun w) G_a) ∘ (c_e ∘ c_can.symm) := by
          have hopen_tr : IsOpen (c_can.target ∩ c_can.symm ⁻¹' c_e.source) :=
            c_can.isOpen_inter_preimage_symm c_e.open_source
          have hmem_tr : c_can x ∈ c_can.target ∩ c_can.symm ⁻¹' c_e.source :=
            ⟨c_can.map_source hx_can, by
              change c_can.symm (c_can x) ∈ c_e.source
              rw [c_can.left_inv hx_can]; exact Cx.mem_chartSource_self⟩
          filter_upwards [hopen_tr.mem_nhds hmem_tr] with w hw
          have hw_ce : c_can.symm w ∈ c_e.source := hw.2
          have hce_w : c_e (c_can.symm w) ∈ Cx.U₁ := c_e.map_source hw_ce
          change s_a.localVal i (c_can.symm w) = evalMvPolyC.{u} (zFun (c_e (c_can.symm w))) G_a
          rw [← hsec_eq _ hce_w, c_e.left_inv hw_ce]
        intro h0
        apply hcan_ne
        rw [hev_can.fderiv_eq, fderiv_comp (c_can x) hg_diff htr_diff]
        have hpt_eq : (c_e ∘ c_can.symm) (c_can x) = u₀ := by
          change c_e (c_can.symm (c_can x)) = c_e x; rw [c_can.left_inv hx_can]
        rw [hpt_eq, h0, ContinuousLinearMap.zero_comp]
      -- Pick a coordinate `k₀ : Fin (d' + 1)` with directional derivative `L_k₀ ≠ 0`!
      have hex_k₀ : ∃ k₀ : Fin (d' + 1),
          fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) G_a) u₀ (Pi.single k₀ (1 : ℂ)) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hfd_ne; ext v
        have hv : v = ∑ k : Fin (d' + 1), v k • Pi.single k (1 : ℂ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        simp [map_smul, hall]
      obtain ⟨k₀, hk₀_ne⟩ := hex_k₀
      -- Apply the 1×1 Schur complement to show the `(D.σ ⊕ Fin 1)` Jacobian determinant is `≠ 0`!
      let idx : Fin 1 → Fin (d' + 1) := fun _ ↦ k₀
      have hidx : Function.Injective idx := fun a b _ ↦ Subsingleton.elim a b
      let g1 : Fin 1 → Γ(X, D.U₀) := fun _ ↦ f_a
      let G1 : Fin 1 → MvPolynomial D.ι (ULift.{u} ℂ) := fun _ ↦ G_a
      let splitVarP := splitSubmersiveVars D.pres D.hdim
      let mapAll : D.σ ⊕ Fin 1 → D.ι := Sum.elim D.pres.map (fun k ↦ splitVarP (Sum.inl (idx k)))
      let relAll : D.σ ⊕ Fin 1 → MvPolynomial D.ι (ULift.{u} ℂ) := Sum.elim D.pres.relation G1
      have hdet_ne : (Matrix.of fun r s : D.σ ⊕ Fin 1 ↦
          (φ (MvPolynomial.aeval D.pres.val
            (MvPolynomial.pderiv (mapAll r) (relAll s)))).down).det ≠ 0 := by
        let A : Matrix D.σ D.σ ℂ := Matrix.of fun r j ↦
          (φ (MvPolynomial.aeval D.pres.val
            (MvPolynomial.pderiv (D.pres.map r) (D.pres.relation j)))).down
        let B : Matrix D.σ (Fin 1) ℂ := Matrix.of fun r _ ↦
          (φ (MvPolynomial.aeval D.pres.val (MvPolynomial.pderiv (D.pres.map r) G_a))).down
        let C : Matrix (Fin 1) D.σ ℂ := Matrix.of fun _ j ↦
          (φ (MvPolynomial.aeval D.pres.val
            (MvPolynomial.pderiv (splitVarP (Sum.inl k₀)) (D.pres.relation j)))).down
        let Dmat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦
          (φ (MvPolynomial.aeval D.pres.val
            (MvPolynomial.pderiv (splitVarP (Sum.inl k₀)) G_a))).down
        have hmat_eq : (Matrix.of fun r s : D.σ ⊕ Fin 1 ↦
            (φ (MvPolynomial.aeval D.pres.val
              (MvPolynomial.pderiv (mapAll r) (relAll s)))).down) =
            Matrix.fromBlocks A B C Dmat := by
          ext (r | l) (j | m) <;> rfl
        have hA_det : A.det ≠ 0 := by
          have hdet : A.det = (φ D.pres.jacobian).down := by
            rw [D.pres.jacobian_eq_jacobiMatrix_det, D.pres.algebraMap_eq]
            let evC : MvPolynomial D.ι (ULift.{u} ℂ) →+* ℂ :=
              ULift.ringEquiv.toRingHom.comp (φ.comp (MvPolynomial.aeval D.pres.val)).toRingHom
            have hA' : A = evC.mapMatrix D.pres.jacobiMatrix := by
              ext r j
              change (φ (MvPolynomial.aeval D.pres.val
                (MvPolynomial.pderiv (D.pres.map r) (D.pres.relation j)))).down =
                evC (D.pres.jacobiMatrix r j)
              rw [D.pres.jacobiMatrix_apply]; rfl
            rw [hA', ← RingHom.map_det]; rfl
          rw [hdet]
          exact ((D.pres.jacobian_isUnit.map φ.toRingHom).map ULift.ringEquiv.toRingHom).ne_zero
        let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_det)
        have hψ_has : HasFDerivAt Cx.ψ (fderiv ℂ Cx.ψ u₀) u₀ :=
          ((Cx.hψ_contDiff.contDiffAt (Cx.hU₁_open.mem_nhds hu₀_U₁)).differentiableAt
            (by simp)).hasFDerivAt
        have hzFun_has : HasFDerivAt zFun
            (D.splitCLE.toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℂ (Fin (d' + 1) → ℂ)).prod (fderiv ℂ Cx.ψ u₀))) u₀ :=
          D.splitCLE.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk hψ_has)
        let Dg : Matrix (Fin 1) D.σ ℂ := Matrix.of fun _ r ↦
          (fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1)) r
        -- Chain rule for ANY polynomial `P` along `zFun` at `u₀` in direction `Pi.single k₀ 1`:
        have hchain_poly : ∀ p : MvPolynomial D.ι (ULift.{u} ℂ),
            fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) p) u₀ (Pi.single k₀ 1) =
              (φ (MvPolynomial.aeval D.pres.val
                (MvPolynomial.pderiv (splitVarP (Sum.inl k₀)) p))).down +
              ∑ r : D.σ, (fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1)) r *
                (φ (MvPolynomial.aeval D.pres.val
                  (MvPolynomial.pderiv (D.pres.map r) p))).down := by
          intro p
          have h1 : HasFDerivAt (fun z : D.ι → ℂ ↦ evalMvPolyC.{u} z p)
              (∑ b : D.ι, evalMvPolyC.{u} (zFun u₀) (MvPolynomial.pderiv b p) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.ι ↦ ℂ) b) (zFun u₀) :=
            hasFDerivAt_evalMvPolyC p (zFun u₀)
          have hcomp : HasFDerivAt (fun w ↦ evalMvPolyC.{u} (zFun w) p)
              ((∑ b : D.ι, evalMvPolyC.{u} (zFun u₀) (MvPolynomial.pderiv b p) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.ι ↦ ℂ) b).comp
                (D.splitCLE.toContinuousLinearMap.comp
                  ((ContinuousLinearMap.id ℂ (Fin (d' + 1) → ℂ)).prod
                    (fderiv ℂ Cx.ψ u₀)))) u₀ := h1.comp u₀ hzFun_has
          rw [hcomp.fderiv]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, FunLike.coe_sum,
            Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul]
          rw [← Equiv.sum_comp splitVarP, Fintype.sum_sum_type]
          congr 1
          · rw [Finset.sum_eq_single k₀]
            · have hco : D.splitCLE (Pi.single k₀ 1, fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1))
                  (splitVarP (Sum.inl k₀)) = 1 := by simp [SmoothProjectiveAffineDatum.splitCLE,
                  submersiveSplitCLE, splitVarP]
              rw [hco, mul_one, hzFun_u₀]
              have hEq : D.coord x hxU₀ = fun b ↦ (φ (D.pres.val b)).down := rfl
              rw [hEq, evalMvPolyC_of_algHom D.pres φ]
            · intro k _ hk
              have hco : D.splitCLE (Pi.single k₀ 1, fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1))
                  (splitVarP (Sum.inl k)) = 0 := by
                simp [SmoothProjectiveAffineDatum.splitCLE, submersiveSplitCLE, splitVarP,
                  Pi.single_eq_of_ne hk]
              rw [hco, mul_zero]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hsp : splitVarP (Sum.inr r) = D.pres.map r := splitSubmersiveVars_inr _ _ r
            have hco : D.splitCLE (Pi.single k₀ 1, fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1))
                (D.pres.map r) = (fderiv ℂ Cx.ψ u₀ (Pi.single k₀ 1)) r := by
              simp [SmoothProjectiveAffineDatum.splitCLE, submersiveSplitCLE]
            rw [hsp, hco, hzFun_u₀, mul_comm]
            have hEq : D.coord x hxU₀ = fun b ↦ (φ (D.pres.val b)).down := rfl
            rw [hEq, evalMvPolyC_of_algHom D.pres φ]
        have hchain_rel : C + Dg * A = 0 := by
          ext l j
          have hev0 : (fun w ↦ evalMvPolyC.{u} (zFun w) (D.pres.relation j)) =ᶠ[𝓝 u₀]
              fun _ ↦ (0 : ℂ) := by
            filter_upwards [Cx.hU₁_open.mem_nhds hu₀_U₁] with w hw
            exact Cx.graph_rel_eq_zero hw j
          have hfd0 : fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) (D.pres.relation j)) u₀
              (Pi.single k₀ 1) = 0 := by rw [hev0.fderiv_eq, fderiv_const_apply (0 : ℂ)]; rfl
          have h1 := hchain_poly (D.pres.relation j)
          rw [hfd0] at h1
          simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, C, Dg, A,
            Matrix.of_apply] using h1.symm
        have hDg_eq : Dg = -(C * ⅟A) := by
          have h1 : Dg * A = -C := eq_neg_of_add_eq_zero_right hchain_rel
          calc Dg = Dg * (A * ⅟A) := by rw [mul_invOf_self, Matrix.mul_one]
            _ = (Dg * A) * ⅟A := by rw [Matrix.mul_assoc]
            _ = -(C * ⅟A) := by rw [h1, Matrix.neg_mul]
        have hschur : (Dmat - C * ⅟A * B) 0 0 =
            fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) G_a) u₀ (Pi.single k₀ 1) := by
          have h1 := hchain_poly G_a
          have h2 : (Dmat + Dg * B) 0 0 =
              fderiv ℂ (fun w ↦ evalMvPolyC.{u} (zFun w) G_a) u₀ (Pi.single k₀ 1) := by
            simpa only [Matrix.add_apply, Matrix.mul_apply, Dmat, Dg, B, Matrix.of_apply]
              using h1.symm
          rw [hDg_eq, Matrix.neg_mul, ← sub_eq_add_neg] at h2
          exact h2
        rw [hmat_eq, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one, hschur]
        exact mul_ne_zero hA_det hk₀_ne
      have hsub := submersive_add_relations D.pres D.hdim g1 G1 (fun _ ↦ hGa) idx hidx φ
        (fun _ ↦ hφ_fa) hdet_ne
      have hspan_eq : Ideal.span (Set.range g1) = Ideal.span {f_a} := by
        rw [Set.range_const]
      let h_det : Γ(X, D.U₀) := MvPolynomial.aeval D.pres.val
        (Matrix.of fun r s : D.σ ⊕ Fin 1 ↦ MvPolynomial.pderiv (mapAll r) (relAll s)).det
      refine ⟨h_det, hsub.1, ?_, ?_⟩
      · have hsm := hsub.2.1; rwa [hspan_eq] at hsm
      · have hpr := hsub.2.2; rwa [hspan_eq] at hpr
    -- Prove `(Ideal.span {f_a}).radical = Ideal.span {f_a}` via colon-ideal Nullstellensatz!
    have hrad : (Ideal.span {f_a}).radical = Ideal.span {f_a} := by
      refine le_antisymm ?_ Ideal.le_radical
      intro r hr
      rw [Ideal.mem_radical_iff] at hr
      obtain ⟨k, hk⟩ := hr
      let J : Ideal Γ(X, D.U₀) :=
        { carrier := {y | y * r ∈ Ideal.span {f_a}}
          add_mem' := fun ha hb ↦ by
            change (_ + _) * r ∈ Ideal.span {f_a}; rw [add_mul]; exact Ideal.add_mem _ ha hb
          zero_mem' := by change 0 * r ∈ Ideal.span {f_a}; rw [zero_mul]; exact Ideal.zero_mem _
          smul_mem' := fun c _ hy ↦ by
            change (c * _) * r ∈ Ideal.span {f_a}; rw [mul_assoc]; exact Ideal.mul_mem_left _ c hy }
      have hJ_top : J = ⊤ := by
        by_contra hne
        obtain ⟨𝔪, h𝔪_max, hJ_le⟩ := Ideal.exists_le_maximal J hne
        have : 𝔪.IsMaximal := h𝔪_max
        have : Algebra.FiniteType (ULift.{u} ℂ) Γ(X, D.U₀) := D.pres.toPresentation.finiteType
        obtain ⟨φ, hφ_ker⟩ := exists_algHom_ker_eq_of_isMaximal 𝔪
        let x : M := complexPointOfAlgHom D.hU₀_aff φ
        have hxU₀ : x.toSchemePoint ∈ D.U₀ := complexPointOfAlgHom_mem D.hU₀_aff φ
        have hφ_eq : complexPointEvalAlgHom x D.U₀ hxU₀ = φ := by
          apply AlgHom.ext; intro s; exact complexPointEval_complexPointOfAlgHom D.hU₀_aff φ s
        have hfa_J : f_a ∈ J := by
          change f_a * r ∈ Ideal.span {f_a}
          exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)
        have hφ_fa : φ f_a = 0 := by
          have hmem : f_a ∈ RingHom.ker φ.toRingHom := hφ_ker.symm ▸ hJ_le hfa_J
          exact hmem
        have hxZa : x.toSchemePoint ∈ Z_a := by
          rw [hx_mem_Za_iff x i (D.hU₀_le_W hxU₀), ← hf_eval x hxU₀]
          change (complexPointEvalAlgHom x D.U₀ hxU₀ f_a).down = 0
          rw [hφ_eq, hφ_fa]; rfl
        obtain ⟨_, _, _, hpr⟩ := hpt x hxU₀ hxZa
        rw [hφ_eq] at hpr
        let : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
        let R := Localization.AtPrime (RingHom.ker φ.toRingHom)
        have hpow : (algebraMap Γ(X, D.U₀) R r) ^ k ∈ (Ideal.span {f_a}).map (algebraMap _ R) := by
          rw [← map_pow]; exact Ideal.mem_map_of_mem _ hk
        have hmem_loc : algebraMap Γ(X, D.U₀) R r ∈ (Ideal.span {f_a}).map (algebraMap _ R) :=
          hpr.mem_of_pow_mem k hpow
        rw [IsLocalization.mem_map_algebraMap_iff (RingHom.ker φ.toRingHom).primeCompl R]
          at hmem_loc
        obtain ⟨⟨⟨a', ha'_mem⟩, ⟨s, hs⟩⟩, hEq⟩ := hmem_loc
        have hsr : s * r ∈ Ideal.span {f_a} := by
          have h1 : algebraMap Γ(X, D.U₀) R (s * r) = algebraMap Γ(X, D.U₀) R a' := by
            rw [map_mul, mul_comm]; exact hEq
          rw [IsLocalization.eq_iff_exists (RingHom.ker φ.toRingHom).primeCompl] at h1
          obtain ⟨⟨t, ht⟩, ht_eq⟩ := h1
          have htsr : t * (s * r) ∈ Ideal.span {f_a} := by
            rw [ht_eq]; exact Ideal.mul_mem_left _ t ha'_mem
          have hts_J : t * s ∈ J := by change (t * s) * r ∈ Ideal.span {f_a}; rwa [mul_assoc]
          have hts_ker : t * s ∈ RingHom.ker φ.toRingHom := hφ_ker.symm ▸ hJ_le hts_J
          exact ((RingHom.ker_isPrime φ.toRingHom).mem_or_mem hts_ker).elim
            (fun h ↦ (ht h).elim) (fun h ↦ (hs h).elim)
        exact hs (hφ_ker.symm ▸ hJ_le hsr)
      have h1J : (1 : Γ(X, D.U₀)) ∈ J := hJ_top ▸ trivial
      simpa [J] using h1J
    refine ⟨hpt, (hpre_zero_aff i D.U₀ D.hU₀_aff D.hU₀_le_W).2.trans hrad⟩
  -- Step 7: Prove global `SmoothOfRelativeDimension d' toSpecY` at EVERY scheme point `y : Y_a`!
  have hsmY : SmoothOfRelativeDimension d' toSpecY := by
    refine ⟨fun y ↦ ?_⟩
    let xS : X := i_a.base y
    have hxS_Za : xS ∈ Z_a := by
      have hm : xS ∈ Set.range i_a.base := ⟨y, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at hm
    -- Lift `xS` to a complex point `x₀ ∈ Z_a(ℂ)` with `xS ⤳ x₀.toSchemePoint`:
    obtain ⟨S_op, _, V, hV_aff, hxS_V, hVS, hsmV⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (n := d' + 1) (f := toSpecC) xS
    have hS_top : S_op = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
      have : pt = toSpecC.base xS := Subsingleton.elim _ _
      rw [this]; exact hVS hxS_V
    have hsmV_top : RingHom.IsStandardSmoothOfRelativeDimension (d' + 1)
        (toSpecC.appLE ⊤ V (fun _ _ ↦ trivial)).hom := by
      revert hVS hsmV; rw [hS_top]; intro _ h; exact h
    let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
    let : Algebra (ULift.{u} ℂ) Γ(X, V) := sectionComplexAlg toSpecC V
    have hsmV_alg : Algebra.IsStandardSmoothOfRelativeDimension (d' + 1) (ULift.{u} ℂ) Γ(X, V) := by
      change RingHom.IsStandardSmoothOfRelativeDimension (d' + 1)
        ((eTop.inv ≫ toSpecC.appLE ⊤ V (fun _ _ ↦ trivial)).hom)
      rw [CommRingCat.hom_comp]
      exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
        eTop.symm.commRingCatIsoToRingEquiv hsmV_top
    obtain ⟨_, _, _, _, PV, _⟩ := hsmV_alg.out
    have : Algebra.FiniteType (ULift.{u} ℂ) Γ(X, V) := PV.toPresentation.finiteType
    let qy : PrimeSpectrum Γ(X, V) := hV_aff.primeIdealOf ⟨xS, hxS_V⟩
    obtain ⟨𝔪, h𝔪_max, hqy_le⟩ := Ideal.exists_le_maximal qy.asIdeal qy.isPrime.ne_top
    have : 𝔪.IsMaximal := h𝔪_max
    obtain ⟨φ₀, hφ₀⟩ := exists_algHom_ker_eq_of_isMaximal 𝔪
    let x₀ : M := complexPointOfAlgHom hV_aff φ₀
    have hx₀_V : x₀.toSchemePoint ∈ V := complexPointOfAlgHom_mem hV_aff φ₀
    have hspec : xS ⤳ x₀.toSchemePoint := by
      let q₀ : PrimeSpectrum Γ(X, V) := (Spec.map (CommRingCat.ofHom φ₀.toRingHom)).base default
      have hq₀_eq : q₀.asIdeal = 𝔪 := by
        rw [← hφ₀]; ext s
        let pt : PrimeSpectrum (ULift.{u} ℂ) := default
        have hq_eq : q₀ = PrimeSpectrum.comap φ₀.toRingHom pt := by
          dsimp only [q₀]
          rw [Subsingleton.elim (default : SpecComplex.{u}) pt]
          rfl
        have hbot : pt.asIdeal = ⊥ := primeSpectrum_ulift_complex_asIdeal pt
        rw [hq_eq, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot]
        rfl
      have hqy_le' : qy ≤ q₀ := by
        change qy.asIdeal ≤ q₀.asIdeal; rw [hq₀_eq]; exact hqy_le
      have hspec_Spec : qy ⤳ q₀ := (PrimeSpectrum.le_iff_specializes qy q₀).mp hqy_le'
      have hfrom_y : hV_aff.fromSpec qy = xS := hV_aff.fromSpec_primeIdealOf ⟨xS, hxS_V⟩
      have hfrom_0 : hV_aff.fromSpec q₀ = x₀.toSchemePoint := rfl
      rw [← hfrom_y, ← hfrom_0]
      exact hspec_Spec.map hV_aff.fromSpec.continuous
    have hx₀_Za : x₀.toSchemePoint ∈ Z_a :=
      hZa_cl.closure_subset_iff.mpr Set.Subset.rfl
        (closure_mono (Set.singleton_subset_iff.mpr hxS_Za) (specializes_iff_mem_closure.mp hspec))
    -- Take `D := smoothProjectiveAffineDatum (d' + 1) e x₀` and extract `h_det`!
    let D := smoothProjectiveAffineDatum (d' + 1) e x₀
    let i := D.chartIdx
    let Ui := projBasicOpen.{u} N i
    let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    let f_a : Γ(X, D.U₀) := (eUi.hom ≫ e.hom.app Ui ≫ X.presheaf.map (homOfLE D.hU₀_le_W).op).hom
      (linearAwayElem.{u} a i)
    obtain ⟨hpt_D, hId_D⟩ := hdatum_smooth x₀ D
    let : Algebra (ULift.{u} ℂ) Γ(X, D.U₀) := sectionComplexAlg toSpecC D.U₀
    obtain ⟨h_det, hdet_ne, hsm_loc, _⟩ := hpt_D x₀ D.hxU₀ hx₀_Za
    have hx₀_det : x₀.toSchemePoint ∈ X.basicOpen h_det :=
      (mem_basicOpen_iff_complexPointEval_ne_zero x₀ D.hxU₀ h_det).mpr hdet_ne
    have hxS_det : xS ∈ X.basicOpen h_det := hspec.mem_open (X.basicOpen h_det).isOpen hx₀_det
    have hxS_U₀ : xS ∈ D.U₀ := hspec.mem_open D.U₀.isOpen D.hxU₀
    -- Transfer `IsStandardSmoothOfRelativeDimension d'` to `Y_a.basicOpen sec_det ∋ y`!
    let U₀_aff : X.affineOpens := ⟨D.U₀, D.hU₀_aff⟩
    let V₀ : Y_a.Opens := i_a ⁻¹ᵁ D.U₀
    have hV₀_aff : IsAffineOpen V₀ := D.hU₀_aff.preimage i_a
    let I0 : Ideal Γ(X, D.U₀) := Ideal.span {f_a}
    have hI0_eq : I_a.ideal U₀_aff = I0 := hId_D
    let eQuot : (Γ(X, D.U₀) ⧸ I0) ≃+* (Γ(X, D.U₀) ⧸ I_a.ideal U₀_aff) :=
      Ideal.quotientEquiv I0 (I_a.ideal U₀_aff) (RingEquiv.refl _)
        (by change I_a.ideal U₀_aff = Ideal.map (RingHom.id _) I0; rw [Ideal.map_id, hI0_eq])
    let eS₀ := eQuot.trans (I_a.subschemeObjIso U₀_aff).symm.commRingCatIsoToRingEquiv
    let eS : (Γ(X, D.U₀) ⧸ I0) ≃+* Γ(Y_a, V₀) :=
      { toEquiv := eS₀.toEquiv, map_mul' := eS₀.map_mul', map_add' := eS₀.map_add' }
    let mkI := Ideal.Quotient.mk I0
    let sec_det : Γ(Y_a, V₀) := eS (mkI h_det)
    have hsec_eq_app : sec_det = (i_a.app D.U₀).hom h_det := by
      have hsub_app := I_a.subschemeι_app U₀_aff
      change eS (mkI h_det) = (I_a.subschemeι.app D.U₀).hom h_det
      rw [hsub_app]; rfl
    have hy_det : y ∈ Y_a.basicOpen sec_det := by
      have hpre : i_a ⁻¹ᵁ X.basicOpen h_det = Y_a.basicOpen ((i_a.app D.U₀).hom h_det) :=
        Scheme.preimage_basicOpen i_a h_det
      rw [hsec_eq_app, ← hpre]; exact hxS_det
    let Wy : Y_a.Opens := Y_a.basicOpen sec_det
    have hWy_aff : IsAffineOpen Wy := hV₀_aff.basicOpen sec_det
    refine ⟨⊤, isAffineOpen_top SpecComplex.{u}, Wy, hWy_aff, hy_det, le_top, ?_⟩
    let eR : ULift.{u} ℂ ≃+* Γ(SpecComplex.{u}, ⊤) := eTop.symm.commRingCatIsoToRingEquiv
    have hres_le : Wy ≤ V₀ := Y_a.basicOpen_le sec_det
    let res : Γ(Y_a, V₀) →+* Γ(Y_a, Wy) := (Y_a.presheaf.map (homOfLE hres_le).op).hom
    let : Algebra Γ(Y_a, V₀) Γ(Y_a, Wy) := res.toAlgebra
    have : IsLocalization.Away sec_det Γ(Y_a, Wy) := hV₀_aff.isLocalization_basicOpen sec_det
    let eLoc : Localization.Away (mkI h_det) ≃+* Γ(Y_a, Wy) :=
      IsLocalization.ringEquivOfRingEquiv
        (R := Γ(X, D.U₀) ⧸ I0) (P := Γ(Y_a, V₀))
        (M := Submonoid.powers (mkI h_det)) (T := Submonoid.powers sec_det)
        (Localization.Away (mkI h_det)) Γ(Y_a, Wy) eS (by rw [Submonoid.map_powers]; rfl)
    have hcomm : ((toSpecY.appLE ⊤ Wy le_top).hom.comp eR.toRingHom) =
        eLoc.toRingHom.comp (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI h_det))) := by
      ext c
      have hcomp_app : toSpecY.appLE ⊤ Wy le_top =
          toSpecC.appLE ⊤ D.U₀ (fun _ _ ↦ trivial) ≫ i_a.app D.U₀ ≫
            Y_a.presheaf.map (homOfLE hres_le).op := by
        dsimp only [toSpecY]
        rw [Scheme.Hom.comp_appLE i_a toSpecC ⊤ Wy le_top]
        dsimp only [Scheme.Hom.appLE]; rw [Category.assoc]
        have hnat := i_a.naturality
          (homOfLE (show D.U₀ ≤ toSpecC ⁻¹ᵁ ⊤ from fun _ _ ↦ trivial)).op
        congr 1
        rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp]; rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, hcomp_app]
      have hsub_app := I_a.subschemeι_app U₀_aff
      have hloc_c : eLoc (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI h_det)) c) =
          res (eS (mkI (algebraMap (ULift.{u} ℂ) Γ(X, D.U₀) c))) := by
        rw [IsScalarTower.algebraMap_apply (ULift.{u} ℂ) (Γ(X, D.U₀) ⧸ I0)
          (Localization.Away (mkI h_det)) c]
        have hq : algebraMap (ULift.{u} ℂ) (Γ(X, D.U₀) ⧸ I0) c =
            mkI (algebraMap (ULift.{u} ℂ) Γ(X, D.U₀) c) :=
          IsScalarTower.algebraMap_apply (ULift.{u} ℂ) Γ(X, D.U₀) (Γ(X, D.U₀) ⧸ I0) c
        rw [hq]
        exact IsLocalization.ringEquivOfRingEquiv_eq _ _
      change res ((I_a.subschemeι.app D.U₀).hom (algebraMap (ULift.{u} ℂ) Γ(X, D.U₀) c)) =
        eLoc (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI h_det)) c)
      rw [hloc_c, hsub_app]; rfl
    have hsm_alg : RingHom.IsStandardSmoothOfRelativeDimension d'
        (algebraMap (ULift.{u} ℂ) (Localization.Away (mkI h_det))) := by
      rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]; exact hsm_loc
    have hcomp_sm := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eLoc hsm_alg
    rw [← hcomm] at hcomp_sm
    have hfinal := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ eR.symm hcomp_sm
    have hcancel_eR : (((toSpecY.appLE ⊤ Wy le_top).hom.comp eR.toRingHom).comp
        eR.symm.toRingHom) = (toSpecY.appLE ⊤ Wy le_top).hom := by ext z; simp
    rwa [hcancel_eR] at hfinal
  -- Step 8: Prove `i_{a*}(1_{Y_a}) = e.hyperplaneClass` via Poincaré–Lelong + transversality!
  refine ⟨Y_a, i_a, hi_a, hsmY, hprojY, ?_⟩
  obtain ⟨S₁, hS₁, ord, hord_loc, hS₁_sup, hS₁_sub, hPL⟩ :=
    poincare_lelong_global_section (d' := d') H s_a Z_a hZa_cl hZa_ne hZa_sup
  -- Step 8a: Every component `η ∈ S₁` has exact vanishing order `ord η = 1`!
  have hord_one : ∀ η ∈ S₁, ord η = 1 := by
    intro η hηS₁
    obtain ⟨z, hz_sm, Φ, i_b, hi_b, u, hu_cd, hu_eq⟩ := hord_loc η hηS₁
    let U_w := (splitLastMeasurableEquiv d') ⁻¹'
      (Metric.ball (0 : Fin d' → ℂ) Φ.r₁ ×ˢ Metric.ball (0 : ℂ) Φ.r₂)
    have hUw_open : IsOpen U_w := by
      have hEq_sp : (splitLastMeasurableEquiv d' : (Fin (d' + 1) → ℂ) → (Fin d' → ℂ) × ℂ) =
          fun w ↦ (fun k : Fin d' ↦ w k.castSucc, w (Fin.last d')) := by
        funext w; apply Prod.ext
        · funext k; change w ((Fin.last d').succAbove k) = w k.castSucc; rw [Fin.succAbove_last]
        · rfl
      have hcont : Continuous (splitLastMeasurableEquiv d') := by
        rw [hEq_sp]
        exact (continuous_pi fun k : Fin d' ↦ continuous_apply k.castSucc).prodMk
          (continuous_apply (Fin.last d'))
      exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hcont
    have h0_Uw : (0 : Fin (d' + 1) → ℂ) ∈ U_w := by
      change (splitLastMeasurableEquiv d' 0).1 ∈ Metric.ball 0 Φ.r₁ ∧
        (splitLastMeasurableEquiv d' 0).2 ∈ Metric.ball 0 Φ.r₂
      have h0 : splitLastMeasurableEquiv d' 0 = (0, 0) := by
        apply Prod.ext
        · funext k; rfl
        · rfl
      rw [h0]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩
    have hsym0 : Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm 0) = z := by
      have hp0 : (prodFinOneEquiv d').symm 0 = (0, 0) := by
        apply Prod.ext
        · funext k; rfl
        · funext j; rfl
      rw [hp0, ← Φ.map_base, Φ.toOpenPartialHomeomorph.left_inv Φ.mem_source]
    have hz_cl : z.toSchemePoint ∈ closure ({η} : Set X) := by
      have h1 := hz_sm.1; rwa [subvarietyComplexPoints_eq_preimage] at h1
    have hz_Za : z.toSchemePoint ∈ Z_a :=
      hZa_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (hS₁_sub η hηS₁)) hz_cl
    have hz_cov : z ∈ H.cover i_b := hi_b Φ.mem_source
    have hs0 : s_a.localVal i_b z = 0 := (hx_mem_Za_iff z i_b hz_cov).mp hz_Za
    have hord_ne0 : ord η ≠ 0 := by
      intro h0
      have hval := (hu_eq 0 h0_Uw).2
      rw [hsym0, hs0, h0, pow_zero, one_mul] at hval
      exact (hu_eq 0 h0_Uw).1 hval.symm
    have hord_lt2 : ord η < 2 := by
      by_contra hge2; push Not at hge2
      -- For `ord η ≥ 2`, `fderiv ℂ (fun w ↦ (w (Fin.last d')) ^ ord η * u w) 0 = 0`!
      have hfd_w0 : fderiv ℂ (fun w : Fin (d' + 1) → ℂ ↦
          s_a.localVal i_b
            (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))) 0 = 0 := by
        have hev : (fun w : Fin (d' + 1) → ℂ ↦
            s_a.localVal i_b (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)))
            =ᶠ[𝓝 0] fun w ↦ (w (Fin.last d')) ^ ord η * u w := by
          filter_upwards [hUw_open.mem_nhds h0_Uw] with w hw
          exact (hu_eq w hw).2
        have hpow_fd :
            HasFDerivAt (𝕜 := ℂ) (fun w : Fin (d' + 1) → ℂ ↦ (w (Fin.last d')) ^ ord η) 0 0 := by
          have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d' + 1) ↦ ℂ)
            (Fin.last d')).hasFDerivAt (x := 0)).pow (ord η)
          have hz_pow : (0 : ℂ) ^ (ord η - 1) = 0 := zero_pow (by omega)
          simpa [hz_pow] using h1
        have hu_fd : HasFDerivAt u (fderiv ℂ u 0) 0 :=
          ((hu_cd.contDiffAt (hUw_open.mem_nhds h0_Uw)).differentiableAt (by simp)).hasFDerivAt
        have hmul := hpow_fd.mul hu_fd
        have hz_p : ((0 : Fin (d' + 1) → ℂ) (Fin.last d')) ^ ord η = 0 := zero_pow (by omega)
        rw [hz_p, zero_smul, smul_zero, add_zero] at hmul
        exact (hmul.congr_of_eventuallyEq hev).fderiv
      -- Compose with `c_z ↦ prodFinOneEquiv (Φ (c_z.symm v))` to get `fderiv (s_a ∘ c_z.symm) = 0`!
      let cz := chartAt (Fin (d' + 1) → ℂ) z
      have hcz : cz ∈ atlas (Fin (d' + 1) → ℂ) M := chart_mem_atlas _ z
      have hz_cz : z ∈ cz.source := mem_chart_source _ z
      let g_tr : (Fin (d' + 1) → ℂ) → (Fin (d' + 1) → ℂ) :=
        fun v ↦ prodFinOneEquiv d' (Φ.toOpenPartialHomeomorph (cz.symm v))
      have hg_0 : g_tr (cz z) = 0 := by
        dsimp only [g_tr]
        rw [cz.left_inv hz_cz, Φ.map_base]
        funext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [prodFinOneEquiv]
      have hg_diff : DifferentiableAt ℂ g_tr (cz z) := by
        have hcd := (contMDiffWithinAt_iff.mp (Φ.contMDiffOn_toFun z Φ.mem_source)).2
        have hopen_tr : IsOpen (cz.target ∩ cz.symm ⁻¹' Φ.toOpenPartialHomeomorph.source) :=
          cz.isOpen_inter_preimage_symm Φ.toOpenPartialHomeomorph.open_source
        have hmem_tr : cz z ∈ cz.target ∩ cz.symm ⁻¹' Φ.toOpenPartialHomeomorph.source :=
          ⟨cz.map_source hz_cz, by
            change cz.symm (cz z) ∈ Φ.toOpenPartialHomeomorph.source
            rw [cz.left_inv hz_cz]; exact Φ.mem_source⟩
        have h1 : ContDiffWithinAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ cz.symm)
            (cz.symm ⁻¹' Φ.toOpenPartialHomeomorph.source) (cz z) := by
          simpa [cz, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Set.preimage_id, Set.inter_univ, Set.univ_inter] using hcd
        have hΦ_diff : DifferentiableAt ℂ (Φ.toOpenPartialHomeomorph ∘ cz.symm) (cz z) :=
          ((h1.mono Set.inter_subset_right).contDiffAt (hopen_tr.mem_nhds hmem_tr)).differentiableAt
            (by simp)
        exact (prodFinOneEquiv d').differentiableAt.comp (cz z) hΦ_diff
      have hf_diff : DifferentiableAt ℂ (fun w : Fin (d' + 1) → ℂ ↦
          s_a.localVal i_b (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))) 0 := by
        have hev : (fun w : Fin (d' + 1) → ℂ ↦
            s_a.localVal i_b (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w)))
            =ᶠ[𝓝 0] fun w ↦ (w (Fin.last d')) ^ ord η * u w := by
          filter_upwards [hUw_open.mem_nhds h0_Uw] with w hw
          exact (hu_eq w hw).2
        have hcd_rhs : ContDiffAt ℂ ∞ (fun w : Fin (d' + 1) → ℂ ↦
            (w (Fin.last d')) ^ ord η * u w) 0 :=
          ((contDiff_apply ℂ (fun _ : Fin (d' + 1) ↦ ℂ) (Fin.last d')).pow (ord η)).contDiffAt.mul
            (hu_cd.contDiffAt (hUw_open.mem_nhds h0_Uw))
        exact (hcd_rhs.congr_of_eventuallyEq hev).differentiableAt (by simp)
      have hev_cz : (fun v ↦ s_a.localVal i_b (cz.symm v)) =ᶠ[𝓝 (cz z)]
          (fun w ↦ s_a.localVal i_b
            (Φ.toOpenPartialHomeomorph.symm ((prodFinOneEquiv d').symm w))) ∘ g_tr := by
        have hopen_tr : IsOpen (cz.target ∩ cz.symm ⁻¹' Φ.toOpenPartialHomeomorph.source) :=
          cz.isOpen_inter_preimage_symm Φ.toOpenPartialHomeomorph.open_source
        have hmem_tr : cz z ∈ cz.target ∩ cz.symm ⁻¹' Φ.toOpenPartialHomeomorph.source :=
          ⟨cz.map_source hz_cz, by
            change cz.symm (cz z) ∈ Φ.toOpenPartialHomeomorph.source
            rw [cz.left_inv hz_cz]; exact Φ.mem_source⟩
        filter_upwards [hopen_tr.mem_nhds hmem_tr] with v hv
        change s_a.localVal i_b (cz.symm v) =
          s_a.localVal i_b (Φ.toOpenPartialHomeomorph.symm
            ((prodFinOneEquiv d').symm
              (prodFinOneEquiv d' (Φ.toOpenPartialHomeomorph (cz.symm v)))))
        rw [(prodFinOneEquiv d').symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv hv.2]
      have hfd_cz0 : fderiv ℂ (fun v ↦ s_a.localVal i_b (cz.symm v)) (cz z) = 0 := by
        rw [hev_cz.fderiv_eq, fderiv_comp (cz z) (hg_0.symm ▸ hf_diff) hg_diff, hg_0, hfd_w0,
          ContinuousLinearMap.zero_comp]
      exact ha_trans z i_b hz_cov cz hcz hz_cz hs0 hfd_cz0
    omega
  -- Step 8b: Deduce `e.hyperplaneClass = ∑ η ∈ S₁.attach, cl_1([η])` from Poincaré–Lelong!
  have hHyp_eq : e.hyperplaneClass =
      ∑ η ∈ S₁.attach, irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
        η.val (hS₁ η.val η.prop) := by
    have hcurv_eq : cinfDeRhamClass H.curvatureForm H.curvatureForm_closed =
        deRhamToCInfDeRham (d' + 1) M 2
          (deRhamClass (e.holomorphicImmersion (d := d' + 1)).inducedKahlerForm
            (e.holomorphicImmersion (d := d' + 1)).inducedKahlerForm_closed) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      exact HermHolLineBundle.curvatureForm_hyperplane (d := d' + 1) e
    have hdeRham_eq :
        (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
            (complexificationMap _ e.hyperplaneClass) =
          (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
            (complexificationMap _
              (∑ η ∈ S₁.attach, irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
                η.val (hS₁ η.val η.prop))) := by
      apply smul_right_injective (M := CInfDeRhamCohomology (d' + 1) M 2)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      dsimp only
      have hLHS : (Real.pi : ℂ) •
          (smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm
            (complexificationMap _ e.hyperplaneClass) =
          cinfDeRhamClass H.curvatureForm H.curvatureForm_closed := by
        apply (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d' + 1)
          (toSpecC := toSpecC) 2).1
        rw [hcurv_eq, smoothProjective_deRham_kahlerForm_eq_pi_mul_hyperplaneClass (d := d' + 1) e,
          map_smul]
        congr 1
        dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply]
        let hgc := (exists_goodCover_smoothProjective (d := d' + 1)
          (toSpecC := toSpecC)).choose_spec.choose_spec
        exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular (d' + 1) M 2)
          (cinfDeRhamToSmoothSingular_bijective_of_goodCover 2 hgc)).apply_symm_apply _
      rw [hLHS, hPL]
      congr 3
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [hord_one η.val η.prop, Nat.cast_one, one_smul]
    exact complexificationMap_injective _
      ((smoothProjective_deRhamIso (d := d' + 1) (toSpecC := toSpecC) 2).symm.injective hdeRham_eq)
  -- Step 8c: Expand `1_{Y_a} = ∑_{ξ ∈ S₀_Y} cl_0([ξ])`, push by `i_{a*}`, and match `S₀_Y ≃ S₁`!
  obtain ⟨hM₀_fin, _, _, _⟩ := minimalPoints_partition_and_smooth (d := d') (toSpecC := toSpecY)
  let S₀_Y : Finset Y_a := hM₀_fin.toFinset
  have hS₀_Y : ∀ ξ : Y_a, ξ ∈ S₀_Y ↔ Order.coheight ξ = ((0 : ℕ) : ℕ∞) := fun ξ ↦
    hM₀_fin.mem_toFinset
  rw [rationalSingularCupUnit_eq_sum_codimZero (d := d') (toSpecC := toSpecY) S₀_Y hS₀_Y, map_sum,
    hHyp_eq]
  have hcoh1_Y : ∀ ξ : S₀_Y, Order.coheight (i_a.base ξ.val) = ((1 : ℕ) : ℕ∞) := fun ξ ↦ by
    have h := (isClosedImmersion_coheight_eq (d_Y := d') (d_X := d' + 1) (p := 0)
      (toSpecY := toSpecY) (toSpecX := toSpecC) i_a rfl ξ.val ((hS₀_Y ξ.val).mp ξ.prop)).2
    have h1 : d' + 1 - (d' - 0) = 1 := by omega
    rw [h1] at h
    exact h
  have hpush_term : ∀ ξ : S₀_Y,
      smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
          (toSpecX := toSpecY) (toSpecY := toSpecC) i_a rfl
          (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
          (irreducibleCycleClass (d := d') (p := 0) (toSpecC := toSpecY)
            ξ.val ((hS₀_Y ξ.val).mp ξ.prop)) =
        irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC)
          (i_a.base ξ.val) (hcoh1_Y ξ) := fun ξ ↦ by
    have hgi := smoothProjective_gysinPushforward_irreducibleCycleClass (d_Y := d') (d_X := d' + 1)
      (p := 0) (toSpecY := toSpecY) (toSpecX := toSpecC) i_a rfl ξ.val ((hS₀_Y ξ.val).mp ξ.prop)
    have haux : ∀ {a : ℕ} (ha : a = 1) (hcoh : Order.coheight (i_a.base ξ.val) = (a : ℕ∞))
        (hle : 2 * a ≤ 2 * (d' + 1)) (hdeg : 2 * d' - 2 * 0 = 2 * (d' + 1) - 2 * a),
        smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
            (toSpecX := toSpecY) (toSpecY := toSpecC) i_a rfl (Nat.zero_le _) hle hdeg
            (irreducibleCycleClass (d := d') (p := 0) (toSpecC := toSpecY)
              ξ.val ((hS₀_Y ξ.val).mp ξ.prop)) =
          irreducibleCycleClass (d := d' + 1) (p := a) (toSpecC := toSpecC) (i_a.base ξ.val) hcoh →
        smoothProjective_gysinPushforward (d₁ := d') (d₂ := d' + 1)
            (toSpecX := toSpecY) (toSpecY := toSpecC) i_a rfl
            (Nat.zero_le (2 * d')) (by omega : 2 ≤ 2 * (d' + 1)) (by omega)
            (irreducibleCycleClass (d := d') (p := 0) (toSpecC := toSpecY)
              ξ.val ((hS₀_Y ξ.val).mp ξ.prop)) =
          irreducibleCycleClass (d := d' + 1) (p := 1) (toSpecC := toSpecC) (i_a.base ξ.val)
            (ha ▸ hcoh) := by
      rintro _ rfl hcoh hle hdeg h; exact h
    exact haux (by omega : d' + 1 - (d' - 0) = 1) _ _ _ hgi
  -- Biject `S₀_Y` onto `S₁` via `ξ ↦ i_a.base ξ`!
  have himg_mem : ∀ ξ : S₀_Y, i_a.base ξ.val ∈ S₁ := fun ξ ↦ by
    have hmemZ : i_a.base ξ.val ∈ Z_a := by
      have hm : i_a.base ξ.val ∈ Set.range i_a.base := ⟨ξ.val, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at hm
    exact hS₁_sup (i_a.base ξ.val) (hcoh1_Y ξ) hmemZ
  have hbij : Function.Bijective (fun ξ : S₀_Y ↦ (⟨i_a.base ξ.val, himg_mem ξ⟩ : S₁)) := by
    constructor
    · intro ξ₁ ξ₂ hEq
      exact Subtype.ext (i_a.isClosedEmbedding.injective (congrArg (fun p : S₁ ↦ p.val) hEq))
    · intro ⟨η, hηS₁⟩
      have hηZ : η ∈ Set.range i_a.base := by
        rw [Scheme.IdealSheafData.range_subschemeι]; exact hS₁_sub η hηS₁
      obtain ⟨ξ, hξ_eq⟩ := hηZ
      have hξ_coh0 : Order.coheight ξ = ((0 : ℕ) : ℕ∞) := by
        change Order.coheight ξ = (0 : ℕ∞)
        rw [Order.coheight_eq_zero]
        intro ξ' hle
        by_contra hnot
        have hne_ξ : ξ' ≠ ξ := fun h ↦ hnot (h ▸ le_rfl)
        have hspecY : ξ' ⤳ ξ := hle
        have hspecX : i_a.base ξ' ⤳ i_a.base ξ := hspecY.map i_a.continuous
        have hneX : i_a.base ξ' ≠ i_a.base ξ := fun h ↦ hne_ξ (i_a.isClosedEmbedding.injective h)
        have hltX : i_a.base ξ < i_a.base ξ' :=
          lt_iff_le_not_ge.mpr ⟨hspecX, fun h ↦ hneX (hspecX.antisymm h).eq⟩
        have hξ'Z : i_a.base ξ' ∈ Z_a := by
          have hm : i_a.base ξ' ∈ Set.range i_a.base := ⟨ξ', rfl⟩
          rwa [Scheme.IdealSheafData.range_subschemeι] at hm
        -- Since `X` is irreducible and `Z_a ≠ univ`, `genericPoint X ∉ Z_a`, giving length-2 chain!
        let ηX : X := genericPoint X
        have hηX_notZ : ηX ∉ Z_a := fun hmem ↦ hZa_ne (Set.eq_univ_iff_forall.mpr fun z ↦
          hZa_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
            (by rw [genericPoint_spec X]; exact Set.mem_univ z))
        have hspec0 : ηX ⤳ i_a.base ξ' :=
          specializes_iff_mem_closure.mpr (by rw [genericPoint_spec X]; exact Set.mem_univ _)
        have hne0 : ηX ≠ i_a.base ξ' := fun h ↦ hηX_notZ (h ▸ hξ'Z)
        have hlt0 : i_a.base ξ' < ηX :=
          lt_iff_le_not_ge.mpr ⟨hspec0, fun h ↦ hne0 (hspec0.antisymm h).eq⟩
        have h1 : ((1 : ℕ) : ℕ∞) ≤ Order.coheight (i_a.base ξ') :=
          le_trans (by simp) (Order.coheight_add_one_le hlt0)
        have h2 : Order.coheight (i_a.base ξ') + 1 ≤ Order.coheight (i_a.base ξ) :=
          Order.coheight_add_one_le hltX
        rw [hξ_eq, hS₁ η hηS₁] at h2
        have h3 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := calc
          ((2 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 := by norm_cast
          _ ≤ Order.coheight (i_a.base ξ') + 1 := by gcongr
          _ ≤ ((1 : ℕ) : ℕ∞) := h2
        have : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp h3
        omega
      exact ⟨⟨ξ, (hS₀_Y ξ).mpr hξ_coh0⟩, Subtype.ext hξ_eq⟩
  exact Finset.sum_bij (fun ξ _ ↦ (⟨i_a.base ξ.val, himg_mem ξ⟩ : S₁))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ hbij.1 h)
    (fun η _ ↦ by obtain ⟨ξ, hξ⟩ := hbij.2 η; exact ⟨ξ, Finset.mem_univ _, hξ⟩)
    (fun ξ _ ↦ hpush_term ξ)

end BertiniSmoothHyperplaneSection

-- === SECTION 4: Unconditional `p = d - 1`, `d ≤ 3`, `d ≥ 4` Bound & Phantom Reduction ===

section UnconditionalPredDimAndLowDimHodge

/-- **UNCONDITIONAL OFFICIAL CLAY HODGE CONJECTURE IN CODIMENSION `p = d - 1`**
(`satisfiesClayHodgeConjectureAt_pred_dim_unconditional`):
For **EVERY** smooth complex projective variety `X / Spec ℂ` of positive dimension `d ≥ 1` (with
ZERO extra hypotheses and ZERO free fields), every rational Hodge class of codimension `d - 1`
(curve class / `H^{2d-2}(X, ℚ) ∩ H^{d-1, d-1}(X)`) is algebraic!
Proved unconditionally by induction on `d` using:
- `d = 1`: `satisfiesClayHodgeConjectureAt_zero_unconditional`,
- `d = 2`: `clay_lefschetz_one_one_unconditional`,
- `d = k + 3`: `exists_smooth_hyperplane_section_bertini` + Hard Lefschetz on Hodge classes +
  inductive hypothesis on the smooth Bertini hyperplane section `Y ↪ X` + Gysin projection! -/
theorem satisfiesClayHodgeConjectureAt_pred_dim_unconditional
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (hd : 1 ≤ d) :
    SatisfiesClayHodgeConjectureAt d toSpecC (d - 1) := by
  induction d generalizing X with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | k
    · exact satisfiesClayHodgeConjectureAt_zero_unconditional (X := X) 1 toSpecC
    · exact clay_lefschetz_one_one_unconditional (X := X) 2 toSpecC
    · refine satisfiesClayHodgeConjectureAt_of_irreducible (d := k + 3) (p := k + 2)
        (toSpecC := toSpecC) ?_
      intro Z toSpecZ _ hprojZ _ α hα
      let e : ProjectiveEmbedding toSpecZ := Classical.choice hprojZ.exists_closedImmersion
      obtain ⟨Y, i, _, _, _, hi_push⟩ :=
        exists_smooth_hyperplane_section_bertini (d' := k + 2) (toSpecC := toSpecZ) e
      -- Step 1: By Hard Lefschetz on Hodge classes, `L_e^{k + 1} : Hdg^1(Z) ≃ Hdg^{k + 2}(Z)`!
      have hbij := smoothProjective_hardLefschetz_hodgeClasses_bijective (d := k + 3)
        (toSpecC := toSpecZ) e (p := 1) (by omega)
      obtain ⟨⟨β, hβ⟩, hLβ⟩ := hbij.2 ⟨α, hα⟩
      have hα_eq : α = cohomCast (by omega : 2 * (1 + (k + 3 - 2 * 1)) = 2 * (k + 2))
          (e.canonicalLefschetzPow 1 (k + 3 - 2 * 1) β) :=
        (congrArg Subtype.val hLβ).symm
      -- Rewrite `L_e^{k + 1}(β) = γ ⌣ e.hyperplaneClass` where `γ = L_e^k(β) ∈ Hdg^{k + 1}(Z)`!
      let γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (k + 1)) :=
        cohomCast (by omega : 2 * (1 + k) = 2 * (k + 1)) (e.canonicalLefschetzPow 1 k β)
      have hγ_hodge : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := k + 3)
          (toSpecC := toSpecZ) (k + 1)).hodgeClasses := by
        have hmem := smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := k + 3) e 1 k hβ
        have hcast_h : ∀ {a b : ℕ} (hab : a = b)
            (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * a)),
            complexificationMap _ y ∈
              (smoothProjective_canonicalPureHodgeStructure (d := k + 3) (toSpecC := toSpecZ)
                (2 * a)).hodgePiece (a : ℤ) →
            complexificationMap _ (cohomCast (by omega : 2 * a = 2 * b) y) ∈
              (smoothProjective_canonicalPureHodgeStructure (d := k + 3) (toSpecC := toSpecZ)
                (2 * b)).hodgePiece (b : ℤ) := by
          rintro a _ rfl y hy; exact hy
        exact hcast_h (by omega : 1 + k = k + 1) _ hmem
      have hα_cup : (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
            (2 * (k + 2))) =
          cohomCast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) 2 (2 * (k + 1))
              e.hyperplaneClass γ) := by
        have hstep : (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ))
              (2 * (k + 2))) =
            rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * (k + 1)) 2
              γ e.hyperplaneClass := by
          rw [hα_eq]
          have haux : ∀ {r : ℕ} (hr : r = k + 1),
              cohomCast (by omega : 2 * (1 + r) = 2 * (k + 2))
                  (e.canonicalLefschetzPow 1 r β) =
                rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * (k + 1)) 2
                  γ e.hyperplaneClass := by
            rintro _ rfl
            change cohomCast (by omega : 2 * (1 + (k + 1)) = 2 * (k + 2))
              (e.canonicalLefschetzStep (1 + k) (e.canonicalLefschetzPow 1 k β)) = _
            have hstep_cast : ∀ {a b : ℕ} (hab : a = b)
                (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * a)),
                cohomCast (by omega : 2 * (a + 1) = 2 * (b + 1))
                    (e.canonicalLefschetzStep a u) =
                  e.canonicalLefschetzStep b (cohomCast (by omega : 2 * a = 2 * b) u) := by
              rintro a _ rfl u; rfl
            exact hstep_cast (by omega : 1 + k = k + 1) (e.canonicalLefschetzPow 1 k β)
          exact haux (by omega : k + 3 - 2 * 1 = k + 1)
        rw [hstep]
        have hcomm := smoothProjective_cup_comm (d := k + 3) (toSpecC := toSpecZ)
          γ e.hyperplaneClass
        have heven : (-1 : ℚ) ^ (2 * (k + 1) * 2) = 1 := by
          have : 2 * (k + 1) * 2 = 2 * (2 * (k + 1)) := by ring
          rw [this, pow_mul]; norm_num
        rw [heven, one_smul] at hcomm
        have h1 := congrArg (cohomCast (by omega : 2 * (k + 1) + 2 = 2 * (k + 2))) hcomm
        rw [cohomCast_comp] at h1
        exact h1.symm
      -- Step 2: Pull `γ` back to `Y` (`dim Y = k + 2`), apply IH at `k + 1 = (k + 2) - 1`, and
      -- push forward along `i : Y ↪ Z`!
      let iγ := smoothProjective_pullback (d₁ := k + 2) (d₂ := k + 3)
        (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl (2 * (k + 1)) γ
      have hiγ_hodge : iγ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := k + 2)
          (toSpecC := i ≫ toSpecZ) (k + 1)).hodgeClasses :=
        smoothProjective_pullback_mem_hodgeClasses (d₁ := k + 2) (d₂ := k + 3) i rfl (k + 1)
          hγ_hodge
      have hiγ_alg : iγ ∈ canonicalAlgebraicClasses (k + 2) (i ≫ toSpecZ) (k + 1) := by
        have hEq := (satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq (k + 2)
          (i ≫ toSpecZ) (k + 1)).mp (ih (X := Y) (i ≫ toSpecZ) (by omega))
        exact hEq ▸ hiγ_hodge
      have hpush_alg : smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
            (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
            (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
            (by omega : 2 * (k + 2) ≤ 2 * (k + 3)) (by omega) iγ ∈
          canonicalAlgebraicClasses (k + 3) toSpecZ (k + 2) := by
        have hp := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
          (d_Y := k + 2) (d_X := k + 3) (q := k + 1) i rfl (by omega) (by omega) hiγ_alg
        have haux : ∀ {a : ℕ} (ha : a = k + 2) (h1 : 2 * a ≤ 2 * (k + 3))
            (h2 : 2 * (k + 2) - 2 * (k + 1) = 2 * (k + 3) - 2 * a),
            smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
                (by omega : 2 * (k + 1) ≤ 2 * (k + 2)) h1 h2 iγ ∈
              canonicalAlgebraicClasses (k + 3) toSpecZ a →
            smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
                (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
                (by omega : 2 * (k + 2) ≤ 2 * (k + 3)) (by omega) iγ ∈
              canonicalAlgebraicClasses (k + 3) toSpecZ (k + 2) := by
          rintro _ rfl h1 h2 h; exact h
        exact haux (by omega : k + 1 + (k + 3 - (k + 2)) = k + 2) _ _ hp
      -- Step 3: Match `i_*(i^* γ) = α` by the Gysin projection formula + `i_*(1_Y) = H`!
      have hproj := smoothProjective_gysinPushforward_projection (d₁ := k + 2) (d₂ := k + 3)
        (k₁ := 0) (k₂ := 2) (m := 2 * (k + 1)) (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ)
        i rfl (by omega) (by omega) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecZ)))) γ
      rw [hi_push] at hproj
      have hproj_cast := congrArg (cohomCast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2))) hproj
      have hcast_push : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (k + 2)) (hb : b ≤ 2 * (k + 2))
          (ha' : a + 2 ≤ 2 * (k + 3)) (hb' : b + 2 ≤ 2 * (k + 3))
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints (i ≫ toSpecZ))) a),
          cohomCast (by omega : a + 2 = b + 2)
              (smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl ha ha' (by omega) u) =
            smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
              (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl hb hb' (by omega)
              (cohomCast hab u) := by
        rintro a _ rfl ha hb ha' hb' u; simp [cohomCast]
      have hcast_eq :
          cohomCast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2))
              (smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl (by omega) (by omega) (by omega)
                (rationalSingularCupProduct (TopCat.of (ComplexPoints (i ≫ toSpecZ)))
                  0 (2 * (k + 1))
                  (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecZ)))) iγ)) =
            smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
              (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
              (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
              (by omega : 2 * (k + 2) ≤ 2 * (k + 3)) (by omega) iγ := by
        have hcomm_cast : ∀ {c : ℕ} (hc : c = 0 + 2 * (k + 1) + 2)
            (h1 : c ≤ 2 * (k + 3)) (h2 : 2 * (k + 2) - (0 + 2 * (k + 1)) = 2 * (k + 3) - c),
            cohomCast (by omega : c = 2 * (k + 2))
                (smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                  (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl (by omega) h1 h2
                  (rationalSingularCupProduct (TopCat.of (ComplexPoints (i ≫ toSpecZ)))
                    0 (2 * (k + 1))
                    (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecZ)))) iγ)) =
              smoothProjective_gysinPushforward (d₁ := k + 2) (d₂ := k + 3)
                (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
                (by omega : 2 * (k + 1) ≤ 2 * (k + 2))
                (by omega : 2 * (k + 2) ≤ 2 * (k + 3)) (by omega) iγ := by
          rintro _ rfl h1 h2
          rw [hcast_push (Nat.zero_add (2 * (k + 1))) (by omega) (by omega) h1 (by omega),
            rationalSingularCupProduct_one_left]
        exact hcomm_cast (by omega : 2 + 2 * (k + 1) = 0 + 2 * (k + 1) + 2) (by omega) (by omega)
      change (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (k + 2))) ∈
        canonicalAlgebraicClasses (k + 3) toSpecZ (k + 2)
      rw [hα_cup, ← hproj_cast, hcast_eq]
      exact hpush_alg

/-- **UNCONDITIONAL OFFICIAL CLAY HODGE CONJECTURE FOR ALL VARIETIES OF DIMENSION `d ≤ 3`**
(`clayHodgeConjecture_of_dim_le_three_unconditional`):
For **EVERY** smooth complex projective variety `X / Spec ℂ` of dimension `d ≤ 3` (points, curves,
surfaces, and threefolds — ZERO extra hypotheses, ZERO free fields), the **full official Clay
Millennium Hodge Conjecture** `SatisfiesClayHodgeConjecture d toSpecC` holds unconditionally in
EVERY codimension `p : ℕ`! -/
theorem clayHodgeConjecture_of_dim_le_three_unconditional
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (hd : d ≤ 3) :
    SatisfiesClayHodgeConjecture d toSpecC := by
  intro p
  by_cases hp0 : p = 0
  · subst hp0; exact satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC
  by_cases hp1 : p = 1
  · subst hp1; exact clay_lefschetz_one_one_unconditional d toSpecC
  by_cases hpgt : d < p
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC hpgt
  by_cases hpeq : p = d
  · rw [hpeq]; exact satisfiesClayHodgeConjectureAt_dim d toSpecC
  have hp_pred : p = d - 1 := by omega
  rw [hp_pred]
  exact satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecC (by omega)

/-- **UNCONDITIONAL COUNTEREXAMPLE LOWER BOUND (`d ≥ 4 ∧ 2 ≤ p ≤ d - 2`)**
(`clay_counterexample_must_have_dim_ge_four_unconditional`):
Any counterexample to the official Clay Millennium Hodge Conjecture MUST have complex dimension
`d ≥ 4` and fail in an intermediate codimension `2 ≤ p ≤ d - 2` (so the minimal possible open
dimension/codimension is `(d, p) = (4, 2)` — middle cohomology `H⁴(X, ℚ)` of a fourfold)! -/
theorem clay_counterexample_must_have_dim_ge_four_unconditional
    {X : Scheme.{u}} (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (hfail : ¬ SatisfiesClayHodgeConjecture d toSpecC) :
    4 ≤ d ∧ ∃ p : ℕ, 2 ≤ p ∧ p + 2 ≤ d ∧ ¬ SatisfiesClayHodgeConjectureAt d toSpecC p := by
  have hd4 : 4 ≤ d := by
    by_contra hlt; push Not at hlt
    exact hfail (clayHodgeConjecture_of_dim_le_three_unconditional d toSpecC (by omega))
  refine ⟨hd4, ?_⟩
  have hex : ∃ p : ℕ, ¬ SatisfiesClayHodgeConjectureAt d toSpecC p := by
    by_contra hall; push Not at hall
    exact hfail hall
  obtain ⟨p, hp_fail⟩ := hex
  refine ⟨p, ?_, ?_, hp_fail⟩
  · by_contra hlt; push Not at hlt
    interval_cases p
    · exact hp_fail (satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC)
    · exact hp_fail (clay_lefschetz_one_one_unconditional d toSpecC)
  · by_contra hgt; push Not at hgt
    by_cases hpgt : d < p
    · exact hp_fail (satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC hpgt)
    by_cases hpeq : p = d
    · rw [hpeq] at hp_fail; exact hp_fail (satisfiesClayHodgeConjectureAt_dim d toSpecC)
    have hp_pred : p = d - 1 := by omega
    rw [hp_pred] at hp_fail
    exact hp_fail (satisfiesClayHodgeConjectureAt_pred_dim_unconditional d toSpecC (by omega))

/-- **UNCONDITIONAL NO-PHANTOM REDUCTION OF THE FULL CLAY MILLENNIUM HODGE CONJECTURE**
(`clayMillennium_of_no_smoothMorphism_phantom_unconditional`):
With codimension `0` (`Phase 26A`) and codimension `1` (`Phase 26B` unconditional Lefschetz `(1,1)`)
both discharged unconditionally with ZERO free fields, the single geometric no-phantom condition
`NoSmoothMorphismPhantomHodgeClasses.{u}` implies the **full official Clay Millennium Hodge
Conjecture** `ClayMillenniumHodgeConjecture.{u}`! -/
theorem clayMillennium_of_no_smoothMorphism_phantom_unconditional
    (hNoPhantom : NoSmoothMorphismPhantomHodgeClasses.{u}) :
    ClayMillenniumHodgeConjecture.{u} :=
  clayMillennium_of_no_smoothMorphism_phantom
    (fun _ d toSpecC _ _ ↦ clay_lefschetz_one_one_unconditional d toSpecC) hNoPhantom

end UnconditionalPredDimAndLowDimHodge

end HodgeConjecture.Cohomology
