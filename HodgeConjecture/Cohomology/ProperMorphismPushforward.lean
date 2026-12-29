/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ConiveauReductionEquiv
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Phase 26A-2: Proper Morphism Pushforward of Algebraic Cycle Classes

This module generalizes the closed-immersion cycle-class pushforward theorems of
`HodgeConjecture.Cohomology.ConiveauReductionEquiv` to **arbitrary `Spec ℂ`-morphisms**
`f : Y ⟶ X` between smooth complex projective varieties of ANY dimensions `d_Y, d_X` (covering
closed immersions, blowups `d_Y = d_X`, resolutions/alterations `d_Y ≤ d_X`, and projections
`d_Y > d_X`):

1. **Dominant Dimension Inequality (`smoothProjective_dominant_dim_le`)**:
   Every `η_Y : Y` of codimension `p` maps to `f.base η_Y : X` of codimension `p_X ≤ d_X` with
   `d_X - p_X ≤ d_Y - p`.
2. **Dimension-Drop Vanishing**
   (`smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop`):
   When `d_X - p_X < d_Y - p` and `d_Y - p ≤ d_X`, `f_*(cl_p([Z_Y])) = 0`.
3. **Generically Finite Degree Formula**
   (`smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism`):
   When `d_X - p_X = d_Y - p`,
   `f_*(cl_p([Z_Y])) = (f.residueDegree η_Y : ℚ) • cl_{p_X}([Z_X])`.
4. **Compatibility with `AlgebraicCycle.map` & Preservation of Canonical Algebraic Classes**:
   Proves `smoothProjective_gysinPushforward_cycleClassMap`,
   `smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism`, and specialized
   corollaries for `d_Y ≤ d_X`, blowups (`d_Y = d_X`), and projections (`d_Y ≥ d_X`).
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Proper Morphisms, Dominant Restriction f_Z, and Residue Degree ===

section ProperDominantRestriction

/-- Helper: functoriality of `Scheme.Hom.appLE` under composition `f ≫ g`. -/
private lemma pm_appLE_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ =
      (f ≫ g).appLE U W (e₂.trans (fun _ hx ↦ e₁ hx)) := by
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.comp_app]
  rw [f.naturality_assoc, ← Functor.map_comp]
  rfl

/-- Every `Spec ℂ`-morphism between projective schemes over `Spec ℂ` is automatically proper! -/
lemma isProper_of_hom_specC {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) : IsProper f := by
  have : IsProper (f ≫ toSpecX) := by rw [hi]; infer_instance
  exact IsProper.of_comp f toSpecX

/-- Under any proper morphism `f : Y ⟶ X`, `f(closure {η_Y}) = closure {f η_Y}`. -/
lemma image_closure_singleton_of_isProper {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    f.base '' closure ({η_Y} : Set Y) = closure ({f.base η_Y} : Set X) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hsub : closure ({η_Y} : Set Y) ⊆ f.base ⁻¹' closure ({f.base η_Y} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (subset_closure rfl))
        (isClosed_closure.preimage f.continuous)
    exact hsub hy
  · exact closure_minimal
      (Set.singleton_subset_iff.mpr ⟨η_Y, subset_closure rfl, rfl⟩)
      (f.isClosedMap _ isClosed_closure)

/-- Canonical dominant morphism `f_Z : subvarietyScheme η_Y ⟶ subvarietyScheme (f.base η_Y)`
induced by any proper morphism `f : Y ⟶ X`. -/
def subvarietyMap {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    subvarietyScheme η_Y ⟶ subvarietyScheme (f.base η_Y) := by
  have hrange : Set.range (subvarietyIncl η_Y ≫ f) = closure ({f.base η_Y} : Set X) := by
    change Set.range (f.base ∘ (subvarietyIncl η_Y).base) = _
    rw [Set.range_comp, range_subvarietyIncl η_Y, image_closure_singleton_of_isProper f η_Y]
  have hker : (subvarietyIncl (f.base η_Y)).ker ≤ (subvarietyIncl η_Y ≫ f).ker := by
    rw [subvarietyIncl, Scheme.IdealSheafData.ker_subschemeι]
    intro U
    have hrad : ((subvarietyIncl η_Y ≫ f).ker.ideal U).IsRadical := by
      rw [Scheme.Hom.ker_apply]
      have : _root_.IsReduced Γ(subvarietyScheme η_Y, (subvarietyIncl η_Y ≫ f) ⁻¹ᵁ U.val) :=
        inferInstance
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
    rw [← hrad.radical]
    have hsup : (subvarietyIncl η_Y ≫ f).ker.support ≤ subvarietyClosed (f.base η_Y) := by
      change ((subvarietyIncl η_Y ≫ f).ker.support : Set X) ⊆ closure {f.base η_Y}
      rw [Scheme.Hom.support_ker, hrange]
      exact closure_minimal subset_rfl isClosed_closure
    have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
    exact hle U
  exact IsClosedImmersion.lift (subvarietyIncl (f.base η_Y)) (subvarietyIncl η_Y ≫ f) hker

lemma subvarietyMap_fac {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    subvarietyMap f η_Y ≫ subvarietyIncl (f.base η_Y) = subvarietyIncl η_Y ≫ f :=
  IsClosedImmersion.lift_fac (subvarietyIncl (f.base η_Y)) (subvarietyIncl η_Y ≫ f) _

lemma subvarietyMap_toSpecC {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    (f : Y ⟶ X) [IsProper f] (hi : f ≫ toSpecX = toSpecY) (η_Y : Y) :
    subvarietyMap f η_Y ≫ subvarietyToSpecC toSpecX (f.base η_Y) =
      subvarietyToSpecC toSpecY η_Y := by
  dsimp only [subvarietyToSpecC]
  rw [← Category.assoc, subvarietyMap_fac, Category.assoc, hi]

instance instIsProperSubvarietyMap {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    IsProper (subvarietyMap f η_Y) := by
  have : IsProper (subvarietyMap f η_Y ≫ subvarietyIncl (f.base η_Y)) := by
    rw [subvarietyMap_fac]; infer_instance
  exact IsProper.of_comp (subvarietyMap f η_Y) (subvarietyIncl (f.base η_Y))

lemma subvarietyMap_surjective {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    Function.Surjective (subvarietyMap f η_Y).base := by
  intro wX
  have hmem : (subvarietyIncl (f.base η_Y)).base wX ∈ f.base '' closure ({η_Y} : Set Y) := by
    rw [image_closure_singleton_of_isProper f η_Y, ← range_subvarietyIncl (f.base η_Y)]
    exact Set.mem_range_self wX
  obtain ⟨y, hy, hfy⟩ := hmem
  rw [← range_subvarietyIncl η_Y] at hy
  obtain ⟨wY, rfl⟩ := hy
  refine ⟨wY, (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective ?_⟩
  change (subvarietyMap f η_Y ≫ subvarietyIncl (f.base η_Y)).base wY = _
  rw [subvarietyMap_fac]
  exact hfy

lemma subvarietyMap_genericPoint {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    (subvarietyMap f η_Y).base (genericPoint (subvarietyScheme η_Y)) =
      genericPoint (subvarietyScheme (f.base η_Y)) := by
  apply (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective
  change (subvarietyMap f η_Y ≫ subvarietyIncl (f.base η_Y)).base
    (genericPoint (subvarietyScheme η_Y)) = _
  rw [subvarietyMap_fac]
  change f.base ((subvarietyIncl η_Y).base (genericPoint (subvarietyScheme η_Y))) = _
  rw [subvarietyIncl_genericPoint (toSpecC := toSpecY) η_Y,
    subvarietyIncl_genericPoint (toSpecC := toSpecX) (f.base η_Y)]

/-- Any closed immersion induces an isomorphism on residue fields at every point. -/
lemma isIso_residueFieldMap_of_isClosedImmersion {Z X : Scheme.{u}} (ι : Z ⟶ X)
    [IsClosedImmersion ι] (z : Z) : IsIso (ι.residueFieldMap z) := by
  have hsurj_stalk : Function.Surjective (ι.stalkMap z).hom := ι.stalkMap_surjective z
  have hsurj_res : Function.Surjective (Z.residue z).hom := Z.residue_surjective z
  have hsurj_rf : Function.Surjective (ι.residueFieldMap z).hom := by
    intro y
    obtain ⟨s, hs⟩ := hsurj_res y
    obtain ⟨t, ht⟩ := hsurj_stalk s
    refine ⟨(X.residue (ι.base z)).hom t, ?_⟩
    have hcomm := congrArg (fun m ↦ m.hom t) (Scheme.residue_residueFieldMap ι z)
    change (ι.residueFieldMap z).hom ((X.residue (ι.base z)).hom t) =
      (Z.residue z).hom ((ι.stalkMap z).hom t) at hcomm
    rw [hcomm, ht, hs]
  have hbij : Function.Bijective (ι.residueFieldMap z).hom :=
    ⟨(ι.residueFieldMap z).hom.injective, hsurj_rf⟩
  exact (ConcreteCategory.isIso_iff_bijective (ι.residueFieldMap z)).mpr hbij

/-- The residue degree of `f_Z` at `genericPoint Z_Y` equals `f.residueDegree η_Y`. -/
theorem subvarietyMap_residueDegree {Y X : Scheme.{u}}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) [IsProper f] (η_Y : Y) :
    (subvarietyMap f η_Y).residueDegree (genericPoint (subvarietyScheme η_Y)) =
      f.residueDegree η_Y := by
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let g_Y : Z_Y := genericPoint Z_Y
  let g_X : Z_X := genericPoint Z_X
  let f_Z : Z_Y ⟶ Z_X := subvarietyMap f η_Y
  have hgY : (subvarietyIncl η_Y).base g_Y = η_Y :=
    subvarietyIncl_genericPoint (toSpecC := toSpecY) η_Y
  have hgX : (subvarietyIncl (f.base η_Y)).base g_X = f.base η_Y :=
    subvarietyIncl_genericPoint (toSpecC := toSpecX) (f.base η_Y)
  have hfZg : f_Z.base g_Y = g_X := subvarietyMap_genericPoint (toSpecY := toSpecY)
    (toSpecX := toSpecX) f η_Y
  have : IsIso ((subvarietyIncl η_Y).residueFieldMap g_Y) :=
    isIso_residueFieldMap_of_isClosedImmersion (subvarietyIncl η_Y) g_Y
  have : IsIso ((subvarietyIncl (f.base η_Y)).residueFieldMap (f_Z.base g_Y)) :=
    isIso_residueFieldMap_of_isClosedImmersion (subvarietyIncl (f.base η_Y)) (f_Z.base g_Y)
  have h_eq1 : f.base η_Y = (subvarietyIncl (f.base η_Y)).base (f_Z.base g_Y) := by
    rw [hfZg, hgX]
  let e₁ : X.residueField (f.base η_Y) ≅ Z_X.residueField (f_Z.base g_Y) :=
    X.residueFieldCongr h_eq1 ≪≫
      asIso ((subvarietyIncl (f.base η_Y)).residueFieldMap (f_Z.base g_Y))
  let e₂ : Y.residueField η_Y ≅ Z_Y.residueField g_Y :=
    Y.residueFieldCongr hgY.symm ≪≫ asIso ((subvarietyIncl η_Y).residueFieldMap g_Y)
  have hcomm : e₁.hom ≫ f_Z.residueFieldMap g_Y = f.residueFieldMap η_Y ≫ e₂.hom := by
    have hcomp := Scheme.Hom.residueFieldMap_congr (subvarietyMap_fac f η_Y) g_Y
    rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at hcomp
    have hcongr_f := Scheme.Hom.residueFieldMap_congr' (f := f) hgY.symm
    have h_eq2 : (subvarietyIncl (f.base η_Y)).base (f_Z.base g_Y) =
        f.base ((subvarietyIncl η_Y).base g_Y) :=
      congrArg (fun m ↦ m.base g_Y) (subvarietyMap_fac f η_Y)
    have hcomp' : (subvarietyIncl (f.base η_Y)).residueFieldMap (f_Z.base g_Y) ≫
        f_Z.residueFieldMap g_Y =
        (X.residueFieldCongr h_eq2).hom ≫
          f.residueFieldMap ((subvarietyIncl η_Y).base g_Y) ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y := hcomp
    have h1 : (X.residueFieldCongr h_eq1).hom ≫
        (subvarietyIncl (f.base η_Y)).residueFieldMap (f_Z.base g_Y) ≫
          f_Z.residueFieldMap g_Y =
        (X.residueFieldCongr h_eq1).hom ≫
          (X.residueFieldCongr h_eq2).hom ≫
            f.residueFieldMap ((subvarietyIncl η_Y).base g_Y) ≫
              (subvarietyIncl η_Y).residueFieldMap g_Y :=
      congrArg ((X.residueFieldCongr h_eq1).hom ≫ ·) hcomp'
    have h2 : (X.residueFieldCongr h_eq1).hom ≫ (X.residueFieldCongr h_eq2).hom =
        (X.residueFieldCongr (congrArg f.base hgY.symm)).hom :=
      X.residueFieldCongr_trans_hom h_eq1 h_eq2
    dsimp only [e₁, e₂, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, h1]
    have h3 : (X.residueFieldCongr h_eq1).hom ≫
        (X.residueFieldCongr h_eq2).hom ≫
          f.residueFieldMap ((subvarietyIncl η_Y).base g_Y) ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y =
        ((X.residueFieldCongr h_eq1).hom ≫ (X.residueFieldCongr h_eq2).hom) ≫
          f.residueFieldMap ((subvarietyIncl η_Y).base g_Y) ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y := by
      rw [Category.assoc]
    rw [h3, h2]
    calc
      (X.residueFieldCongr (congrArg f.base hgY.symm)).hom ≫
          f.residueFieldMap ((subvarietyIncl η_Y).base g_Y) ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y
        = ((X.residueFieldCongr (congrArg f.base hgY.symm)).hom ≫
            f.residueFieldMap ((subvarietyIncl η_Y).base g_Y)) ≫
              (subvarietyIncl η_Y).residueFieldMap g_Y := (Category.assoc _ _ _).symm
      _ = (f.residueFieldMap η_Y ≫ (Y.residueFieldCongr hgY.symm).hom) ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y := by rw [← hcongr_f]
      _ = f.residueFieldMap η_Y ≫ (Y.residueFieldCongr hgY.symm).hom ≫
            (subvarietyIncl η_Y).residueFieldMap g_Y := Category.assoc _ _ _
  let r₁ := e₁.commRingCatIsoToRingEquiv
  let r₂ := e₂.commRingCatIsoToRingEquiv
  dsimp only [Scheme.Hom.residueDegree]
  let _ := (f_Z.residueFieldMap g_Y).hom.toAlgebra
  let _ := (f.residueFieldMap η_Y).hom.toAlgebra
  symm
  refine Algebra.finrank_eq_of_equiv_equiv r₁ r₂ ?_
  ext a
  have := congrArg (fun m ↦ m.hom a) hcomm
  simpa [r₁, r₂, RingHom.algebraMap_toAlgebra] using this

/-- On an integral scheme `Z`, sections over any nonempty open `U` form an integral domain. -/
lemma isDomain_sections_of_isIntegral_open {Z : Scheme.{u}} [IsIntegral Z]
    (U : Z.Opens) (hU : (U : Set Z).Nonempty) : IsDomain Γ(Z, U) := by
  have : Nonempty U := let ⟨x, hx⟩ := hU; ⟨⟨x, hx⟩⟩
  exact Function.Injective.isDomain (Z.germToFunctionField U).hom
    (Z.germToFunctionField_injective U)

/-- For any nonempty affine opens `V_X ⊆ Z_X` and `V_Y ⊆ f_Z⁻¹(V_X)` of integral schemes with
`f_Z(g_Y) = g_X`, the induced ring map `Γ(Z_X, V_X) → Γ(Z_Y, V_Y)` is injective and
`f_Z.residueDegree g_Y` equals
`Module.finrank (FractionRing Γ(Z_X, V_X)) (FractionRing Γ(Z_Y, V_Y))`. -/
theorem residueDegree_eq_finrank_fractionRing {Z_Y Z_X : Scheme.{u}}
    [IsIntegral Z_Y] [IsIntegral Z_X] (f_Z : Z_Y ⟶ Z_X)
    (hg : f_Z.base (genericPoint Z_Y) = genericPoint Z_X)
    (V_X : Z_X.Opens) (hVX : IsAffineOpen V_X) (hgX : genericPoint Z_X ∈ V_X)
    (V_Y : Z_Y.Opens) (hVY : IsAffineOpen V_Y) (hgY : genericPoint Z_Y ∈ V_Y)
    (hle : V_Y ≤ f_Z ⁻¹ᵁ V_X) :
    letI : IsDomain Γ(Z_X, V_X) := isDomain_sections_of_isIntegral_open V_X ⟨_, hgX⟩
    letI : IsDomain Γ(Z_Y, V_Y) := isDomain_sections_of_isIntegral_open V_Y ⟨_, hgY⟩
    let φ : Γ(Z_X, V_X) →+* Γ(Z_Y, V_Y) := (f_Z.appLE V_X V_Y hle).hom
    Function.Injective φ ∧
      ∀ (hφ : Function.Injective φ),
        letI : Algebra (FractionRing Γ(Z_X, V_X)) (FractionRing Γ(Z_Y, V_Y)) :=
          (IsFractionRing.lift (K := FractionRing Γ(Z_X, V_X))
            (g := (algebraMap Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y))).comp φ)
            ((IsFractionRing.injective Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y))).comp hφ)).toAlgebra
        f_Z.residueDegree (genericPoint Z_Y) =
          Module.finrank (FractionRing Γ(Z_X, V_X)) (FractionRing Γ(Z_Y, V_Y)) := by
  have : IsDomain Γ(Z_X, V_X) := isDomain_sections_of_isIntegral_open V_X ⟨_, hgX⟩
  have : IsDomain Γ(Z_Y, V_Y) := isDomain_sections_of_isIntegral_open V_Y ⟨_, hgY⟩
  have : Nonempty V_X := ⟨⟨genericPoint Z_X, hgX⟩⟩
  have : Nonempty V_Y := ⟨⟨genericPoint Z_Y, hgY⟩⟩
  have : IsFractionRing Γ(Z_X, V_X) Z_X.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z_X V_X hVX
  have : IsFractionRing Γ(Z_Y, V_Y) Z_Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z_Y V_Y hVY
  let φ : Γ(Z_X, V_X) →+* Γ(Z_Y, V_Y) := (f_Z.appLE V_X V_Y hle).hom
  -- Stalk map at generic point (adjusted by `hg`) is a ring hom between fields, hence injective:
  let st : Z_X.functionField ⟶ Z_Y.functionField :=
    (Z_X.presheaf.stalkCongr (.of_eq hg.symm)).hom ≫ f_Z.stalkMap (genericPoint Z_Y)
  have hst_comm : Z_X.germToFunctionField V_X ≫ st = f_Z.appLE V_X V_Y hle ≫
      Z_Y.germToFunctionField V_Y := by
    dsimp only [st, Scheme.germToFunctionField]
    rw [← Category.assoc]
    have h1 : Z_X.presheaf.germ V_X (genericPoint Z_X) hgX ≫
        (Z_X.presheaf.stalkCongr (.of_eq hg.symm)).hom =
        Z_X.presheaf.germ V_X (f_Z.base (genericPoint Z_Y)) (hg.symm ▸ hgX) :=
      Z_X.presheaf.germ_stalkSpecializes hgX (.of_eq hg)
    rw [h1]
    have h2 : f_Z.appLE V_X V_Y hle ≫ Z_Y.presheaf.germ V_Y (genericPoint Z_Y) hgY =
        f_Z.app V_X ≫ Z_Y.presheaf.germ (f_Z ⁻¹ᵁ V_X) (genericPoint Z_Y) (hle hgY) := by
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc, Z_Y.presheaf.germ_res]
    rw [h2]
    exact f_Z.germ_stalkMap V_X (genericPoint Z_Y) (hle hgY)
  have hφ_inj : Function.Injective φ := by
    have hinjL : Function.Injective (Z_X.germToFunctionField V_X ≫ st).hom :=
      st.hom.injective.comp (Z_X.germToFunctionField_injective V_X)
    rw [hst_comm] at hinjL
    exact Function.Injective.of_comp (f := (Z_Y.germToFunctionField V_Y).hom) hinjL
  refine ⟨hφ_inj, fun hφ ↦ ?_⟩
  let gLift : FractionRing Γ(Z_X, V_X) →+* FractionRing Γ(Z_Y, V_Y) :=
    IsFractionRing.lift (K := FractionRing Γ(Z_X, V_X))
      (g := (algebraMap Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y))).comp φ)
      ((IsFractionRing.injective Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y))).comp hφ)
  let _ : Algebra (FractionRing Γ(Z_X, V_X)) (FractionRing Γ(Z_Y, V_Y)) := gLift.toAlgebra
  -- Canonical isomorphisms `FractionRing Γ(Z_X, V_X) ≃+* Z_X.residueField (f_Z g_Y)` and for `Y`:
  have hresX_bij : Function.Bijective (Z_X.residue (genericPoint Z_X)).hom :=
    ⟨(Z_X.residue (genericPoint Z_X)).hom.injective, Z_X.residue_surjective _⟩
  have hresY_bij : Function.Bijective (Z_Y.residue (genericPoint Z_Y)).hom :=
    ⟨(Z_Y.residue (genericPoint Z_Y)).hom.injective, Z_Y.residue_surjective _⟩
  let eFX : FractionRing Γ(Z_X, V_X) ≃+* Z_X.functionField :=
    (IsLocalization.algEquiv (nonZeroDivisors Γ(Z_X, V_X))
      (FractionRing Γ(Z_X, V_X)) Z_X.functionField).toRingEquiv
  let eFY : FractionRing Γ(Z_Y, V_Y) ≃+* Z_Y.functionField :=
    (IsLocalization.algEquiv (nonZeroDivisors Γ(Z_Y, V_Y))
      (FractionRing Γ(Z_Y, V_Y)) Z_Y.functionField).toRingEquiv
  let eRX : Z_X.functionField ≃+* Z_X.residueField (f_Z.base (genericPoint Z_Y)) :=
    (RingEquiv.ofBijective _ hresX_bij).trans
      (Z_X.residueFieldCongr hg.symm).commRingCatIsoToRingEquiv
  let eRY : Z_Y.functionField ≃+* Z_Y.residueField (genericPoint Z_Y) :=
    RingEquiv.ofBijective _ hresY_bij
  let iX : Z_X.residueField (f_Z.base (genericPoint Z_Y)) ≃+* FractionRing Γ(Z_X, V_X) :=
    (eFX.trans eRX).symm
  let iY : Z_Y.residueField (genericPoint Z_Y) ≃+* FractionRing Γ(Z_Y, V_Y) :=
    (eFY.trans eRY).symm
  dsimp only [Scheme.Hom.residueDegree]
  let _ : Algebra (Z_X.residueField (f_Z.base (genericPoint Z_Y)))
      (Z_Y.residueField (genericPoint Z_Y)) :=
    (f_Z.residueFieldMap (genericPoint Z_Y)).hom.toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv iX iY ?_
  -- Check compatibility `iY ∘ f_Z.residueFieldMap = gLift ∘ iX`, equivalently on `FractionRing A`:
  have hcomm_frac : ∀ z : FractionRing Γ(Z_X, V_X),
      (f_Z.residueFieldMap (genericPoint Z_Y)).hom ((eFX.trans eRX) z) =
        (eFY.trans eRY) (gLift z) := by
    have hhom : ((f_Z.residueFieldMap (genericPoint Z_Y)).hom.comp (eFX.trans eRX).toRingHom) =
        ((eFY.trans eRY).toRingHom.comp gLift) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(Z_X, V_X))
      ext a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : eFX (algebraMap Γ(Z_X, V_X) (FractionRing Γ(Z_X, V_X)) a) =
          (Z_X.germToFunctionField V_X).hom a :=
        (IsLocalization.algEquiv (nonZeroDivisors Γ(Z_X, V_X))
          (FractionRing Γ(Z_X, V_X)) Z_X.functionField).commutes a
      have h2 : gLift (algebraMap Γ(Z_X, V_X) (FractionRing Γ(Z_X, V_X)) a) =
          algebraMap Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y)) (φ a) :=
        IsFractionRing.lift_algebraMap _ a
      have h3 : eFY (algebraMap Γ(Z_Y, V_Y) (FractionRing Γ(Z_Y, V_Y)) (φ a)) =
          (Z_Y.germToFunctionField V_Y).hom (φ a) :=
        (IsLocalization.algEquiv (nonZeroDivisors Γ(Z_Y, V_Y))
          (FractionRing Γ(Z_Y, V_Y)) Z_Y.functionField).commutes (φ a)
      change (f_Z.residueFieldMap (genericPoint Z_Y)).hom
          (eRX (eFX (algebraMap Γ(Z_X, V_X) (FractionRing Γ(Z_X, V_X)) a))) =
        eRY (eFY (gLift (algebraMap Γ(Z_X, V_X) (FractionRing Γ(Z_X, V_X)) a)))
      rw [h1, h2, h3]
      have hres_comm := congrArg (fun m ↦ m.hom ((Z_X.germToFunctionField V_X).hom a))
        (Scheme.residue_residueFieldCongr Z_X hg.symm)
      have hrf_comm := congrArg (fun m ↦ m.hom
          ((Z_X.presheaf.stalkCongr (.of_eq hg.symm)).hom ((Z_X.germToFunctionField V_X).hom a)))
        (Scheme.residue_residueFieldMap f_Z (genericPoint Z_Y))
      have hst_a := congrArg (fun m ↦ m.hom a) hst_comm
      change (f_Z.residueFieldMap (genericPoint Z_Y)).hom
          ((Z_X.residue (genericPoint Z_X) ≫ (Z_X.residueFieldCongr hg.symm).hom).hom
            ((Z_X.germToFunctionField V_X).hom a)) =
        (Z_Y.residue (genericPoint Z_Y)).hom ((Z_Y.germToFunctionField V_Y).hom (φ a))
      rw [hres_comm]
      change (Z_X.residue (f_Z.base (genericPoint Z_Y)) ≫
          f_Z.residueFieldMap (genericPoint Z_Y)).hom
            ((Z_X.presheaf.stalkCongr (.of_eq hg.symm)).hom
              ((Z_X.germToFunctionField V_X).hom a)) = _
      rw [hrf_comm]
      exact congrArg (Z_Y.residue (genericPoint Z_Y)).hom hst_a
    exact RingHom.congr_fun hhom
  ext x
  change gLift (iX x) = iY ((f_Z.residueFieldMap (genericPoint Z_Y)).hom x)
  have hx : x = (eFX.trans eRX) (iX x) := ((eFX.trans eRX).apply_symm_apply x).symm
  conv_rhs => rw [hx, hcomm_frac]
  exact ((eFY.trans eRY).symm_apply_apply (gLift (iX x))).symm

end ProperDominantRestriction

-- === SECTION 2: Standard Smooth Transcendence Bound, Dimension Inequality, and Finite Extension ===

section DimensionInequalityAndFiniteExtension

/-- Helper: differentiate a polynomial `p : Polynomial F` coefficientwise along a `k`-derivation
`D : Derivation k F K` and evaluate at `α : K`. -/
private def pmPolyCoeffDeriv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p : Polynomial F) : K :=
  ∑ i ∈ p.support, D (p.coeff i) * α ^ i

private lemma pmPolyCoeffDeriv_add {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p q : Polynomial F) :
    pmPolyCoeffDeriv F D α (p + q) = pmPolyCoeffDeriv F D α p + pmPolyCoeffDeriv F D α q := by
  classical
  have hsum : ∀ (r : Polynomial F) (s : Finset ℕ), r.support ⊆ s →
      pmPolyCoeffDeriv F D α r = ∑ i ∈ s, D (r.coeff i) * α ^ i := fun r s hs ↦ by
    dsimp only [pmPolyCoeffDeriv]
    refine Finset.sum_subset hs fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
  let s := p.support ∪ q.support
  rw [hsum (p + q) s Polynomial.support_add, hsum p s Finset.subset_union_left,
    hsum q s Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

private lemma pmPolyCoeffDeriv_C_mul_X_pow {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (a : F) (n : ℕ) :
    pmPolyCoeffDeriv F D α (Polynomial.C a * Polynomial.X ^ n) = D a * α ^ n := by
  classical
  dsimp only [pmPolyCoeffDeriv]
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Polynomial.C a * Polynomial.X ^ n).support = {n} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = n <;> simp [hi, ha]
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_C_mul_X_pow]
    simp

private lemma pmPolyCoeffDeriv_mul {k K : Type*} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (D : Derivation k F K) (α : K) (p q : Polynomial F) :
    pmPolyCoeffDeriv F D α (p * q) =
      (Polynomial.aeval α p) * pmPolyCoeffDeriv F D α q +
      (Polynomial.aeval α q) * pmPolyCoeffDeriv F D α p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, pmPolyCoeffDeriv_add, hp₁, hp₂, map_add, pmPolyCoeffDeriv_add]; ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, pmPolyCoeffDeriv_add, hq₁, hq₂, map_add, pmPolyCoeffDeriv_add]; ring
    | monomial m b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      have hmul : (Polynomial.C a * Polynomial.X ^ n) * (Polynomial.C b * Polynomial.X ^ m) =
          Polynomial.C (a * b) * Polynomial.X ^ (n + m) := by
        rw [map_mul, pow_add]; ring
      rw [hmul, pmPolyCoeffDeriv_C_mul_X_pow, pmPolyCoeffDeriv_C_mul_X_pow,
        pmPolyCoeffDeriv_C_mul_X_pow, D.leibniz a b]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def,
        IntermediateField.algebraMap_apply, pow_add]
      ring

/-- Single-element characteristic-0 field derivation extension. -/
private lemma pm_exists_derivation_extend_single {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] (F : IntermediateField k K) (D : Derivation k F K) (α : K) :
    let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {α})
    ∃ D' : Derivation k F' K,
      ∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩ = D x := by
  classical
  let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {α})
  have hD_k : ∀ c : k, D (algebraMap k F c) = 0 := fun c ↦ D.map_algebraMap c
  by_cases halg : IsAlgebraic F α
  · let μ : Polynomial F := minpoly F α
    have hμ_int : IsIntegral F α := halg.isIntegral
    have hμ_irr : Irreducible μ := minpoly.irreducible hμ_int
    have hμ_aeval : Polynomial.aeval α μ = 0 := minpoly.aeval F α
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have hμ_deg : 0 < μ.natDegree := minpoly.natDegree_pos hμ_int
    have hμ'_ne : μ.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have hμ'_aeval_ne : Polynomial.aeval α μ.derivative ≠ 0 := by
      intro h0
      have hdvd : μ ∣ μ.derivative := minpoly.dvd F α h0
      have hle := Polynomial.natDegree_le_of_dvd hdvd hμ'_ne
      have hlt := Polynomial.natDegree_derivative_lt (p := μ) (by omega)
      omega
    let S_alg : IntermediateField k K :=
      { carrier := {x | ∃ p : Polynomial F, x = Polynomial.aeval α p}
        mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, (map_mul _ p q).symm⟩
        one_mem' := ⟨1, (map_one _).symm⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, (map_add _ p q).symm⟩
        zero_mem' := ⟨0, (map_zero _).symm⟩
        algebraMap_mem' := fun r ↦ ⟨Polynomial.C (algebraMap k F r), by simp⟩
        inv_mem' := by
          rintro x ⟨p, rfl⟩
          by_cases h0 : Polynomial.aeval α p = 0
          · exact ⟨0, by rw [h0, inv_zero, map_zero]⟩
          · have hndvd : ¬ (μ ∣ p) := fun hd ↦ h0 (by
              rcases hd with ⟨q, rfl⟩; rw [map_mul, hμ_aeval, zero_mul])
            obtain ⟨a, b, hab⟩ := hμ_irr.coprime_iff_not_dvd.mpr hndvd
            refine ⟨b, ?_⟩
            have hev := congrArg (Polynomial.aeval α) hab
            rw [map_add, map_mul, map_mul, map_one, hμ_aeval, mul_zero, zero_add] at hev
            exact inv_eq_of_mul_eq_one_left hev }
    have hF'_le : F' ≤ S_alg := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (hx | rfl)
      · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
      · exact ⟨Polynomial.X, by simp⟩)
    let c : K := -(pmPolyCoeffDeriv F D α μ) / Polynomial.aeval α μ.derivative
    let Dp : Polynomial F → K := fun p ↦
      pmPolyCoeffDeriv F D α p + c * Polynomial.aeval α p.derivative
    have hDp_add : ∀ p q, Dp (p + q) = Dp p + Dp q := fun p q ↦ by
      dsimp only [Dp]; rw [pmPolyCoeffDeriv_add, Polynomial.derivative_add, map_add]; ring
    have hDp_mul : ∀ p q,
        Dp (p * q) = Polynomial.aeval α p * Dp q + Polynomial.aeval α q * Dp p := fun p q ↦ by
      dsimp only [Dp]
      rw [pmPolyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul]; ring
    have hDp_μ : Dp μ = 0 := by
      dsimp only [Dp, c]; rw [div_mul_cancel₀ _ hμ'_aeval_ne, add_neg_cancel]
    have hDp_congr : ∀ p q : Polynomial F, Polynomial.aeval α p = Polynomial.aeval α q →
        Dp p = Dp q := fun p q hpq ↦ by
      obtain ⟨r, hr⟩ := minpoly.dvd F α (show Polynomial.aeval α (p - q) = 0 by
        rw [map_sub, hpq, sub_self])
      have hsub : Dp (p - q) = 0 := by
        rw [hr, hDp_mul, hμ_aeval, hDp_μ, zero_mul, mul_zero, add_zero]
      have h1 := hDp_add (p - q) q
      rw [sub_add_cancel, hsub, zero_add] at h1
      exact h1
    let f : F' → K := fun x ↦ Dp (hF'_le x.prop).choose
    have hf_eq : ∀ (x : F') (p : Polynomial F), x.val = Polynomial.aeval α p → f x = Dp p :=
      fun x p hp ↦ hDp_congr _ p ((hF'_le x.prop).choose_spec.symm.trans hp)
    refine ⟨{
      toFun := f
      map_add' := fun x y ↦ by
        obtain ⟨p, hp⟩ := hF'_le x.prop
        obtain ⟨q, hq⟩ := hF'_le y.prop
        rw [hf_eq (x + y) (p + q) (by change x.val + y.val = _; rw [map_add, hp, hq]),
          hDp_add, ← hf_eq x p hp, ← hf_eq y q hq]
      map_smul' := fun r x ↦ by
        obtain ⟨p, hp⟩ := hF'_le x.prop
        let rF : F := algebraMap k F r
        rw [hf_eq (r • x) (Polynomial.C rF * p) (by
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, Polynomial.aeval_C, hp]
          rfl), hDp_mul]
        have hDrF : Dp (Polynomial.C rF) = 0 := by
          dsimp only [Dp]
          have h1 : pmPolyCoeffDeriv F D α (Polynomial.C rF) = D rF := by
            simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α rF 0
          rw [h1, hD_k r, Polynomial.derivative_C, map_zero, mul_zero, add_zero]
        rw [hDrF, mul_zero, add_zero, Polynomial.aeval_C, ← hf_eq x p hp, RingHom.id_apply,
          Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        change f 1 = 0
        rw [hf_eq 1 1 (by change (1 : K) = _; simp)]
        dsimp only [Dp]
        have h1 : pmPolyCoeffDeriv F D α 1 = 0 := by
          simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α 1 0
        rw [h1, Polynomial.derivative_one, map_zero, mul_zero, add_zero]
      leibniz' := fun x y ↦ by
        change f (x * y) = x • f y + y • f x
        obtain ⟨p, hp⟩ := hF'_le x.prop
        obtain ⟨q, hq⟩ := hF'_le y.prop
        rw [hf_eq (x * y) (p * q) (by change x.val * y.val = _; rw [map_mul, hp, hq]),
          hDp_mul, ← hf_eq x p hp, ← hf_eq y q hq, ← hp, ← hq]
        rfl }, fun x ↦ ?_⟩
    change f ⟨x.val, _⟩ = D x
    rw [hf_eq ⟨x.val, _⟩ (Polynomial.C x) (by simp)]
    dsimp only [Dp]
    have h1 : pmPolyCoeffDeriv F D α (Polynomial.C x) = D x := by
      simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α x 0
    rw [h1, Polynomial.derivative_C, map_zero, mul_zero, add_zero]
  · have haeval_inj : Function.Injective (Polynomial.aeval (R := F) α) := by
      rw [injective_iff_map_eq_zero]
      intro p hp; by_contra hne; exact halg ⟨p, hne, hp⟩
    let S_tr : IntermediateField k K :=
      { carrier := {x | ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
          x = Polynomial.aeval α p / Polynomial.aeval α q}
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
            by rw [map_mul, map_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
            by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        algebraMap_mem' := fun r ↦ ⟨Polynomial.C (algebraMap k F r), 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : Polynomial.aeval α p = 0
          · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
          · exact ⟨q, p, hp, by rw [inv_div]⟩ }
    have hF'_le : F' ≤ S_tr := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (hx | rfl)
      · exact ⟨Polynomial.C ⟨x, hx⟩, 1, by simp, by simp⟩
      · exact ⟨Polynomial.X, 1, by simp, by simp⟩)
    let Qp : Polynomial F → Polynomial F → K := fun p q ↦
      (pmPolyCoeffDeriv F D α p * Polynomial.aeval α q -
        Polynomial.aeval α p * pmPolyCoeffDeriv F D α q) / (Polynomial.aeval α q) ^ 2
    have hQp_congr : ∀ {p₁ q₁ p₂ q₂ : Polynomial F},
        Polynomial.aeval α q₁ ≠ 0 → Polynomial.aeval α q₂ ≠ 0 →
        Polynomial.aeval α p₁ / Polynomial.aeval α q₁ =
          Polynomial.aeval α p₂ / Polynomial.aeval α q₂ →
        Qp p₁ q₁ = Qp p₂ q₂ := fun {p₁ q₁ p₂ q₂} hq₁ hq₂ heq ↦ by
      have hpoly : p₁ * q₂ = p₂ * q₁ := haeval_inj (by
        rw [map_mul, map_mul]; exact (div_eq_div_iff hq₁ hq₂).mp heq)
      have hder := congrArg (pmPolyCoeffDeriv F D α) hpoly
      rw [pmPolyCoeffDeriv_mul, pmPolyCoeffDeriv_mul] at hder
      have hp1q2 : Polynomial.aeval α p₁ * Polynomial.aeval α q₂ =
          Polynomial.aeval α p₂ * Polynomial.aeval α q₁ := (div_eq_div_iff hq₁ hq₂).mp heq
      dsimp only [Qp]
      rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
      linear_combination
        (Polynomial.aeval α q₁ * Polynomial.aeval α q₂) * hder -
        (Polynomial.aeval α q₂ * pmPolyCoeffDeriv F D α q₁ +
          Polynomial.aeval α q₁ * pmPolyCoeffDeriv F D α q₂) * hp1q2
    let f : F' → K := fun x ↦ Qp (hF'_le x.prop).choose (hF'_le x.prop).choose_spec.choose
    have hf_eq : ∀ (x : F') (p q : Polynomial F), Polynomial.aeval α q ≠ 0 →
        x.val = Polynomial.aeval α p / Polynomial.aeval α q → f x = Qp p q :=
      fun x p q hq hpq ↦
        hQp_congr (hF'_le x.prop).choose_spec.choose_spec.1 hq
          ((hF'_le x.prop).choose_spec.choose_spec.2.symm.trans hpq)
    refine ⟨{
      toFun := f
      map_add' := fun x y ↦ by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hF'_le x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hF'_le y.prop
        have hq12 : Polynomial.aeval α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf_eq (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hq12 (by
            change x.val + y.val = _
            rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring),
          hf_eq x p₁ q₁ hq₁ hx, hf_eq y p₂ q₂ hq₂ hy]
        dsimp only [Qp]
        rw [pmPolyCoeffDeriv_add, pmPolyCoeffDeriv_mul, pmPolyCoeffDeriv_mul, pmPolyCoeffDeriv_mul,
          map_add, map_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring
      map_smul' := fun r x ↦ by
        obtain ⟨p, q, hq, hx⟩ := hF'_le x.prop
        let rF : F := algebraMap k F r
        rw [hf_eq (r • x) (Polynomial.C rF * p) q hq (by
            rw [IntermediateField.coe_smul, Algebra.smul_def, hx, map_mul, Polynomial.aeval_C,
              mul_div_assoc]; rfl),
          hf_eq x p q hq hx]
        dsimp only [Qp]
        have hDrF : pmPolyCoeffDeriv F D α (Polynomial.C rF) = 0 := by
          have h1 : pmPolyCoeffDeriv F D α (Polynomial.C rF) = D rF := by
            simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α rF 0
          rw [h1, hD_k r]
        rw [pmPolyCoeffDeriv_mul, hDrF, mul_zero, add_zero, map_mul, Polynomial.aeval_C,
          RingHom.id_apply, Algebra.smul_def]
        change (algebraMap k K r * pmPolyCoeffDeriv F D α p * Polynomial.aeval α q -
          algebraMap k K r * Polynomial.aeval α p * pmPolyCoeffDeriv F D α q) /
          Polynomial.aeval α q ^ 2 = algebraMap k K r * _
        field_simp [hq]
      map_one_eq_zero' := by
        change f 1 = 0
        rw [hf_eq 1 1 1 (by simp) (by change (1 : K) = _; simp)]
        dsimp only [Qp]
        have h1 : pmPolyCoeffDeriv F D α 1 = 0 := by
          simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α 1 0
        rw [h1]; simp
      leibniz' := fun x y ↦ by
        change f (x * y) = x • f y + y • f x
        obtain ⟨p₁, q₁, hq₁, hx⟩ := hF'_le x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := hF'_le y.prop
        have hq12 : Polynomial.aeval α (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf_eq (x * y) (p₁ * p₂) (q₁ * q₂) hq12 (by
            change x.val * y.val = _
            rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
          hf_eq x p₁ q₁ hq₁ hx, hf_eq y p₂ q₂ hq₂ hy]
        change Qp (p₁ * p₂) (q₁ * q₂) = x.val * Qp p₂ q₂ + y.val * Qp p₁ q₁
        rw [hx, hy]
        dsimp only [Qp]
        rw [pmPolyCoeffDeriv_mul, pmPolyCoeffDeriv_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring }, fun x ↦ ?_⟩
    change f ⟨x.val, _⟩ = D x
    rw [hf_eq ⟨x.val, _⟩ (Polynomial.C x) 1 (by simp) (by simp)]
    dsimp only [Qp]
    have h1 : pmPolyCoeffDeriv F D α (Polynomial.C x) = D x := by
      simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α x 0
    have h1' : pmPolyCoeffDeriv F D α 1 = 0 := by
      simpa using pmPolyCoeffDeriv_C_mul_X_pow F D α 1 0
    rw [h1, h1', map_one, one_pow, mul_one, mul_zero, sub_zero, div_one]

private lemma pm_exists_derivation_extend_list {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] (L : List K) (F : IntermediateField k K) (D : Derivation k F K) :
    let F' : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ L})
    ∃ D' : Derivation k F' K,
      ∀ x : F, D' ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩ = D x := by
  induction L generalizing F with
  | nil =>
    let F' : IntermediateField k K :=
      IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ ([] : List K)})
    have hEq : F' = F := by
      apply le_antisymm
      · exact IntermediateField.adjoin_le_iff.mpr (by
          rintro x (hx | hx)
          · exact hx
          · exact (List.not_mem_nil hx).elim)
      · exact fun x hx ↦ IntermediateField.subset_adjoin k _ (Or.inl hx)
    refine ⟨{
      toFun := fun x ↦ D ⟨x.val, hEq.le x.prop⟩
      map_add' := fun x y ↦ D.map_add ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩
      map_smul' := fun c x ↦ D.map_smul c ⟨x.val, hEq.le x.prop⟩
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun x y ↦
        D.leibniz ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩ }, fun _ ↦ rfl⟩
  | cons a t ih =>
    let F₁ : IntermediateField k K := IntermediateField.adjoin k ((F : Set K) ∪ {a})
    obtain ⟨D₁, hD₁⟩ := pm_exists_derivation_extend_single F D a
    obtain ⟨D₂, hD₂⟩ := ih F₁ D₁
    let F₂ : IntermediateField k K := IntermediateField.adjoin k ((F₁ : Set K) ∪ {x | x ∈ t})
    let F' : IntermediateField k K :=
      IntermediateField.adjoin k ((F : Set K) ∪ {x | x ∈ (a :: t)})
    have hF₁_le : F₁ ≤ F' := IntermediateField.adjoin_le_iff.mpr (by
      rintro y (hy | rfl)
      · exact IntermediateField.subset_adjoin k _ (Or.inl hy)
      · exact IntermediateField.subset_adjoin k _ (Or.inr List.mem_cons_self))
    have hEq : F' = F₂ := by
      apply le_antisymm
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro x (hx | hx)
        · exact IntermediateField.subset_adjoin k _
            (Or.inl (IntermediateField.subset_adjoin k _ (Or.inl hx)))
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact IntermediateField.subset_adjoin k _
              (Or.inl (IntermediateField.subset_adjoin k _ (Or.inr rfl)))
          · exact IntermediateField.subset_adjoin k _ (Or.inr hxt)
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro x (hx | hx)
        · exact hF₁_le hx
        · exact IntermediateField.subset_adjoin k _ (Or.inr (List.mem_cons_of_mem a hx))
    refine ⟨{
      toFun := fun x ↦ D₂ ⟨x.val, hEq.le x.prop⟩
      map_add' := fun x y ↦ D₂.map_add ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩
      map_smul' := fun c x ↦ D₂.map_smul c ⟨x.val, hEq.le x.prop⟩
      map_one_eq_zero' := D₂.map_one_eq_zero
      leibniz' := fun x y ↦
        D₂.leibniz ⟨x.val, hEq.le x.prop⟩ ⟨y.val, hEq.le y.prop⟩ }, fun x ↦ ?_⟩
    exact (hD₂ ⟨x.val, IntermediateField.subset_adjoin k _ (Or.inl x.prop)⟩).trans (hD₁ x)

private lemma pm_exists_derivation_of_mvPoly_inj {k R : Type u} [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [hft : Algebra.FiniteType k R]
    {r : ℕ} (φ : MvPolynomial (Fin r) k →ₐ[k] R) (hφ : Function.Injective φ) (a : Fin r) :
    ∃ D : Derivation k R (FractionRing R),
      ∀ b : Fin r, D (φ (MvPolynomial.X b)) = if a = b then 1 else 0 := by
  classical
  let K := FractionRing R
  let φK : MvPolynomial (Fin r) k →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp φ
  have hφK_inj : Function.Injective φK := (IsFractionRing.injective R K).comp hφ
  let F₀ : IntermediateField k K :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin r) k, φK q ≠ 0 ∧ x = φK p / φK q}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
          by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
          by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨MvPolynomial.C c, 1, by simp, by simp [φK]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : φK p = 0
        · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  let pd := MvPolynomial.pderiv (R := k) a
  let Qp : MvPolynomial (Fin r) k → MvPolynomial (Fin r) k → K := fun p q ↦
    (φK (pd p) * φK q - φK p * φK (pd q)) / (φK q) ^ 2
  have hQp_congr : ∀ {p₁ q₁ p₂ q₂ : MvPolynomial (Fin r) k}, φK q₁ ≠ 0 → φK q₂ ≠ 0 →
      φK p₁ / φK q₁ = φK p₂ / φK q₂ → Qp p₁ q₁ = Qp p₂ q₂ := fun {p₁ q₁ p₂ q₂} hq₁ hq₂ heq ↦ by
    have hpoly : p₁ * q₂ = p₂ * q₁ := hφK_inj (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hq₁ hq₂).mp heq)
    have hder := congrArg (fun u ↦ φK (pd u)) hpoly
    rw [pd.leibniz, pd.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, map_mul, map_mul] at hder
    have hp1q2 : φK p₁ * φK q₂ = φK p₂ * φK q₁ := (div_eq_div_iff hq₁ hq₂).mp heq
    dsimp only [Qp]
    rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
    linear_combination
      (φK q₁ * φK q₂) * hder - (φK q₂ * φK (pd q₁) + φK q₁ * φK (pd q₂)) * hp1q2
  let f₀ : F₀ → K := fun x ↦ Qp x.prop.choose x.prop.choose_spec.choose
  have hf₀_eq : ∀ (x : F₀) (p q : MvPolynomial (Fin r) k), φK q ≠ 0 → x.val = φK p / φK q →
      f₀ x = Qp p q := fun x p q hq hpq ↦
    hQp_congr x.prop.choose_spec.choose_spec.1 hq (x.prop.choose_spec.choose_spec.2.symm.trans hpq)
  let D₀ : Derivation k F₀ K :=
    { toFun := f₀
      map_add' := fun x y ↦ by
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.prop
        have hq12 : φK (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf₀_eq (x + y) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) hq12 (by
            change x.val + y.val = _
            rw [hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring),
          hf₀_eq x p₁ q₁ hq₁ hx, hf₀_eq y p₂ q₂ hq₂ hy]
        dsimp only [Qp]
        simp only [map_add, map_mul, pd.leibniz, smul_eq_mul]
        field_simp [hq₁, hq₂]; ring
      map_smul' := fun c x ↦ by
        obtain ⟨p, q, hq, hx⟩ := x.prop
        have hC : φK (MvPolynomial.C c) = algebraMap k K c := AlgHom.commutes φK c
        rw [hf₀_eq (c • x) (MvPolynomial.C c * p) q hq (by
            rw [IntermediateField.coe_smul, Algebra.smul_def, hx, map_mul, hC, mul_div_assoc]),
          hf₀_eq x p q hq hx]
        dsimp only [Qp]
        rw [pd.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
          map_mul, map_mul, hC, RingHom.id_apply, Algebra.smul_def]
        field_simp [hq]
      map_one_eq_zero' := by
        change f₀ 1 = 0
        rw [hf₀_eq 1 1 1 (by simp) (by change (1 : K) = _; simp)]
        dsimp only [Qp]; simp
      leibniz' := fun x y ↦ by
        change f₀ (x * y) = x • f₀ y + y • f₀ x
        obtain ⟨p₁, q₁, hq₁, hx⟩ := x.prop
        obtain ⟨p₂, q₂, hq₂, hy⟩ := y.prop
        have hq12 : φK (q₁ * q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq₁ hq₂
        rw [hf₀_eq (x * y) (p₁ * p₂) (q₁ * q₂) hq12 (by
            change x.val * y.val = _
            rw [hx, hy, map_mul, map_mul, div_mul_div_comm]),
          hf₀_eq x p₁ q₁ hq₁ hx, hf₀_eq y p₂ q₂ hq₂ hy]
        change Qp (p₁ * p₂) (q₁ * q₂) = x.val * Qp p₂ q₂ + y.val * Qp p₁ q₁
        rw [hx, hy]
        dsimp only [Qp]
        rw [pd.leibniz, pd.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        field_simp [hq₁, hq₂]; ring }
  obtain ⟨Sgen, hSgen⟩ := hft.out
  let Lgen : List K := Sgen.toList.map (algebraMap R K)
  let F_top : IntermediateField k K := IntermediateField.adjoin k ((F₀ : Set K) ∪ {x | x ∈ Lgen})
  obtain ⟨D_top, hD_top⟩ := pm_exists_derivation_extend_list Lgen F₀ D₀
  have hR_mem : ∀ x : R, algebraMap R K x ∈ F_top := fun x ↦ by
    have hx : x ∈ Algebra.adjoin k (Sgen : Set R) := by rw [hSgen]; trivial
    refine Algebra.adjoin_induction ?_ (fun c ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ ?_)
      (fun _ _ _ _ h₁ h₂ ↦ ?_) hx
    · intro g hg
      exact IntermediateField.subset_adjoin k _
        (Or.inr (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hg, rfl⟩))
    · rw [← IsScalarTower.algebraMap_apply k R K c]; exact F_top.algebraMap_mem c
    · rw [map_add]; exact F_top.add_mem h₁ h₂
    · rw [map_mul]; exact F_top.mul_mem h₁ h₂
  refine ⟨{
    toFun := fun x ↦ D_top ⟨algebraMap R K x, hR_mem x⟩
    map_add' := fun x y ↦ by
      have h1 : (⟨algebraMap R K (x + y), hR_mem (x + y)⟩ : F_top) =
          ⟨algebraMap R K x, hR_mem x⟩ + ⟨algebraMap R K y, hR_mem y⟩ :=
        Subtype.ext (map_add (algebraMap R K) x y)
      rw [h1, map_add]
    map_smul' := fun c x ↦ by
      have h1 : (⟨algebraMap R K (c • x), hR_mem (c • x)⟩ : F_top) =
          c • ⟨algebraMap R K x, hR_mem x⟩ := by
        apply Subtype.ext
        change algebraMap R K (c • x) = (c • (⟨algebraMap R K x, hR_mem x⟩ : F_top)).val
        rw [IntermediateField.coe_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply k R K c]
      rw [h1, D_top.map_smul]; rfl
    map_one_eq_zero' := by
      change D_top ⟨algebraMap R K 1, hR_mem 1⟩ = 0
      have h1 : (⟨algebraMap R K 1, hR_mem 1⟩ : F_top) = 1 := Subtype.ext (map_one _)
      rw [h1]; exact D_top.map_one_eq_zero
    leibniz' := fun x y ↦ by
      change D_top ⟨algebraMap R K (x * y), hR_mem (x * y)⟩ =
        x • D_top ⟨algebraMap R K y, hR_mem y⟩ + y • D_top ⟨algebraMap R K x, hR_mem x⟩
      have h1 : (⟨algebraMap R K (x * y), hR_mem (x * y)⟩ : F_top) =
          ⟨algebraMap R K x, hR_mem x⟩ * ⟨algebraMap R K y, hR_mem y⟩ :=
        Subtype.ext (map_mul (algebraMap R K) x y)
      rw [h1, D_top.leibniz, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def]; rfl }, fun b ↦ ?_⟩
  change D_top ⟨φK (MvPolynomial.X b), _⟩ = _
  have hmem0 : φK (MvPolynomial.X b) ∈ F₀ := ⟨MvPolynomial.X b, 1, by simp, by simp⟩
  rw [hD_top ⟨φK (MvPolynomial.X b), hmem0⟩]
  change f₀ ⟨φK (MvPolynomial.X b), hmem0⟩ = _
  rw [hf₀_eq ⟨φK (MvPolynomial.X b), hmem0⟩ (MvPolynomial.X b) 1 (by simp) (by simp)]
  dsimp only [Qp, pd]
  rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_one, map_one, map_zero, mul_one, mul_zero,
    sub_zero, one_pow, div_one]
  by_cases hab : a = b
  · subst hab; simp [Pi.single_eq_same]
  · simp [hab]

/-- Transcendence-degree upper bound: no `(m + 1)`-variable polynomial ring over `ULift ℂ` embeds
into a standard-smooth integral domain of relative dimension `m` over `ULift ℂ`. -/
private lemma pm_mvPoly_not_injective_of_isStandardSmooth {R : Type u} [CommRing R] [IsDomain R]
    [Algebra (ULift.{u} ℂ) R] {m : ℕ}
    (hsm : Algebra.IsStandardSmoothOfRelativeDimension m (ULift.{u} ℂ) R)
    (φ : MvPolynomial (Fin (m + 1)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] R) :
    ¬ Function.Injective φ := by
  classical
  intro hφ
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P, hdimP⟩⟩ := hsm.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  have : Algebra.FiniteType (ULift.{u} ℂ) R := P.toPresentation.finiteType
  have : CharZero (ULift.{u} ℂ) :=
    charZero_of_injective_algebraMap (ULift.ringEquiv (R := ℂ)).symm.injective
  let K := FractionRing R
  choose D hD using fun a : Fin (m + 1) ↦ pm_exists_derivation_of_mvPoly_inj φ hφ a
  let splitVar := splitSubmersiveVars P hdimP
  let ev : Derivation (ULift.{u} ℂ) R K →ₗ[K] (Fin m → K) :=
    { toFun := fun δ k ↦ δ (P.val (splitVar (Sum.inl k)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    have hδ_free : ∀ k : Fin m, δ (P.val (splitVar (Sum.inl k))) = 0 := fun k ↦ congrFun hδ k
    let toK : MvPolynomial ι (ULift.{u} ℂ) →+* K :=
      (algebraMap R K).comp (MvPolynomial.aeval P.val).toRingHom
    let J : Matrix σ σ K := (toK.mapMatrix P.jacobiMatrix)ᵀ
    let v : σ → K := fun l ↦ δ (P.val (P.map l))
    have hchain : ∀ q : MvPolynomial ι (ULift.{u} ℂ),
        δ (MvPolynomial.aeval P.val q) =
          ∑ i : ι, toK (MvPolynomial.pderiv i q) * δ (P.val i) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C,
          map_zero, zero_mul, Finset.sum_const_zero]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, add_mul, Finset.sum_add_distrib, hp₁, hp₂]
      | mul_X p a hp =>
        rw [map_mul, MvPolynomial.aeval_X, δ.leibniz, hp, Algebra.smul_def, Algebra.smul_def,
          Finset.mul_sum]
        have hterm : ∀ i : ι, toK (MvPolynomial.pderiv i (p * MvPolynomial.X a)) * δ (P.val i) =
            algebraMap R K (P.val a) * (toK (MvPolynomial.pderiv i p) * δ (P.val i)) +
            (if i = a then toK p * δ (P.val a) else 0) := by
          intro i
          rw [(MvPolynomial.pderiv i).leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul]
          have hXa : toK (MvPolynomial.X a) = algebraMap R K (P.val a) := by
            dsimp only [toK]; rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_X]
          rw [hXa]
          by_cases hia : i = a
          · subst hia; simp [Pi.single_eq_same]; ring
          · simp [hia]; ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact add_comm _ _
    have hJv : J *ᵥ v = 0 := by
      funext j
      have hrel : δ (MvPolynomial.aeval P.val (P.relation j)) = 0 := by
        rw [P.aeval_val_relation j, map_zero]
      rw [hchain (P.relation j)] at hrel
      have hsplit : ∑ i : ι, toK (MvPolynomial.pderiv i (P.relation j)) * δ (P.val i) =
          ∑ l : σ, J j l * v l := by
        rw [← Equiv.sum_comp splitVar, Fintype.sum_sum_type]
        have hzero_inl : ∑ k : Fin m,
            toK (MvPolynomial.pderiv (splitVar (Sum.inl k)) (P.relation j)) *
              δ (P.val (splitVar (Sum.inl k))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hδ_free k, mul_zero]
        rw [hzero_inl, zero_add]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [splitSubmersiveVars_inr P hdimP l]
        dsimp only [J, v]
        rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
      rwa [hsplit] at hrel
    have hJ_unit : IsUnit J.det := by
      have hdet : J.det = algebraMap R K P.jacobian := by
        dsimp only [J]
        rw [Matrix.det_transpose, ← RingHom.map_det, P.jacobian_eq_jacobiMatrix_det,
          P.algebraMap_eq]
        rfl
      rw [hdet]
      exact P.jacobian_isUnit.map (algebraMap R K)
    have hv0 : v = 0 := by
      have h1 := congrArg (J⁻¹ *ᵥ ·) hJv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hδ_val : ∀ i : ι, δ (P.val i) = 0 := fun i ↦ by
      rcases hi : splitVar.symm i with k | l
      · have heq : i = splitVar (Sum.inl k) := by rw [← hi, splitVar.apply_symm_apply]
        rw [heq]; exact hδ_free k
      · have heq : i = P.map l := by
          rw [← splitSubmersiveVars_inr P hdimP l, ← hi, splitVar.apply_symm_apply]
        rw [heq]; exact congrFun hv0 l
    ext x
    rw [← P.aeval_val_σ x, hchain (P.σ x)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hδ_val i, mul_zero]
  have hli : LinearIndependent K (fun a : Fin (m + 1) ↦ ev (D a)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hzero : ∑ a : Fin (m + 1), c a • D a = 0 := hev_inj (by
      rw [map_sum, map_zero]; simpa only [map_smul] using hc)
    have hsum_apply : ∀ (s : Finset (Fin (m + 1))) (x : R),
        (∑ a ∈ s, c a • D a) x = ∑ a ∈ s, c a * D a x := fun s x ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    have heval := congrArg (fun δ : Derivation (ULift.{u} ℂ) R K ↦ δ (φ (MvPolynomial.X b))) hzero
    rw [hsum_apply, zero_apply] at heval
    simp_rw [hD] at heval
    rw [Finset.sum_eq_single b] at heval
    · simpa using heval
    · intro a _ hab; simp [hab]
    · intro hnot; exact (hnot (Finset.mem_univ b)).elim
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

/-- Extract a standard-smooth affine open neighborhood `V ≤ subvarietySmoothLocus η` around any
point `w ∈ subvarietySmoothLocus η` of exact relative dimension `d - p` over `ULift ℂ`. -/
lemma exists_standardSmooth_affineOpen_at {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (w : subvarietySmoothLocus (toSpecC := toSpecC) η) :
    ∃ (V : (subvarietyScheme η).Opens) (_ : IsAffineOpen V) (_ : w.val ∈ V)
      (_ : V ≤ subvarietySmoothLocus (toSpecC := toSpecC) η),
      @Algebra.IsStandardSmoothOfRelativeDimension (d - p) (ULift.{u} ℂ)
        Γ(subvarietyScheme η, V) _ _ (sectionComplexAlg (subvarietyToSpecC toSpecC η) V) := by
  let Z := subvarietyScheme η
  let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
  have hrel := (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
  obtain ⟨U, _, V, hV, hwV, hle, hsmV⟩ := hrel.exists_isStandardSmoothOfRelativeDimension w
  have hU_top : U = ⊤ := eq_top_iff.mpr fun pt _ ↦ by
    rw [Subsingleton.elim pt ((Zreg.ι ≫ subvarietyToSpecC toSpecC η).base w)]
    exact hle hwV
  subst hU_top
  let V₁ : Z.Opens := Zreg.ι ''ᵁ V
  have hV₁_aff : IsAffineOpen V₁ := hV.image_of_isOpenImmersion Zreg.ι
  have hwV₁ : w.val ∈ V₁ := ⟨w, hwV, rfl⟩
  have hV₁_le : V₁ ≤ Zreg := by rintro _ ⟨z, _, rfl⟩; exact z.prop
  have hle_ran : V₁ ≤ Zreg.ι.opensRange := by rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have : IsIso (Zreg.ι.app V₁) := Zreg.ι.isIso_app V₁ hle_ran
  have hpre_eq : Zreg.ι ⁻¹ᵁ V₁ = V := by
    ext z; constructor
    · rintro ⟨z', hz', hEq⟩; exact (Zreg.ι.isOpenEmbedding.injective hEq) ▸ hz'
    · intro hz; exact ⟨z, hz, rfl⟩
  have hle_V : V ≤ Zreg.ι ⁻¹ᵁ V₁ := hpre_eq.ge
  have hiso : IsIso (Zreg.ι.appLE V₁ V hle_V) := by
    have happ : Zreg.ι.appLE V₁ V hle_V =
        Zreg.ι.app V₁ ≫ Zreg.toScheme.presheaf.map (eqToHom hpre_eq.symm).op := rfl
    rw [happ]; infer_instance
  let isoApp := asIso (Zreg.ι.appLE V₁ V hle_V)
  have hfac : (subvarietyToSpecC toSpecC η).appLE ⊤ V₁ (fun _ _ ↦ trivial) =
      (Zreg.ι ≫ subvarietyToSpecC toSpecC η).appLE ⊤ V (fun _ _ ↦ trivial) ≫ isoApp.inv := by
    have h1 := (pm_appLE_comp Zreg.ι (subvarietyToSpecC toSpecC η) ⊤ V₁ V
      (fun _ _ ↦ trivial) hle_V).symm
    rw [h1, Category.assoc]
    change _ = _ ≫ isoApp.hom ≫ isoApp.inv
    rw [isoApp.hom_inv_id, Category.comp_id]
  have hsm_raw : RingHom.IsStandardSmoothOfRelativeDimension (d - p)
      ((subvarietyToSpecC toSpecC η).appLE ⊤ V₁ (fun _ _ ↦ trivial)).hom := by
    rw [hfac, CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
      isoApp.symm.commRingCatIsoToRingEquiv hsmV
  refine ⟨V₁, hV₁_aff, hwV₁, hV₁_le, ?_⟩
  let _ : Algebra (ULift.{u} ℂ) Γ(Z, V₁) := sectionComplexAlg (subvarietyToSpecC toSpecC η) V₁
  change RingHom.IsStandardSmoothOfRelativeDimension (d - p)
    ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
      (subvarietyToSpecC toSpecC η).appLE ⊤ V₁ (fun _ _ ↦ trivial)).hom
  rw [CommRingCat.hom_comp]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
    (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).symm.commRingCatIsoToRingEquiv hsm_raw

/-- Shrinking a standard-smooth affine open `V` to a basic open `Z.basicOpen s` preserves
`Algebra.IsStandardSmoothOfRelativeDimension m (ULift ℂ) Γ(Z, Z.basicOpen s)`. -/
lemma isStandardSmooth_basicOpen {Z : Scheme.{u}} {m : ℕ}
    (toSpecZ : Z ⟶ SpecComplex.{u}) {V : Z.Opens} (hV : IsAffineOpen V) (s : Γ(Z, V))
    (hsm : @Algebra.IsStandardSmoothOfRelativeDimension m (ULift.{u} ℂ) Γ(Z, V) _ _
      (sectionComplexAlg toSpecZ V)) :
    @Algebra.IsStandardSmoothOfRelativeDimension m (ULift.{u} ℂ) Γ(Z, Z.basicOpen s) _ _
      (sectionComplexAlg toSpecZ (Z.basicOpen s)) := by
  let _ : Algebra (ULift.{u} ℂ) Γ(Z, V) := sectionComplexAlg toSpecZ V
  let _ : Algebra (ULift.{u} ℂ) Γ(Z, Z.basicOpen s) := sectionComplexAlg toSpecZ (Z.basicOpen s)
  let _ : Algebra Γ(Z, V) Γ(Z, Z.basicOpen s) :=
    (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op).hom.toAlgebra
  have : IsScalarTower (ULift.{u} ℂ) Γ(Z, V) Γ(Z, Z.basicOpen s) := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    change ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
        toSpecZ.appLE ⊤ (Z.basicOpen s) (fun _ _ ↦ trivial)).hom c =
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
        toSpecZ.appLE ⊤ V (fun _ _ ↦ trivial) ≫
        Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op).hom c
    congr 2; dsimp only [Scheme.Hom.appLE]; simp only [Category.assoc, ← Functor.map_comp]; rfl
  have : IsLocalization.Away s Γ(Z, Z.basicOpen s) := hV.isLocalization_basicOpen s
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(Z, V) Γ(Z, Z.basicOpen s) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away s
  have htr : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) (ULift.{u} ℂ)
      Γ(Z, Z.basicOpen s) :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans (n := m) (m := 0)
      (R := ULift.{u} ℂ) (S := Γ(Z, V)) (T := Γ(Z, Z.basicOpen s))
  simpa only [zero_add] using htr

/-- Any nonempty standard-smooth affine open `V` of `Z_reg` of dimension `m` admits an injective
`(ULift ℂ)`-algebra homomorphism `MvPolynomial (Fin m) (ULift ℂ) →ₐ[ULift ℂ] Γ(Z, V)`. -/
lemma exists_injective_mvPoly_of_standardSmooth_open {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (V : (subvarietyScheme η).Opens) (_hV : IsAffineOpen V)
    (hV_ne : (V : Set (subvarietyScheme η)).Nonempty)
    (hV_le : V ≤ subvarietySmoothLocus (toSpecC := toSpecC) η)
    (hsm : @Algebra.IsStandardSmoothOfRelativeDimension (d - p) (ULift.{u} ℂ)
      Γ(subvarietyScheme η, V) _ _ (sectionComplexAlg (subvarietyToSpecC toSpecC η) V)) :
    letI := sectionComplexAlg (subvarietyToSpecC toSpecC η) V
    ∃ ψ : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(subvarietyScheme η, V),
      Function.Injective ψ := by
  classical
  let Z := subvarietyScheme η
  let _ : Algebra (ULift.{u} ℂ) Γ(Z, V) := sectionComplexAlg (subvarietyToSpecC toSpecC η) V
  -- `V` is a nonempty smooth open of `Z_reg` over `Spec ℂ`, hence has a `ℂ`-point `x₀`:
  let Zreg := subvarietySmoothLocus (toSpecC := toSpecC) η
  have := (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
  let V_reg : Zreg.toScheme.Opens := Zreg.ι ⁻¹ᵁ V
  have hVreg_ne : Nonempty V_reg.toScheme := by
    obtain ⟨w, hw⟩ := hV_ne
    exact ⟨⟨⟨w, hV_le hw⟩, hw⟩⟩
  have hsm0 : SmoothOfRelativeDimension (0 + (d - p))
      (V_reg.ι ≫ Zreg.ι ≫ subvarietyToSpecC toSpecC η) := inferInstance
  have : SmoothOfRelativeDimension (d - p)
      (V_reg.ι ≫ Zreg.ι ≫ subvarietyToSpecC toSpecC η) := by simpa only [zero_add] using hsm0
  obtain ⟨zV⟩ := nonempty_complexPoints_of_smooth
    (V_reg.ι ≫ Zreg.ι ≫ subvarietyToSpecC toSpecC η) (d := d - p)
  let x₀ : ComplexPoints (subvarietyToSpecC toSpecC η) :=
    ComplexPoints.map (V_reg.ι ≫ Zreg.ι) (by rw [Category.assoc]) zV
  have hx₀V : x₀.toSchemePoint ∈ V := zV.toSchemePoint.prop
  let φ₀ : Γ(Z, V) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := complexPointEvalAlgHom x₀ V hx₀V
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P, hdimP⟩⟩ := hsm.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableEq σ := Classical.decEq σ
  obtain ⟨δ, _, _, evS, hδ, _, _, _, _, _, _, _, _, hev_add, hev_mul, hev_alg, _, hev_coord, _, _,
      _⟩ :=
    smooth_stalk_holomorphic_structure P hdimP φ₀
  let ψ : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(Z, V) :=
    MvPolynomial.aeval fun k : Fin (d - p) ↦ P.val (splitSubmersiveVars P hdimP (Sum.inl k))
  refine ⟨ψ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro q hq
  let a₀ : Fin (d - p) → ℂ := ((submersiveSplitCLE P hdimP).symm (fun a ↦ (φ₀ (P.val a)).down)).1
  have hev_ψ : ∀ (r : MvPolynomial (Fin (d - p)) (ULift.{u} ℂ)) (a : Fin (d - p) → ℂ),
      a ∈ Metric.ball a₀ δ → evS (ψ r) a = evalMvPolyC.{u} a r := by
    intro r a ha
    induction r using MvPolynomial.induction_on with
    | C c =>
      dsimp only [ψ]; rw [MvPolynomial.aeval_C, hev_alg c a ha, evalMvPolyC_C]
    | add r₁ r₂ hr₁ hr₂ =>
      rw [map_add, hev_add _ _ a ha, hr₁, hr₂, map_add]
    | mul_X r k hr =>
      rw [map_mul, hev_mul _ _ a ha, hr, map_mul, evalMvPolyC_X]
      congr 1
      dsimp only [ψ]; rw [MvPolynomial.aeval_X]
      exact hev_coord k a ha
  let qC : MvPolynomial (Fin (d - p)) ℂ := MvPolynomial.map (ULift.ringEquiv (R := ℂ)).toRingHom q
  have hqC_zero : ∀ a ∈ Metric.ball a₀ δ, MvPolynomial.eval a qC = 0 := by
    intro a ha
    have heq : MvPolynomial.eval a qC = evalMvPolyC.{u} a q := by
      dsimp only [qC, evalMvPolyC]
      rw [MvPolynomial.eval_map]; rfl
    rw [heq, ← hev_ψ q a ha, hq]
    have h0 := hev_alg 0 a ha
    simpa only [map_zero, ULift.zero_down] using h0
  have hqC : qC = 0 := by
    by_contra hne
    have hvol0 := nonzero_mvPolynomial_zeroLocus_measure_zero qC hne
    have hsub : Metric.ball a₀ δ ⊆ {a | MvPolynomial.eval a qC = 0} := hqC_zero
    have hball0 : volume (Metric.ball a₀ δ) = 0 := measure_mono_null hsub hvol0
    exact (Metric.measure_ball_pos volume a₀ hδ).ne' hball0
  have hmap_inj : Function.Injective
      (MvPolynomial.map (ULift.ringEquiv (R := ℂ)).toRingHom :
        MvPolynomial (Fin (d - p)) (ULift.{u} ℂ) → MvPolynomial (Fin (d - p)) ℂ) :=
    MvPolynomial.map_injective _ (ULift.ringEquiv (R := ℂ)).injective
  exact hmap_inj (hqC.trans (map_zero _).symm)

/-- **Dominant Dimension Inequality (Given `Order.coheight (f.base η_Y) = p_X`)**:
for any `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties,
`d_X - p_X ≤ d_Y - p`. -/
theorem smoothProjective_dominant_dim_le_of_coheight {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞)) :
    d_X - p_X ≤ d_Y - p := by
  have : IsProper f := isProper_of_hom_specC f hi
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z : Z_Y ⟶ Z_X := subvarietyMap f η_Y
  have hfZ_spec : f_Z ≫ subvarietyToSpecC toSpecX (f.base η_Y) = subvarietyToSpecC toSpecY η_Y :=
    subvarietyMap_toSpecC f hi η_Y
  have hg : f_Z.base (genericPoint Z_Y) = genericPoint Z_X :=
    subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y
  obtain ⟨V_X, hVX_aff, hgX_VX, hVX_le, hsm_VX⟩ := exists_standardSmooth_affineOpen_at
    (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y) hη_X
    ⟨genericPoint Z_X, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)⟩
  obtain ⟨V_Y0, hVY0_aff, hgY_VY0, hVY0_le, hsm_VY0⟩ := exists_standardSmooth_affineOpen_at
    (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y
    ⟨genericPoint Z_Y, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η_Y⟩
  have hgY_pre : genericPoint Z_Y ∈ f_Z ⁻¹ᵁ V_X := by
    change f_Z.base (genericPoint Z_Y) ∈ V_X; rw [hg]; exact hgX_VX
  obtain ⟨_, ⟨V_Y1, hVY1_aff, rfl⟩, hgY_VY1, hVY1_le⟩ :=
    Z_Y.isBasis_affineOpens.exists_subset_of_mem_open hgY_pre (f_Z ⁻¹ᵁ V_X).isOpen
  obtain ⟨s₁, s₂, hVY_eq, hgY_VY⟩ :=
    exists_basicOpen_le_affine_inter hVY0_aff hVY1_aff (genericPoint Z_Y) ⟨hgY_VY0, hgY_VY1⟩
  let V_Y : Z_Y.Opens := Z_Y.basicOpen s₁
  have hVY_aff : IsAffineOpen V_Y := hVY0_aff.basicOpen s₁
  have hVY_le_pre : V_Y ≤ f_Z ⁻¹ᵁ V_X := (hVY_eq.symm ▸ Z_Y.basicOpen_le s₂).trans hVY1_le
  have hsm_VY : @Algebra.IsStandardSmoothOfRelativeDimension (d_Y - p) (ULift.{u} ℂ) Γ(Z_Y, V_Y)
      _ _ (sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y) :=
    isStandardSmooth_basicOpen (subvarietyToSpecC toSpecY η_Y) hVY0_aff s₁ hsm_VY0
  have : IsDomain Γ(Z_X, V_X) := isDomain_sections_of_isIntegral_open V_X ⟨_, hgX_VX⟩
  have : IsDomain Γ(Z_Y, V_Y) := isDomain_sections_of_isIntegral_open V_Y ⟨_, hgY_VY⟩
  let _ : Algebra (ULift.{u} ℂ) Γ(Z_X, V_X) :=
    sectionComplexAlg (subvarietyToSpecC toSpecX (f.base η_Y)) V_X
  let _ : Algebra (ULift.{u} ℂ) Γ(Z_Y, V_Y) := sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y
  obtain ⟨ψ_X, hψ_X⟩ := exists_injective_mvPoly_of_standardSmooth_open (d := d_X) (p := p_X)
    (toSpecC := toSpecX) (f.base η_Y) hη_X V_X hVX_aff ⟨_, hgX_VX⟩ hVX_le hsm_VX
  have hφ_inj : Function.Injective (f_Z.appLE V_X V_Y hVY_le_pre).hom :=
    (residueDegree_eq_finrank_fractionRing f_Z hg V_X hVX_aff hgX_VX V_Y hVY_aff hgY_VY
      hVY_le_pre).1
  let φ_alg : Γ(Z_X, V_X) →ₐ[ULift.{u} ℂ] Γ(Z_Y, V_Y) :=
    { (f_Z.appLE V_X V_Y hVY_le_pre).hom with
      commutes' := fun c ↦ by
        change ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
          (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
          f_Z.appLE V_X V_Y hVY_le_pre).hom c =
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
          (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V_Y (fun _ _ ↦ trivial)).hom c
        have hcomp := pm_appLE_comp f_Z (subvarietyToSpecC toSpecX (f.base η_Y)) ⊤ V_X V_Y
          (fun _ _ ↦ trivial) hVY_le_pre
        have hcongr : ∀ {g₁ g₂ : Z_Y ⟶ SpecComplex.{u}} (h : g₁ = g₂)
            (e₁ : V_Y ≤ g₁ ⁻¹ᵁ ⊤), g₁.appLE ⊤ V_Y e₁ = g₂.appLE ⊤ V_Y (h ▸ e₁) := by
          rintro _ _ rfl _; rfl
        have hEq : (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
            f_Z.appLE V_X V_Y hVY_le_pre =
            (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V_Y (fun _ _ ↦ trivial) :=
          hcomp.trans (hcongr hfZ_spec _)
        rw [hEq] }
  by_contra hlt
  push Not at hlt
  let emb : Fin (d_Y - p + 1) → Fin (d_X - p_X) := Fin.castLE (by omega)
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let tot : MvPolynomial (Fin (d_Y - p + 1)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] Γ(Z_Y, V_Y) :=
    (φ_alg.comp ψ_X).comp (MvPolynomial.rename emb)
  have htot_inj : Function.Injective tot :=
    (hφ_inj.comp hψ_X).comp (MvPolynomial.rename_injective emb hemb_inj)
  exact pm_mvPoly_not_injective_of_isStandardSmooth hsm_VY tot htot_inj

/-- **Target Theorem 1 — Dominant Dimension Inequality (`smoothProjective_dominant_dim_le`)**:
For any `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties and any point
`η_Y : Y` with `Order.coheight η_Y = p`, there exists `p_X ≤ d_X` with
`Order.coheight (f.base η_Y) = p_X` and `d_X - p_X ≤ d_Y - p`. -/
theorem smoothProjective_dominant_dim_le {Y X : Scheme.{u}} {d_Y d_X p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞)) :
    ∃ p_X : ℕ, p_X ≤ d_X ∧ Order.coheight (f.base η_Y) = (p_X : ℕ∞) ∧ d_X - p_X ≤ d_Y - p := by
  have hle : Order.coheight (f.base η_Y) ≤ (d_X : ℕ∞) :=
    coheight_le_dim_of_smooth (d := d_X) (toSpecC := toSpecX) (f.base η_Y)
  have hfin : Order.coheight (f.base η_Y) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨p_X, hpX_raw⟩ := ENat.ne_top_iff_exists.mp hfin
  have hpX_eq : Order.coheight (f.base η_Y) = (p_X : ℕ∞) := hpX_raw.symm
  have hpX_le : p_X ≤ d_X := ENat.natCast_le_natCast.mp (hpX_eq ▸ hle)
  exact ⟨p_X, hpX_le, hpX_eq,
    smoothProjective_dominant_dim_le_of_coheight f hi η_Y hη_Y hpX_eq⟩

/-- **Finite Field Extension at Equal Dimension**:
When `d_X - p_X = d_Y - p`, for standard-smooth affine opens `V_X ⊆ Z_X,reg`, `V_Y ⊆ Z_Y,reg`
with `V_Y ≤ f_Z⁻¹(V_X)`, the extension `FractionRing Γ(Z_Y, V_Y) / FractionRing Γ(Z_X, V_X)` is
finite dimensional! -/
theorem finiteDimensional_fractionRing_of_eq_dim {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) [IsProper f]
    (η_Y : Y) (_hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdim : d_X - p_X = d_Y - p)
    (V_X : (subvarietyScheme (f.base η_Y)).Opens) (hVX_aff : IsAffineOpen V_X)
    (hgX_VX : genericPoint (subvarietyScheme (f.base η_Y)) ∈ V_X)
    (hVX_le : V_X ≤ subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y))
    (hsm_VX : @Algebra.IsStandardSmoothOfRelativeDimension (d_X - p_X) (ULift.{u} ℂ)
      Γ(subvarietyScheme (f.base η_Y), V_X) _ _
      (sectionComplexAlg (subvarietyToSpecC toSpecX (f.base η_Y)) V_X))
    (V_Y : (subvarietyScheme η_Y).Opens) (hVY_aff : IsAffineOpen V_Y)
    (hgY_VY : genericPoint (subvarietyScheme η_Y) ∈ V_Y)
    (hVY_le_pre : V_Y ≤ subvarietyMap f η_Y ⁻¹ᵁ V_X)
    (hsm_VY : @Algebra.IsStandardSmoothOfRelativeDimension (d_Y - p) (ULift.{u} ℂ)
      Γ(subvarietyScheme η_Y, V_Y) _ _
      (sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y)) :
    letI : IsDomain Γ(subvarietyScheme (f.base η_Y), V_X) :=
      isDomain_sections_of_isIntegral_open V_X ⟨_, hgX_VX⟩
    letI : IsDomain Γ(subvarietyScheme η_Y, V_Y) :=
      isDomain_sections_of_isIntegral_open V_Y ⟨_, hgY_VY⟩
    let hφ := (residueDegree_eq_finrank_fractionRing (subvarietyMap f η_Y)
      (subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y)
      V_X hVX_aff hgX_VX V_Y hVY_aff hgY_VY hVY_le_pre).1
    letI : Algebra (FractionRing Γ(subvarietyScheme (f.base η_Y), V_X))
        (FractionRing Γ(subvarietyScheme η_Y, V_Y)) :=
      (IsFractionRing.lift (K := FractionRing Γ(subvarietyScheme (f.base η_Y), V_X))
        (g := (algebraMap Γ(subvarietyScheme η_Y, V_Y)
            (FractionRing Γ(subvarietyScheme η_Y, V_Y))).comp
          ((subvarietyMap f η_Y).appLE V_X V_Y hVY_le_pre).hom)
        ((IsFractionRing.injective _ _).comp hφ)).toAlgebra
    FiniteDimensional (FractionRing Γ(subvarietyScheme (f.base η_Y), V_X))
      (FractionRing Γ(subvarietyScheme η_Y, V_Y)) := by
  classical
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z := subvarietyMap f η_Y
  let A := Γ(Z_X, V_X)
  let B := Γ(Z_Y, V_Y)
  have : IsDomain A := isDomain_sections_of_isIntegral_open V_X ⟨_, hgX_VX⟩
  have : IsDomain B := isDomain_sections_of_isIntegral_open V_Y ⟨_, hgY_VY⟩
  let _ : Algebra (ULift.{u} ℂ) A := sectionComplexAlg (subvarietyToSpecC toSpecX (f.base η_Y)) V_X
  let _ : Algebra (ULift.{u} ℂ) B := sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y
  have hg := subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y
  have hφ := (residueDegree_eq_finrank_fractionRing f_Z hg V_X hVX_aff hgX_VX V_Y hVY_aff hgY_VY
    hVY_le_pre).1
  let K := FractionRing A
  let L := FractionRing B
  let φ_hom : A →+* B := (f_Z.appLE V_X V_Y hVY_le_pre).hom
  let gKL : K →+* L :=
    IsFractionRing.lift (K := K) (g := (algebraMap B L).comp φ_hom)
      ((IsFractionRing.injective B L).comp hφ)
  let _ : Algebra K L := gKL.toAlgebra
  have hφ_alg : ∀ c : ULift.{u} ℂ, φ_hom (algebraMap (ULift.{u} ℂ) A c) =
      algebraMap (ULift.{u} ℂ) B c := fun c ↦ by
    have hcomp := pm_appLE_comp f_Z (subvarietyToSpecC toSpecX (f.base η_Y)) ⊤ V_X V_Y
      (fun _ _ ↦ trivial) hVY_le_pre
    have hcongr : ∀ {g₁ g₂ : Z_Y ⟶ SpecComplex.{u}} (h : g₁ = g₂)
        (e₁ : V_Y ≤ g₁ ⁻¹ᵁ ⊤), g₁.appLE ⊤ V_Y e₁ = g₂.appLE ⊤ V_Y (h ▸ e₁) := by
      rintro _ _ rfl _; rfl
    change ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
      (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
      f_Z.appLE V_X V_Y hVY_le_pre).hom c =
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
      (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V_Y (fun _ _ ↦ trivial)).hom c
    have hEq : (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
        f_Z.appLE V_X V_Y hVY_le_pre =
        (subvarietyToSpecC toSpecY η_Y).appLE ⊤ V_Y (fun _ _ ↦ trivial) :=
      hcomp.trans (hcongr (subvarietyMap_toSpecC f hi η_Y) _)
    rw [hEq]
  let φ_alg : A →ₐ[ULift.{u} ℂ] B := { φ_hom with commutes' := hφ_alg }
  obtain ⟨ψ_X, hψ_X⟩ := exists_injective_mvPoly_of_standardSmooth_open (d := d_X) (p := p_X)
    (toSpecC := toSpecX) (f.base η_Y) hη_X V_X hVX_aff ⟨_, hgX_VX⟩ hVX_le hsm_VX
  let m := d_Y - p
  let ψ_m : MvPolynomial (Fin m) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] A :=
    ψ_X.comp (MvPolynomial.rename (finCongr hdim.symm))
  have hψ_m_inj : Function.Injective ψ_m :=
    hψ_X.comp (MvPolynomial.rename_injective _ (finCongr hdim.symm).injective)
  -- Every element `b ∈ B` is algebraic over `K`:
  have hB_alg : ∀ b : B, IsAlgebraic K (algebraMap B L b) := fun b ↦ by
    let ψ_b : MvPolynomial (Fin (m + 1)) (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] B :=
      MvPolynomial.aeval (Fin.cons b (fun k : Fin m ↦ φ_alg (ψ_m (MvPolynomial.X k))))
    have hnot : ¬ Function.Injective ψ_b :=
      pm_mvPoly_not_injective_of_isStandardSmooth hsm_VY ψ_b
    have hker : ∃ P : MvPolynomial (Fin (m + 1)) (ULift.{u} ℂ), P ≠ 0 ∧ ψ_b P = 0 := by
      by_contra hall; push Not at hall
      exact hnot ((injective_iff_map_eq_zero ψ_b).mpr fun P hP ↦ by
        by_contra hP0; exact hall P hP0 hP)
    obtain ⟨P, hP_ne, hP_zero⟩ := hker
    let Q : Polynomial (MvPolynomial (Fin m) (ULift.{u} ℂ)) :=
      MvPolynomial.finSuccEquiv (ULift.{u} ℂ) m P
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne ((MvPolynomial.finSuccEquiv (ULift.{u} ℂ) m).injective
      (h0.trans (map_zero _).symm))
    let coeffMap : MvPolynomial (Fin m) (ULift.{u} ℂ) →+* K :=
      (algebraMap A K).comp ψ_m.toRingHom
    have hcoeff_inj : Function.Injective coeffMap :=
      (IsFractionRing.injective A K).comp hψ_m_inj
    let Q_K : Polynomial K := Q.map coeffMap
    have hQK_ne : Q_K ≠ 0 := fun h0 ↦ hQ_ne (Polynomial.map_injective coeffMap hcoeff_inj
      (h0.trans (Polynomial.map_zero coeffMap).symm))
    refine ⟨Q_K, hQK_ne, ?_⟩
    have haeval_eq : ∀ R : MvPolynomial (Fin (m + 1)) (ULift.{u} ℂ),
        Polynomial.aeval (algebraMap B L b) ((MvPolynomial.finSuccEquiv (ULift.{u} ℂ) m R).map
          coeffMap) = algebraMap B L (ψ_b R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
        change Polynomial.aeval (algebraMap B L b)
          (Polynomial.map coeffMap (Polynomial.C (MvPolynomial.C c))) = _
        rw [Polynomial.map_C, Polynomial.aeval_C]
        change gKL (algebraMap A K (ψ_m (MvPolynomial.C c))) =
          algebraMap B L (ψ_b (MvPolynomial.C c))
        rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hφ_alg c]
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [map_add, Polynomial.map_add, hr₁, hr₂]
      | mul_X r k hr =>
        rw [map_mul, Polynomial.map_mul, map_mul, hr, map_mul, map_mul]
        congr 1
        refine Fin.cases ?_ ?_ k
        · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X]
          simp [ψ_b]
        · intro j
          rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C]
          change gKL (algebraMap A K (ψ_m (MvPolynomial.X j))) = _
          rw [IsFractionRing.lift_algebraMap]
          simp [ψ_b, φ_alg]
    rw [haeval_eq P, hP_zero, map_zero]
  -- `B` is finitely generated over `ULift ℂ`, hence `L = FractionRing B` is generated as a field
  -- over `K` by finitely many algebraic elements, so `FiniteDimensional K L`!
  obtain ⟨ι, σ, _, hfinι, ⟨P_B, _⟩⟩ := hsm_VY.out
  have hftB : Algebra.FiniteType (ULift.{u} ℂ) B := P_B.toPresentation.finiteType
  obtain ⟨Sgen, hSgen⟩ := hftB.out
  let S_L : Set L := (algebraMap B L) '' (Sgen : Set B)
  have hSL_fin : S_L.Finite := Sgen.finite_toSet.image _
  have hSL_int : ∀ x ∈ S_L, IsIntegral K x := by
    rintro _ ⟨b, _, rfl⟩; exact (hB_alg b).isIntegral
  have htop : IntermediateField.adjoin K S_L = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨b, c, _, hx_eq⟩ := IsFractionRing.div_surjective (A := B) x
    rw [← hx_eq]
    have hB_mem : ∀ u : B, algebraMap B L u ∈ IntermediateField.adjoin K S_L := fun u ↦ by
      have hu : u ∈ Algebra.adjoin (ULift.{u} ℂ) (Sgen : Set B) := by rw [hSgen]; trivial
      refine Algebra.adjoin_induction ?_ (fun r ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ ?_)
        (fun _ _ _ _ h₁ h₂ ↦ ?_) hu
      · intro g hg; exact IntermediateField.subset_adjoin K S_L ⟨g, hg, rfl⟩
      · have hr : algebraMap B L (algebraMap (ULift.{u} ℂ) B r) =
            algebraMap K L (algebraMap A K (algebraMap (ULift.{u} ℂ) A r)) := by
          change _ = gKL (algebraMap A K (algebraMap (ULift.{u} ℂ) A r))
          rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, hφ_alg r]
        rw [hr]
        exact (IntermediateField.adjoin K S_L).algebraMap_mem _
      · rw [map_add]; exact (IntermediateField.adjoin K S_L).add_mem h₁ h₂
      · rw [map_mul]; exact (IntermediateField.adjoin K S_L).mul_mem h₁ h₂
    exact (IntermediateField.adjoin K S_L).div_mem (hB_mem b) (hB_mem c)
  have : Finite S_L := hSL_fin.to_subtype
  have hfd_adj : FiniteDimensional K (IntermediateField.adjoin K S_L) :=
    IntermediateField.finiteDimensional_adjoin hSL_int
  have htop_equiv : (IntermediateField.adjoin K S_L) ≃ₗ[K] L :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  exact Module.Finite.equiv htop_equiv

end DimensionInequalityAndFiniteExtension

-- === SECTION 3: Dimension Drop Case (d_X - p_X < d_Y - p ⇒ f_* cl_p([Z_Y]) = 0) ===

section DimensionDropVanishing

/-- Every nonempty Zariski-open subset `W` of `subvarietyScheme η` defines an open and DENSE
subset of `subvarietySmoothComplexPoints η`. -/
lemma zariskiOpen_dense_in_subvarietySmoothComplexPoints {Y : Scheme.{u}} {d p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecY]
    [hproj : IsProjectiveOverSpecC toSpecY] (η : Y) (hη : Order.coheight η = (p : ℕ∞))
    (W : (subvarietyScheme η).Opens) (hW_ne : (W : Set (subvarietyScheme η)).Nonempty) :
    let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η
    let U_W : Set ZY_reg := {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecY η),
      ComplexPoints.map (subvarietyIncl η) rfl z = y.val ∧ z.toSchemePoint ∈ W}
    IsOpen U_W ∧ Dense U_W := by
  classical
  let Z := subvarietyScheme η
  let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η
  let U_W : Set ZY_reg := {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecY η),
    ComplexPoints.map (subvarietyIncl η) rfl z = y.val ∧ z.toSchemePoint ∈ W}
  have hgenW : genericPoint Z ∈ W :=
    ((genericPoint_spec Z).mem_open_set_iff W.isOpen).mpr (by simpa using hW_ne)
  -- Step 1: `U_W` is open because its complement in `ZY_reg` is the preimage of closed `ι(Wᶜ)`!
  have hU_open : IsOpen U_W := by
    let S : Set Y := (subvarietyIncl η).base '' (W : Set Z)ᶜ
    have hS_closed : IsClosed S :=
      (subvarietyIncl η).isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl
    have hU_eq : U_W = (fun y : ZY_reg ↦ y.val.toSchemePoint) ⁻¹' Sᶜ := by
      ext y; constructor
      · rintro ⟨z, hz_eq, hzW⟩ ⟨w, hw_notW, hw_eq⟩
        have hzw : w = z.toSchemePoint :=
          (subvarietyIncl η).isClosedEmbedding.injective (hw_eq.trans (by
            dsimp only; rw [← hz_eq]; rfl))
        exact hw_notW (hzw ▸ hzW)
      · intro hy
        obtain ⟨z, hz_eq⟩ := y.prop.1
        refine ⟨z, hz_eq, ?_⟩
        by_contra hnot
        exact hy ⟨z.toSchemePoint, hnot, by dsimp only; rw [← hz_eq]; rfl⟩
    rw [hU_eq]
    exact hS_closed.isOpen_compl.preimage
      ((continuous_toSchemePoint_of_isProjective toSpecY).comp continuous_subtypeVal)
  -- Step 2: `U_W` is dense in `ZY_reg` using `smooth_stalk_holomorphic_structure`!
  refine ⟨hU_open, ?_⟩
  rw [dense_iff_inter_open]
  intro O hO_open ⟨y₀, hy₀O⟩
  obtain ⟨z₀, hz₀_eq⟩ := y₀.prop.1
  have hz₀_reg : z₀.toSchemePoint ∈ subvarietySmoothLocus (toSpecC := toSpecY) η := by
    by_contra hnot
    exact y₀.prop.2 ⟨z₀.toSchemePoint, hnot, by rw [← hz₀_eq]; rfl⟩
  -- Pick projective embedding `eY : Y ↪ ℙ^N` and chart `i` containing `eY(y₀)`:
  let eY := Classical.choice hproj.exists_closedImmersion
  let N := eY.ambientDim
  obtain ⟨i, hi_src⟩ := exists_chart_projComplexPoint (ComplexPoints.map eY.hom eY.comm y₀.val)
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  let fP : Z ⟶ ProjSpaceComplex.{u} N := subvarietyIncl η ≫ eY.hom
  have hfP_comm : fP ≫ projSpaceToSpecC.{u} N = subvarietyToSpecC toSpecY η := by
    dsimp only [fP, subvarietyToSpecC]; rw [Category.assoc, eY.comm]
  let UZ : Z.Opens := fP ⁻¹ᵁ Ui
  have hUZ_aff : IsAffineOpen UZ := hUi_aff.preimage fP
  have hz₀_UZ : z₀.toSchemePoint ∈ UZ := by
    change fP.base z₀.toSchemePoint ∈ Ui
    have : fP.base z₀.toSchemePoint = (ComplexPoints.map eY.hom eY.comm y₀.val).toSchemePoint := by
      rw [← hz₀_eq]; rfl
    rw [this]; exact hi_src
  -- Intersect `UZ` with a standard-smooth affine open `V_sm ≤ Z_reg` containing `z₀`:
  obtain ⟨V_sm, hVsm_aff, hz₀_Vsm, hVsm_le, hsm_Vsm⟩ := exists_standardSmooth_affineOpen_at
    (d := d) (p := p) (toSpecC := toSpecY) η hη ⟨z₀.toSchemePoint, hz₀_reg⟩
  obtain ⟨s₁, s₂, hV_eq, hz₀_V⟩ :=
    exists_basicOpen_le_affine_inter hVsm_aff hUZ_aff z₀.toSchemePoint ⟨hz₀_Vsm, hz₀_UZ⟩
  let V : Z.Opens := Z.basicOpen s₁
  have hV_aff : IsAffineOpen V := hVsm_aff.basicOpen s₁
  have hV_le_reg : V ≤ subvarietySmoothLocus (toSpecC := toSpecY) η :=
    (Z.basicOpen_le s₁).trans hVsm_le
  have hV_le_UZ : V ≤ UZ := by
    change Z.basicOpen s₁ ≤ UZ; rw [hV_eq]; exact Z.basicOpen_le s₂
  have hsm_V : @Algebra.IsStandardSmoothOfRelativeDimension (d - p) (ULift.{u} ℂ) Γ(Z, V) _ _
      (sectionComplexAlg (subvarietyToSpecC toSpecY η) V) :=
    isStandardSmooth_basicOpen (subvarietyToSpecC toSpecY η) hVsm_aff s₁ hsm_Vsm
  have : IsDomain Γ(Z, V) := isDomain_sections_of_isIntegral_open V ⟨_, hz₀_V⟩
  let _ : Algebra (ULift.{u} ℂ) Γ(Z, V) := sectionComplexAlg (subvarietyToSpecC toSpecY η) V
  -- Find nonzero `g ∈ Γ(Z, V)` with `Z.basicOpen g ≤ V ⊓ W`!
  have hgenV : genericPoint Z ∈ V :=
    ((genericPoint_spec Z).mem_open_set_iff V.isOpen).mpr (by simpa using ⟨z₀.toSchemePoint, hz₀_V⟩)
  obtain ⟨g, hg_le, hgen_g⟩ :=
    hV_aff.exists_basicOpen_le (V := V ⊓ W) ⟨genericPoint Z, ⟨hgenV, hgenW⟩⟩ hgenV
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, Scheme.basicOpen_zero] at hgen_g; exact hgen_g
  -- Apply `smooth_stalk_holomorphic_structure` at `z₀` on `V`:
  let φ₀ : Γ(Z, V) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := complexPointEvalAlgHom z₀ V hz₀_V
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P, hdimP⟩⟩ := hsm_V.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableEq σ := Classical.decEq σ
  obtain ⟨δ, _, _, evS, hδ, _, _, _, _, _, _, hev_cd, hev_a₀, hev_add, hev_mul, hev_alg, _, _,
      _, hev_germ_inj, _⟩ := smooth_stalk_holomorphic_structure P hdimP φ₀
  let a₀ : Fin (d - p) → ℂ := ((submersiveSplitCLE P hdimP).symm (fun a ↦ (φ₀ (P.val a)).down)).1
  -- Define `ℂ`-points `z_a : ComplexPoints (subvarietyToSpecC toSpecY η)` on `Metric.ball a₀ δ`:
  let algAt : (a : Metric.ball a₀ δ) → Γ(Z, V) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := fun a ↦
    { toFun := fun s ↦ ULift.up (evS s a.val)
      map_one' := ULift.ext (by simpa only [map_one, ULift.one_down] using hev_alg 1 a.val a.prop)
      map_mul' := fun s t ↦ congrArg ULift.up (hev_mul s t a.val a.prop)
      map_zero' :=
        ULift.ext (by simpa only [map_zero, ULift.zero_down] using hev_alg 0 a.val a.prop)
      map_add' := fun s t ↦ congrArg ULift.up (hev_add s t a.val a.prop)
      commutes' := fun c ↦ congrArg ULift.up (hev_alg c a.val a.prop) }
  let zAt : Metric.ball a₀ δ → ComplexPoints (subvarietyToSpecC toSpecY η) :=
    fun a ↦ complexPointOfAlgHom hV_aff (algAt a)
  have hzAt_memV : ∀ a, (zAt a).toSchemePoint ∈ V := fun a ↦ complexPointOfAlgHom_mem hV_aff _
  have hzAt_reg : ∀ a, ComplexPoints.map (subvarietyIncl η) rfl (zAt a) ∈ ZY_reg := fun a ↦
    ⟨Set.mem_range_self (zAt a), fun ⟨w, hw_not, hw_eq⟩ ↦ by
      have hzw : w = (zAt a).toSchemePoint := (subvarietyIncl η).isClosedEmbedding.injective hw_eq
      exact hw_not (hzw ▸ hV_le_reg (hzAt_memV a))⟩
  let yAt : Metric.ball a₀ δ → ZY_reg := fun a ↦
    ⟨ComplexPoints.map (subvarietyIncl η) rfl (zAt a), hzAt_reg a⟩
  have hyAt_a₀ : yAt ⟨a₀, Metric.mem_ball_self hδ⟩ = y₀ := by
    apply Subtype.ext
    rw [← hz₀_eq]
    change ComplexPoints.map (subvarietyIncl η) rfl (zAt ⟨a₀, Metric.mem_ball_self hδ⟩) =
      ComplexPoints.map (subvarietyIncl η) rfl z₀
    congr 1
    -- Two `ℂ`-points in affine `V` with equal `complexPointEval` are equal!
    have hev_eq : ∀ s : Γ(Z, V),
        complexPointEval (zAt ⟨a₀, Metric.mem_ball_self hδ⟩) V (hzAt_memV _) s =
          complexPointEval z₀ V hz₀_V s := fun s ↦ by
      rw [complexPointEval_complexPointOfAlgHom]
      exact ULift.ext (hev_a₀ s)
    apply ComplexPoints.ext
    -- Both factor through `hV_aff.fromSpec`:
    let m₁ := (zAt ⟨a₀, Metric.mem_ball_self hδ⟩).val
    let m₂ := z₀.val
    have hm₁ : m₁ = Spec.map (CommRingCat.ofHom (algAt ⟨a₀, Metric.mem_ball_self hδ⟩).toRingHom) ≫
        hV_aff.fromSpec := rfl
    have hm₂ : m₂ = Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫ hV_aff.fromSpec := by
      have hle_z0 : ⊤ ≤ z₀.val ⁻¹ᵁ V := fun pt _ ↦ by
        obtain rfl : pt = default := Subsingleton.elim pt default; exact hz₀_V
      have h1 := IsAffineOpen.SpecMap_appLE_fromSpec z₀.val hV_aff (isAffineOpen_top _) hle_z0
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
      have h2 : CommRingCat.ofHom φ₀.toRingHom =
          z₀.val.appLE V ⊤ hle_z0 ≫ (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).hom := rfl
      rw [h2, Spec.map_comp, Category.assoc, h1, ← Spec.map_comp_assoc, Iso.inv_hom_id,
        Spec.map_id, Category.id_comp]
    change m₁ = m₂
    rw [hm₁, hm₂]
    congr 2
    apply CommRingCat.hom_ext; apply RingHom.ext; intro s
    exact ULift.ext (hev_a₀ s)
  -- Show `yAt` is continuous on `Metric.ball a₀ δ` using projective coordinates in chart `i`:
  have hyAt_cont : Continuous yAt := by
    have hemb : Topology.IsEmbedding
        (ComplexPoints.map eY.hom eY.comm ∘ (Subtype.val : ZY_reg → ComplexPoints toSpecY)) :=
      (isClosedEmbedding_map_of_isClosedImmersion eY.hom eY.comm).isEmbedding.comp
        Topology.IsEmbedding.subtypeVal
    rw [hemb.continuous_iff]
    let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    let coordSec : Fin N → Γ(Z, V) := fun k ↦
      (Z.presheaf.map (homOfLE hV_le_UZ).op).hom
        ((eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i (MvPolynomial.X k)))
    have hmem_src : ∀ a : Metric.ball a₀ δ,
        ComplexPoints.map eY.hom eY.comm (yAt a).val ∈ (projSpaceOpenChart.{u} N i).source :=
      fun a ↦ hV_le_UZ (hzAt_memV a)
    have hchart_val : ∀ (a : Metric.ball a₀ δ) (k : Fin N),
        projSpaceOpenChart.{u} N i (ComplexPoints.map eY.hom eY.comm (yAt a).val) k =
          evS (coordSec k) a.val := fun a k ↦ by
      have hcomp : ComplexPoints.map eY.hom eY.comm (yAt a).val =
          ComplexPoints.map fP hfP_comm (zAt a) :=
        (ComplexPoints.map_comp (subvarietyIncl η) eY.hom rfl eY.comm (zAt a)).symm
      rw [hcomp]
      have hsrc : ComplexPoints.map fP hfP_comm (zAt a) ∈ projChartSet.{u} N i :=
        hV_le_UZ (hzAt_memV a)
      change projSpaceOpenChart.{u} N i (ComplexPoints.map fP hfP_comm (zAt a)) k = _
      rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hsrc]
      change (projPointChartRingHom (ComplexPoints.map fP hfP_comm (zAt a)) i hsrc
        (coordRatio.{u} N i (i.succAbove k))).down = _
      rw [← polyNToAwayEquiv_X N i k,
        complexPointEval_pullback_projChart (zAt a) N i fP hfP_comm (hV_le_UZ (hzAt_memV a)),
        ← complexPointEval_res (zAt a) hV_le_UZ (hzAt_memV a)]
      change (complexPointEval (zAt a) V (hzAt_memV a) (coordSec k)).down = _
      rw [complexPointEval_complexPointOfAlgHom]; rfl
    have hcont_coord : Continuous (fun a : Metric.ball a₀ δ ↦
        projSpaceOpenChart.{u} N i (ComplexPoints.map eY.hom eY.comm (yAt a).val)) := by
      refine continuous_pi fun k ↦ ?_
      have hfun : (fun a : Metric.ball a₀ δ ↦
          projSpaceOpenChart.{u} N i (ComplexPoints.map eY.hom eY.comm (yAt a).val) k) =
          fun a ↦ evS (coordSec k) a.val := funext fun a ↦ hchart_val a k
      rw [hfun]
      exact (hev_cd (coordSec k)).continuousOn.comp_continuous continuous_subtypeVal
        (fun a ↦ a.prop)
    have hcomp_symm : (ComplexPoints.map eY.hom eY.comm ∘ (Subtype.val : ZY_reg → _)) ∘ yAt =
        (projSpaceOpenChart.{u} N i).symm ∘
          (fun a : Metric.ball a₀ δ ↦
            projSpaceOpenChart.{u} N i (ComplexPoints.map eY.hom eY.comm (yAt a).val)) := by
      funext a
      exact ((projSpaceOpenChart.{u} N i).left_inv (hmem_src a)).symm
    rw [hcomp_symm]
    exact (projSpaceOpenChart.{u} N i).continuousOn_symm.comp_continuous hcont_coord
      (fun _ ↦ Set.mem_univ _)
  -- Pull `O` back along `yAt`: get an open neighborhood of `a₀` in `Metric.ball a₀ δ`!
  have hpreO_open : IsOpen (yAt ⁻¹' O) := hO_open.preimage hyAt_cont
  have ha₀_preO : (⟨a₀, Metric.mem_ball_self hδ⟩ : Metric.ball a₀ δ) ∈ yAt ⁻¹' O := by
    rw [Set.mem_preimage, hyAt_a₀]; exact hy₀O
  obtain ⟨U_ball, hU_ball_open, hU_ball_eq⟩ := isOpen_induced_iff.mp hpreO_open
  have ha₀_Uball : a₀ ∈ U_ball ∩ Metric.ball a₀ δ :=
    ⟨by have : (⟨a₀, Metric.mem_ball_self hδ⟩ : Metric.ball a₀ δ) ∈ Subtype.val ⁻¹' U_ball := by
          rw [hU_ball_eq]; exact ha₀_preO
        exact this, Metric.mem_ball_self hδ⟩
  -- `evS g` cannot vanish on all of `U_ball ∩ Metric.ball a₀ δ`, by germ injectivity!
  have hex_a : ∃ a ∈ U_ball ∩ Metric.ball a₀ δ, evS g a ≠ 0 := by
    by_contra hall; push Not at hall
    have hev0 : ∀ᶠ a in 𝓝 a₀, evS g a = 0 :=
      Filter.mem_of_superset ((hU_ball_open.inter Metric.isOpen_ball).mem_nhds ha₀_Uball) hall
    have hloc0 := hev_germ_inj g hev0
    have : (RingHom.ker φ₀.toRingHom).IsPrime := RingHom.ker_isPrime φ₀.toRingHom
    have hinj : Function.Injective
        (algebraMap Γ(Z, V) (Localization.AtPrime (RingHom.ker φ₀.toRingHom))) :=
      IsLocalization.injective _ (RingHom.ker φ₀.toRingHom).primeCompl_le_nonZeroDivisors
    exact hg_ne (hinj (hloc0.trans (map_zero _).symm))
  obtain ⟨a, ⟨haU, haB⟩, hga_ne⟩ := hex_a
  have hy_O : yAt ⟨a, haB⟩ ∈ O := by
    have : (⟨a, haB⟩ : Metric.ball a₀ δ) ∈ yAt ⁻¹' O := by rw [← hU_ball_eq]; exact haU
    exact this
  have hy_W : yAt ⟨a, haB⟩ ∈ U_W := by
    refine ⟨zAt ⟨a, haB⟩, rfl, (hg_le ?_).2⟩
    rw [mem_basicOpen_iff_complexPointEval_ne_zero (zAt ⟨a, haB⟩) (hzAt_memV ⟨a, haB⟩) g,
      complexPointEval_complexPointOfAlgHom]
    intro h0; exact hga_ne (congrArg ULift.down h0)
  exact ⟨yAt ⟨a, haB⟩, hy_O, hy_W⟩

/-- Helper: pulling back a closed `C^∞` form `α` on `X(ℂ)` representing `deRhamIso⁻¹ (1 ⊗ β)`
along `fHol` represents `deRhamIso⁻¹ (1 ⊗ cohomCast (f^* β))` on `Y(ℂ)`. -/
lemma smoothProjective_pullback_cinfDeRhamClass {Y X : Scheme.{u}} {d_Y d_X k₁ k₂ : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (hk : k₁ = k₂)
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k₁)
    (α : letI := smoothProjectiveChartedSpace d_X toSpecX
      letI := smoothProjectiveIsManifold d_X toSpecX
      CInfDifferentialForm d_X (ComplexPoints toSpecX) k₁)
    (hα_cl : letI := smoothProjectiveChartedSpace d_X toSpecX
      letI := smoothProjectiveIsManifold d_X toSpecX
      cinfExtDeriv d_X (ComplexPoints toSpecX) k₁ α = 0)
    (hα_eq : letI := smoothProjectiveChartedSpace d_X toSpecX
      letI := smoothProjectiveIsManifold d_X toSpecX
      cinfDeRhamClass α hα_cl =
        (smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) k₁).symm
          (complexificationMap _ β)) :
    letI := smoothProjectiveChartedSpace d_Y toSpecY
    letI := smoothProjectiveIsManifold d_Y toSpecY
    letI := smoothProjectiveChartedSpace d_X toSpecX
    letI := smoothProjectiveIsManifold d_X toSpecX
    let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) f hi
    let α_Y := CInfDifferentialForm.castDeg hk (holomorphic_cinfPullbackForm fHol k₁ α)
    have hαY_cl : cinfExtDeriv d_Y (ComplexPoints toSpecY) k₂ α_Y = 0 := by
      dsimp only [α_Y]
      rw [cinfExtDeriv_castDeg, holomorphic_cinfPullbackForm_extDeriv, hα_cl, map_zero, map_zero]
    cinfDeRhamClass α_Y hαY_cl =
      (smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) k₂).symm
        (complexificationMap _
          (cohomCast hk (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁ β))) := by
  subst hk
  let _ := smoothProjectiveChartedSpace d_Y toSpecY
  let _ := smoothProjectiveIsManifold d_Y toSpecY
  let _ := isManifold_real_infty d_Y (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace d_X toSpecX
  let _ := smoothProjectiveIsManifold d_X toSpecX
  let _ := isManifold_real_infty d_X (ComplexPoints toSpecX)
  let M_Y := ComplexPoints toSpecY
  let M_X := ComplexPoints toSpecX
  let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) f hi
  let fReal := holomorphic_toRealSmoothMap fHol
  have hcl_pb : cinfExtDeriv d_Y M_Y k₁ (holomorphic_cinfPullbackForm fHol k₁ α) = 0 := by
    rw [holomorphic_cinfPullbackForm_extDeriv, hα_cl, map_zero]
  apply (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d_Y) (toSpecC := toSpecY) k₁).1
  have hR : cinfDeRhamToSmoothSingular d_Y M_Y k₁
      ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) k₁).symm
        (complexificationMap _
          (cohomCast rfl (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁ β)))) =
      realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y k₁
        (complexificationMap _
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁ β)) := by
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
      LinearEquiv.symm_trans_apply, cohomCast]
    exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_Y M_Y k₁)
      (cinfDeRhamToSmoothSingular_bijective_of_goodCover k₁
        (exists_goodCover_smoothProjective (d := d_Y)
          (toSpecC := toSpecY)).choose_spec.choose_spec)).apply_symm_apply _
  have hX : cinfDeRhamToSmoothSingular d_X M_X k₁ (cinfDeRhamClass α hα_cl) =
      realSingularToSmoothSingular (Fin d_X → ℂ) M_X k₁ (complexificationMap _ β) := by
    rw [hα_eq]
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
      LinearEquiv.symm_trans_apply]
    exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_X M_X k₁)
      (cinfDeRhamToSmoothSingular_bijective_of_goodCover k₁
        (exists_goodCover_smoothProjective (d := d_X)
          (toSpecC := toSpecX)).choose_spec.choose_spec)).apply_symm_apply _
  have hL : cinfDeRhamToSmoothSingular d_Y M_Y k₁
      (cinfDeRhamClass (holomorphic_cinfPullbackForm fHol k₁ α) hcl_pb) =
      realSmoothSingularCohomologyPullback fReal k₁
        (cinfDeRhamToSmoothSingular d_X M_X k₁ (cinfDeRhamClass α hα_cl)) :=
    realCInfDeRhamToSmoothSingular_pullback fReal
      (cinfDeRhamEquivReal d_X M_X k₁ (cinfDeRhamClass α hα_cl))
  have hpb_sing : realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y k₁
      (complexificationMap _
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁ β)) =
      realSmoothSingularCohomologyPullback fReal k₁
        (realSingularToSmoothSingular (Fin d_X → ℂ) M_X k₁ (complexificationMap _ β)) := by
    have htmul : complexificationMap _
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁ β) =
        LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁)
          (complexificationMap _ β) := by
      change (1 : ℂ) ⊗ₜ[ℚ] _ =
        LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi k₁)
          ((1 : ℂ) ⊗ₜ[ℚ] β)
      rw [LinearMap.baseChange_tmul]
    rw [htmul]
    exact realSingularToSmoothSingular_pullback fReal (complexificationMap _ β)
  rw [hR, hpb_sing, ← hX]
  exact hL

/-- **Target Theorem 2 — Dimension-Drop Vanishing**:
Whenever `d_X - p_X < d_Y - p` and `d_Y - p ≤ d_X`, pushing `irreducibleCycleClass η_Y hη_Y`
forward along `f : Y ⟶ X` yields `0`! -/
theorem smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop
    {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdrop : d_X - p_X < d_Y - p) (hcod : d_Y - p ≤ d_X) :
    have hp : p ≤ d_Y :=
      (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * p ≤ 2 * d_Y)
        (by omega : 2 * (d_X - (d_Y - p)) ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * p = 2 * d_X - 2 * (d_X - (d_Y - p)))
        (irreducibleCycleClass (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y) = 0 := by
  let _ := smoothProjectiveChartedSpace d_Y toSpecY
  let _ := smoothProjectiveIsManifold d_Y toSpecY
  let _ := isManifold_real_infty d_Y (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace d_X toSpecX
  let _ := smoothProjectiveIsManifold d_X toSpecX
  let _ := isManifold_real_infty d_X (ComplexPoints toSpecX)
  have hp : p ≤ d_Y :=
    (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
  have hpX : p_X ≤ d_X :=
    (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX) (f.base η_Y) hη_X).1
  let m_Y := d_Y - p
  let m_X := d_X - p_X
  let q_X := d_X - m_Y
  let _ := subvarietySmoothChartedSpace d_Y p toSpecY η_Y hη_Y
  let _ := subvarietySmoothIsManifold d_Y p toSpecY η_Y hη_Y
  let _ := isManifold_real_infty m_Y (subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y)
  let M_Y := ComplexPoints toSpecY
  let M_X := ComplexPoints toSpecX
  let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y
  let ZX_reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) (f.base η_Y)
  have : IsProper f := isProper_of_hom_specC f hi
  let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) f hi
  let fReal := holomorphic_toRealSmoothMap fHol
  let ιG := subvarietySmoothGlobalInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y
  -- Verify `f_* cl_p([Z_Y]) = 0` via nondegeneracy of rational Poincaré pairing on `X`:
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d_X) (toSpecC := toSpecX)
    (by omega : 2 * q_X ≤ 2 * d_X)
  apply LinearMap.ext; intro β
  rw [map_zero, LinearMap.zero_apply]
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_zero,
    smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hi
      (by omega : 2 * p ≤ 2 * d_Y) (by omega : 2 * q_X ≤ 2 * d_X)
      (by omega : 2 * d_Y - 2 * p = 2 * d_X - 2 * q_X),
    smoothProjective_rationalPoincarePairing_cast (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * p ≤ 2 * d_Y)]
  -- Lift `1 ⊗ β` on `X` to a closed global `C^∞` form `α`, and pull back to `Y`:
  obtain ⟨⟨α, hα_cl⟩, hα_mk⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * d_X - 2 * q_X)).symm
      (complexificationMap _ β))
  have hα_eq : cinfDeRhamClass α hα_cl =
      (smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * d_X - 2 * q_X)).symm
        (complexificationMap _ β) := hα_mk
  have hpb_class := smoothProjective_pullback_cinfDeRhamClass (d_Y := d_Y) (d_X := d_X) f hi
    (by omega : 2 * d_X - 2 * q_X = 2 * d_Y - 2 * p) β α hα_cl hα_eq
  let α_Y := CInfDifferentialForm.castDeg (by omega : 2 * d_X - 2 * q_X = 2 * d_Y - 2 * p)
    (holomorphic_cinfPullbackForm fHol (2 * d_X - 2 * q_X) α)
  have hαY_cl : cinfExtDeriv d_Y M_Y (2 * d_Y - 2 * p) α_Y = 0 := by
    dsimp only [α_Y]
    rw [cinfExtDeriv_castDeg, holomorphic_cinfPullbackForm_extDeriv, hα_cl, map_zero, map_zero]
  rw [← hpb_class, irreducibleCycleClass_pairing_eq_integral (d := d_Y) (p := p)
    (toSpecC := toSpecY) η_Y hη_Y α_Y hαY_cl]
  -- Prove the pulled-back top form `γ` on `ZY_reg` is IDENTICALLY ZERO!
  let γ : RealCInfForm (Fin m_Y → ℂ) ZY_reg (2 * m_Y) :=
    subvarietySmoothPullbackForm η_Y hη_Y (2 * m_Y)
      (realCInfCastDeg (by omega : 2 * d_Y - 2 * p = 2 * m_Y)
        (cinfFormEquivReal d_Y M_Y (2 * d_Y - 2 * p) α_Y))
  have hγ_zero : γ = 0 := by
    -- Dense Zariski-open `U_reg := f_Z⁻¹(Z_X,reg) ⊆ Z_Y`!
    let f_Z := subvarietyMap f η_Y
    let W_reg : (subvarietyScheme η_Y).Opens :=
      f_Z ⁻¹ᵁ subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)
    have hW_ne : (W_reg : Set (subvarietyScheme η_Y)).Nonempty :=
      ⟨genericPoint (subvarietyScheme η_Y), by
        change f_Z.base (genericPoint (subvarietyScheme η_Y)) ∈
          subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)
        rw [subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y]
        exact genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)⟩
    have hU_dense := (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d_Y) (p := p)
      (toSpecY := toSpecY) η_Y hη_Y W_reg hW_ne).2
    -- Pointwise vanishing on `U_W`: at every `y ∈ U_W`, `f(y) ∈ ZX_reg`, so `d(f ∘ ι_Y)` factors
    -- through `ℂ^{m_X}` of real dimension `2 m_X < 2 m_Y`!
    have hvanish_U : ∀ (c : OpenPartialHomeomorph ZY_reg (Fin m_Y → ℂ))
        (hc : c ∈ atlas (Fin m_Y → ℂ) ZY_reg) (y : ZY_reg) (hyc : y ∈ c.source),
        (∃ z : ComplexPoints (subvarietyToSpecC toSpecY η_Y),
          ComplexPoints.map (subvarietyIncl η_Y) rfl z = y.val ∧ z.toSchemePoint ∈ W_reg) →
        γ.inChart c hc (c y) = 0 := by
      intro c hc y hyc ⟨z, hz_eq, hzW⟩
      have hfy_reg : fHol.toFun y.val ∈ ZX_reg := by
        refine ⟨?_, ?_⟩
        · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage]
          change (ComplexPoints.map f hi y.val).toSchemePoint ∈ closure ({f.base η_Y} : Set X)
          rw [ComplexPoints.toSchemePoint_map, ← image_closure_singleton_of_isProper f η_Y]
          refine ⟨y.val.toSchemePoint, ?_, rfl⟩
          have := y.prop.1; rwa [subvarietyComplexPoints_eq_preimage] at this
        · rintro ⟨wX, hwX_not, hwX_eq⟩
          have heq : wX = f_Z.base z.toSchemePoint := by
            apply (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective
            rw [hwX_eq]
            change (ComplexPoints.map f hi y.val).toSchemePoint =
              (f_Z ≫ subvarietyIncl (f.base η_Y)).base z.toSchemePoint
            rw [subvarietyMap_fac, ← hz_eq]; rfl
          exact hwX_not (heq ▸ hzW)
      obtain ⟨Φ_X⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d_X) (p := p_X)
        (toSpecC := toSpecX) (f.base η_Y) hη_X (fHol.toFun y.val) hfy_reg
      let eX := Φ_X.toOpenPartialHomeomorph
      let chX := chartAt (Fin d_X → ℂ) (fHol.toFun y.val)
      have hchX : chX ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
      let chY := chartAt (Fin d_Y → ℂ) y.val
      have hchY : chY ∈ atlas (Fin d_Y → ℂ) M_Y := chart_mem_atlas _ _
      -- Compute `γ.inChart c hc (c y)` via `realCInfPullbackForm`:
      have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (η_f : CInfDifferentialForm d_Y M_Y a)
          (e : OpenPartialHomeomorph M_Y (Fin d_Y → ℂ)) (he : e ∈ atlas (Fin d_Y → ℂ) M_Y)
          (u : Fin d_Y → ℂ),
          (cinfFormEquivReal d_Y M_Y b (CInfDifferentialForm.castDeg hab η_f)).inChart e he u =
            altDomCast hab (η_f.inChart e he u) := by
        rintro a _ rfl η_f e he u; ext v; rfl
      have hcastR_eq : ∀ {a b : ℕ} (hab : a = b) (η_f : RealCInfForm (Fin d_Y → ℂ) M_Y a)
          (e : OpenPartialHomeomorph M_Y (Fin d_Y → ℂ)) (he : e ∈ atlas (Fin d_Y → ℂ) M_Y)
          (u : Fin d_Y → ℂ),
          (realCInfCastDeg hab η_f).inChart e he u =
            altDomCast hab (η_f.inChart e he u) := by
        rintro a _ rfl η_f e he u; ext v; rfl
      dsimp only [γ, subvarietySmoothPullbackForm]
      rw [realCInfPullbackForm_inChart_of_mem ιG _ hc hchY (c.map_source hyc)
        (by rw [c.left_inv hyc]; exact mem_chart_source _ _),
        c.left_inv hyc, hcastR_eq, hcast_eq]
      change (altDomCast _ (altDomCast _
          ((holomorphic_cinfPullbackForm fHol (2 * d_X - 2 * q_X) α).inChart
            chY hchY (chY y.val)))).compContinuousLinearMap _ = 0
      rw [show (holomorphic_cinfPullbackForm fHol (2 * d_X - 2 * q_X) α).inChart chY hchY
          (chY y.val) =
        (α.inChart chX hchX (chX (fHol.toFun y.val))).compContinuousLinearMap
          (fderiv ℝ (chX ∘ fReal.toFun ∘ chY.symm) (chY y.val)) from by
        have h1 := realCInfPullbackForm_inChart_of_mem fReal
          (cinfFormEquivReal d_X M_X (2 * d_X - 2 * q_X) α) hchY hchX
          (chY.map_source (mem_chart_source _ _))
          (by rw [chY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _)
        rwa [chY.left_inv (mem_chart_source _ _)] at h1]
      -- Combine the chain rule `fderiv ℝ (chX ∘ f ∘ ιG ∘ c.symm) (c y)`!
      let w := c y
      have hd1 : DifferentiableAt ℝ (chY ∘ ιG.toFun ∘ c.symm) w :=
        ((ιG.contDiffOn_inCharts hc hchY).contDiffAt
          ((c.isOpen_inter_preimage_symm (chY.open_source.preimage ιG.continuous)).mem_nhds
            ⟨c.map_source hyc, by
              change ιG.toFun (c.symm (c y)) ∈ chY.source
              rw [c.left_inv hyc]; exact mem_chart_source _ _⟩)).differentiableAt
          (by simp)
      have hd2 : DifferentiableAt ℝ (chX ∘ fReal.toFun ∘ chY.symm) (chY y.val) :=
        ((fReal.contDiffOn_inCharts hchY hchX).contDiffAt
          ((chY.isOpen_inter_preimage_symm (chX.open_source.preimage fReal.continuous)).mem_nhds
            ⟨chY.map_source (mem_chart_source _ _), by
              change fReal.toFun (chY.symm (chY y.val)) ∈ chX.source
              rw [chY.left_inv (mem_chart_source _ _)]
              exact mem_chart_source _ _⟩)).differentiableAt
          (by simp)
      have hpt_mid : (chY ∘ ιG.toFun ∘ c.symm) w = chY y.val := by
        change chY (c.symm (c y)).val = chY y.val; rw [c.left_inv hyc]
      -- Near `w`, `chX ∘ f ∘ ιG ∘ c.symm` factors through `Fin m_X → ℂ` via `Φ_X`!
      let g₁ : (Fin m_Y → ℂ) → (Fin m_X → ℂ) := fun t ↦ (eX (fHol.toFun (c.symm t).val)).1
      let g₂ : (Fin m_X → ℂ) → (Fin d_X → ℂ) := fun u ↦ chX (eX.symm (u, (0 : Fin p_X → ℂ)))
      have hev_comp : (chX ∘ fReal.toFun ∘ chY.symm) ∘ (chY ∘ ιG.toFun ∘ c.symm) =ᶠ[𝓝 w]
          g₂ ∘ g₁ := by
        have ho1 := c.isOpen_inter_preimage_symm (chY.open_source.preimage ιG.continuous)
        have ho2 := c.isOpen_inter_preimage_symm
          (eX.open_source.preimage (fHol.contMDiff.continuous.comp continuous_subtypeVal))
        filter_upwards [(ho1.inter ho2).mem_nhds
          ⟨⟨c.map_source hyc, by
              change ιG.toFun (c.symm (c y)) ∈ chY.source
              rw [c.left_inv hyc]; exact mem_chart_source _ _⟩,
           ⟨c.map_source hyc, by
              change fHol.toFun (c.symm (c y)).val ∈ eX.source
              rw [c.left_inv hyc]; exact Φ_X.mem_source⟩⟩] with t ht
        have hty : (c.symm t).val ∈ chY.source := ht.1.2
        have htx : fHol.toFun (c.symm t).val ∈ eX.source := ht.2.2
        have htx_Z : fHol.toFun (c.symm t).val ∈ subvarietyComplexPoints toSpecX (f.base η_Y) := by
          rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage]
          change (ComplexPoints.map f hi (c.symm t).val).toSchemePoint ∈ closure {f.base η_Y}
          rw [ComplexPoints.toSchemePoint_map, ← image_closure_singleton_of_isProper f η_Y]
          refine ⟨(c.symm t).val.toSchemePoint, ?_, rfl⟩
          have := (c.symm t).prop.1; rwa [subvarietyComplexPoints_eq_preimage] at this
        have hsnd : (eX (fHol.toFun (c.symm t).val)).2 = 0 :=
          (Φ_X.mem_subvariety_iff _ htx).mp htx_Z
        have hpair : ((eX (fHol.toFun (c.symm t).val)).1, (0 : Fin p_X → ℂ)) =
            eX (fHol.toFun (c.symm t).val) := Prod.ext rfl hsnd.symm
        change chX (fReal.toFun (chY.symm (chY (c.symm t).val))) =
          chX (eX.symm ((eX (fHol.toFun (c.symm t).val)).1, 0))
        rw [chY.left_inv hty, hpair, eX.left_inv htx]; rfl
      have hg₁_diff : DifferentiableAt ℝ g₁ w := by
        have hmd_eX : ContMDiffAt (𝓘(ℂ, Fin d_X → ℂ))
            (𝓘(ℂ, (Fin m_X → ℂ) × (Fin p_X → ℂ))) ω eX (fHol.toFun y.val) :=
          Φ_X.contMDiffOn_toFun.contMDiffAt (eX.open_source.mem_nhds Φ_X.mem_source)
        have hcd_eX : ContDiffAt ℂ ω (eX ∘ chX.symm) (chX (fHol.toFun y.val)) := by
          have h1 := (contMDiffAt_iff.mp hmd_eX).2
          simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, chartAt_self_eq, Set.range_id,
            contDiffWithinAt_univ] at h1
          exact h1
        have hcd_eX_R : DifferentiableAt ℝ (eX ∘ chX.symm) (chX (fHol.toFun y.val)) :=
          ((hcd_eX.restrict_scalars ℝ).differentiableAt (by simp))
        have htot : DifferentiableAt ℝ
            ((Prod.fst ∘ (eX ∘ chX.symm)) ∘ (chX ∘ fReal.toFun ∘ chY.symm) ∘
              (chY ∘ ιG.toFun ∘ c.symm)) w := by
          have hpt2 : ((chX ∘ fReal.toFun ∘ chY.symm) ∘ (chY ∘ ιG.toFun ∘ c.symm)) w =
              chX (fHol.toFun y.val) := by
            change chX (fReal.toFun (chY.symm (chY (c.symm (c y)).val))) = _
            rw [c.left_inv hyc, chY.left_inv (mem_chart_source _ _)]; rfl
          rw [← hpt_mid] at hd2
          have hd12 := hd2.comp w hd1
          rw [← hpt2] at hcd_eX_R
          exact (differentiableAt_fst.comp _ hcd_eX_R).comp w hd12
        have hev1 : g₁ =ᶠ[𝓝 w]
            (Prod.fst ∘ (eX ∘ chX.symm)) ∘ (chX ∘ fReal.toFun ∘ chY.symm) ∘
              (chY ∘ ιG.toFun ∘ c.symm) := by
          have ho1 := c.isOpen_inter_preimage_symm (chY.open_source.preimage ιG.continuous)
          have ho2 := c.isOpen_inter_preimage_symm
            (chX.open_source.preimage (fHol.contMDiff.continuous.comp continuous_subtypeVal))
          filter_upwards [(ho1.inter ho2).mem_nhds
            ⟨⟨c.map_source hyc, by
                change ιG.toFun (c.symm (c y)) ∈ chY.source
                rw [c.left_inv hyc]; exact mem_chart_source _ _⟩,
             ⟨c.map_source hyc, by
                change fHol.toFun (c.symm (c y)).val ∈ chX.source
                rw [c.left_inv hyc]; exact mem_chart_source _ _⟩⟩] with t ht
          have hty : (c.symm t).val ∈ chY.source := ht.1.2
          have htx : fHol.toFun (c.symm t).val ∈ chX.source := ht.2.2
          change (eX (fHol.toFun (c.symm t).val)).1 =
            (eX (chX.symm (chX (fReal.toFun (chY.symm (chY (c.symm t).val)))))).1
          rw [chY.left_inv hty]; change _ = (eX (chX.symm (chX (fHol.toFun (c.symm t).val)))).1
          rw [chX.left_inv htx]
        exact htot.congr_of_eventuallyEq hev1
      have hg₂_diff : DifferentiableAt ℝ g₂ (g₁ w) := by
        have hg1w : g₁ w = 0 := by
          change (eX (fHol.toFun (c.symm (c y)).val)).1 = 0
          rw [c.left_inv hyc, Φ_X.map_base]
        have h0_tgt : ((0 : Fin m_X → ℂ), (0 : Fin p_X → ℂ)) ∈ eX.target := by
          rw [Φ_X.target_eq]; exact ⟨Metric.mem_ball_self Φ_X.hr₁, Metric.mem_ball_self Φ_X.hr₂⟩
        have hsym0 : eX.symm ((0 : Fin m_X → ℂ), (0 : Fin p_X → ℂ)) = fHol.toFun y.val := by
          rw [← Φ_X.map_base, eX.left_inv Φ_X.mem_source]
        have hmd_inv : ContMDiffAt (𝓘(ℂ, (Fin m_X → ℂ) × (Fin p_X → ℂ))) (𝓘(ℂ, Fin d_X → ℂ)) ω
            eX.symm ((0 : Fin m_X → ℂ), (0 : Fin p_X → ℂ)) :=
          Φ_X.contMDiffOn_invFun.contMDiffAt (eX.open_target.mem_nhds h0_tgt)
        have hcd_inv : ContDiffAt ℂ ω (chX ∘ eX.symm) ((0 : Fin m_X → ℂ), (0 : Fin p_X → ℂ)) := by
          have h1 := (contMDiffAt_iff.mp hmd_inv).2
          rw [hsym0] at h1
          simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, chartAt_self_eq, Set.range_id,
            contDiffWithinAt_univ] at h1
          exact h1
        rw [hg1w]
        change DifferentiableAt ℝ
          ((chX ∘ eX.symm) ∘ fun u : Fin m_X → ℂ ↦ (u, (0 : Fin p_X → ℂ))) 0
        exact ((hcd_inv.restrict_scalars ℝ).differentiableAt (by simp)).comp (0 : Fin m_X → ℂ)
          (differentiableAt_id.prodMk (differentiableAt_const (0 : Fin p_X → ℂ)))
      have hfd_fac :
          (fderiv ℝ (chX ∘ fReal.toFun ∘ chY.symm) (chY y.val)).comp
            (fderiv ℝ (chY ∘ ιG.toFun ∘ c.symm) w) =
          (fderiv ℝ g₂ (g₁ w)).comp (fderiv ℝ g₁ w) := by
        rw [← hpt_mid, ← fderiv_comp w (hpt_mid.symm ▸ hd2) hd1, hev_comp.fderiv_eq,
          fderiv_comp w hg₂_diff hg₁_diff]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCast_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      let L₁ : (Fin m_Y → ℂ) →L[ℝ] (Fin m_X → ℂ) := fderiv ℝ g₁ w
      let L₂ : (Fin m_X → ℂ) →L[ℝ] (Fin d_X → ℂ) := fderiv ℝ g₂ (g₁ w)
      have harg : (fun j : Fin (2 * d_X - 2 * q_X) ↦
          fderiv ℝ (chX ∘ fReal.toFun ∘ chY.symm) (chY y.val)
            (fderiv ℝ (chY ∘ ιG.toFun ∘ c.symm) w (v (finCongr (by omega) j)))) =
          fun j ↦ L₂ (L₁ (v (finCongr (by omega) j))) := by
        funext j
        exact congrArg (fun L : (Fin m_Y → ℂ) →L[ℝ] (Fin d_X → ℂ) ↦
          L (v (finCongr (by omega) j))) hfd_fac
      change (α.inChart chX hchX (chX (fHol.toFun y.val)))
        (fun j ↦ fderiv ℝ (chX ∘ fReal.toFun ∘ chY.symm) (chY y.val)
          (fderiv ℝ (chY ∘ ιG.toFun ∘ c.symm) w (v (finCongr (by omega) j)))) = 0
      rw [harg]
      let altX : (Fin m_X → ℂ) [⋀^Fin (2 * d_X - 2 * q_X)]→ₗ[ℝ] ℂ :=
        ((α.inChart chX hchX (chX (fHol.toFun y.val))).compContinuousLinearMap L₂).toAlternatingMap
      change altX (fun j ↦ L₁ (v (finCongr (by omega) j))) = 0
      refine altX.map_linearDependent _ fun hli ↦ ?_
      have hcard := hli.fintype_card_le_finrank
      have hfr : Module.finrank ℝ (Fin m_X → ℂ) = 2 * m_X := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Complex.finrank_real_complex, smul_eq_mul, mul_comm]
      rw [Fintype.card_fin, hfr] at hcard
      omega
    -- Extend pointwise vanishing from dense `U_W` to all of `ZY_reg` by continuity!
    apply RealCInfForm.ext; intro c hc w
    by_cases hw : w ∈ c.target
    · let U_W : Set ZY_reg := {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecY η_Y),
        ComplexPoints.map (subvarietyIncl η_Y) rfl z = y.val ∧ z.toSchemePoint ∈ W_reg}
      have hdens : w ∈ closure (c '' (c.source ∩ U_W)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let O_w : Set ZY_reg := c.source ∩ c ⁻¹' Metric.ball w ε
        have hOw_open : IsOpen O_w := c.isOpen_inter_preimage Metric.isOpen_ball
        have hOw_ne : O_w.Nonempty := ⟨c.symm w, c.map_target hw, by
          rw [Set.mem_preimage, c.right_inv hw]; exact Metric.mem_ball_self hε⟩
        obtain ⟨y, hyO, hyU⟩ := (dense_iff_inter_open.mp hU_dense) O_w hOw_open hOw_ne
        refine ⟨c y, ⟨y, ⟨hyO.1, hyU⟩, rfl⟩, ?_⟩
        rw [dist_comm]; exact hyO.2
      have hcont_at : ContinuousAt (γ.inChart c hc) w :=
        (γ.contDiffOn c hc).continuousOn.continuousAt (c.open_target.mem_nhds hw)
      change γ.inChart c hc w = 0
      by_contra hne
      have hnhds : (γ.inChart c hc) ⁻¹' ({0}ᶜ) ∈ 𝓝 w :=
        hcont_at.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne)
      obtain ⟨_, ht_nz, y, ⟨hyc, hyU⟩, rfl⟩ := mem_closure_iff_nhds.mp hdens _ hnhds
      exact ht_nz (hvanish_U c hc y hyc hyU)
    · exact γ.zero_outside c hc w hw
  change subvarietySmoothIntegral η_Y hη_Y γ = 0
  rw [hγ_zero]
  change ∑' j, ∫ w in ((canonicalSubvarietyChartPartition d_Y p toSpecY η_Y hη_Y).chart j).target,
    ((canonicalSubvarietyChartPartition d_Y p toSpecY η_Y hη_Y).pou j _ : ℂ) * (0 : ℂ) = 0
  simp

end DimensionDropVanishing

-- === SECTION 4: Finite Etale Degree Formula in Equal Dimension and Cycle Pushforward ===

section GenericallyFiniteDegreeFormula

/-- Helper: clear denominators of any polynomial `qF ∈ K[T]` over an integral domain `A` with
fraction field `K` using a single nonzero denominator `d ∈ A`. -/
private lemma pm_clear_poly_denom {A K : Type u} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (qF : Polynomial K) :
    ∃ (d : A) (qA : Polynomial A), d ≠ 0 ∧
      qA.map (algebraMap A K) = Polynomial.C (algebraMap A K d) * qF := by
  classical
  have hcoeff : ∀ k : ℕ, ∃ a d : A, d ≠ 0 ∧ algebraMap A K d * qF.coeff k = algebraMap A K a := by
    intro k
    obtain ⟨a, d, hd, hEq⟩ := IsFractionRing.div_surjective (A := A) (qF.coeff k)
    refine ⟨a, d, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [← hEq, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)]
  choose a_of d_of hd_ne h_eq using hcoeff
  let d : A := ∏ k ∈ qF.support, d_of k
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd_ne k
  have hterm : ∀ k ∈ qF.support,
      ∃ c : A, algebraMap A K c = algebraMap A K d * qF.coeff k := fun k hk ↦ by
    let rest : A := ∏ j ∈ qF.support.erase k, d_of j
    have hd_split : d = rest * d_of k := (Finset.prod_erase_mul qF.support d_of hk).symm
    refine ⟨rest * a_of k, ?_⟩
    rw [map_mul, hd_split, map_mul, mul_assoc, h_eq k]
  let coeffA : ℕ → A := fun k ↦ if hk : k ∈ qF.support then (hterm k hk).choose else 0
  let qA : Polynomial A := ∑ k ∈ qF.support, Polynomial.monomial k (coeffA k)
  refine ⟨d, qA, hd, ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  change (qA.map (algebraMap A K)).coeff n = (Polynomial.C (algebraMap A K d) * qF).coeff n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [qA]
  have hsum_c : (∑ k ∈ qF.support, Polynomial.monomial k (coeffA k)).coeff n =
      ∑ k ∈ qF.support, (Polynomial.monomial k (coeffA k)).coeff n :=
    map_sum (Polynomial.lcoeff A n) _ qF.support
  have hmono : ∀ k : ℕ, (Polynomial.monomial k (coeffA k)).coeff n =
      if k = n then coeffA k else 0 := fun k ↦ by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [hsum_c, map_sum]
  by_cases hn : n ∈ qF.support
  · rw [Finset.sum_eq_single n]
    · rw [hmono n]
      simp only [↓reduceIte, coeffA, hn, ↓reduceDIte]
      exact (hterm n hn).choose_spec
    · intro k _ hkn
      rw [hmono k]; simp [hkn]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      rw [hmono k]; simp [hkn]]
    have h0 : qF.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, mul_zero]

/-- Pure-algebra core of Helper 4A (Stage 1): given an injective `ULift ℂ`-algebra map
`φ₀ : A₀ →ₐ[ULift ℂ] B₀` between integral domains with `B₀` of finite type over `ULift ℂ` and
`FiniteDimensional K L` for fraction fields `K, L`, produces a primitive generator `θ₀ ∈ B₀`,
a monic separable minimal polynomial `P_K` of degree `Module.finrank K L`, its Bézout witnesses
`u_K, v_K`, and a single nonzero denominator `h_alg ∈ A₀` clearing all denominators! -/
private lemma pm_exists_etale_algebra_data {A₀ B₀ K L : Type u}
    [CommRing A₀] [IsDomain A₀] [Algebra (ULift.{u} ℂ) A₀]
    [CommRing B₀] [IsDomain B₀] [Algebra (ULift.{u} ℂ) B₀]
    [Field K] [Algebra A₀ K] [IsFractionRing A₀ K]
    [Field L] [Algebra B₀ L] [IsFractionRing B₀ L]
    [Algebra K L]
    (φ₀ : A₀ →ₐ[ULift.{u} ℂ] B₀)
    (hKL_comm : ∀ a : A₀, algebraMap K L (algebraMap A₀ K a) = algebraMap B₀ L (φ₀ a))
    (hft_B₀ : Algebra.FiniteType (ULift.{u} ℂ) B₀)
    (hfd_KL : FiniteDimensional K L) :
    ∃ (h_alg : A₀) (_ : h_alg ≠ 0) (θ₀ : B₀) (P_K u_K v_K : Polynomial K)
      (d_P d_u d_v : A₀) (P₀ u₀ v₀ : Polynomial A₀) (Sgen : Finset B₀)
      (d_g : B₀ → A₀) (Q_g : B₀ → Polynomial A₀),
      P_K = minpoly K (algebraMap B₀ L θ₀) ∧
      P_K.Monic ∧
      P_K.natDegree = Module.finrank K L ∧
      u_K * P_K + v_K * P_K.derivative = 1 ∧
      d_P ∣ h_alg ∧ d_u ∣ h_alg ∧ d_v ∣ h_alg ∧
      P₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_P) * P_K ∧
      u₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_u) * u_K ∧
      v₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_v) * v_K ∧
      Algebra.adjoin (ULift.{u} ℂ) (Sgen : Set B₀) = ⊤ ∧
      (∀ g ∈ Sgen, d_g g ∣ h_alg) ∧
      (∀ g : B₀, φ₀ (d_g g) * g = (Q_g g).eval₂ φ₀.toRingHom θ₀) := by
  classical
  have hcomp_KL : (algebraMap B₀ L).comp φ₀.toRingHom =
      (algebraMap K L).comp (algebraMap A₀ K) :=
    RingHom.ext fun a ↦ (hKL_comm a).symm
  have hK_cz : CharZero K := ⟨fun m n h ↦ by
    have hinj : Function.Injective ((algebraMap A₀ K).comp (algebraMap (ULift.{u} ℂ) A₀)) :=
      (IsFractionRing.injective A₀ K).comp (algebraMap (ULift.{u} ℂ) A₀).injective
    have h1 : ((algebraMap A₀ K).comp (algebraMap (ULift.{u} ℂ) A₀)) (m : ULift.{u} ℂ) =
        ((algebraMap A₀ K).comp (algebraMap (ULift.{u} ℂ) A₀)) (n : ULift.{u} ℂ) := by
      simpa only [map_natCast] using h
    exact Nat.cast_injective (congrArg ULift.down (hinj h1))⟩
  have hsep_KL : Algebra.IsSeparable K L := inferInstance
  obtain ⟨θ_L, hθL_top⟩ := Field.exists_primitive_element K L
  obtain ⟨b_θ, c_θ, hc_θ_mem, hθL_div⟩ := IsFractionRing.div_surjective (A := B₀) θ_L
  have hc_θL_ne : algebraMap B₀ L c_θ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc_θ_mem
  have hc_int : IsIntegral K (algebraMap B₀ L c_θ) := Algebra.IsIntegral.isIntegral _
  let mc : Polynomial K := minpoly K (algebraMap B₀ L c_θ)
  have hmc0 : mc.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hc_int hc_θL_ne
  obtain ⟨d_c, q_c, hd_c_ne, hqc_map⟩ := pm_clear_poly_denom (A := A₀) (K := K) mc
  have hqc_coeff0 : q_c.coeff 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r : Polynomial K ↦ r.coeff 0) hqc_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, h0, map_zero] at h1
    have hdK : algebraMap A₀ K d_c ≠ 0 := fun hd0 ↦ hd_c_ne
      (IsFractionRing.injective A₀ K (hd0.trans (map_zero _).symm))
    exact mul_ne_zero hdK hmc0 h1.symm
  have hqc_ev : q_c.eval₂ φ₀.toRingHom c_θ = 0 := by
    apply IsFractionRing.injective B₀ L
    rw [map_zero]
    have h1 : algebraMap B₀ L (q_c.eval₂ φ₀.toRingHom c_θ) =
        Polynomial.aeval (algebraMap B₀ L c_θ) (q_c.map (algebraMap A₀ K)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp_KL]
    rw [h1, hqc_map, map_mul, minpoly.aeval, mul_zero]
  have hqc_split : Polynomial.X * q_c.divX + Polynomial.C (q_c.coeff 0) = q_c := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    change (Polynomial.X * q_c.divX + Polynomial.C (q_c.coeff 0)).coeff n = q_c.coeff n
    cases n with
    | zero => simp
    | succ k => simp
  let a_c : A₀ := q_c.coeff 0
  let r_c : B₀ := -(q_c.divX.eval₂ φ₀.toRingHom c_θ)
  have hrc_mul : r_c * c_θ = φ₀ a_c := by
    have h1 := congrArg (Polynomial.eval₂ φ₀.toRingHom c_θ) hqc_split
    rw [hqc_ev, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h1
    dsimp only [r_c, a_c]
    linear_combination -h1
  let θ₀ : B₀ := r_c * b_θ
  have hθ₀_eq : algebraMap B₀ L θ₀ = algebraMap A₀ K a_c • θ_L := by
    apply mul_right_cancel₀ hc_θL_ne
    rw [Algebra.smul_def, mul_assoc, ← hθL_div, div_mul_cancel₀ _ hc_θL_ne, hKL_comm,
      ← map_mul, ← map_mul]
    congr 1; dsimp only [θ₀]; rw [mul_right_comm, hrc_mul]
  have ha_cK_ne : algebraMap A₀ K a_c ≠ 0 := fun h0 ↦ hqc_coeff0
    (IsFractionRing.injective A₀ K (h0.trans (map_zero _).symm))
  have hθ₀_top : IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hθL_top, IntermediateField.adjoin_le_iff]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hmem : algebraMap B₀ L θ₀ ∈ IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L) :=
      IntermediateField.subset_adjoin K _ rfl
    have hinv : (algebraMap A₀ K a_c)⁻¹ • algebraMap B₀ L θ₀ = θ_L := by
      rw [hθ₀_eq, smul_smul, inv_mul_cancel₀ ha_cK_ne, one_smul]
    rw [← hinv]
    exact (IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L)).toSubalgebra.smul_mem
      hmem (algebraMap A₀ K a_c)⁻¹
  have hθ₀_int : IsIntegral K (algebraMap B₀ L θ₀) := Algebra.IsIntegral.isIntegral _
  let P_K : Polynomial K := minpoly K (algebraMap B₀ L θ₀)
  have hPK_monic : P_K.Monic := minpoly.monic hθ₀_int
  have hPK_deg : P_K.natDegree = Module.finrank K L := by
    have hfr := IntermediateField.adjoin.finrank hθ₀_int
    have htop_eq : Module.finrank K (IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L)) =
        Module.finrank K L :=
      LinearEquiv.finrank_eq ((IntermediateField.equivOfEq hθ₀_top).trans
        IntermediateField.topEquiv).toLinearEquiv
    change (minpoly K (algebraMap B₀ L θ₀)).natDegree = Module.finrank K L
    exact hfr.symm.trans htop_eq
  obtain ⟨u_K, v_K, hcop_K⟩ := (minpoly.irreducible hθ₀_int).separable
  obtain ⟨d_P, P₀, hd_P_ne, hP₀_map⟩ := pm_clear_poly_denom (A := A₀) (K := K) P_K
  obtain ⟨d_u, u₀, hd_u_ne, hu₀_map⟩ := pm_clear_poly_denom (A := A₀) (K := K) u_K
  obtain ⟨d_v, v₀, hd_v_ne, hv₀_map⟩ := pm_clear_poly_denom (A := A₀) (K := K) v_K
  obtain ⟨Sgen, hSgen⟩ := hft_B₀.out
  have hgen_repr : ∀ g : B₀, ∃ (d_g : A₀) (Q_g : Polynomial A₀),
      d_g ≠ 0 ∧ φ₀ d_g * g = Q_g.eval₂ φ₀.toRingHom θ₀ := fun g ↦ by
    have hmem : algebraMap B₀ L g ∈
        (IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L)).toSubalgebra := by
      change algebraMap B₀ L g ∈ (IntermediateField.adjoin K ({algebraMap B₀ L θ₀} : Set L) : Set L)
      rw [hθ₀_top]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ₀_int.isAlgebraic] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨qK, hqK⟩ := hmem
    obtain ⟨d_g, Q_g, hd_g_ne, hQg_map⟩ := pm_clear_poly_denom (A := A₀) (K := K) qK
    refine ⟨d_g, Q_g, hd_g_ne, ?_⟩
    apply IsFractionRing.injective B₀ L
    have h1 : algebraMap B₀ L (Q_g.eval₂ φ₀.toRingHom θ₀) =
        Polynomial.aeval (algebraMap B₀ L θ₀) (Q_g.map (algebraMap A₀ K)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp_KL]
    rw [map_mul, h1, hQg_map, map_mul, Polynomial.aeval_C, hKL_comm]
    congr 1
    exact hqK.symm
  choose d_g Q_g hd_g_ne hQg_eq using hgen_repr
  let d_all : A₀ := ∏ g ∈ Sgen, d_g g
  have hd_all_ne : d_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd_g_ne g
  let h_alg : A₀ := d_P * d_u * d_v * d_all
  have hh_alg_ne : h_alg ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd_P_ne hd_u_ne) hd_v_ne) hd_all_ne
  exact ⟨h_alg, hh_alg_ne, θ₀, P_K, u_K, v_K, d_P, d_u, d_v, P₀, u₀, v₀, Sgen, d_g, Q_g,
    rfl, hPK_monic, hPK_deg, hcop_K,
    ⟨d_u * d_v * d_all, by dsimp only [h_alg]; ring⟩,
    ⟨d_P * d_v * d_all, by dsimp only [h_alg]; ring⟩,
    ⟨d_P * d_u * d_all, by dsimp only [h_alg]; ring⟩,
    hP₀_map, hu₀_map, hv₀_map, hSgen,
    fun g hgS ↦
      (Finset.dvd_prod_of_mem d_g hgS).trans ⟨d_P * d_u * d_v, by dsimp only [h_alg]; ring⟩,
    hQg_eq⟩

/-- Pure-algebra core of Helper 4A (Stage 2): given `A = A₀[1/h]`, `B = B₀[1/φ₀(h)]` with
`h_alg ∣ h`, descends `(P_K, u_K, v_K, θ₀)` to a standard monogenic étale presentation
`B ≅ A[T] / (P)` with `u * P + v * P' = 1`! -/
private lemma pm_etale_localization_presentation {A₀ B₀ A B : Type u}
    [CommRing A₀] [IsDomain A₀] [Algebra (ULift.{u} ℂ) A₀]
    [CommRing B₀] [IsDomain B₀] [Algebra (ULift.{u} ℂ) B₀]
    [CommRing A] [CommRing B]
    (φ₀ : A₀ →ₐ[ULift.{u} ℂ] B₀) (hφ₀_inj : Function.Injective φ₀)
    (resX : A₀ →+* A) (resY : B₀ →+* B) (φ : A →+* B)
    (hφ_res : ∀ a : A₀, φ (resX a) = resY (φ₀ a))
    (h : A₀) (hh_ne : h ≠ 0)
    (hlocX : @IsLocalization.Away A₀ _ h A _ resX.toAlgebra)
    (hlocY : @IsLocalization.Away B₀ _ (φ₀ h) B _ resY.toAlgebra)
    (θ₀ : B₀)
    (P_K u_K v_K : Polynomial (FractionRing A₀))
    (d_P d_u d_v : A₀) (P₀ u₀ v₀ : Polynomial A₀)
    (Sgen : Finset B₀) (d_g : B₀ → A₀) (Q_g : B₀ → Polynomial A₀) :
    let K := FractionRing A₀
    let L := FractionRing B₀
    let gKL : K →+* L := IsFractionRing.lift (K := K) (g := (algebraMap B₀ L).comp φ₀.toRingHom)
      ((IsFractionRing.injective B₀ L).comp hφ₀_inj)
    letI : Algebra K L := gKL.toAlgebra
    P_K = minpoly K (algebraMap B₀ L θ₀) →
    P_K.Monic →
    u_K * P_K + v_K * P_K.derivative = 1 →
    d_P ∣ h → d_u ∣ h → d_v ∣ h →
    P₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_P) * P_K →
    u₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_u) * u_K →
    v₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d_v) * v_K →
    Algebra.adjoin (ULift.{u} ℂ) (Sgen : Set B₀) = ⊤ →
    (∀ g ∈ Sgen, d_g g ∣ h) →
    (∀ g : B₀, φ₀ (d_g g) * g = (Q_g g).eval₂ φ₀.toRingHom θ₀) →
    ∃ P u v : Polynomial A,
      P.Monic ∧
      P.natDegree = P_K.natDegree ∧
      P.eval₂ φ (resY θ₀) = 0 ∧
      u * P + v * P.derivative = 1 ∧
      (∀ b : B, ∃ q : Polynomial A, q.eval₂ φ (resY θ₀) = b) ∧
      (∀ q : Polynomial A, q.eval₂ φ (resY θ₀) = 0 → P ∣ q) := by
  intro K L gKL hPK_eq hPK_monic hcop_K hdP hdu hdv hP₀ hu₀ hv₀ hSgen hdg_dvd hQg_eq
  let _ : Algebra K L := gKL.toAlgebra
  let _ : Algebra A₀ A := resX.toAlgebra
  let _ : Algebra B₀ B := resY.toAlgebra
  have hhK_ne : algebraMap A₀ K h ≠ 0 := fun h0 ↦ hh_ne
    (IsFractionRing.injective A₀ K (h0.trans (map_zero _).symm))
  have hφhL_ne : algebraMap B₀ L (φ₀ h) ≠ 0 := fun h0 ↦ hh_ne
    (hφ₀_inj (IsFractionRing.injective B₀ L (h0.trans (map_zero (algebraMap B₀ L)).symm) |>.trans
      (map_zero φ₀).symm))
  let iAK : A →+* K := IsLocalization.Away.lift h (IsUnit.mk0 (algebraMap A₀ K h) hhK_ne)
  let iBL : B →+* L :=
    IsLocalization.Away.lift (φ₀ h) (IsUnit.mk0 (algebraMap B₀ L (φ₀ h)) hφhL_ne)
  have hiAK_res : ∀ a : A₀, iAK (resX a) = algebraMap A₀ K a := fun a ↦
    IsLocalization.lift_eq (M := Submonoid.powers h) _ a
  have hiBL_res : ∀ b : B₀, iBL (resY b) = algebraMap B₀ L b := fun b ↦
    IsLocalization.lift_eq (M := Submonoid.powers (φ₀ h)) _ b
  have hiAK_inj : Function.Injective iAK := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers h) x
    change x * resX (h ^ n) = resX a at hEq
    have h1 : iAK (x * resX (h ^ n)) = algebraMap A₀ K a := by rw [hEq, hiAK_res]
    rw [map_mul, hx, zero_mul] at h1
    have ha0 : a = 0 := IsFractionRing.injective A₀ K (h1.symm.trans (map_zero _).symm)
    rw [ha0, map_zero] at hEq
    have hunit : IsUnit (resX (h ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h).pow n
    exact hunit.mul_left_eq_zero.mp hEq
  have hiBL_inj : Function.Injective iBL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers (φ₀ h)) x
    change x * resY (φ₀ h ^ n) = resY b at hEq
    have h1 : iBL (x * resY (φ₀ h ^ n)) = algebraMap B₀ L b := by rw [hEq, hiBL_res]
    rw [map_mul, hx, zero_mul] at h1
    have hb0 : b = 0 := IsFractionRing.injective B₀ L (h1.symm.trans (map_zero _).symm)
    rw [hb0, map_zero] at hEq
    have hunit : IsUnit (resY (φ₀ h ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (φ₀ h)).pow n
    exact hunit.mul_left_eq_zero.mp hEq
  have hiBL_φ : iBL.comp φ = gKL.comp iAK := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext a
    change iBL (φ (resX a)) = gKL (iAK (resX a))
    rw [hφ_res, hiBL_res, hiAK_res, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    rfl
  have hisUnit_of_dvd : ∀ d : A₀, d ∣ h → IsUnit (resX d) := fun d ⟨c, hc⟩ ↦ by
    obtain ⟨u_h, hu_h⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) h
    refine isUnit_iff_exists_inv.mpr ⟨resX c * (↑(u_h⁻¹) : A), ?_⟩
    rw [← mul_assoc, ← map_mul, ← hc]
    change (algebraMap A₀ A h) * (↑(u_h⁻¹) : A) = 1
    rw [← hu_h]
    exact u_h.mul_inv
  have hlift_poly : ∀ (qK : Polynomial K) (d : A₀) (q₀ : Polynomial A₀), d ∣ h →
      q₀.map (algebraMap A₀ K) = Polynomial.C (algebraMap A₀ K d) * qK →
      ∃ qA : Polynomial A, qA.map iAK = qK := fun qK d q₀ hdvd hq_map ↦ by
    obtain ⟨u_d, hu_d⟩ := hisUnit_of_dvd d hdvd
    refine ⟨Polynomial.C (↑(u_d⁻¹) : A) * q₀.map resX, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    have hcomp : iAK.comp resX = algebraMap A₀ K := RingHom.ext hiAK_res
    rw [hcomp, hq_map, ← mul_assoc, ← Polynomial.C_mul, ← hiAK_res d, ← hu_d, ← map_mul]
    simp
  obtain ⟨P, hP_map⟩ := hlift_poly P_K d_P P₀ hdP hP₀
  obtain ⟨u, hu_map⟩ := hlift_poly u_K d_u u₀ hdu hu₀
  obtain ⟨v, hv_map⟩ := hlift_poly v_K d_v v₀ hdv hv₀
  let θ : B := resY θ₀
  have hP_deg : P.natDegree = P_K.natDegree := by
    rw [← hP_map]; exact (Polynomial.natDegree_map_eq_of_injective hiAK_inj _).symm
  have hP_monic : P.Monic := by
    apply hiAK_inj
    change iAK P.leadingCoeff = iAK 1
    rw [map_one, ← Polynomial.leadingCoeff_map_of_injective hiAK_inj, hP_map,
      hPK_monic.leadingCoeff]
  have hcop : u * P + v * P.derivative = 1 := by
    apply Polynomial.map_injective iAK hiAK_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one, hP_map, hu_map, hv_map, hcop_K]
  have hP_eval : P.eval₂ φ θ = 0 := by
    apply hiBL_inj
    rw [map_zero, Polynomial.hom_eval₂, hiBL_φ, hiBL_res]
    have h1 : Polynomial.eval₂ (gKL.comp iAK) (algebraMap B₀ L θ₀) P =
        Polynomial.aeval (algebraMap B₀ L θ₀) (P.map iAK) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
    rw [h1, hP_map, hPK_eq]
    exact minpoly.aeval K (algebraMap B₀ L θ₀)
  have hsurj : ∀ b : B, ∃ q : Polynomial A, q.eval₂ φ θ = b := by
    let imSub : Subring B :=
      { carrier := {b | ∃ q : Polynomial A, q.eval₂ φ θ = b}
        mul_mem' := by rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ * q₂, Polynomial.eval₂_mul _ _⟩
        one_mem' := ⟨1, Polynomial.eval₂_one _ _⟩
        add_mem' := by rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, Polynomial.eval₂_add _ _⟩
        zero_mem' := ⟨0, Polynomial.eval₂_zero _ _⟩
        neg_mem' := by rintro _ ⟨q, rfl⟩; exact ⟨-q, by simp⟩ }
    have hφ_mem : ∀ a : A, φ a ∈ imSub := fun a ↦ ⟨Polynomial.C a, Polynomial.eval₂_C _ _⟩
    have hB₀_mem : ∀ b₀ : B₀, resY b₀ ∈ imSub := fun b₀ ↦ by
      have hb₀ : b₀ ∈ Algebra.adjoin (ULift.{u} ℂ) (Sgen : Set B₀) := by rw [hSgen]; trivial
      refine Algebra.adjoin_induction ?_ (fun c ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ ?_)
        (fun _ _ _ _ h₁ h₂ ↦ ?_) hb₀
      · intro g hgS
        obtain ⟨u_dg, hu_dg⟩ := hisUnit_of_dvd (d_g g) (hdg_dvd g hgS)
        have hmul : φ (resX (d_g g)) * resY g = ((Q_g g).map resX).eval₂ φ θ := by
          rw [hφ_res, ← map_mul, hQg_eq g, Polynomial.eval₂_map]
          have hcomp : φ.comp resX = resY.comp φ₀.toRingHom := RingHom.ext hφ_res
          rw [hcomp, ← Polynomial.hom_eval₂]
        have hg_eq : resY g = (Polynomial.C (↑(u_dg⁻¹) : A) * (Q_g g).map resX).eval₂ φ θ := by
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hmul, ← mul_assoc, ← map_mul, ← hu_dg]
          simp
        exact ⟨Polynomial.C (↑(u_dg⁻¹) : A) * (Q_g g).map resX, hg_eq.symm⟩
      · have hcomm : φ (resX (algebraMap (ULift.{u} ℂ) A₀ c)) =
            resY (algebraMap (ULift.{u} ℂ) B₀ c) := by rw [hφ_res, φ₀.commutes]
        rw [← hcomm]; exact hφ_mem _
      · rw [map_add]; exact imSub.add_mem h₁ h₂
      · rw [map_mul]; exact imSub.mul_mem h₁ h₂
    intro b
    obtain ⟨⟨b₀, ⟨_, n, rfl⟩⟩, hEq⟩ := IsLocalization.surj (Submonoid.powers (φ₀ h)) b
    change b * resY (φ₀ h ^ n) = resY b₀ at hEq
    have hunit : IsUnit (resX (h ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h).pow n
    obtain ⟨u_hn, hu_hn⟩ := hunit
    have hb_eq : b = φ (↑(u_hn⁻¹) : A) * resY b₀ := by
      have h1 : b * φ (resX (h ^ n)) = resY b₀ := by rw [hφ_res, map_pow]; exact hEq
      calc b = b * (φ (resX (h ^ n)) * φ (↑(u_hn⁻¹) : A)) := by
            rw [← map_mul, ← hu_hn]; simp
        _ = (b * φ (resX (h ^ n))) * φ (↑(u_hn⁻¹) : A) := by ring
        _ = φ (↑(u_hn⁻¹) : A) * resY b₀ := by rw [h1, mul_comm]
    rw [hb_eq]
    exact imSub.mul_mem (hφ_mem _) (hB₀_mem b₀)
  have hker : ∀ q : Polynomial A, q.eval₂ φ θ = 0 → P ∣ q := by
    have _ : Nontrivial A :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one (by simpa only [map_zero, map_one] using congrArg iAK h01)⟩⟩
    intro q hq
    have hrem_ev : (q %ₘ P).eval₂ φ θ = 0 := by
      have hdiv := Polynomial.modByMonic_add_div q P
      have hev := congrArg (Polynomial.eval₂ φ θ) hdiv
      rw [hq, Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_eval, zero_mul, add_zero] at hev
      exact hev
    have hremK : (q %ₘ P).map iAK = 0 := by
      have haev : Polynomial.aeval (algebraMap B₀ L θ₀) ((q %ₘ P).map iAK) = 0 := by
        have h1 : iBL ((q %ₘ P).eval₂ φ θ) = 0 := by rw [hrem_ev, map_zero]
        rw [Polynomial.hom_eval₂, hiBL_φ, hiBL_res] at h1
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact h1
      have hdvd : P_K ∣ (q %ₘ P).map iAK := hPK_eq ▸ minpoly.dvd K (algebraMap B₀ L θ₀) haev
      by_contra hne0
      have hdeg_le : P_K.degree ≤ ((q %ₘ P).map iAK).degree :=
        Polynomial.degree_le_of_dvd hdvd hne0
      have hdeg_lt : (q %ₘ P).degree < P.degree := Polynomial.degree_modByMonic_lt q hP_monic
      rw [← hP_map, Polynomial.degree_map_eq_of_injective hiAK_inj,
        Polynomial.degree_map_eq_of_injective hiAK_inj] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_lt
    have hrem0 : q %ₘ P = 0 :=
      Polynomial.map_injective iAK hiAK_inj (hremK.trans (Polynomial.map_zero iAK).symm)
    have hdiv := Polynomial.modByMonic_add_div q P
    rw [hrem0, zero_add] at hdiv
    exact ⟨q /ₘ P, hdiv.symm⟩
  exact ⟨P, u, v, hP_monic, hP_deg, hP_eval, hcop, hsurj, hker⟩

/-- **Helper 4A — Standard Finite Étale Open Locus at Equal Dimension**:
When `d_X - p_X = d_Y - p`, there exists a nonempty affine open `V_X ⊆ Z_X,reg` containing
`genericPoint Z_X` whose preimage `V_Y := f_Z⁻¹(V_X) ⊆ Z_Y,reg` is also affine, such that
`B := Γ(Z_Y, V_Y)` is a standard monogenic finite étale extension of `A := Γ(Z_X, V_X)`:
`B ≅ A[T] / (P)` where `P ∈ A[T]` is monic of degree `deg_f := f.residueDegree η_Y ≥ 1` and
`u * P + v * P' = 1` in `A[T]`. -/
private lemma exists_etale_finite_open_of_eq_dim {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) [IsProper f]
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdim : d_X - p_X = d_Y - p) :
    let Z_Y := subvarietyScheme η_Y
    let Z_X := subvarietyScheme (f.base η_Y)
    let f_Z := subvarietyMap f η_Y
    ∃ (V_X : Z_X.Opens) (_ : IsAffineOpen V_X) (_ : genericPoint Z_X ∈ V_X)
      (_ : V_X ≤ subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y))
      (V_Y : Z_Y.Opens) (_ : IsAffineOpen V_Y) (hVY_eq : V_Y = f_Z ⁻¹ᵁ V_X)
      (_ : V_Y ≤ subvarietySmoothLocus (toSpecC := toSpecY) η_Y)
      (θ : Γ(Z_Y, V_Y)) (P u v : Polynomial Γ(Z_X, V_X)),
      let φ : Γ(Z_X, V_X) →+* Γ(Z_Y, V_Y) := (f_Z.appLE V_X V_Y hVY_eq.le).hom
      1 ≤ f.residueDegree η_Y ∧
      P.Monic ∧
      P.natDegree = f.residueDegree η_Y ∧
      P.eval₂ φ θ = 0 ∧
      u * P + v * P.derivative = 1 ∧
      (∀ b : Γ(Z_Y, V_Y), ∃ q : Polynomial Γ(Z_X, V_X), q.eval₂ φ θ = b) ∧
      (∀ q : Polynomial Γ(Z_X, V_X), q.eval₂ φ θ = 0 → P ∣ q) := by
  classical
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z := subvarietyMap f η_Y
  have hg := subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y
  obtain ⟨U_X, hUX_aff, hgX_UX, hUX_reg, hsm_UX⟩ := exists_standardSmooth_affineOpen_at
    (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y) hη_X
    ⟨genericPoint Z_X, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y)⟩
  obtain ⟨U_Y', hUY'_aff, hgY_UY', hUY'_reg, hsm_UY'⟩ := exists_standardSmooth_affineOpen_at
    (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y
    ⟨genericPoint Z_Y, genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η_Y⟩
  have hgY_pre : genericPoint Z_Y ∈ f_Z ⁻¹ᵁ U_X := by
    change f_Z.base (genericPoint Z_Y) ∈ U_X; rw [hg]; exact hgX_UX
  obtain ⟨s₁, hs₁_le, hgY_s₁⟩ := hUY'_aff.exists_basicOpen_le (V := U_Y' ⊓ f_Z ⁻¹ᵁ U_X)
    ⟨genericPoint Z_Y, ⟨hgY_UY', hgY_pre⟩⟩ hgY_UY'
  let U_Y : Z_Y.Opens := Z_Y.basicOpen s₁
  have hUY_aff : IsAffineOpen U_Y := hUY'_aff.basicOpen s₁
  have hUY_le_pre : U_Y ≤ f_Z ⁻¹ᵁ U_X := hs₁_le.trans inf_le_right
  have hUY_reg : U_Y ≤ subvarietySmoothLocus (toSpecC := toSpecY) η_Y :=
    (Z_Y.basicOpen_le s₁).trans hUY'_reg
  have hsm_UY : @Algebra.IsStandardSmoothOfRelativeDimension (d_Y - p) (ULift.{u} ℂ) Γ(Z_Y, U_Y)
      _ _ (sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) U_Y) :=
    isStandardSmooth_basicOpen (subvarietyToSpecC toSpecY η_Y) hUY'_aff s₁ hsm_UY'
  let A₀ := Γ(Z_X, U_X)
  let B₀ := Γ(Z_Y, U_Y)
  have hA₀_dom : IsDomain A₀ := isDomain_sections_of_isIntegral_open U_X ⟨_, hgX_UX⟩
  have hB₀_dom : IsDomain B₀ := isDomain_sections_of_isIntegral_open U_Y ⟨_, hgY_s₁⟩
  let _ : Algebra (ULift.{u} ℂ) A₀ := sectionComplexAlg (subvarietyToSpecC toSpecX (f.base η_Y)) U_X
  let _ : Algebra (ULift.{u} ℂ) B₀ := sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) U_Y
  have hφ₀_comm : ∀ c : ULift.{u} ℂ,
      (f_Z.appLE U_X U_Y hUY_le_pre).hom (algebraMap (ULift.{u} ℂ) A₀ c) =
        algebraMap (ULift.{u} ℂ) B₀ c := fun c ↦ by
    have hcomp := pm_appLE_comp f_Z (subvarietyToSpecC toSpecX (f.base η_Y)) ⊤ U_X U_Y
      (fun _ _ ↦ trivial) hUY_le_pre
    have hcongr : ∀ {g₁ g₂ : Z_Y ⟶ SpecComplex.{u}} (heq : g₁ = g₂)
        (e₁ : U_Y ≤ g₁ ⁻¹ᵁ ⊤), g₁.appLE ⊤ U_Y e₁ = g₂.appLE ⊤ U_Y (heq ▸ e₁) := by
      rintro _ _ rfl _; rfl
    change ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
      (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ U_X (fun _ _ ↦ trivial) ≫
      f_Z.appLE U_X U_Y hUY_le_pre).hom c = _
    rw [hcomp.trans (hcongr (subvarietyMap_toSpecC f hi η_Y) _)]; rfl
  let φ₀ : A₀ →ₐ[ULift.{u} ℂ] B₀ :=
    { (f_Z.appLE U_X U_Y hUY_le_pre).hom with commutes' := hφ₀_comm }
  have hres_pair := residueDegree_eq_finrank_fractionRing f_Z hg U_X hUX_aff hgX_UX
    U_Y hUY_aff hgY_s₁ hUY_le_pre
  have hφ₀_inj : Function.Injective φ₀ := hres_pair.1
  have hfd_KL := finiteDimensional_fractionRing_of_eq_dim f hi η_Y hη_Y hη_X hdim
    U_X hUX_aff hgX_UX hUX_reg hsm_UX U_Y hUY_aff hgY_s₁ hUY_le_pre hsm_UY
  obtain ⟨ιB, σB, _, hfinιB, ⟨P_B, _⟩⟩ := hsm_UY.out
  have hft_B₀ : Algebra.FiniteType (ULift.{u} ℂ) B₀ := P_B.toPresentation.finiteType
  let gKL : FractionRing A₀ →+* FractionRing B₀ :=
    IsFractionRing.lift (K := FractionRing A₀)
      (g := (algebraMap B₀ (FractionRing B₀)).comp φ₀.toRingHom)
      ((IsFractionRing.injective B₀ (FractionRing B₀)).comp hφ₀_inj)
  let _ : Algebra (FractionRing A₀) (FractionRing B₀) := gKL.toAlgebra
  have hKL_comm : ∀ a : A₀, algebraMap (FractionRing A₀) (FractionRing B₀)
      (algebraMap A₀ (FractionRing A₀) a) = algebraMap B₀ (FractionRing B₀) (φ₀ a) := fun a ↦
    IsFractionRing.lift_algebraMap (g := (algebraMap B₀ (FractionRing B₀)).comp φ₀.toRingHom)
      ((IsFractionRing.injective B₀ (FractionRing B₀)).comp hφ₀_inj) a
  obtain ⟨h_alg, hh_alg_ne, θ₀, P_K, u_K, v_K, d_P, d_u, d_v, P₀, u₀, v₀, Sgen, d_g, Q_g,
    hPK_eq, hPK_monic, hPK_deg, hcop_K, hdP, hdu, hdv, hP₀, hu₀, hv₀, hSgen, hdg_dvd, hQg_eq⟩ :=
    pm_exists_etale_algebra_data (K := FractionRing A₀) (L := FractionRing B₀)
      φ₀ hKL_comm hft_B₀ hfd_KL
  have hdeg_eq : f.residueDegree η_Y = P_K.natDegree := by
    rw [hPK_deg, ← subvarietyMap_residueDegree (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y]
    exact hres_pair.2 hφ₀_inj
  have hdeg_pos : 1 ≤ f.residueDegree η_Y := by
    rw [hdeg_eq, hPK_deg]
    exact Module.finrank_pos
  -- Remove bad closed locus `C_bad = f_Z(U_Yᶜ ∪ Z_Y,regᶜ)` using Target Theorem 1:
  let C_bad : Set Z_X :=
    f_Z.base '' ((U_Y : Set Z_Y)ᶜ ∪ (subvarietySmoothLocus (toSpecC := toSpecY) η_Y : Set Z_Y)ᶜ)
  have hC_bad_closed : IsClosed C_bad :=
    f_Z.isClosedMap _ (U_Y.isOpen.isClosed_compl.union
      (subvarietySmoothLocus (toSpecC := toSpecY) η_Y).isOpen.isClosed_compl)
  have hgX_not_bad : genericPoint Z_X ∉ C_bad := by
    rintro ⟨z, hz_bad, hfz⟩
    let y : Y := (subvarietyIncl η_Y).base z
    have hfy : f.base y = f.base η_Y := by
      change (subvarietyIncl η_Y ≫ f).base z = _
      rw [← subvarietyMap_fac f η_Y]
      change (subvarietyIncl (f.base η_Y)).base (f_Z.base z) = _
      rw [hfz, subvarietyIncl_genericPoint (toSpecC := toSpecX) (f.base η_Y)]
    have hy_spec : η_Y ⤳ y := specializes_iff_mem_closure.mpr (by
      rw [← range_subvarietyIncl η_Y]; exact Set.mem_range_self z)
    have hy_eq : y = η_Y := by
      by_contra hne
      have hlt : y < η_Y :=
        lt_iff_le_not_ge.mpr ⟨hy_spec, fun h ↦ hne (hy_spec.antisymm h).eq.symm⟩
      have hcoh_ge : Order.coheight η_Y + 1 ≤ Order.coheight y := Order.coheight_add_one_le hlt
      have hy_fin : Order.coheight y ≤ (d_Y : ℕ∞) :=
        coheight_le_dim_of_smooth (d := d_Y) (toSpecC := toSpecY) y
      obtain ⟨p_y, hpy_raw⟩ := ENat.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hy_fin)
      have hpy_eq : Order.coheight y = (p_y : ℕ∞) := hpy_raw.symm
      have hpy_le : p_y ≤ d_Y := ENat.natCast_le_natCast.mp (hpy_eq ▸ hy_fin)
      have hdim_y := smoothProjective_dominant_dim_le_of_coheight (d_Y := d_Y) (d_X := d_X)
        f hi y hpy_eq (hfy.symm ▸ hη_X)
      rw [hη_Y, hpy_eq] at hcoh_ge
      have hp_lt : p + 1 ≤ p_y := by exact_mod_cast hcoh_ge
      have hp_le : p ≤ d_Y :=
        (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
      have hpX_le : p_X ≤ d_X :=
        (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX) (f.base η_Y)
          hη_X).1
      omega
    have hz_gen : z = genericPoint Z_Y :=
      (subvarietyIncl η_Y).isClosedEmbedding.injective
        (hy_eq.trans (subvarietyIncl_genericPoint (toSpecC := toSpecY) η_Y).symm)
    subst hz_gen
    rcases hz_bad with h1 | h2
    · exact h1 hgY_s₁
    · exact h2 (genericPoint_mem_subvarietySmoothLocus (toSpecC := toSpecY) η_Y)
  let W_good : Z_X.Opens := U_X ⊓ ⟨C_badᶜ, hC_bad_closed.isOpen_compl⟩
  obtain ⟨h₀, hh₀_le, hgX_h₀⟩ := hUX_aff.exists_basicOpen_le (V := W_good)
    ⟨genericPoint Z_X, ⟨hgX_UX, hgX_not_bad⟩⟩ hgX_UX
  have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ by rw [h0, Scheme.basicOpen_zero] at hgX_h₀; exact hgX_h₀
  let h : A₀ := h₀ * h_alg
  have hh_ne : h ≠ 0 := mul_ne_zero hh₀_ne hh_alg_ne
  let V_X : Z_X.Opens := Z_X.basicOpen h
  let V_Y : Z_Y.Opens := Z_Y.basicOpen (φ₀ h)
  have hVX_aff : IsAffineOpen V_X := hUX_aff.basicOpen h
  have hVY_aff : IsAffineOpen V_Y := hUY_aff.basicOpen (φ₀ h)
  have hVX_le_UX : V_X ≤ U_X := Z_X.basicOpen_le h
  have hVX_le_h₀ : V_X ≤ Z_X.basicOpen h₀ := by
    change Z_X.basicOpen (h₀ * h_alg) ≤ Z_X.basicOpen h₀
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hVX_reg : V_X ≤ subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y) :=
    hVX_le_UX.trans hUX_reg
  have hgX_VX : genericPoint Z_X ∈ V_X := by
    have h0_prime : (⊥ : Ideal A₀).IsPrime := ⟨by simp, fun hab ↦ mul_eq_zero.mp hab⟩
    let p0 : Spec A₀ := (⟨⊥, h0_prime⟩ : PrimeSpectrum A₀)
    have hmemU : hUX_aff.fromSpec p0 ∈ (U_X : Set Z_X) := by
      rw [← hUX_aff.range_fromSpec]; exact Set.mem_range_self p0
    have hpr : hUX_aff.primeIdealOf ⟨hUX_aff.fromSpec p0, hmemU⟩ = p0 := by
      apply hUX_aff.fromSpec.isOpenEmbedding.injective
      rw [hUX_aff.fromSpec_primeIdealOf]
    have hne_VX : (V_X : Set Z_X).Nonempty := by
      refine ⟨hUX_aff.fromSpec p0, ?_⟩
      change (⟨hUX_aff.fromSpec p0, hmemU⟩ : U_X).val ∈ Z_X.basicOpen h
      rw [hUX_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hmemU⟩ h, hpr]
      exact hh_ne
    exact ((genericPoint_spec Z_X).mem_open_set_iff V_X.isOpen).mpr (by simpa using hne_VX)
  have hVY_eq : V_Y = f_Z ⁻¹ᵁ V_X := by
    have hpre_le_UY : f_Z ⁻¹ᵁ V_X ≤ U_Y := by
      intro z hz
      have hfz_good : f_Z.base z ∈ W_good := hh₀_le (hVX_le_h₀ hz)
      by_contra hnot
      exact hfz_good.2 ⟨z, Or.inl hnot, rfl⟩
    have hres_eq : Z_Y.basicOpen (φ₀ h) = (f_Z ⁻¹ᵁ Z_X.basicOpen h) ⊓ U_Y := by
      change Z_Y.basicOpen
        ((Z_Y.presheaf.map (homOfLE hUY_le_pre).op).hom ((f_Z.app U_X).hom h)) = _
      rw [Scheme.basicOpen_res, Scheme.Hom.preimage_basicOpen, inf_comm]
    exact hres_eq.trans (inf_eq_left.mpr hpre_le_UY)
  have hVY_reg : V_Y ≤ subvarietySmoothLocus (toSpecC := toSpecY) η_Y :=
    (Z_Y.basicOpen_le (φ₀ h)).trans hUY_reg
  let resX : A₀ →+* Γ(Z_X, V_X) := (Z_X.presheaf.map (homOfLE hVX_le_UX).op).hom
  let resY : B₀ →+* Γ(Z_Y, V_Y) := (Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le (φ₀ h))).op).hom
  let φ : Γ(Z_X, V_X) →+* Γ(Z_Y, V_Y) := (f_Z.appLE V_X V_Y hVY_eq.le).hom
  have hφ_res : ∀ a : A₀, φ (resX a) = resY (φ₀ a) := fun a ↦ by
    change ((Z_X.presheaf.map (homOfLE hVX_le_UX).op ≫ f_Z.appLE V_X V_Y hVY_eq.le).hom) a =
      ((f_Z.appLE U_X U_Y hUY_le_pre ≫
        Z_Y.presheaf.map (homOfLE (Z_Y.basicOpen_le (φ₀ h))).op).hom) a
    congr 1
    simp only [Scheme.Hom.appLE, Category.assoc]
    rw [f_Z.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨P, u, v, hP_monic, hP_deg, hP_eval, hcop, hsurj, hker⟩ :=
    pm_etale_localization_presentation φ₀ hφ₀_inj resX resY φ hφ_res h hh_ne
      (hUX_aff.isLocalization_basicOpen h) (hUY_aff.isLocalization_basicOpen (φ₀ h))
      θ₀ P_K u_K v_K d_P d_u d_v P₀ u₀ v₀ Sgen d_g Q_g hPK_eq hPK_monic hcop_K
      (hdP.trans (dvd_mul_left h_alg h₀)) (hdu.trans (dvd_mul_left h_alg h₀))
      (hdv.trans (dvd_mul_left h_alg h₀)) hP₀ hu₀ hv₀ hSgen
      (fun g hgS ↦ (hdg_dvd g hgS).trans (dvd_mul_left h_alg h₀)) hQg_eq
  exact ⟨V_X, hVX_aff, hgX_VX, hVX_reg, V_Y, hVY_aff, hVY_eq, hVY_reg, resY θ₀, P, u, v,
    hdeg_pos, hP_monic, hP_deg.trans hdeg_eq.symm, hP_eval, hcop, hsurj, hker⟩

/-- **Helper 4B-1 — Regular Functions on Affine Smooth Opens are Holomorphic**:
Every regular section `a ∈ Γ(subvarietyScheme η, V)` on an affine open `V ≤ Z_reg` evaluates to
a `ContDiffAt ℂ ω` (holomorphic) function in any manifold chart `c` of `Z_reg(ℂ)`. -/
private lemma regularSection_contDiffAt_subvarietySmooth {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (V : (subvarietyScheme η).Opens) (hV_aff : IsAffineOpen V) (a : Γ(subvarietyScheme η, V)) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    ∀ (evA : subvarietySmoothComplexPoints (toSpecC := toSpecC) η → ℂ),
      (∀ (y : subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (z : ComplexPoints (subvarietyToSpecC toSpecC η)),
        ComplexPoints.map (subvarietyIncl η) rfl z = y.val →
        (hz : z.toSchemePoint ∈ V) → evA y = (complexPointEval z V hz a).down) →
      ∀ (c : OpenPartialHomeomorph (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (Fin (d - p) → ℂ)),
      c ∈ atlas (Fin (d - p) → ℂ) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) →
      ∀ (y₀ : subvarietySmoothComplexPoints (toSpecC := toSpecC) η), y₀ ∈ c.source →
      ∀ (z₀ : ComplexPoints (subvarietyToSpecC toSpecC η)),
      ComplexPoints.map (subvarietyIncl η) rfl z₀ = y₀.val →
      z₀.toSchemePoint ∈ V →
      ContDiffAt ℂ ω (evA ∘ c.symm) (c y₀) := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let Z := subvarietyScheme η
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  intro evA hevA c hc y₀ hy₀ z₀ hz₀_eq hz₀_V
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  let N := e.ambientDim
  obtain ⟨i, hi_src⟩ := exists_chart_projComplexPoint (ComplexPoints.map e.hom e.comm y₀.val)
  let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
  have hUi_aff : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
  let fP : Z ⟶ ProjSpaceComplex.{u} N := subvarietyIncl η ≫ e.hom
  have hfP_comm : fP ≫ projSpaceToSpecC.{u} N = subvarietyToSpecC toSpecC η := by
    dsimp only [fP, subvarietyToSpecC]; rw [Category.assoc, e.comm]
  let UZ : Z.Opens := fP ⁻¹ᵁ Ui
  have hUZ_aff : IsAffineOpen UZ := hUi_aff.preimage fP
  have hz₀_UZ : z₀.toSchemePoint ∈ UZ := by
    change fP.base z₀.toSchemePoint ∈ Ui
    have h1 : fP.base z₀.toSchemePoint = (ComplexPoints.map e.hom e.comm y₀.val).toSchemePoint := by
      rw [← hz₀_eq]; rfl
    rw [h1]; exact hi_src
  -- Intersect `V` and `UZ` in a common basic open `W = Z.basicOpen s₁ = Z.basicOpen s₂ ∋ z₀`:
  obtain ⟨s₁, s₂, hW_eq, hz₀_W⟩ :=
    exists_basicOpen_le_affine_inter hV_aff hUZ_aff z₀.toSchemePoint ⟨hz₀_V, hz₀_UZ⟩
  let W : Z.Opens := Z.basicOpen s₂
  have hW_le_V : W ≤ V := by dsimp only [W]; rw [← hW_eq]; exact Z.basicOpen_le s₁
  have hW_le_UZ : W ≤ UZ := Z.basicOpen_le s₂
  have hz₀_W' : z₀.toSchemePoint ∈ W := by dsimp only [W]; rwa [← hW_eq]
  -- Write `a|_W = p|_W / (s₂|_W)^k` using `IsLocalization.Away s₂ Γ(Z, W)`:
  let resW_UZ : Γ(Z, UZ) →+* Γ(Z, W) := (Z.presheaf.map (homOfLE hW_le_UZ).op).hom
  let resW_V : Γ(Z, V) →+* Γ(Z, W) := (Z.presheaf.map (homOfLE hW_le_V).op).hom
  let _ : Algebra Γ(Z, UZ) Γ(Z, W) := resW_UZ.toAlgebra
  have hlocW : IsLocalization.Away s₂ Γ(Z, W) := hUZ_aff.isLocalization_basicOpen s₂
  obtain ⟨⟨p_sec, ⟨_, k, rfl⟩⟩, hp_eq⟩ := IsLocalization.surj (Submonoid.powers s₂) (resW_V a)
  -- Lift `p_sec, s₂ ∈ Γ(Z, UZ)` to `MvPolynomial (Fin N) (ULift ℂ)` via closed immersion `fP`:
  let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
    (mem_projGrading_X N i) Nat.zero_lt_one
  have hsurj_poly : Function.Surjective
      (((eUi.hom ≫ fP.app Ui).hom).comp (polyNToAwayEquiv.{u} N i).toRingHom) :=
    ((fP.app_surjective Ui hUi_aff).comp (ConcreteCategory.bijective_of_isIso eUi.hom).2).comp
      (polyNToAwayEquiv.{u} N i).surjective
  obtain ⟨P_p, hP_p⟩ := hsurj_poly p_sec
  obtain ⟨P_s, hP_s⟩ := hsurj_poly s₂
  have hP_p' : (eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i P_p) = p_sec := hP_p
  have hP_s' : (eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i P_s) = s₂ := hP_s
  -- Holomorphicity of the projective chart coordinate map `w ↦ projChart(i)(e(c.symm w))`:
  let ιP := subvarietySmoothProjImmersion (d := d) (p := p) (toSpecC := toSpecC) e η hη
  let chP : OpenPartialHomeomorph (ComplexPoints (projSpaceToSpecC.{u} N)) (Fin N → ℂ) :=
    projSpaceOpenChart.{u} N i
  have hchP : chP ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) :=
    ⟨i, rfl⟩
  have hmem_chP : ιP.toFun (c.symm (c y₀)) ∈ chP.source := by
    rw [c.left_inv hy₀]; exact hi_src
  have hopen_chP : IsOpen (c.target ∩ c.symm ⁻¹' (ιP.toFun ⁻¹' chP.source)) :=
    c.isOpen_inter_preimage_symm (chP.open_source.preimage ιP.contMDiff.continuous)
  have hcoord_cd : ContDiffAt ℂ ω (chP ∘ ιP.toFun ∘ c.symm) (c y₀) :=
    (ιP.toHolomorphicMap.contDiffOn_inCharts hc hchP).contDiffAt
      (hopen_chP.mem_nhds ⟨c.map_source hy₀, hmem_chP⟩)
  -- On an open neighborhood of `c y₀`, `c.symm w` lies in `W(ℂ)` where `evA = P_p / P_s^k`:
  let U_W : Set Zreg := {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecC η),
    ComplexPoints.map (subvarietyIncl η) rfl z = y.val ∧ z.toSchemePoint ∈ W}
  have hUW_open : IsOpen U_W :=
    (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d) (p := p) (toSpecY := toSpecC)
      η hη W ⟨z₀.toSchemePoint, hz₀_W'⟩).1
  have hopen_W : IsOpen (c.target ∩ c.symm ⁻¹' U_W) := c.isOpen_inter_preimage_symm hUW_open
  have hev_eval : ∀ (y : Zreg) (z : ComplexPoints (subvarietyToSpecC toSpecC η)),
      ComplexPoints.map (subvarietyIncl η) rfl z = y.val →
      (hz : z.toSchemePoint ∈ UZ) → ∀ Q : MvPolynomial (Fin N) (ULift.{u} ℂ),
        (complexPointEval z UZ hz (((eUi.hom ≫ fP.app Ui).hom) (polyNToAwayEquiv.{u} N i Q))).down =
          evalMvPolyC.{u} (chP (ιP.toFun y)) Q := by
    intro y z hz_eq hzUZ Q
    have hcomp : ιP.toFun y = ComplexPoints.map fP hfP_comm z := by
      change ComplexPoints.map e.hom e.comm y.val = _
      rw [← hz_eq]
      exact (ComplexPoints.map_comp (subvarietyIncl η) e.hom rfl e.comm z).symm
    have hsrc : ComplexPoints.map fP hfP_comm z ∈ projChartSet.{u} N i := hzUZ
    have hsrc' : (ComplexPoints.map fP hfP_comm z).toSchemePoint ∈
        Proj.basicOpen (projGrading.{u} N) (MvPolynomial.X i) := hzUZ
    rw [hcomp, ← complexPointEval_pullback_projChart z N i fP hfP_comm hzUZ]
    have hhom : ULift.ringEquiv.toRingHom.comp
        ((projPointChartRingHom (ComplexPoints.map fP hfP_comm z) i hsrc').comp
          (polyNToAwayEquiv.{u} N i).toRingHom) =
        evalMvPolyC.{u} (chP (ComplexPoints.map fP hfP_comm z)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, evalMvPolyC_C, polyNToAwayEquiv_C]
        change (projPointChartRingHom (ComplexPoints.map fP hfP_comm z) i hsrc'
          (complexToAwayHom.{u} N i r)).down = r.down
        dsimp only [complexToAwayHom, RingHom.coe_comp, Function.comp_apply]
        rw [projPointChartRingHom_fromZero]
        change ((degZeroRingEquiv.{u} N).symm (degZeroRingEquiv.{u} N r)).down = r.down
        rw [(degZeroRingEquiv.{u} N).symm_apply_apply]
      · intro j
        simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, evalMvPolyC_X, polyNToAwayEquiv_X]
        change (projPointChartRingHom (ComplexPoints.map fP hfP_comm z) i hsrc'
          (coordRatio.{u} N i (i.succAbove j))).down =
          chP (ComplexPoints.map fP hfP_comm z) j
        dsimp only [chP]
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hsrc]
        rfl
    exact RingHom.congr_fun hhom Q
  have hs₂_ne : evalMvPolyC.{u} (chP (ιP.toFun y₀)) P_s ≠ 0 := by
    rw [← hev_eval y₀ z₀ hz₀_eq hz₀_UZ P_s, hP_s']
    have hne := (mem_basicOpen_iff_complexPointEval_ne_zero z₀ hz₀_UZ s₂).mp hz₀_W'
    intro h0; exact hne (ULift.ext h0)
  have hev_rat : (evA ∘ c.symm) =ᶠ[𝓝 (c y₀)]
      fun w ↦ evalMvPolyC.{u} (chP (ιP.toFun (c.symm w))) P_p /
        (evalMvPolyC.{u} (chP (ιP.toFun (c.symm w))) P_s) ^ k := by
    filter_upwards [hopen_W.mem_nhds ⟨c.map_source hy₀, by
      change c.symm (c y₀) ∈ U_W
      rw [c.left_inv hy₀]; exact ⟨z₀, hz₀_eq, hz₀_W'⟩⟩] with w hw
    obtain ⟨z, hz_eq, hzW⟩ := hw.2
    have hzV : z.toSchemePoint ∈ V := hW_le_V hzW
    have hzUZ : z.toSchemePoint ∈ UZ := hW_le_UZ hzW
    change evA (c.symm w) = _
    rw [hevA (c.symm w) z hz_eq hzV]
    have hmul_W := congrArg (fun t : Γ(Z, W) ↦ (complexPointEval z W hzW t).down) hp_eq
    rw [map_mul] at hmul_W
    change ((complexPointEval z W hzW (resW_V a)) *
        (complexPointEval z W hzW (resW_UZ (s₂ ^ k)))).down =
      (complexPointEval z W hzW (resW_UZ p_sec)).down at hmul_W
    rw [complexPointEval_res z hW_le_V hzW, complexPointEval_res z hW_le_UZ hzW,
      complexPointEval_res z hW_le_UZ hzW] at hmul_W
    change (complexPointEval z V hzV a).down * (complexPointEval z UZ hzUZ (s₂ ^ k)).down =
      (complexPointEval z UZ hzUZ p_sec).down at hmul_W
    rw [map_pow] at hmul_W
    have hpow_down : ((complexPointEval z UZ hzUZ s₂) ^ k).down =
        (complexPointEval z UZ hzUZ s₂).down ^ k :=
      (ULift.ringEquiv (R := ℂ)).toRingHom.map_pow (complexPointEval z UZ hzUZ s₂) k
    rw [hpow_down, ← hP_p', ← hP_s', hev_eval (c.symm w) z hz_eq hzUZ P_p,
      hev_eval (c.symm w) z hz_eq hzUZ P_s] at hmul_W
    have hden_ne : evalMvPolyC.{u} (chP (ιP.toFun (c.symm w))) P_s ≠ 0 := by
      rw [← hev_eval (c.symm w) z hz_eq hzUZ P_s, hP_s']
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero z hzUZ s₂).mp hzW
      intro h0; exact hne (ULift.ext h0)
    exact eq_div_of_mul_eq (pow_ne_zero k hden_ne) hmul_W
  have hnum_cd : ContDiffAt ℂ ω (fun w ↦ evalMvPolyC.{u} (chP (ιP.toFun (c.symm w))) P_p) (c y₀) :=
    (contDiff_evalMvPolyC P_p).contDiffAt.comp (c y₀) hcoord_cd
  have hden_cd :
      ContDiffAt ℂ ω (fun w ↦ (evalMvPolyC.{u} (chP (ιP.toFun (c.symm w))) P_s) ^ k) (c y₀) :=
    ((contDiff_evalMvPolyC P_s).contDiffAt.comp (c y₀) hcoord_cd).pow k
  have hden_ne0 : (evalMvPolyC.{u} (chP (ιP.toFun (c.symm (c y₀)))) P_s) ^ k ≠ 0 := by
    rw [c.left_inv hy₀]; exact pow_ne_zero k hs₂_ne
  exact (hnum_cd.div hden_cd hden_ne0).congr_of_eventuallyEq hev_rat

/-- Uniqueness of `ComplexPoints` inside an affine open `U`: two `ℂ`-points in `U` with identical
regular-function evaluations `Γ(Z, U) → ULift ℂ` are equal! -/
private lemma pm_complexPoint_eq_of_eval_eq {Z : Scheme.{u}} {toSpecC : Z ⟶ SpecComplex.{u}}
    {U : Z.Opens} (hU : IsAffineOpen U) (z₁ z₂ : ComplexPoints toSpecC)
    (hz₁ : z₁.toSchemePoint ∈ U) (hz₂ : z₂.toSchemePoint ∈ U)
    (heq : ∀ a : Γ(Z, U), complexPointEval z₁ U hz₁ a = complexPointEval z₂ U hz₂ a) :
    z₁ = z₂ := by
  let eTop := Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))
  have hlift_eq : ∀ (z : ComplexPoints toSpecC) (hz : z.toSchemePoint ∈ U),
      ∃ zL : SpecComplex.{u} ⟶ Spec Γ(Z, U),
        zL ≫ hU.fromSpec = z.val ∧
        ∀ a : Γ(Z, U), (Spec.preimage zL).hom a = complexPointEval z U hz a := by
    intro z hz
    have hsub : Set.range z.val.base ⊆ Set.range hU.fromSpec.base := by
      rw [hU.range_fromSpec]
      rintro _ ⟨pt, rfl⟩
      obtain rfl : pt = default := Subsingleton.elim pt default
      exact hz
    let zL : SpecComplex.{u} ⟶ Spec Γ(Z, U) := IsOpenImmersion.lift hU.fromSpec z.val hsub
    have hfac : zL ≫ hU.fromSpec = z.val := IsOpenImmersion.lift_fac hU.fromSpec z.val hsub
    refine ⟨zL, hfac, fun a ↦ ?_⟩
    have hpre : Spec.preimage zL = (Scheme.ΓSpecIso Γ(Z, U)).inv ≫ zL.appTop ≫ eTop.hom := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (Spec.preimage zL)
      rw [Spec.map_preimage] at hnat
      rw [← Category.assoc, ← hnat, Category.assoc, eTop.inv_hom_id, Category.comp_id]
    have hfrom : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
        (Scheme.ΓSpecIso Γ(Z, U)).inv := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc]
      have hmap : (Spec Γ(Z, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
          (Spec Γ(Z, U)).presheaf.map (homOfLE hU.fromSpec_preimage_self.ge).op =
          𝟙 Γ(Spec Γ(Z, U), ⊤) := by
        rw [← Functor.map_comp]
        exact (Spec Γ(Z, U)).presheaf.map_id (Opposite.op ⊤)
      rw [hmap, Category.comp_id]
    have hle : ⊤ ≤ z.val ⁻¹ᵁ U := fun pt _ ↦ by
      obtain rfl : pt = default := Subsingleton.elim pt default; exact hz
    have hle' : ⊤ ≤ (zL ≫ hU.fromSpec) ⁻¹ᵁ U := by rw [hfac]; exact hle
    have hcomp : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ zL.appTop =
        z.val.appLE U ⊤ hle := by
      have h1 : (zL ≫ hU.fromSpec).appLE U ⊤ hle' =
          hU.fromSpec.app U ≫ zL.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ hle' :=
        Scheme.Hom.comp_appLE zL hU.fromSpec U ⊤ hle'
      have h2 : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ zL.appTop =
          (zL ≫ hU.fromSpec).appLE U ⊤ hle' := by
        rw [h1, Scheme.Hom.appLE, Category.assoc]
        congr 1
        exact zL.naturality (homOfLE hU.fromSpec_preimage_self.ge).op
      rw [h2]
      have hcongr : ∀ {f₁ f₂ : SpecComplex.{u} ⟶ Z} (hf : f₁ = f₂) (e₁ : ⊤ ≤ f₁ ⁻¹ᵁ U)
          (e₂ : ⊤ ≤ f₂ ⁻¹ᵁ U), f₁.appLE U ⊤ e₁ = f₂.appLE U ⊤ e₂ := by
        rintro _ _ rfl _ _; rfl
      exact hcongr hfac hle' hle
    rw [hpre, ← hfrom, ← Category.assoc, hcomp]
    rfl
  obtain ⟨zL₁, hfac₁, hpre₁⟩ := hlift_eq z₁ hz₁
  obtain ⟨zL₂, hfac₂, hpre₂⟩ := hlift_eq z₂ hz₂
  have hpre_eq : Spec.preimage zL₁ = Spec.preimage zL₂ := by
    apply ConcreteCategory.hom_ext
    intro a; rw [hpre₁ a, hpre₂ a, heq a]
  have hzL_eq : zL₁ = zL₂ := by
    rw [← Spec.map_preimage zL₁, ← Spec.map_preimage zL₂, hpre_eq]
  apply Subtype.ext
  rw [← hfac₁, ← hfac₂, hzL_eq]

/-- Local holomorphic simple-root branches for a monic family of polynomials `P_w(T)` whose
coefficients are `ContDiffAt ℂ ω` at `w₀` and separable at `w₀`. -/
private lemma pm_local_holomorphic_roots_at {n m : ℕ} (hm : 1 ≤ m)
    (a : ℕ → (Fin n → ℂ) → ℂ) (w₀ : Fin n → ℂ)
    (ha_cd : ∀ k < m, ContDiffAt ℂ ω (a k) w₀)
    (ha_monic : ∀ w, a m w = 1)
    (hsep : (∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (a k w₀)).Separable) :
    let Pw : (Fin n → ℂ) → Polynomial ℂ :=
      fun w ↦ ∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (a k w)
    ∃ (r : ℝ) (t₀ : Fin m → ℂ) (ε : Fin m → ℝ) (ρ : Fin m → (Fin n → ℂ) → ℂ),
      0 < r ∧
      (∀ j : Fin m, 0 < ε j) ∧
      (Pairwise fun i j : Fin m ↦
        Disjoint (Metric.ball (t₀ i) (ε i)) (Metric.ball (t₀ j) (ε j))) ∧
      (∀ j : Fin m, ContDiffOn ℂ ω (ρ j) (Metric.ball w₀ r)) ∧
      (∀ j : Fin m, ∀ w ∈ Metric.ball w₀ r, ρ j w ∈ Metric.ball (t₀ j) (ε j)) ∧
      (∀ j : Fin m, ∀ w ∈ Metric.ball w₀ r, (Pw w).eval (ρ j w) = 0) ∧
      (∀ w ∈ Metric.ball w₀ r, ∀ t : ℂ, (Pw w).eval t = 0 ↔ ∃ j : Fin m, t = ρ j w) := by
  classical
  intro Pw
  have hPw_coeff : ∀ w k, (Pw w).coeff k = if k ≤ m then a k w else 0 := fun w k ↦ by
    change Polynomial.lcoeff ℂ k (∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (a j w)) = _
    rw [map_sum]
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    · rw [Finset.sum_eq_zero]
      · simp [hk]
      · intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hjm)
        simp [Polynomial.coeff_monomial, hjk]
  have hPw_deg : ∀ w, (Pw w).natDegree = m := fun w ↦ by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hPw_coeff]; simp [not_le.mpr hk]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hPw_coeff]; simp [ha_monic w]
  have hPw_monic : ∀ w, (Pw w).Monic := fun w ↦ by
    change (Pw w).coeff (Pw w).natDegree = 1
    rw [hPw_deg, hPw_coeff]; simp [ha_monic w]
  have hcard : (Pw w₀).roots.card = m := by
    rw [← hPw_deg w₀]
    exact ((IsAlgClosed.splits (Pw w₀)).natDegree_eq_card_roots).symm
  have hnodup : (Pw w₀).roots.Nodup := Polynomial.nodup_roots hsep
  let rootsFin : Finset ℂ := (Pw w₀).roots.toFinset
  have hcard_fin : rootsFin.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let eRoot : Fin m ≃ rootsFin := (Fintype.equivFinOfCardEq (by simp [hcard_fin])).symm
  let t₀ : Fin m → ℂ := fun j ↦ (eRoot j).val
  have ht₀_inj : Function.Injective t₀ := fun i j h ↦ eRoot.injective (Subtype.ext h)
  have ht₀_root : ∀ j : Fin m, (Pw w₀).eval (t₀ j) = 0 := fun j ↦
    (Polynomial.mem_roots (hPw_monic w₀).ne_zero).mp (Multiset.mem_toFinset.mp (eRoot j).prop)
  have ht₀_deriv : ∀ j : Fin m, (Pw w₀).derivative.eval (t₀ j) ≠ 0 := by
    change (Pw w₀).Separable at hsep
    obtain ⟨u, v, huv⟩ := hsep
    intro j h0
    have hev := congrArg (Polynomial.eval (t₀ j)) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ht₀_root j, h0,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  let F : (Fin n → ℂ) × ℂ → ℂ := fun wt ↦ (Pw wt.1).eval wt.2
  have hF_eq : ∀ wt : (Fin n → ℂ) × ℂ,
      F wt = ∑ k ∈ Finset.range (m + 1), a k wt.1 * wt.2 ^ k := fun wt ↦ by
    change Polynomial.evalRingHom wt.2
      (∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (a k wt.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Polynomial.eval_monomial
  have hF_cd : ∀ j : Fin m, ContDiffAt ℂ ω F (w₀, t₀ j) := fun j ↦ by
    have hfun : F = fun wt : (Fin n → ℂ) × ℂ ↦
        ∑ k ∈ Finset.range (m + 1), a k wt.1 * wt.2 ^ k := funext hF_eq
    rw [hfun]
    refine ContDiffAt.sum fun k hk ↦ ?_
    have hak : ContDiffAt ℂ ω (fun wt : (Fin n → ℂ) × ℂ ↦ a k wt.1) (w₀, t₀ j) := by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases lt_or_eq_of_le hk_le with hlt | hk_eq
      · exact (ha_cd k hlt).comp (w₀, t₀ j) contDiffAt_fst
      · have hc : (fun wt : (Fin n → ℂ) × ℂ ↦ a k wt.1) = fun _ ↦ 1 :=
          funext fun wt ↦ by rw [hk_eq]; exact ha_monic wt.1
        rw [hc]; exact contDiffAt_const
    exact hak.mul (contDiffAt_snd.pow k)
  have hF_inv : ∀ j : Fin m,
      (fderiv ℂ F (w₀, t₀ j) ∘L ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).IsInvertible := fun j ↦ by
    have hcomp_has :
        HasDerivAt (fun t : ℂ ↦ F (w₀, t)) ((Pw w₀).derivative.eval (t₀ j)) (t₀ j) :=
      (Pw w₀).hasDerivAt (t₀ j)
    have hF_has : HasFDerivAt F (fderiv ℂ F (w₀, t₀ j)) (w₀, t₀ j) :=
      ((hF_cd j).differentiableAt (by simp)).hasFDerivAt
    have hinr_has : HasDerivAt (fun t : ℂ ↦ ((w₀, t) : (Fin n → ℂ) × ℂ)) (0, (1 : ℂ)) (t₀ j) :=
      (hasDerivAt_const (t₀ j) w₀).prodMk (hasDerivAt_id (t₀ j))
    have hval : fderiv ℂ F (w₀, t₀ j) (0, (1 : ℂ)) = (Pw w₀).derivative.eval (t₀ j) :=
      (hF_has.comp_hasDerivAt (t₀ j) hinr_has).unique hcomp_has
    have hne := ht₀_deriv j
    let c := (Pw w₀).derivative.eval (t₀ j)
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℂ ℂ) ?_ ?_
    · apply ContinuousLinearMap.ext; intro t
      change (fderiv ℂ F (w₀, t₀ j)) (0, c⁻¹ * t) = t
      have hsm : ((0 : Fin n → ℂ), c⁻¹ * t) = (c⁻¹ * t) • ((0 : Fin n → ℂ), (1 : ℂ)) := by
        ext <;> simp
      rw [hsm, map_smul, hval, smul_eq_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · apply ContinuousLinearMap.ext; intro t
      change c⁻¹ * (fderiv ℂ F (w₀, t₀ j)) (0, t) = t
      have hsm : ((0 : Fin n → ℂ), t) = t • ((0 : Fin n → ℂ), (1 : ℂ)) := by ext <;> simp
      rw [hsm, map_smul, hval, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  have hbranch : ∀ j : Fin m,
      ∃ (rj εj : ℝ) (ρj : (Fin n → ℂ) → ℂ),
        0 < rj ∧ 0 < εj ∧
        (∀ i : Fin m, i ≠ j → εj ≤ dist (t₀ j) (t₀ i) / 2) ∧
        ContDiffOn ℂ ω ρj (Metric.ball w₀ rj) ∧
        (∀ w ∈ Metric.ball w₀ rj, ρj w ∈ Metric.ball (t₀ j) εj) ∧
        (∀ w ∈ Metric.ball w₀ rj, F (w, ρj w) = 0) := fun j ↦ by
    have hcd_at := hF_cd j
    have hinv := hF_inv j
    let ρj : (Fin n → ℂ) → ℂ := hcd_at.implicitFunction (by simp) hinv
    have hρ0 : ρj w₀ = t₀ j := hcd_at.implicitFunction_apply_self (by simp) hinv
    have hρ_cd : ContDiffAt ℂ ω ρj w₀ := hcd_at.contDiffAt_implicitFunction (by simp) hinv
    have hρ_iff : ∀ᶠ wt in 𝓝 (w₀, t₀ j), F wt = F (w₀, t₀ j) ↔ ρj wt.1 = wt.2 :=
      hcd_at.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    rw [show F (w₀, t₀ j) = 0 from ht₀_root j, nhds_prod_eq, Filter.eventually_prod_iff] at hρ_iff
    obtain ⟨p, hp, q, hq, hpq⟩ := hρ_iff
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hp
    obtain ⟨ε₁, hε₁, hball₂⟩ := Metric.eventually_nhds_iff.mp hq
    let other : Finset (Fin m) := Finset.univ.erase j
    have hsep_ε : ∃ εj > 0, εj ≤ ε₁ ∧ ∀ i : Fin m, i ≠ j → εj ≤ dist (t₀ j) (t₀ i) / 2 := by
      by_cases hemp : other.Nonempty
      · let dmin : ℝ := other.inf' hemp fun i ↦ dist (t₀ j) (t₀ i) / 2
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          exact div_pos (dist_pos.mpr fun h ↦ Finset.ne_of_mem_erase hi (ht₀_inj h.symm)) two_pos
        refine ⟨min ε₁ dmin, lt_min hε₁ hdmin_pos, min_le_left _ _, fun i hij ↦ ?_⟩
        exact (min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
      · refine ⟨ε₁, hε₁, le_rfl, fun i hij ↦ ?_⟩
        exact (hemp ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩).elim
    obtain ⟨εj, hεj, hεj_le, hεj_sep⟩ := hsep_ε
    obtain ⟨r₂, hr₂, hball_cd⟩ := Metric.eventually_nhds_iff.mp
      (hρ_cd.eventually (by simp : (ω : WithTop ℕ∞) ≠ ∞))
    obtain ⟨r₃, hr₃, hball_in⟩ := Metric.eventually_nhds_iff.mp
      (hρ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (by rw [hρ0]; exact Metric.mem_ball_self hεj)))
    let rj : ℝ := min r₁ (min r₂ r₃)
    have hrj : 0 < rj := lt_min hr₁ (lt_min hr₂ hr₃)
    refine ⟨rj, εj, ρj, hrj, hεj, hεj_sep, ?_, ?_, ?_⟩
    · intro w hw
      have hw2 : dist w w₀ < r₂ :=
        (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact (hball_cd hw2).contDiffWithinAt
    · intro w hw
      have hw3 : dist w w₀ < r₃ :=
        (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact hball_in hw3
    · intro w hw
      have hw1 : dist w w₀ < r₁ := (Metric.mem_ball.mp hw).trans_le (min_le_left _ _)
      have hw3 : dist w w₀ < r₃ :=
        (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hρ_dist : dist (ρj w) (t₀ j) < ε₁ :=
        (Metric.mem_ball.mp (hball_in hw3)).trans_le hεj_le
      exact (hpq (hball₁ hw1) (hball₂ hρ_dist)).mpr rfl
  choose rj ε ρ hrj hε hε_sep hρ_cd hρ_in hρ_zero using hbranch
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let r : ℝ := Finset.univ.inf' hne_fin rj
  have hr : 0 < r := (Finset.lt_inf'_iff hne_fin).mpr fun j _ ↦ hrj j
  have hr_le : ∀ j : Fin m, r ≤ rj j := fun j ↦ Finset.inf'_le rj (Finset.mem_univ j)
  have hdisj : Pairwise fun i j : Fin m ↦
      Disjoint (Metric.ball (t₀ i) (ε i)) (Metric.ball (t₀ j) (ε j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have h1 := Metric.mem_ball.mp hti
    have h2 := Metric.mem_ball.mp htj
    have h3 := dist_triangle (t₀ i) t (t₀ j)
    rw [dist_comm (t₀ i) t] at h3
    have hεi := hε_sep i j hij.symm
    have hεj := hε_sep j i hij
    rw [dist_comm (t₀ j) (t₀ i)] at hεj
    linarith
  refine ⟨r, t₀, ε, ρ, hr, hε, hdisj,
    fun j ↦ (hρ_cd j).mono (Metric.ball_subset_ball (hr_le j)),
    fun j w hw ↦ hρ_in j w (Metric.ball_subset_ball (hr_le j) hw),
    fun j w hw ↦ hρ_zero j w (Metric.ball_subset_ball (hr_le j) hw), ?_⟩
  intro w hw t
  constructor
  · intro ht
    have hρ_inj : Function.Injective (fun j : Fin m ↦ ρ j w) := by
      intro i j hij
      by_contra hne
      have hij' : ρ i w = ρ j w := hij
      exact Set.disjoint_left.mp (hdisj hne)
        (hρ_in i w (Metric.ball_subset_ball (hr_le i) hw))
        (by rw [hij']; exact hρ_in j w (Metric.ball_subset_ball (hr_le j) hw))
    have hsub : Finset.univ.image (fun j : Fin m ↦ ρ j w) ⊆ (Pw w).roots.toFinset := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hPw_monic w).ne_zero).mpr
          (hρ_zero j w (Metric.ball_subset_ball (hr_le j) hw)))
    have hcard_le :
        (Pw w).roots.toFinset.card ≤ (Finset.univ.image (fun j : Fin m ↦ ρ j w)).card := by
      rw [Finset.card_image_of_injective _ hρ_inj, Finset.card_univ, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' (Pw w)).trans_eq (hPw_deg w))
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
    have ht_mem : t ∈ (Pw w).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hPw_monic w).ne_zero).mpr ht)
    rw [← heq] at ht_mem
    rcases Finset.mem_image.mp ht_mem with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact hρ_zero j w (Metric.ball_subset_ball (hr_le j) hw)

/-- **Helper 4B-3 — Pure Manifold Degree-`deg` Biholomorphic Covering Integration Formula**:
If `f : M_Y → M_X` is a holomorphic finite covering of degree `deg` (every point `x₀ ∈ M_X` has an
open neighborhood `W` whose preimage splits into `deg` pairwise disjoint open sheets `S j`
biholomorphic to `W` via `f`), then for EVERY compactly supported top-form `α` on `M_X`,
`∫_{M_Y} f^* α = deg · ∫_{M_X} α`! -/
private theorem compactManifoldIntegral_pullback_eq_deg_mul_of_biholomorphic_cover
    {n deg : ℕ} {M_Y M_X : Type u}
    [TopologicalSpace M_Y] [ChartedSpace (Fin n → ℂ) M_Y] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M_Y]
    [T2Space M_Y]
    [TopologicalSpace M_X] [ChartedSpace (Fin n → ℂ) M_X] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M_X]
    [T2Space M_X] :
    letI := isManifold_real_infty n M_Y
    letI := isManifold_real_infty n M_X
    ∀ (f : RealSmoothMap (Fin n → ℂ) (Fin n → ℂ) M_Y M_X)
      (_hholo_f : ∀ (e₁ : OpenPartialHomeomorph M_Y (Fin n → ℂ))
        (_he₁ : e₁ ∈ atlas (Fin n → ℂ) M_Y)
        (e₂ : OpenPartialHomeomorph M_X (Fin n → ℂ)) (_he₂ : e₂ ∈ atlas (Fin n → ℂ) M_X)
        (w : Fin n → ℂ), w ∈ e₁.target → f.toFun (e₁.symm w) ∈ e₂.source →
          DifferentiableAt ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w)
      (_hcover : ∀ x₀ : M_X,
        ∃ (W : Opens M_X) (_ : x₀ ∈ W) (S : Fin deg → Opens M_Y)
          (_ : Pairwise fun i j ↦ Disjoint (S i : Set M_Y) (S j : Set M_Y))
          (_ : f.toFun ⁻¹' (W : Set M_X) = ⋃ j, (S j : Set M_Y))
          (σ : Fin deg → M_X → M_Y),
          (∀ j x, x ∈ W → σ j x ∈ S j ∧ f.toFun (σ j x) = x) ∧
          (∀ j y, y ∈ S j → σ j (f.toFun y) = y) ∧
          (∀ j, ContinuousOn (σ j) (W : Set M_X)) ∧
          (∀ j (cX : OpenPartialHomeomorph M_X (Fin n → ℂ)), cX ∈ atlas (Fin n → ℂ) M_X →
            ∀ (cY : OpenPartialHomeomorph M_Y (Fin n → ℂ)), cY ∈ atlas (Fin n → ℂ) M_Y →
            ContDiffOn ℝ ∞ (cY ∘ σ j ∘ cX.symm)
              (cX.target ∩ cX.symm ⁻¹' ((W : Set M_X) ∩ σ j ⁻¹' cY.source))))
      (α : CompactCInfForm (Fin n → ℂ) M_X (2 * n))
      (fα : CompactCInfForm (Fin n → ℂ) M_Y (2 * n))
      (_hfα : fα.val = realCInfPullbackForm f (2 * n) α.val),
      compactManifoldIntegral n M_Y fα = (deg : ℂ) * compactManifoldIntegral n M_X α := by
  classical
  let _ := isManifold_real_infty n M_Y
  let _ := isManifold_real_infty n M_X
  intro f hholo_f hcover α fα hfα
  obtain ⟨K, hK, hαK⟩ := α.prop
  -- Build a finite smooth partition of unity covering `K` subordinate to evenly covered opens!
  have hlocal : ∀ x : M_X,
      ∃ (W : Opens M_X) (S : Fin deg → Opens M_Y)
        (_ : Pairwise fun i j ↦ Disjoint (S i : Set M_Y) (S j : Set M_Y))
        (_ : f.toFun ⁻¹' (W : Set M_X) = ⋃ j, (S j : Set M_Y))
        (σ : Fin deg → M_X → M_Y)
        (_ : ∀ j y, y ∈ W → σ j y ∈ S j ∧ f.toFun (σ j y) = y)
        (_ : ∀ j y, y ∈ S j → σ j (f.toFun y) = y)
        (_ : ∀ j, ContinuousOn (σ j) (W : Set M_X))
        (_ : ∀ j (cX : OpenPartialHomeomorph M_X (Fin n → ℂ)), cX ∈ atlas (Fin n → ℂ) M_X →
          ∀ (cY : OpenPartialHomeomorph M_Y (Fin n → ℂ)), cY ∈ atlas (Fin n → ℂ) M_Y →
          ContDiffOn ℝ ∞ (cY ∘ σ j ∘ cX.symm)
            (cX.target ∩ cX.symm ⁻¹' ((W : Set M_X) ∩ σ j ⁻¹' cY.source)))
        (g : M_X → ℝ) (L V : Set M_X),
        IsCompact L ∧ L ⊆ (W : Set M_X) ∧ Function.support g ⊆ L ∧
        (∀ y, 0 ≤ g y) ∧
        (∀ e' ∈ atlas (Fin n → ℂ) M_X, ContDiffOn ℝ ∞ (g ∘ e'.symm) e'.target) ∧
        IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, 0 < g y := by
    intro x
    obtain ⟨W, hxW, S, hS_disj, hS_pre, σ, hσ_mem, hσ_left, hσ_cont, hσ_cd⟩ := hcover x
    let e := chartAt (Fin n → ℂ) x
    have he : e ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ _
    have hx_src : x ∈ e.source := mem_chart_source _ _
    let x₀ : EuclideanSpace ℝ (Fin (2 * n)) := (eucCoordEquiv n).symm (e x)
    have hopen_pre : IsOpen ((eucCoordEquiv n) ⁻¹' (e.target ∩ e.symm ⁻¹' (W : Set M_X))) :=
      (e.isOpen_inter_preimage_symm W.isOpen).preimage (eucCoordEquiv n).continuous
    have hx₀_mem : x₀ ∈ (eucCoordEquiv n) ⁻¹' (e.target ∩ e.symm ⁻¹' (W : Set M_X)) := by
      change (eucCoordEquiv n) ((eucCoordEquiv n).symm (e x)) ∈ e.target ∩ e.symm ⁻¹' (W : Set M_X)
      rw [(eucCoordEquiv n).apply_symm_apply]
      refine ⟨e.map_source hx_src, ?_⟩
      change e.symm (e x) ∈ W; rw [e.left_inv hx_src]; exact hxW
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre x₀ hx₀_mem
    let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let g : M_X → ℝ := fun y ↦ if y ∈ e.source then χ ((eucCoordEquiv n).symm (e y)) else 0
    let L : Set M_X := e.symm '' ((eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2))
    have hcb_sub : (eucCoordEquiv n) '' Metric.closedBall x₀ (r / 2) ⊆
        e.target ∩ e.symm ⁻¹' (W : Set M_X) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hr_sub (Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hz]))
    have hL_comp : IsCompact L :=
      ((isCompact_closedBall x₀ (r / 2)).image (eucCoordEquiv n).continuous).image_of_continuousOn
        (e.continuousOn_symm.mono (hcb_sub.trans Set.inter_subset_left))
    have hL_sub_e : L ⊆ e.source := by
      rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hcb_sub hw).1
    have hL_sub_W : L ⊆ (W : Set M_X) := by
      rintro _ ⟨w, hw, rfl⟩; exact (hcb_sub hw).2
    have hsupp_g : Function.support g ⊆ L := by
      intro y hy
      rw [Function.mem_support] at hy
      by_cases hys : y ∈ e.source
      · dsimp only [g] at hy; simp only [hys, ↓reduceIte] at hy
        have hdist : dist ((eucCoordEquiv n).symm (e y)) x₀ ≤ r / 2 := by
          by_contra hlt; push Not at hlt
          exact hy (χ.zero_of_le_dist (le_of_lt hlt))
        exact ⟨e y, ⟨(eucCoordEquiv n).symm (e y), Metric.mem_closedBall.mpr hdist,
          (eucCoordEquiv n).apply_symm_apply _⟩, e.left_inv hys⟩
      · dsimp only [g] at hy; simp [hys] at hy
    have hnonneg : ∀ y, 0 ≤ g y := fun y ↦ by
      dsimp only [g]; split_ifs
      · exact χ.nonneg
      · exact le_rfl
    have hcd : ∀ e' ∈ atlas (Fin n → ℂ) M_X, ContDiffOn ℝ ∞ (g ∘ e'.symm) e'.target := by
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
      · have hnotL : e'.symm w ∉ L := fun hL ↦ hmem ⟨hw, hL_sub_e hL⟩
        have hopen_c : IsOpen (e'.target ∩ e'.symm ⁻¹' Lᶜ) :=
          e'.isOpen_inter_preimage_symm hL_comp.isClosed.isOpen_compl
        have hev : (g ∘ e'.symm) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hopen_c.mem_nhds ⟨hw, hnotL⟩] with z hz
          by_contra hne; exact hz.2 (hsupp_g hne)
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    let V : Set M_X := e.source ∩ e ⁻¹' ((eucCoordEquiv n).symm ⁻¹' Metric.ball x₀ (r / 4))
    have hV_open : IsOpen V :=
      e.isOpen_inter_preimage (Metric.isOpen_ball.preimage (eucCoordEquiv n).symm.continuous)
    have hxV : x ∈ V := ⟨hx_src, by
      simpa [x₀, Metric.mem_ball] using (by positivity : (0 : ℝ) < r / 4)⟩
    have hpos : ∀ y ∈ V, 0 < g y := fun y hy ↦ by
      dsimp only [g]; simp only [hy.1, ↓reduceIte]
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)]; exact zero_lt_one
    exact ⟨W, S, hS_disj, hS_pre, σ, hσ_mem, hσ_left, hσ_cont, hσ_cd,
      g, L, V, hL_comp, hL_sub_W, hsupp_g, hnonneg, hcd, hV_open, hxV, hpos⟩
  choose W S hS_disj hS_pre σ hσ_mem hσ_left hσ_cont hσ_cd
    g L V hL_comp hL_sub hsupp_g hnonneg hcd hV_open hxV hpos using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  let eIdx : Fin s.card ≃ { x : M_X // x ∈ s } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let SumG : M_X → ℝ := fun y ↦ ∑ l : Fin s.card, g (eIdx l).val y
  have hSumG_cont : Continuous SumG := by
    rw [continuous_iff_continuousAt]; intro y
    let e0 := chartAt (Fin n → ℂ) y
    have he0 : e0 ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ _
    have hy0 : y ∈ e0.source := mem_chart_source _ _
    have hS_cd : ContDiffOn ℝ ∞ (SumG ∘ e0.symm) e0.target := by
      have hsum : (SumG ∘ e0.symm) = fun w ↦ ∑ l : Fin s.card, (g (eIdx l).val ∘ e0.symm) w :=
        funext fun _ ↦ rfl
      rw [hsum]; exact ContDiffOn.sum fun l _ ↦ hcd (eIdx l).val e0 he0
    refine ((hS_cd.contDiffAt (e0.open_target.mem_nhds (e0.map_source hy0))).continuousAt.comp
      (e0.continuousAt hy0)).congr ?_
    filter_upwards [e0.open_source.mem_nhds hy0] with z hz
    change SumG (e0.symm (e0 z)) = SumG z; rw [e0.left_inv hz]
  let Hood : Set M_X := { y | 0 < SumG y }
  have hHood_open : IsOpen Hood := isOpen_lt continuous_const hSumG_cont
  have hK_hood : K ⊆ Hood := fun y hy ↦ by
    obtain ⟨x, hx_s, hyV⟩ := Set.mem_iUnion₂.mp (hs hy)
    let l₀ : Fin s.card := eIdx.symm ⟨x, hx_s⟩
    have hl₀ : (eIdx l₀).val = x := congrArg Subtype.val (eIdx.apply_symm_apply ⟨x, hx_s⟩)
    exact Finset.sum_pos' (fun l _ ↦ hnonneg (eIdx l).val y)
      ⟨l₀, Finset.mem_univ l₀, by rw [hl₀]; exact hpos x y hyV⟩
  let ρ : Fin s.card → M_X → ℝ := fun l y ↦ g (eIdx l).val y / SumG y
  have hρ_cd : ∀ l e' (_he' : e' ∈ atlas (Fin n → ℂ) M_X),
      ContDiffOn ℝ ∞ (ρ l ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' Hood) := fun l e' he' ↦ by
    have hnum : ContDiffOn ℝ ∞ ((g (eIdx l).val) ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' Hood) :=
      (hcd (eIdx l).val e' he').mono Set.inter_subset_left
    have hden : ContDiffOn ℝ ∞ (SumG ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' Hood) := by
      have hsum : (SumG ∘ e'.symm) = fun w ↦ ∑ j : Fin s.card, (g (eIdx j).val ∘ e'.symm) w :=
        funext fun _ ↦ rfl
      rw [hsum]
      exact (ContDiffOn.sum fun j _ ↦ hcd (eIdx j).val e' he').mono Set.inter_subset_left
    exact hnum.div hden fun w hw ↦ ne_of_gt hw.2
  have hρ_sum : ∀ y ∈ Hood, ∑ l : Fin s.card, ρ l y = 1 := fun y hy ↦ by
    dsimp only [ρ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hy)
  let αCInf : CInfDifferentialForm n M_X (2 * n) := (cinfFormEquivReal n M_X (2 * n)).symm α.val
  have hαK' : ∀ (e : OpenPartialHomeomorph M_X (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M_X)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K → αCInf.inChart e he w = 0 :=
    fun e he w hw hnot ↦ CompactCInfForm.vanish_inChart hαK e he hw hnot
  have hpiece_supp : ∀ l : Fin s.card, ∀ x ∉ K ∩ L (eIdx l).val,
      ∀ (e : OpenPartialHomeomorph M_X (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M_X),
        x ∈ e.source →
        (cinfFormEquivReal n M_X (2 * n)
          (compactCInfSmul (ρ l) Hood K hHood_open hK hK_hood (hρ_cd l) αCInf hαK')).inChart
            e he (e x) = 0 := fun l x hx e he hxe ↦ by
    change (compactCInfSmul (ρ l) Hood K hHood_open hK hK_hood (hρ_cd l) αCInf hαK').inChart
      e he (e x) = 0
    rw [compactCInfSmul_inChart_of_mem (e.map_source hxe), e.left_inv hxe]
    by_cases hxK : x ∈ K
    · have hxL : x ∉ L (eIdx l).val := fun h ↦ hx ⟨hxK, h⟩
      have hg0 : g (eIdx l).val x = 0 := by by_contra hne; exact hxL (hsupp_g _ hne)
      have hρ0 : ρ l x = 0 := by dsimp only [ρ]; rw [hg0, zero_div]
      rw [hρ0, Complex.ofReal_zero]; ext _; simp
    · rw [show αCInf.inChart e he (e x) = 0 from hαK x hxK e he hxe]; ext _; simp
  let pieceX : Fin s.card → CompactCInfForm (Fin n → ℂ) M_X (2 * n) := fun l ↦
    ⟨cinfFormEquivReal n M_X (2 * n)
      (compactCInfSmul (ρ l) Hood K hHood_open hK hK_hood (hρ_cd l) αCInf hαK'),
      ⟨K ∩ L (eIdx l).val, hK.inter_right (hL_comp (eIdx l).val).isClosed, hpiece_supp l⟩⟩
  have hsum_eval_M : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
      [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M] [T2Space M] {ι : Type} (t : Finset ι)
      (F : ι → CompactCInfForm (Fin n → ℂ) M (2 * n))
      (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ),
      (∑ i ∈ t, F i).val.inChart e he w = ∑ i ∈ t, (F i).val.inChart e he w := by
    intro M _ _ _ _ ι t F e he w
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, RealCInfForm.inChart_add,
        ih]
  have hα_sum : α = ∑ l : Fin s.card, pieceX l := by
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    rw [hsum_eval_M]
    by_cases hw : w ∈ e.target
    · simp_rw [pieceX]
      change α.val.inChart e he w = ∑ l : Fin s.card,
        (compactCInfSmul (ρ l) Hood K hHood_open hK hK_hood (hρ_cd l) αCInf hαK').inChart e he w
      simp_rw [compactCInfSmul_inChart_of_mem hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ K
      · rw [hρ_sum (e.symm w) (hK_hood hmem), Complex.ofReal_one, one_smul]; rfl
      · rw [hαK' e he w hw hmem, smul_zero]; exact CompactCInfForm.vanish_inChart hαK e he hw hmem
    · rw [α.val.zero_outside e he w hw]
      exact (Finset.sum_eq_zero fun l _ ↦ (pieceX l).val.zero_outside e he w hw).symm
  -- For each piece `l` (supported in `W_l`) and each sheet `j : Fin deg` (`S_{l,j} ≃ W_l`),
  -- restrict `pieceX l` to `W_l`, pull back via biholomorphism `f_{l,j} : S_{l,j} → W_l`,
  -- and extend by zero to `M_Y`!
  let pieceW : ∀ l : Fin s.card, CompactCInfForm (Fin n → ℂ) (W (eIdx l).val) (2 * n) := fun l ↦
    restrictCompactCInfForm (W (eIdx l).val) (pieceX l).val
      (hK.inter_right (hL_comp (eIdx l).val).isClosed)
      (Set.inter_subset_right.trans (hL_sub (eIdx l).val)) (hpiece_supp l)
  let fSheet : ∀ (l : Fin s.card) (j : Fin deg),
      RealSmoothMap (Fin n → ℂ) (Fin n → ℂ) (S (eIdx l).val j) (W (eIdx l).val) := fun l j ↦
    RealSmoothMap.codRestrictOpens
      (f.comp (RealSmoothMap.opensSubtypeVal (E := Fin n → ℂ) (S (eIdx l).val j)))
      (W (eIdx l).val)
      (fun y ↦ by
        change y.val ∈ f.toFun ⁻¹' (W (eIdx l).val : Set M_X)
        rw [hS_pre (eIdx l).val]; exact Set.mem_iUnion.mpr ⟨j, y.prop⟩)
  let gSheet : ∀ (l : Fin s.card) (j : Fin deg),
      RealSmoothMap (Fin n → ℂ) (Fin n → ℂ) (W (eIdx l).val) (S (eIdx l).val j) := fun l j ↦
    RealSmoothMap.ofLocalChart
      (fun x : W (eIdx l).val ↦ ⟨σ (eIdx l).val j x.val, (hσ_mem (eIdx l).val j x.val x.prop).1⟩)
      (((hσ_cont (eIdx l).val j).comp_continuous continuous_subtypeVal
        (fun x ↦ x.prop)).subtype_mk _) fun xW ↦ by
      let eX := chartAt (Fin n → ℂ) xW.val
      have heX : eX ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ xW.val
      let xS : S (eIdx l).val j :=
        ⟨σ (eIdx l).val j xW.val, (hσ_mem (eIdx l).val j xW.val xW.prop).1⟩
      let eY := chartAt (Fin n → ℂ) xS.val
      have heY : eY ∈ atlas (Fin n → ℂ) M_Y := chart_mem_atlas _ xS.val
      let eW' := eX.subtypeRestr ⟨xW⟩
      let eS' := eY.subtypeRestr ⟨xS⟩
      refine ⟨eW', chart_mem_atlas _ xW, eS', chart_mem_atlas _ xS,
        mem_chart_source (Fin n → ℂ) xW, mem_chart_source (Fin n → ℂ) xS, ?_⟩
      have hopen_dom : IsOpen (eX.target ∩ eX.symm ⁻¹'
          ((W (eIdx l).val : Set M_X) ∩ σ (eIdx l).val j ⁻¹' eY.source)) :=
        eX.isOpen_inter_preimage_symm
          ((hσ_cont (eIdx l).val j).isOpen_inter_preimage (W (eIdx l).val).isOpen eY.open_source)
      have hcd := (hσ_cd (eIdx l).val j eX heX eY heY).contDiffAt
        (hopen_dom.mem_nhds ⟨eX.map_source (mem_chart_source (Fin n → ℂ) xW.val), by
          rw [eX.left_inv (mem_chart_source (Fin n → ℂ) xW.val)]; exact xW.prop, by
          change σ (eIdx l).val j (eX.symm (eX xW.val)) ∈ eY.source
          rw [eX.left_inv (mem_chart_source (Fin n → ℂ) xW.val)]
          exact mem_chart_source (Fin n → ℂ) xS.val⟩)
      have hcont_g : Continuous (fun x : W (eIdx l).val ↦
          (⟨σ (eIdx l).val j x.val, (hσ_mem (eIdx l).val j x.val x.prop).1⟩ :
            S (eIdx l).val j)) :=
        ((hσ_cont (eIdx l).val j).comp_continuous continuous_subtypeVal
          (fun x ↦ x.prop)).subtype_mk _
      have hopen_sub := eW'.isOpen_inter_preimage_symm (eS'.open_source.preimage hcont_g)
      have hev : (eS' ∘ (fun x : W (eIdx l).val ↦
          (⟨σ (eIdx l).val j x.val, (hσ_mem (eIdx l).val j x.val x.prop).1⟩ :
            S (eIdx l).val j)) ∘ eW'.symm) =ᶠ[𝓝 (eW' xW)]
          (eY ∘ σ (eIdx l).val j ∘ eX.symm) := by
        filter_upwards [hopen_sub.mem_nhds ⟨eW'.map_source (mem_chart_source (Fin n → ℂ) xW), by
          change (⟨σ (eIdx l).val j (eW'.symm (eW' xW)).val, _⟩ : S (eIdx l).val j) ∈ eS'.source
          rw [eW'.left_inv (mem_chart_source (Fin n → ℂ) xW)]
          exact mem_chart_source (Fin n → ℂ) xS⟩] with t ht
        have hsym_t : (eW'.symm t).val = eX.symm t := eX.subtypeRestr_symm_apply ⟨xW⟩ ht.1
        change eY (σ (eIdx l).val j (eW'.symm t).val) = eY (σ (eIdx l).val j (eX.symm t))
        rw [hsym_t]
      exact hcd.congr_of_eventuallyEq hev
  have hleft_S : ∀ l j (y : S (eIdx l).val j), (gSheet l j).toFun ((fSheet l j).toFun y) = y :=
    fun l j y ↦ Subtype.ext (hσ_left (eIdx l).val j y.val y.prop)
  have hright_S : ∀ l j (x : W (eIdx l).val), (fSheet l j).toFun ((gSheet l j).toFun x) = x :=
    fun l j x ↦ Subtype.ext (hσ_mem (eIdx l).val j x.val x.prop).2
  let sheetForm : ∀ (l : Fin s.card) (j : Fin deg),
      CompactCInfForm (Fin n → ℂ) (S (eIdx l).val j) (2 * n) := fun l j ↦
    ⟨realCInfPullbackForm (fSheet l j) (2 * n) (pieceW l).val, by
      obtain ⟨C_W, hC_W, hαW⟩ := (pieceW l).prop
      have hcomp : IsCompact ((fSheet l j).toFun ⁻¹' C_W) := by
        have heq : (fSheet l j).toFun ⁻¹' C_W = (gSheet l j).toFun '' C_W := by
          ext y; constructor
          · intro hy; exact ⟨(fSheet l j).toFun y, hy, hleft_S l j y⟩
          · rintro ⟨x, hx, rfl⟩; rwa [Set.mem_preimage, hright_S l j x]
        rw [heq]; exact hC_W.image (gSheet l j).continuous
      refine ⟨(fSheet l j).toFun ⁻¹' C_W, hcomp, fun y hy eS heS hyeS ↦ ?_⟩
      let eW := chartAt (Fin n → ℂ) ((fSheet l j).toFun y)
      have hsym : eS.symm (eS y) = y := eS.left_inv hyeS
      rw [realCInfPullbackForm_inChart_of_mem (fSheet l j) (pieceW l).val heS
        (chart_mem_atlas _ _) (eS.map_source hyeS)
        (by rw [hsym]; exact mem_chart_source _ _)]
      have h0 := hαW ((fSheet l j).toFun y) hy eW (chart_mem_atlas _ _) (mem_chart_source _ _)
      change ((pieceW l).val.inChart eW (chart_mem_atlas _ _)
        (eW ((fSheet l j).toFun (eS.symm (eS y))))).compContinuousLinearMap
        (fderiv ℝ (eW ∘ (fSheet l j).toFun ∘ eS.symm) (eS y)) = 0
      rw [hsym, h0]; ext _; rfl⟩
  let extPieceY : Fin s.card → CompactCInfForm (Fin n → ℂ) M_Y (2 * n) := fun l ↦
    ∑ j : Fin deg, compactCInfExtendByZeroForm (Fin n → ℂ) (S (eIdx l).val j) (2 * n)
      (sheetForm l j)
  -- Each `extPieceY l` equals `f^* (pieceX l)` on `M_Y`!
  have hext_eq_pb : ∀ l : Fin s.card,
      (extPieceY l).val = realCInfPullbackForm f (2 * n) (pieceX l).val := by
    intro l
    apply RealCInfForm.ext; intro eY heY w
    dsimp only [extPieceY]
    rw [hsum_eval_M]
    by_cases hw : w ∈ eY.target
    · let y : M_Y := eY.symm w
      let eX := chartAt (Fin n → ℂ) (f.toFun y)
      have heX : eX ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ _
      rw [realCInfPullbackForm_inChart_of_mem f (pieceX l).val heY heX hw
        (mem_chart_source _ _)]
      by_cases hfy : f.toFun y ∈ (W (eIdx l).val : Set M_X)
      · have hy_pre : y ∈ ⋃ j : Fin deg, (S (eIdx l).val j : Set M_Y) := by
          rw [← hS_pre (eIdx l).val]; exact hfy
        obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hy_pre
        rw [Finset.sum_eq_single j₀]
        · rw [compactCInfExtendByZeroForm_inChart_of_mem (S (eIdx l).val j₀) (sheetForm l j₀)
            heY hw hj₀]
          let yS : S (eIdx l).val j₀ := ⟨y, hj₀⟩
          let eM := chartAt (Fin n → ℂ) y
          have heM : eM ∈ atlas (Fin n → ℂ) M_Y := chart_mem_atlas _ _
          let eS := eM.subtypeRestr ⟨yS⟩
          have heS : eS ∈ atlas (Fin n → ℂ) (S (eIdx l).val j₀) := chart_mem_atlas _ yS
          let xW : W (eIdx l).val := (fSheet l j₀).toFun yS
          let eW := eX.subtypeRestr ⟨xW⟩
          have heW : eW ∈ atlas (Fin n → ℂ) (W (eIdx l).val) := chart_mem_atlas _ xW
          have hyS_src : yS ∈ eS.source := mem_chart_source _ yS
          have hyS_tgt : eS yS ∈ eS.target := eS.map_source hyS_src
          have hsym_yS : eS.symm (eS yS) = yS := eS.left_inv hyS_src
          have hpbS := realCInfPullbackForm_inChart_of_mem (fSheet l j₀) (pieceW l).val heS heW
            hyS_tgt (by rw [hsym_yS]; exact mem_chart_source _ xW)
          have hpw_eq : (pieceW l).val.inChart eW heW (eW xW) =
              (pieceX l).val.inChart eX heX (eX (f.toFun y)) := by
            have h1 := realCInfPullbackForm_inChart_of_mem
              (RealSmoothMap.opensSubtypeVal (E := Fin n → ℂ) (W (eIdx l).val)) (pieceX l).val
              heW heX (eW.map_source (mem_chart_source _ xW))
              (by rw [eW.left_inv (mem_chart_source _ xW)]; exact mem_chart_source _ (f.toFun y))
            have hev_id : (eX ∘ (RealSmoothMap.opensSubtypeVal (E := Fin n → ℂ)
                (W (eIdx l).val)).toFun ∘ eW.symm) =ᶠ[𝓝 (eW xW)] id := by
              filter_upwards [eW.open_target.mem_nhds (eW.map_source (mem_chart_source _ xW))]
                with t ht
              exact eW.right_inv ht
            rw [hev_id.fderiv_eq, fderiv_id, eW.left_inv (mem_chart_source _ xW)] at h1
            exact h1.trans (by ext _; rfl)
          have hev_fS : (eW ∘ (fSheet l j₀).toFun ∘ eS.symm) =ᶠ[𝓝 (eS yS)]
              (eX ∘ f.toFun ∘ eM.symm) := by
            have ho := eS.isOpen_inter_preimage_symm
              (eW.open_source.preimage (fSheet l j₀).continuous)
            filter_upwards [ho.mem_nhds ⟨hyS_tgt, by
              change (fSheet l j₀).toFun (eS.symm (eS yS)) ∈ eW.source
              rw [hsym_yS]; exact mem_chart_source _ xW⟩] with t ht
            have hsym_t : (eS.symm t).val = eM.symm t := eM.subtypeRestr_symm_apply ⟨yS⟩ ht.1
            change eX (f.toFun (eS.symm t).val) = eX (f.toFun (eM.symm t))
            rw [hsym_t]
          have hd1 : DifferentiableAt ℝ (eX ∘ f.toFun ∘ eM.symm) (eM y) :=
            ((f.contDiffOn_inCharts heM heX).contDiffAt
              ((eM.isOpen_inter_preimage_symm (eX.open_source.preimage f.continuous)).mem_nhds
                ⟨eM.map_source (mem_chart_source _ y), by
                  change f.toFun (eM.symm (eM y)) ∈ eX.source
                  rw [eM.left_inv (mem_chart_source _ y)]; exact mem_chart_source _ _⟩)
              ).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (eM ∘ eY.symm) w :=
            ((chartTransition_contDiffOn_real heY heM).contDiffAt
              ((eY.symm.trans eM).open_source.mem_nhds ⟨hw, mem_chart_source _ y⟩)
              ).differentiableAt (by simp)
          have hev_ch : ((eX ∘ f.toFun ∘ eM.symm) ∘ (eM ∘ eY.symm)) =ᶠ[𝓝 w]
              (eX ∘ f.toFun ∘ eY.symm) := by
            filter_upwards [(eY.symm.trans eM).open_source.mem_nhds ⟨hw, mem_chart_source _ y⟩]
              with t ht
            have ht2 : eY.symm t ∈ eM.source := ht.2
            change eX (f.toFun (eM.symm (eM (eY.symm t)))) = eX (f.toFun (eY.symm t))
            rw [eM.left_inv ht2]
          have hchain : (fderiv ℝ (eX ∘ f.toFun ∘ eM.symm) (eM y)).comp
              (fderiv ℝ (eM ∘ eY.symm) w) = fderiv ℝ (eX ∘ f.toFun ∘ eY.symm) w := by
            change (fderiv ℝ (eX ∘ f.toFun ∘ eM.symm) ((eM ∘ eY.symm) w)).comp
              (fderiv ℝ (eM ∘ eY.symm) w) = _
            rw [← fderiv_comp w hd1 hd2, hev_ch.fderiv_eq]
          change ((sheetForm l j₀).val.inChart eS heS (eS yS)).compContinuousLinearMap
              (fderiv ℝ (eM ∘ eY.symm) w) = _
          rw [show (sheetForm l j₀).val.inChart eS heS (eS yS) =
              ((pieceW l).val.inChart eW heW (eW xW)).compContinuousLinearMap
                (fderiv ℝ (eX ∘ f.toFun ∘ eM.symm) (eM y)) from by
            change (realCInfPullbackForm (fSheet l j₀) (2 * n) (pieceW l).val).inChart eS heS
              (eS yS) = _
            rw [hpbS, hsym_yS, hev_fS.fderiv_eq]; rfl]
          rw [hpw_eq]
          ext v
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
          congr 1; funext k
          exact congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ L (v k)) hchain
        · intro j _ hne
          have hnotj : y ∉ (S (eIdx l).val j : Set M_Y) := fun hj ↦
            Set.disjoint_left.mp (hS_disj (eIdx l).val hne) hj hj₀
          exact compactCInfExtendByZeroForm_inChart_of_notMem (S (eIdx l).val j) (sheetForm l j)
            heY hnotj
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      · have hzero_sum : ∑ j : Fin deg,
            (compactCInfExtendByZeroForm (Fin n → ℂ) (S (eIdx l).val j) (2 * n)
              (sheetForm l j)).val.inChart eY heY w = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnotj : y ∉ (S (eIdx l).val j : Set M_Y) := fun hj ↦ by
            have : y ∈ f.toFun ⁻¹' (W (eIdx l).val : Set M_X) := by
              rw [hS_pre (eIdx l).val]; exact Set.mem_iUnion.mpr ⟨j, hj⟩
            exact hfy this
          exact compactCInfExtendByZeroForm_inChart_of_notMem (S (eIdx l).val j) (sheetForm l j)
            heY hnotj
        have hnotKL : f.toFun y ∉ K ∩ L (eIdx l).val := fun h ↦
          hfy (hL_sub (eIdx l).val h.2)
        have hpx0 := hpiece_supp l (f.toFun y) hnotKL eX heX (mem_chart_source _ _)
        rw [hzero_sum, hpx0]; ext _; rfl
    · rw [(realCInfPullbackForm f (2 * n) (pieceX l).val).zero_outside eY heY w hw]
      exact Finset.sum_eq_zero fun j _ ↦
        (compactCInfExtendByZeroForm (Fin n → ℂ) (S (eIdx l).val j) (2 * n)
          (sheetForm l j)).val.zero_outside eY heY w hw
  have hfα_sum : fα = ∑ l : Fin s.card, extPieceY l := by
    apply Subtype.ext; apply RealCInfForm.ext; intro eY heY w
    rw [hfα, hsum_eval_M]
    simp_rw [hext_eq_pb]
    by_cases hw : w ∈ eY.target
    · let eX := chartAt (Fin n → ℂ) (f.toFun (eY.symm w))
      have heX : eX ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ _
      rw [realCInfPullbackForm_inChart_of_mem f α.val heY heX hw (mem_chart_source _ _)]
      simp_rw [realCInfPullbackForm_inChart_of_mem f (pieceX _).val heY heX hw
        (mem_chart_source _ _)]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.sum_apply]
      have hα_pt : α.val.inChart eX heX (eX (f.toFun (eY.symm w))) =
          ∑ l : Fin s.card, (pieceX l).val.inChart eX heX (eX (f.toFun (eY.symm w))) := by
        rw [← hsum_eval_M, ← hα_sum]
      rw [hα_pt, ContinuousAlternatingMap.sum_apply]
    · rw [(realCInfPullbackForm f (2 * n) α.val).zero_outside eY heY w hw]
      exact (Finset.sum_eq_zero fun l _ ↦
        (realCInfPullbackForm f (2 * n) (pieceX l).val).zero_outside eY heY w hw).symm
  -- Compute the integral piece-by-piece and sheet-by-sheet!
  rw [hfα_sum, map_sum, hα_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [extPieceY]
  rw [map_sum]
  have hsheet_int : ∀ j : Fin deg,
      compactManifoldIntegral n M_Y
          (compactCInfExtendByZeroForm (Fin n → ℂ) (S (eIdx l).val j) (2 * n) (sheetForm l j)) =
        compactManifoldIntegral n M_X (pieceX l) := fun j ↦ by
    rw [compactManifoldIntegral_extendByZero (S (eIdx l).val j) (sheetForm l j)]
    have hbih := compactManifoldIntegral_pullback_eq_of_biholomorphism
      (fSheet l j) (gSheet l j) (hleft_S l j) (hright_S l j)
      (fun eS heS eW heW w hw hfw ↦ by
        rcases heS with ⟨_, ⟨xS, rfl⟩, rfl⟩
        rcases heW with ⟨_, ⟨xW, rfl⟩, rfl⟩
        let eY := chartAt (Fin n → ℂ) xS.val
        have heY : eY ∈ atlas (Fin n → ℂ) M_Y := chart_mem_atlas _ xS.val
        let eX := chartAt (Fin n → ℂ) xW.val
        have heX : eX ∈ atlas (Fin n → ℂ) M_X := chart_mem_atlas _ xW.val
        let eS' := eY.subtypeRestr ⟨xS⟩
        let eW' := eX.subtypeRestr ⟨xW⟩
        have hopen_sub := eS'.isOpen_inter_preimage_symm
          (eW'.open_source.preimage (fSheet l j).continuous)
        have hev : (eW' ∘ (fSheet l j).toFun ∘ eS'.symm) =ᶠ[𝓝 w] (eX ∘ f.toFun ∘ eY.symm) := by
          filter_upwards [hopen_sub.mem_nhds ⟨hw, hfw⟩] with t ht
          have hsym_t : (eS'.symm t).val = eY.symm t := eY.subtypeRestr_symm_apply ⟨xS⟩ ht.1
          change eX (f.toFun (eS'.symm t).val) = eX (f.toFun (eY.symm t))
          rw [hsym_t]
        have hw_eY : w ∈ eY.target := by
          have h1 := eS'.map_target hw
          rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
          rw [← eS'.right_inv hw]; exact eY.map_source h1
        have hfy_src : f.toFun (eY.symm w) ∈ eX.source := by
          have h1 : (fSheet l j).toFun (eS'.symm w) ∈ eW'.source := hfw
          rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
          have hsym_w : (eS'.symm w).val = eY.symm w := eY.subtypeRestr_symm_apply ⟨xS⟩ hw
          change f.toFun (eS'.symm w).val ∈ eX.source at h1
          rwa [hsym_w] at h1
        exact (hev.differentiableAt_iff).mpr (hholo_f eY heY eX heX w hw_eY hfy_src))
      (pieceW l)
    have hsf_int : compactManifoldIntegral n (S (eIdx l).val j) (sheetForm l j) =
        compactManifoldIntegral n (W (eIdx l).val) (pieceW l) :=
      (congrArg (compactManifoldIntegral n (S (eIdx l).val j)) (Subtype.ext rfl)).trans hbih
    rw [hsf_int, ← compactManifoldIntegral_extendByZero (W (eIdx l).val) (pieceW l)]
    congr 1; apply Subtype.ext
    exact extendByZero_restrictCompactCInfForm (W (eIdx l).val) (pieceX l).val
      (hK.inter_right (hL_comp (eIdx l).val).isClosed)
      (Set.inter_subset_right.trans (hL_sub (eIdx l).val)) (hpiece_supp l)
  simp only [hsheet_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Helper 4B-2 — Evenly Covered Holomorphic Neighborhoods on the Étale Open Locus**:
Given the standard monogenic finite étale open pair `(V_X, V_Y, θ, P, u, v)` of Helper 4A at equal
dimension `d_X - p_X = d_Y - p`, the induced holomorphic map `fO : O_Y → O_X` between the
corresponding complex open submanifolds `O_Y ⊆ Z_Y,reg(ℂ)` and `O_X ⊆ Z_X,reg(ℂ)` is a holomorphic
degree-`f.residueDegree η_Y` covering space with smooth local biholomorphic sections! -/
private lemma exists_evenlyCovered_biholomorphic_open_of_etale
    {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [hprojY : IsProjectiveOverSpecC toSpecY] [hprojX : IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) [IsProper f]
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdim : d_X - p_X = d_Y - p)
    (V_X : (subvarietyScheme (f.base η_Y)).Opens) (hVX_aff : IsAffineOpen V_X)
    (hgX_VX : genericPoint (subvarietyScheme (f.base η_Y)) ∈ V_X)
    (hVX_reg : V_X ≤ subvarietySmoothLocus (toSpecC := toSpecX) (f.base η_Y))
    (V_Y : (subvarietyScheme η_Y).Opens) (hVY_aff : IsAffineOpen V_Y)
    (hVY_eq : V_Y = (subvarietyMap f η_Y) ⁻¹ᵁ V_X)
    (hVY_reg : V_Y ≤ subvarietySmoothLocus (toSpecC := toSpecY) η_Y)
    (θ : Γ(subvarietyScheme η_Y, V_Y))
    (P u v : Polynomial Γ(subvarietyScheme (f.base η_Y), V_X))
    (hdeg_pos : 1 ≤ f.residueDegree η_Y)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = f.residueDegree η_Y)
    (hP_eval : P.eval₂ ((subvarietyMap f η_Y).appLE V_X V_Y hVY_eq.le).hom θ = 0)
    (hcop : u * P + v * P.derivative = 1)
    (hsurj : ∀ b : Γ(subvarietyScheme η_Y, V_Y),
      ∃ q : Polynomial Γ(subvarietyScheme (f.base η_Y), V_X),
        q.eval₂ ((subvarietyMap f η_Y).appLE V_X V_Y hVY_eq.le).hom θ = b)
    (hker : ∀ q : Polynomial Γ(subvarietyScheme (f.base η_Y), V_X),
      q.eval₂ ((subvarietyMap f η_Y).appLE V_X V_Y hVY_eq.le).hom θ = 0 → P ∣ q) :
    letI := subvarietySmoothChartedSpace d_Y p toSpecY η_Y hη_Y
    letI := subvarietySmoothIsManifold d_Y p toSpecY η_Y hη_Y
    letI := subvarietySmoothChartedSpace d_X p_X toSpecX (f.base η_Y) hη_X
    letI := subvarietySmoothIsManifold d_X p_X toSpecX (f.base η_Y) hη_X
    let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y
    let ZX_reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) (f.base η_Y)
    ∃ (O_X : Opens ZX_reg) (O_Y : Opens ZY_reg) (fO : O_Y → O_X),
      (O_X : Set ZX_reg) =
        {x | ∃ z : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y)),
          ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl z = x.val ∧
          z.toSchemePoint ∈ V_X} ∧
      (O_Y : Set ZY_reg) =
        {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecY η_Y),
          ComplexPoints.map (subvarietyIncl η_Y) rfl z = y.val ∧
          z.toSchemePoint ∈ V_Y} ∧
      (∀ y : O_Y, (fO y).val.val = ComplexPoints.map f hi y.val.val) ∧
      Continuous fO ∧
      (∀ (cY : OpenPartialHomeomorph O_Y (Fin (d_Y - p) → ℂ)),
        cY ∈ atlas (Fin (d_Y - p) → ℂ) O_Y →
        ∀ (cX : OpenPartialHomeomorph O_X (Fin (d_X - p_X) → ℂ)),
        cX ∈ atlas (Fin (d_X - p_X) → ℂ) O_X →
        ContDiffOn ℂ ω (fun w ↦ (cX (fO (cY.symm w))) ∘ finCongr hdim.symm)
          (cY.target ∩ cY.symm ⁻¹' (fO ⁻¹' cX.source))) ∧
      (∀ x₀ : O_X,
        ∃ (W : Opens O_X) (_ : x₀ ∈ W) (S : Fin (f.residueDegree η_Y) → Opens O_Y)
          (_ : Pairwise fun i j ↦ Disjoint (S i : Set O_Y) (S j : Set O_Y))
          (_ : fO ⁻¹' (W : Set O_X) = ⋃ j, (S j : Set O_Y))
          (σ : Fin (f.residueDegree η_Y) → O_X → O_Y),
          (∀ j x, x ∈ W → σ j x ∈ S j ∧ fO (σ j x) = x) ∧
          (∀ j y, y ∈ S j → σ j (fO y) = y) ∧
          (∀ j, ContinuousOn (σ j) (W : Set O_X)) ∧
          (∀ j (cX : OpenPartialHomeomorph O_X (Fin (d_X - p_X) → ℂ)),
            cX ∈ atlas (Fin (d_X - p_X) → ℂ) O_X →
            ∀ (cY : OpenPartialHomeomorph O_Y (Fin (d_Y - p) → ℂ)),
            cY ∈ atlas (Fin (d_Y - p) → ℂ) O_Y →
            ContDiffOn ℝ ∞ (fun w ↦ (cY (σ j (cX.symm w))) ∘ finCongr hdim)
              (cX.target ∩ cX.symm ⁻¹' ((W : Set O_X) ∩ σ j ⁻¹' cY.source)))) := by
  classical
  let _ := smoothProjectiveChartedSpace d_Y toSpecY
  let _ := smoothProjectiveIsManifold d_Y toSpecY
  let _ := smoothProjectiveChartedSpace d_X toSpecX
  let _ := smoothProjectiveIsManifold d_X toSpecX
  let _ := subvarietySmoothChartedSpace d_Y p toSpecY η_Y hη_Y
  let _ := subvarietySmoothIsManifold d_Y p toSpecY η_Y hη_Y
  let _ := subvarietySmoothChartedSpace d_X p_X toSpecX (f.base η_Y) hη_X
  let _ := subvarietySmoothIsManifold d_X p_X toSpecX (f.base η_Y) hη_X
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z := subvarietyMap f η_Y
  let φ : Γ(Z_X, V_X) →+* Γ(Z_Y, V_Y) := (f_Z.appLE V_X V_Y hVY_eq.le).hom
  let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y
  let ZX_reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) (f.base η_Y)
  let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) f hi
  let deg_f := f.residueDegree η_Y
  have hgY_VY : genericPoint Z_Y ∈ V_Y := by
    rw [hVY_eq]
    change f_Z.base (genericPoint Z_Y) ∈ V_X
    rw [subvarietyMap_genericPoint (toSpecY := toSpecY) (toSpecX := toSpecX) f η_Y]
    exact hgX_VX
  let O_X_set : Set ZX_reg :=
    {x | ∃ z : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y)),
      ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl z = x.val ∧ z.toSchemePoint ∈ V_X}
  let O_Y_set : Set ZY_reg :=
    {y | ∃ z : ComplexPoints (subvarietyToSpecC toSpecY η_Y),
      ComplexPoints.map (subvarietyIncl η_Y) rfl z = y.val ∧ z.toSchemePoint ∈ V_Y}
  have hOX_open : IsOpen O_X_set :=
    (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d_X) (p := p_X) (toSpecY := toSpecX)
      (f.base η_Y) hη_X V_X ⟨genericPoint Z_X, hgX_VX⟩).1
  have hOY_open : IsOpen O_Y_set :=
    (zariskiOpen_dense_in_subvarietySmoothComplexPoints (d := d_Y) (p := p) (toSpecY := toSpecY)
      η_Y hη_Y V_Y ⟨genericPoint Z_Y, hgY_VY⟩).1
  let O_X : Opens ZX_reg := ⟨O_X_set, hOX_open⟩
  let O_Y : Opens ZY_reg := ⟨O_Y_set, hOY_open⟩
  let zX_of : O_X → ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y)) := fun x ↦ x.prop.choose
  have hzX_eq : ∀ x : O_X, ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl (zX_of x) =
      x.val.val := fun x ↦ x.prop.choose_spec.1
  have hzX_mem : ∀ x : O_X, (zX_of x).toSchemePoint ∈ V_X := fun x ↦ x.prop.choose_spec.2
  let zY_of : O_Y → ComplexPoints (subvarietyToSpecC toSpecY η_Y) := fun y ↦ y.prop.choose
  have hzY_eq : ∀ y : O_Y, ComplexPoints.map (subvarietyIncl η_Y) rfl (zY_of y) = y.val.val :=
    fun y ↦ y.prop.choose_spec.1
  have hzY_mem : ∀ y : O_Y, (zY_of y).toSchemePoint ∈ V_Y := fun y ↦ y.prop.choose_spec.2
  have hmem_ZXreg : ∀ z : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y)),
      z.toSchemePoint ∈ V_X →
      ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl z ∈ ZX_reg := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage]
      change (subvarietyIncl (f.base η_Y)).base z.toSchemePoint ∈ closure {f.base η_Y}
      rw [← range_subvarietyIncl (f.base η_Y)]; exact Set.mem_range_self _
    · rintro ⟨wX, hwX_not, hwX_eq⟩
      have heq : wX = z.toSchemePoint :=
        (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective hwX_eq
      exact hwX_not (hVX_reg (heq.symm ▸ hz))
  have hmem_ZYreg : ∀ z : ComplexPoints (subvarietyToSpecC toSpecY η_Y),
      z.toSchemePoint ∈ V_Y →
      ComplexPoints.map (subvarietyIncl η_Y) rfl z ∈ ZY_reg := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage]
      change (subvarietyIncl η_Y).base z.toSchemePoint ∈ closure {η_Y}
      rw [← range_subvarietyIncl η_Y]; exact Set.mem_range_self _
    · rintro ⟨wY, hwY_not, hwY_eq⟩
      have heq : wY = z.toSchemePoint :=
        (subvarietyIncl η_Y).isClosedEmbedding.injective hwY_eq
      exact hwY_not (hVY_reg (heq.symm ▸ hz))
  -- Construct `fO : O_Y → O_X` and verify continuity & holomorphicity:
  have hfO_prop : ∀ y : O_Y,
      ∃ (hreg : fHol.toFun y.val.val ∈ ZX_reg), (⟨fHol.toFun y.val.val, hreg⟩ : ZX_reg) ∈ O_X := by
    intro y
    let zX := ComplexPoints.map f_Z (subvarietyMap_toSpecC f hi η_Y) (zY_of y)
    have hzX_V : zX.toSchemePoint ∈ V_X := by
      have hm := hzY_mem y; rw [hVY_eq] at hm; exact hm
    have hmap_eq : ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl zX =
        fHol.toFun y.val.val := by
      apply Subtype.ext
      change ((zY_of y).val ≫ f_Z) ≫ subvarietyIncl (f.base η_Y) = y.val.val.val ≫ f
      rw [← hzY_eq y]
      change ((zY_of y).val ≫ f_Z) ≫ subvarietyIncl (f.base η_Y) =
        ((zY_of y).val ≫ subvarietyIncl η_Y) ≫ f
      rw [Category.assoc, Category.assoc, subvarietyMap_fac]
    refine ⟨hmap_eq ▸ hmem_ZXreg zX hzX_V, zX, hmap_eq, hzX_V⟩
  let fO : O_Y → O_X := fun y ↦ ⟨⟨fHol.toFun y.val.val, (hfO_prop y).1⟩, (hfO_prop y).2⟩
  have hfO_val : ∀ y : O_Y, (fO y).val.val = ComplexPoints.map f hi y.val.val := fun _ ↦ rfl
  have hfO_zX : ∀ y : O_Y,
      zX_of (fO y) = ComplexPoints.map f_Z (subvarietyMap_toSpecC f hi η_Y) (zY_of y) := fun y ↦ by
    apply Subtype.ext
    rw [← cancel_mono (subvarietyIncl (f.base η_Y))]
    change (ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl (zX_of (fO y))).val =
      ((zY_of y).val ≫ f_Z) ≫ subvarietyIncl (f.base η_Y)
    rw [hzX_eq (fO y), hfO_val y, ← hzY_eq y]
    change ((zY_of y).val ≫ subvarietyIncl η_Y) ≫ f =
      ((zY_of y).val ≫ f_Z) ≫ subvarietyIncl (f.base η_Y)
    rw [Category.assoc, Category.assoc, subvarietyMap_fac]
  have hfO_cont : Continuous fO :=
    ((fHol.contMDiff.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
      _).subtype_mk _
  -- Holomorphicity of `fO` in charts of `O_Y` and `O_X`:
  have hfO_holo : ∀ (cY : OpenPartialHomeomorph O_Y (Fin (d_Y - p) → ℂ)),
      cY ∈ atlas (Fin (d_Y - p) → ℂ) O_Y →
      ∀ (cX : OpenPartialHomeomorph O_X (Fin (d_X - p_X) → ℂ)),
      cX ∈ atlas (Fin (d_X - p_X) → ℂ) O_X →
      ContDiffOn ℂ ω (fun w ↦ (cX (fO (cY.symm w))) ∘ finCongr hdim.symm)
        (cY.target ∩ cY.symm ⁻¹' (fO ⁻¹' cX.source)) := by
    intro cY hcY cX hcX w hw
    rcases hcY with ⟨_, ⟨y0, rfl⟩, rfl⟩
    rcases hcX with ⟨_, ⟨x0, rfl⟩, rfl⟩
    let c₁ := chartAt (Fin (d_Y - p) → ℂ) y0.val
    have hc₁ : c₁ ∈ atlas (Fin (d_Y - p) → ℂ) ZY_reg := chart_mem_atlas _ _
    let c₂ := chartAt (Fin (d_X - p_X) → ℂ) x0.val
    have hc₂ : c₂ ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg := chart_mem_atlas _ _
    let cY' := c₁.subtypeRestr ⟨y0⟩
    let cX' := c₂.subtypeRestr ⟨x0⟩
    let ιY := subvarietySmoothHolomorphicInclusion (d := d_Y) (p := p) (toSpecC := toSpecY)
      η_Y hη_Y
    let y : O_Y := cY'.symm w
    let x : O_X := fO y
    obtain ⟨Φ_X⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d_X) (p := p_X)
      (toSpecC := toSpecX) (f.base η_Y) hη_X x.val.val x.val.prop
    let eX := Φ_X.toOpenPartialHomeomorph
    let c_tan := subvarietySmoothTangentialChart x.val.prop Φ_X
    have hc_tan : c_tan ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg := ⟨x.val, Φ_X, rfl⟩
    have hw_c1 : w ∈ c₁.target := by
      have h1 := cY'.map_target hw.1
      rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
      rw [← cY'.right_inv hw.1]; exact c₁.map_source h1
    have hsym_w : (cY'.symm w).val = c₁.symm w := c₁.subtypeRestr_symm_apply ⟨y0⟩ hw.1
    have hx_c2 : x.val ∈ c₂.source := by
      have h2 : fO (cY'.symm w) ∈ cX'.source := hw.2
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at h2
    have hcomp_eq : (fun t ↦ cX' (fO (cY'.symm t))) =ᶠ[𝓝 w]
        (c_tan.symm.trans c₂) ∘ (Prod.fst ∘ eX ∘ fHol.toFun ∘ ιY.toFun ∘ c₁.symm) := by
      have ho1 := cY'.isOpen_inter_preimage_symm (cX'.open_source.preimage hfO_cont)
      have ho2 := cY'.isOpen_inter_preimage_symm
        ((c_tan.open_source.preimage continuous_subtypeVal).preimage hfO_cont)
      filter_upwards [(ho1.inter ho2).mem_nhds ⟨hw, ⟨hw.1, Φ_X.mem_source⟩⟩] with t ht
      have hsym_t : (cY'.symm t).val = c₁.symm t := c₁.subtypeRestr_symm_apply ⟨y0⟩ ht.1.1
      have ht_tan : (fO (cY'.symm t)).val ∈ c_tan.source := ht.2.2
      change c₂ (fO (cY'.symm t)).val =
        c₂ (c_tan.symm ((eX (fHol.toFun (c₁.symm t).val)).1))
      rw [← hsym_t]
      change c₂ (fO (cY'.symm t)).val = c₂ (c_tan.symm (c_tan (fO (cY'.symm t)).val))
      rw [c_tan.left_inv ht_tan]
    have htr_cd : ContDiffAt ℂ ω (c_tan.symm.trans c₂) (c_tan x.val) := by
      have hcd : ContDiffOn ℂ ω (c_tan.symm.trans c₂) (c_tan.symm.trans c₂).source := by
        simpa [contDiffPregroupoid] using
          ((contDiffGroupoid ω (𝓘(ℂ, Fin (d_X - p_X) → ℂ))).compatible hc_tan hc₂).1
      exact hcd.contDiffAt ((c_tan.symm.trans c₂).open_source.mem_nhds
        ⟨c_tan.map_source (show x.val ∈ c_tan.source from Φ_X.mem_source), by
          change c_tan.symm (c_tan x.val) ∈ c₂.source
          rw [c_tan.left_inv (show x.val ∈ c_tan.source from Φ_X.mem_source)]; exact hx_c2⟩)
    have hmap_cd : ContDiffAt ℂ ω (Prod.fst ∘ eX ∘ fHol.toFun ∘ ιY.toFun ∘ c₁.symm) w := by
      let chX := chartAt (Fin d_X → ℂ) x.val.val
      have hchX : chX ∈ atlas (Fin d_X → ℂ) (ComplexPoints toSpecX) := chart_mem_atlas _ _
      let chY := chartAt (Fin d_Y → ℂ) y.val.val
      have hchY : chY ∈ atlas (Fin d_Y → ℂ) (ComplexPoints toSpecY) := chart_mem_atlas _ _
      have hev : (eX ∘ fHol.toFun ∘ ιY.toFun ∘ c₁.symm) =ᶠ[𝓝 w]
          (eX ∘ chX.symm) ∘ (chX ∘ fHol.toFun ∘ chY.symm) ∘ (chY ∘ ιY.toFun ∘ c₁.symm) := by
        have ho1 := c₁.isOpen_inter_preimage_symm (chY.open_source.preimage ιY.contMDiff.continuous)
        have ho2 := c₁.isOpen_inter_preimage_symm
          (chX.open_source.preimage (fHol.contMDiff.continuous.comp ιY.contMDiff.continuous))
        filter_upwards [(ho1.inter ho2).mem_nhds
          ⟨⟨hw_c1, by
              change (c₁.symm w).val ∈ chY.source; rw [← hsym_w]; exact mem_chart_source _ _⟩,
           ⟨hw_c1, by
              change fHol.toFun (c₁.symm w).val ∈ chX.source
              rw [← hsym_w]; exact mem_chart_source _ _⟩⟩] with t ht
        have ht1 : (c₁.symm t).val ∈ chY.source := ht.1.2
        have ht2 : fHol.toFun (c₁.symm t).val ∈ chX.source := ht.2.2
        change eX (fHol.toFun (c₁.symm t).val) =
          eX (chX.symm (chX (fHol.toFun (chY.symm (chY (c₁.symm t).val)))))
        rw [chY.left_inv ht1, chX.left_inv ht2]
      have hd1 : ContDiffAt ℂ ω (chY ∘ ιY.toFun ∘ c₁.symm) w :=
        (ιY.toHolomorphicMap.contDiffOn_inCharts hc₁ hchY).contDiffAt
          ((c₁.isOpen_inter_preimage_symm
              (chY.open_source.preimage ιY.contMDiff.continuous)).mem_nhds
            ⟨hw_c1, by
              change (c₁.symm w).val ∈ chY.source; rw [← hsym_w]; exact mem_chart_source _ _⟩)
      have hd2 : ContDiffAt ℂ ω (chX ∘ fHol.toFun ∘ chY.symm) (chY y.val.val) :=
        (fHol.contDiffOn_inCharts hchY hchX).contDiffAt
          ((chY.isOpen_inter_preimage_symm
            (chX.open_source.preimage fHol.contMDiff.continuous)).mem_nhds
            ⟨chY.map_source (mem_chart_source _ _), by
              change fHol.toFun (chY.symm (chY y.val.val)) ∈ chX.source
              rw [chY.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _⟩)
      have hd3 : ContDiffAt ℂ ω (eX ∘ chX.symm) (chX x.val.val) := by
        have hmd : ContMDiffAt (𝓘(ℂ, Fin d_X → ℂ))
            (𝓘(ℂ, (Fin (d_X - p_X) → ℂ) × (Fin p_X → ℂ))) ω eX x.val.val :=
          Φ_X.contMDiffOn_toFun.contMDiffAt (eX.open_source.mem_nhds Φ_X.mem_source)
        have h1 := (contMDiffAt_iff.mp hmd).2
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ, chX] using h1
      have hpt1 : (chY ∘ ιY.toFun ∘ c₁.symm) w = chY y.val.val := by
        change chY (c₁.symm w).val = chY y.val.val; rw [← hsym_w]
      have hpt2 : ((chX ∘ fHol.toFun ∘ chY.symm) ∘ (chY ∘ ιY.toFun ∘ c₁.symm)) w =
          chX x.val.val := by
        change chX (fHol.toFun (chY.symm (chY (c₁.symm w).val))) = chX x.val.val
        rw [← hsym_w, chY.left_inv (mem_chart_source _ _)]
      rw [← hpt1] at hd2; rw [← hpt2] at hd3
      exact contDiffAt_fst.comp w ((hd3.comp w (hd2.comp w hd1)).congr_of_eventuallyEq hev)
    have hpt_tan : (Prod.fst ∘ eX ∘ fHol.toFun ∘ ιY.toFun ∘ c₁.symm) w = c_tan x.val := by
      change (eX (fHol.toFun (c₁.symm w).val)).1 = (eX x.val.val).1; rw [← hsym_w]
    rw [← hpt_tan] at htr_cd
    have hcomp_cd : ContDiffAt ℂ ω (fun t ↦ cX' (fO (cY'.symm t))) w :=
      (htr_cd.comp w hmap_cd).congr_of_eventuallyEq hcomp_eq
    exact (((LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
      (finCongr hdim)).toContinuousLinearMap.contDiff.contDiffAt).comp w
        hcomp_cd).contDiffWithinAt
  -- Helper evaluation functions for sections of `Γ(Z_X, V_X)` and `Γ(Z_Y, V_Y)`:
  let evA_reg : Γ(Z_X, V_X) → ZX_reg → ℂ := fun a x ↦
    if hx : x ∈ O_X then (complexPointEval (zX_of ⟨x, hx⟩) V_X (hzX_mem ⟨x, hx⟩) a).down else 0
  have hevA_reg : ∀ (a : Γ(Z_X, V_X)) (x : ZX_reg)
      (z : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y))),
      ComplexPoints.map (subvarietyIncl (f.base η_Y)) rfl z = x.val →
      (hz : z.toSchemePoint ∈ V_X) → evA_reg a x = (complexPointEval z V_X hz a).down := by
    intro a x z hz_eq hzV
    have hxO : x ∈ O_X := ⟨z, hz_eq, hzV⟩
    dsimp only [evA_reg]; simp only [hxO, ↓reduceDIte]
    have hzeq : zX_of ⟨x, hxO⟩ = z := Subtype.ext <|
      (cancel_mono (subvarietyIncl (f.base η_Y))).mp
        (congrArg Subtype.val ((hzX_eq ⟨x, hxO⟩).trans hz_eq.symm))
    have hcongr : ∀ {z₁ z₂ : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y))} (h : z₁ = z₂)
        (h₁ : z₁.toSchemePoint ∈ V_X) (h₂ : z₂.toSchemePoint ∈ V_X),
        (complexPointEval z₁ V_X h₁ a).down = (complexPointEval z₂ V_X h₂ a).down := by
      rintro _ _ rfl _ _; rfl
    exact hcongr hzeq _ _
  let evθ_reg : ZY_reg → ℂ := fun y ↦
    if hy : y ∈ O_Y then (complexPointEval (zY_of ⟨y, hy⟩) V_Y (hzY_mem ⟨y, hy⟩) θ).down else 0
  have hevθ_reg : ∀ (y : ZY_reg) (z : ComplexPoints (subvarietyToSpecC toSpecY η_Y)),
      ComplexPoints.map (subvarietyIncl η_Y) rfl z = y.val →
      (hz : z.toSchemePoint ∈ V_Y) → evθ_reg y = (complexPointEval z V_Y hz θ).down := by
    intro y z hz_eq hzV
    have hyO : y ∈ O_Y := ⟨z, hz_eq, hzV⟩
    dsimp only [evθ_reg]; simp only [hyO, ↓reduceDIte]
    have hzeq : zY_of ⟨y, hyO⟩ = z := Subtype.ext <|
      (cancel_mono (subvarietyIncl η_Y)).mp
        (congrArg Subtype.val ((hzY_eq ⟨y, hyO⟩).trans hz_eq.symm))
    have hcongr : ∀ {z₁ z₂ : ComplexPoints (subvarietyToSpecC toSpecY η_Y)} (h : z₁ = z₂)
        (h₁ : z₁.toSchemePoint ∈ V_Y) (h₂ : z₂.toSchemePoint ∈ V_Y),
        (complexPointEval z₁ V_Y h₁ θ).down = (complexPointEval z₂ V_Y h₂ θ).down := by
      rintro _ _ rfl _ _; rfl
    exact hcongr hzeq _ _
  have hevθ_cont : Continuous (fun y : O_Y ↦ evθ_reg y.val) := by
    rw [continuous_iff_continuousAt]; intro y
    let c := chartAt (Fin (d_Y - p) → ℂ) y.val
    have hcd := regularSection_contDiffAt_subvarietySmooth (d := d_Y) (p := p) (toSpecC := toSpecY)
      η_Y hη_Y V_Y hVY_aff θ evθ_reg hevθ_reg c (chart_mem_atlas _ _) y.val (mem_chart_source _ _)
      (zY_of y) (hzY_eq y) (hzY_mem y)
    have hcomp : ContinuousAt ((evθ_reg ∘ c.symm) ∘ (c ∘ Subtype.val)) y :=
      ContinuousAt.comp (g := evθ_reg ∘ c.symm) (f := c ∘ Subtype.val) hcd.continuousAt
        ((c.continuousAt (mem_chart_source (Fin (d_Y - p) → ℂ) y.val)).comp
          continuous_subtypeVal.continuousAt)
    refine hcomp.congr ?_
    filter_upwards [(c.open_source.preimage continuous_subtypeVal).mem_nhds
      (mem_chart_source (Fin (d_Y - p) → ℂ) y.val)] with t ht
    change evθ_reg (c.symm (c t.val)) = evθ_reg t.val
    rw [c.left_inv ht]
  -- Construct evenly covered open `W ∋ x₀` with disjoint sheets `S j` and holomorphic `σ j`:
  refine ⟨O_X, O_Y, fO, rfl, rfl, hfO_val, hfO_cont, hfO_holo, fun x₀ ↦ ?_⟩
  let cX₀ := chartAt (Fin (d_X - p_X) → ℂ) x₀.val
  have hcX₀ : cX₀ ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg := chart_mem_atlas _ _
  have hx₀_src : x₀.val ∈ cX₀.source := mem_chart_source _ _
  let w₀ : Fin (d_X - p_X) → ℂ := cX₀ x₀.val
  let a_coef : ℕ → (Fin (d_X - p_X) → ℂ) → ℂ := fun k w ↦
    if k < deg_f then evA_reg (P.coeff k) (cX₀.symm w) else if k = deg_f then 1 else 0
  have ha_cd : ∀ k < deg_f, ContDiffAt ℂ ω (a_coef k) w₀ := fun k hk ↦ by
    have hfun : a_coef k = evA_reg (P.coeff k) ∘ cX₀.symm := funext fun w ↦ by
      dsimp only [a_coef]; simp [hk]
    rw [hfun]
    exact regularSection_contDiffAt_subvarietySmooth (d := d_X) (p := p_X) (toSpecC := toSpecX)
      (f.base η_Y) hη_X V_X hVX_aff (P.coeff k) (evA_reg (P.coeff k)) (hevA_reg (P.coeff k))
      cX₀ hcX₀ x₀.val hx₀_src (zX_of x₀) (hzX_eq x₀) (hzX_mem x₀)
  have ha_monic : ∀ w, a_coef deg_f w = 1 := fun w ↦ by dsimp only [a_coef]; simp
  let evRing : O_X → (Γ(Z_X, V_X) →+* ℂ) := fun x ↦
    ULift.ringEquiv.toRingHom.comp (complexPointEval (zX_of x) V_X (hzX_mem x))
  have hPw_eq_map : ∀ (x : O_X), x.val ∈ cX₀.source →
      (∑ k ∈ Finset.range (deg_f + 1), Polynomial.monomial k (a_coef k (cX₀ x.val))) =
        P.map (evRing x) := fun x hx_src ↦ by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change Polynomial.lcoeff ℂ k (∑ j ∈ Finset.range (deg_f + 1),
      Polynomial.monomial j (a_coef j (cX₀ x.val))) = (P.map (evRing x)).coeff k
    rw [map_sum, Polynomial.coeff_map]
    by_cases hk : k ≤ deg_f
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
          ↓reduceIte, a_coef]
        rcases lt_or_eq_of_le hk with hlt | rfl
        · simp only [hlt, ↓reduceIte, cX₀.left_inv hx_src]
          exact hevA_reg (P.coeff k) x.val (zX_of x) (hzX_eq x) (hzX_mem x)
        · simp only [lt_irrefl, ↓reduceIte]
          have hlc : P.coeff deg_f = 1 := by
            dsimp only [deg_f]; rw [← hP_deg]; exact hP_monic.leadingCoeff
          rw [hlc, map_one]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    · rw [Finset.sum_eq_zero]
      · have hgt : P.natDegree < k := by rw [hP_deg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
      · intro j hj
        have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hjk]
  have hsep0 : (∑ k ∈ Finset.range (deg_f + 1), Polynomial.monomial k (a_coef k w₀)).Separable := by
    rw [hPw_eq_map x₀ hx₀_src]
    refine ⟨u.map (evRing x₀), v.map (evRing x₀), ?_⟩
    rw [Polynomial.derivative_map, ← Polynomial.map_mul,
      ← Polynomial.map_mul, ← Polynomial.map_add, hcop, Polynomial.map_one]
  obtain ⟨r₀, t₀, ε, ρ, hr₀, hε, hdisj, hρ_cd, hρ_in, hρ_zero, hρ_iff⟩ :=
    pm_local_holomorphic_roots_at hdeg_pos a_coef w₀ ha_cd ha_monic hsep0
  -- Shrink `r₀` to `r₁ > 0` so `Metric.ball w₀ r₁ ⊆ cX₀.target ∩ cX₀.symm ⁻¹' O_X`:
  have hopen_OX : IsOpen (cX₀.target ∩ cX₀.symm ⁻¹' (O_X : Set ZX_reg)) :=
    cX₀.isOpen_inter_preimage_symm O_X.isOpen
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen_OX w₀
    ⟨cX₀.map_source hx₀_src, by
      change cX₀.symm (cX₀ x₀.val) ∈ O_X; rw [cX₀.left_inv hx₀_src]; exact x₀.prop⟩
  let r₁ : ℝ := min r₀ r₂
  have hr₁ : 0 < r₁ := lt_min hr₀ hr₂
  have hr₁_le0 : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_sub : Metric.ball w₀ r₁ ⊆ cX₀.target ∩ cX₀.symm ⁻¹' (O_X : Set ZX_reg) :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂_sub
  let W : Opens O_X :=
    ⟨Subtype.val ⁻¹' (cX₀.source ∩ cX₀ ⁻¹' Metric.ball w₀ r₁),
      (cX₀.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtypeVal⟩
  have hx₀W : x₀ ∈ W := ⟨hx₀_src, Metric.mem_ball_self hr₁⟩
  let S : Fin deg_f → Opens O_Y := fun j ↦
    ⟨(fO ⁻¹' (W : Set O_X)) ∩ ((fun y : O_Y ↦ evθ_reg y.val) ⁻¹' Metric.ball (t₀ j) (ε j)),
      (W.isOpen.preimage hfO_cont).inter (Metric.isOpen_ball.preimage hevθ_cont)⟩
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i : Set O_Y) (S j : Set O_Y) := fun i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦ Set.disjoint_left.mp (hdisj hij) hyi.2 hyj.2
  have hev_eval₂ : ∀ (y : O_Y) (q : Polynomial Γ(Z_X, V_X)),
      (complexPointEval (zY_of y) V_Y (hzY_mem y) (q.eval₂ φ θ)).down =
        (q.map (evRing (fO y))).eval (evθ_reg y.val) := fun y q ↦ by
    let ψY : Γ(Z_Y, V_Y) →+* ℂ :=
      ULift.ringEquiv.toRingHom.comp (complexPointEval (zY_of y) V_Y (hzY_mem y))
    have hcomp_φ : ψY.comp φ = evRing (fO y) := by
      ext a
      change (complexPointEval (zY_of y) V_Y (hzY_mem y) ((f_Z.appLE V_X V_Y hVY_eq.le).hom a)).down
        = (complexPointEval (zX_of (fO y)) V_X (hzX_mem (fO y)) a).down
      have hpull : complexPointEval (ComplexPoints.map f_Z (subvarietyMap_toSpecC f hi η_Y)
          (zY_of y)) V_X (by have hm := hzY_mem y; rw [hVY_eq] at hm; exact hm) a =
          complexPointEval (zY_of y) V_Y (hzY_mem y) ((f_Z.appLE V_X V_Y hVY_eq.le).hom a) := by
        dsimp only [complexPointEval]
        have hle2 : ⊤ ≤ (zY_of y).val ⁻¹ᵁ V_Y := fun pt _ ↦ by
          obtain rfl : pt = default := Subsingleton.elim pt default; exact hzY_mem y
        have happ := pm_appLE_comp (zY_of y).val f_Z V_X V_Y ⊤ hVY_eq.le hle2
        exact congrArg (fun m ↦ (m ≫ (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).hom).hom a)
          happ.symm
      rw [← hpull]
      have hcongr : ∀ {z₁ z₂ : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y))} (h : z₁ = z₂)
          (h₁ : z₁.toSchemePoint ∈ V_X) (h₂ : z₂.toSchemePoint ∈ V_X),
          (complexPointEval z₁ V_X h₁ a).down = (complexPointEval z₂ V_X h₂ a).down := by
        rintro _ _ rfl _ _; rfl
      exact hcongr (hfO_zX y).symm _ _
    change ψY (q.eval₂ φ θ) = _
    rw [Polynomial.hom_eval₂, hcomp_φ, ← Polynomial.eval_map]
    congr 1
    exact (hevθ_reg y.val (zY_of y) (hzY_eq y) (hzY_mem y)).symm
  have hS_pre : fO ⁻¹' (W : Set O_X) = ⋃ j, (S j : Set O_Y) := by
    ext y; constructor
    · intro hyW
      have hroot : (P.map (evRing (fO y))).eval (evθ_reg y.val) = 0 := by
        rw [← hev_eval₂ y P, hP_eval, map_zero]; rfl
      rw [← hPw_eq_map (fO y) hyW.1] at hroot
      obtain ⟨j, hj⟩ := (hρ_iff (cX₀ (fO y).val) (Metric.ball_subset_ball hr₁_le0 hyW.2)
        (evθ_reg y.val)).mp hroot
      exact Set.mem_iUnion.mpr ⟨j, hyW, by
        change evθ_reg y.val ∈ Metric.ball (t₀ j) (ε j)
        rw [hj]; exact hρ_in j _ (Metric.ball_subset_ball hr₁_le0 hyW.2)⟩
    · intro hyU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
      exact hj.1
  -- Build local sections `σ j : O_X → O_Y` via `complexPointOfAlgHom hVY_aff`:
  have hsec_ex : ∀ (j : Fin deg_f) (x : O_X), x ∈ W →
      ∃ ψ : @AlgHom (ULift.{u} ℂ) Γ(Z_Y, V_Y) (ULift.{u} ℂ) _ _ _
          (sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y) _,
        (∀ q : Polynomial Γ(Z_X, V_X),
          (ψ (q.eval₂ φ θ)).down = (q.map (evRing x)).eval (ρ j (cX₀ x.val))) := by
    intro j x hxW
    let _ : Algebra (ULift.{u} ℂ) Γ(Z_X, V_X) :=
      sectionComplexAlg (subvarietyToSpecC toSpecX (f.base η_Y)) V_X
    let _ : Algebra (ULift.{u} ℂ) Γ(Z_Y, V_Y) :=
      sectionComplexAlg (subvarietyToSpecC toSpecY η_Y) V_Y
    let t : ℂ := ρ j (cX₀ x.val)
    have ht_root : (P.map (evRing x)).eval t = 0 := by
      rw [← hPw_eq_map x hxW.1]
      exact hρ_zero j _ (Metric.ball_subset_ball hr₁_le0 hxW.2)
    have hwd : ∀ q₁ q₂ : Polynomial Γ(Z_X, V_X), q₁.eval₂ φ θ = q₂.eval₂ φ θ →
        (q₁.map (evRing x)).eval t = (q₂.map (evRing x)).eval t := fun q₁ q₂ hq ↦ by
      have h0 : (q₁ - q₂).eval₂ φ θ = 0 := by rw [Polynomial.eval₂_sub, hq, sub_self]
      obtain ⟨r, hr⟩ := hker (q₁ - q₂) h0
      have hev : ((q₁ - q₂).map (evRing x)).eval t = 0 := by
        rw [hr, Polynomial.map_mul, Polynomial.eval_mul, ht_root, zero_mul]
      rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero] at hev
      exact hev
    let val : Γ(Z_Y, V_Y) → ULift.{u} ℂ := fun b ↦
      ULift.up (((hsurj b).choose.map (evRing x)).eval t)
    have hval_spec : ∀ q : Polynomial Γ(Z_X, V_X),
        (val (q.eval₂ φ θ)).down = (q.map (evRing x)).eval t := fun q ↦
      hwd (hsurj (q.eval₂ φ θ)).choose q (hsurj (q.eval₂ φ θ)).choose_spec
    have hφ_comm : ∀ c : ULift.{u} ℂ,
        φ (algebraMap (ULift.{u} ℂ) Γ(Z_X, V_X) c) = algebraMap (ULift.{u} ℂ) Γ(Z_Y, V_Y) c := by
      intro c
      have hcomp := pm_appLE_comp f_Z (subvarietyToSpecC toSpecX (f.base η_Y)) ⊤ V_X V_Y
        (fun _ _ ↦ trivial) hVY_eq.le
      have hcongr : ∀ {g₁ g₂ : Z_Y ⟶ SpecComplex.{u}} (heq : g₁ = g₂) (e₁ : V_Y ≤ g₁ ⁻¹ᵁ ⊤),
          g₁.appLE ⊤ V_Y e₁ = g₂.appLE ⊤ V_Y (heq ▸ e₁) := by rintro _ _ rfl _; rfl
      change ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv ≫
        (subvarietyToSpecC toSpecX (f.base η_Y)).appLE ⊤ V_X (fun _ _ ↦ trivial) ≫
        f_Z.appLE V_X V_Y hVY_eq.le).hom c = _
      rw [hcomp.trans (hcongr (subvarietyMap_toSpecC f hi η_Y) _)]; rfl
    refine ⟨
      { toFun := val
        map_one' := ULift.ext (by
          have h1 := hval_spec 1; rw [Polynomial.eval₂_one, Polynomial.map_one,
            Polynomial.eval_one] at h1; exact h1)
        map_mul' := fun b₁ b₂ ↦ ULift.ext (by
          obtain ⟨q₁, rfl⟩ := hsurj b₁; obtain ⟨q₂, rfl⟩ := hsurj b₂
          rw [← Polynomial.eval₂_mul, hval_spec (q₁ * q₂), Polynomial.map_mul, Polynomial.eval_mul]
          change _ = (val (q₁.eval₂ φ θ)).down * (val (q₂.eval₂ φ θ)).down
          rw [hval_spec q₁, hval_spec q₂])
        map_zero' := ULift.ext (by
          have h0 := hval_spec 0; rw [Polynomial.eval₂_zero, Polynomial.map_zero,
            Polynomial.eval_zero] at h0; exact h0)
        map_add' := fun b₁ b₂ ↦ ULift.ext (by
          obtain ⟨q₁, rfl⟩ := hsurj b₁; obtain ⟨q₂, rfl⟩ := hsurj b₂
          rw [← Polynomial.eval₂_add, hval_spec (q₁ + q₂), Polynomial.map_add, Polynomial.eval_add]
          change _ = (val (q₁.eval₂ φ θ)).down + (val (q₂.eval₂ φ θ)).down
          rw [hval_spec q₁, hval_spec q₂])
        commutes' := fun c ↦ ULift.ext (by
          have h1 := hval_spec (Polynomial.C (algebraMap (ULift.{u} ℂ) Γ(Z_X, V_X) c))
          rw [Polynomial.eval₂_C, hφ_comm c, Polynomial.map_C, Polynomial.eval_C] at h1
          rw [h1]
          change (complexPointEval (zX_of x) V_X (hzX_mem x)
            (algebraMap (ULift.{u} ℂ) Γ(Z_X, V_X) c)).down = c.down
          rw [complexPointEval_algMap]) },
      hval_spec⟩
  have hOY_ne : Nonempty O_Y := by
    obtain ⟨ψ₀, _⟩ := hsec_ex ⟨0, hdeg_pos⟩ x₀ hx₀W
    let z₀ := complexPointOfAlgHom hVY_aff ψ₀
    have hz₀ := complexPointOfAlgHom_mem hVY_aff ψ₀
    exact ⟨⟨⟨ComplexPoints.map (subvarietyIncl η_Y) rfl z₀, hmem_ZYreg z₀ hz₀⟩, z₀, rfl, hz₀⟩⟩
  let y_def : O_Y := Classical.choice hOY_ne
  let σ : Fin deg_f → O_X → O_Y := fun j x ↦
    if hx : x ∈ W then
      let z := complexPointOfAlgHom hVY_aff (hsec_ex j x hx).choose
      let hz := complexPointOfAlgHom_mem hVY_aff (hsec_ex j x hx).choose
      ⟨⟨ComplexPoints.map (subvarietyIncl η_Y) rfl z, hmem_ZYreg z hz⟩, z, rfl, hz⟩
    else y_def
  have hσ_zY : ∀ j x (hx : x ∈ W),
      zY_of (σ j x) = complexPointOfAlgHom hVY_aff (hsec_ex j x hx).choose := fun j x hx ↦ by
    apply Subtype.ext
    rw [← cancel_mono (subvarietyIncl η_Y)]
    change (ComplexPoints.map (subvarietyIncl η_Y) rfl (zY_of (σ j x))).val = _
    rw [hzY_eq (σ j x)]; dsimp only [σ]; simp [hx]; rfl
  have hσ_eval : ∀ j x (hx : x ∈ W) (q : Polynomial Γ(Z_X, V_X)),
      (complexPointEval (zY_of (σ j x)) V_Y (hzY_mem (σ j x)) (q.eval₂ φ θ)).down =
        (q.map (evRing x)).eval (ρ j (cX₀ x.val)) := fun j x hx q ↦ by
    have hcongr : ∀ {z₁ z₂ : ComplexPoints (subvarietyToSpecC toSpecY η_Y)} (h : z₁ = z₂)
        (h₁ : z₁.toSchemePoint ∈ V_Y) (h₂ : z₂.toSchemePoint ∈ V_Y),
        (complexPointEval z₁ V_Y h₁ (q.eval₂ φ θ)).down =
          (complexPointEval z₂ V_Y h₂ (q.eval₂ φ θ)).down := by rintro _ _ rfl _ _; rfl
    rw [hcongr (hσ_zY j x hx) (hzY_mem (σ j x)) (complexPointOfAlgHom_mem hVY_aff _),
      complexPointEval_complexPointOfAlgHom]
    exact (hsec_ex j x hx).choose_spec q
  have hσ_right : ∀ j x, x ∈ W → fO (σ j x) = x := fun j x hx ↦ by
    have hzX_eq' : zX_of (fO (σ j x)) = zX_of x := by
      apply pm_complexPoint_eq_of_eval_eq hVX_aff _ _ (hzX_mem (fO (σ j x))) (hzX_mem x)
      intro a
      apply ULift.ext
      have h1 := hev_eval₂ (σ j x) (Polynomial.C a)
      have h2 := hσ_eval j x hx (Polynomial.C a)
      rw [Polynomial.eval₂_C, Polynomial.map_C, Polynomial.eval_C] at h1 h2
      exact h1.symm.trans h2
    apply Subtype.ext; apply Subtype.ext
    rw [← hzX_eq (fO (σ j x)), ← hzX_eq x, hzX_eq']
  have hσ_mem : ∀ j x, x ∈ W → σ j x ∈ S j ∧ fO (σ j x) = x := fun j x hx ↦ by
    refine ⟨⟨?_, ?_⟩, hσ_right j x hx⟩
    · change fO (σ j x) ∈ W; rw [hσ_right j x hx]; exact hx
    · change evθ_reg (σ j x).val ∈ Metric.ball (t₀ j) (ε j)
      rw [hevθ_reg (σ j x).val (zY_of (σ j x)) (hzY_eq (σ j x)) (hzY_mem (σ j x))]
      have h1 := hσ_eval j x hx Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.map_X, Polynomial.eval_X] at h1
      rw [h1]; exact hρ_in j _ (Metric.ball_subset_ball hr₁_le0 hx.2)
  have hσ_left : ∀ j y, y ∈ S j → σ j (fO y) = y := fun j y hy ↦ by
    have hθ_eq : evθ_reg y.val = ρ j (cX₀ (fO y).val) := by
      have hroot : (P.map (evRing (fO y))).eval (evθ_reg y.val) = 0 := by
        rw [← hev_eval₂ y P, hP_eval, map_zero]; rfl
      rw [← hPw_eq_map (fO y) hy.1.1] at hroot
      obtain ⟨j', hj'⟩ := (hρ_iff (cX₀ (fO y).val) (Metric.ball_subset_ball hr₁_le0 hy.1.2)
        (evθ_reg y.val)).mp hroot
      have hjj' : j' = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne)
          (by
            change evθ_reg y.val ∈ Metric.ball (t₀ j') (ε j')
            rw [hj']; exact hρ_in j' _ (Metric.ball_subset_ball hr₁_le0 hy.1.2))
          hy.2
      rwa [hjj'] at hj'
    have hzY_eq' : zY_of (σ j (fO y)) = zY_of y := by
      apply pm_complexPoint_eq_of_eval_eq hVY_aff _ _ (hzY_mem _) (hzY_mem y)
      intro b
      obtain ⟨q, rfl⟩ := hsurj b
      apply ULift.ext
      rw [hσ_eval j (fO y) hy.1 q, hev_eval₂ y q, hθ_eq]
    apply Subtype.ext; apply Subtype.ext
    rw [← hzY_eq (σ j (fO y)), ← hzY_eq y, hzY_eq']
  -- Continuity and holomorphicity of each local section `σ j` at every `x₁ ∈ W` via `eY`!
  let eY : ProjectiveEmbedding toSpecY := Classical.choice hprojY.exists_closedImmersion
  let N := eY.ambientDim
  let ιP := subvarietySmoothProjImmersion (d := d_Y) (p := p) (toSpecC := toSpecY) eY η_Y hη_Y
  have hσ_loc : ∀ (j : Fin deg_f) (x₁ : O_X) (hx₁ : x₁ ∈ W),
      ContinuousAt (σ j) x₁ ∧
      ∀ (cX : OpenPartialHomeomorph O_X (Fin (d_X - p_X) → ℂ)),
        cX ∈ atlas (Fin (d_X - p_X) → ℂ) O_X → x₁ ∈ cX.source →
        ∀ (cY : OpenPartialHomeomorph O_Y (Fin (d_Y - p) → ℂ)),
        cY ∈ atlas (Fin (d_Y - p) → ℂ) O_Y → σ j x₁ ∈ cY.source →
        ContDiffAt ℂ ω (fun w ↦ (cY (σ j (cX.symm w))) ∘ finCongr hdim) (cX x₁) := by
    intro j x₁ hx₁
    let y₁ : O_Y := σ j x₁
    let zY₁ := zY_of y₁
    obtain ⟨i, hi_src⟩ :=
      exists_chart_projComplexPoint (ComplexPoints.map eY.hom eY.comm y₁.val.val)
    let Ui : (ProjSpaceComplex.{u} N).Opens := projBasicOpen.{u} N i
    have hUi_aff : IsAffineOpen Ui :=
      Proj.isAffineOpen_basicOpen (projGrading.{u} N) (MvPolynomial.X i)
        (mem_projGrading_X N i) Nat.zero_lt_one
    let fP : Z_Y ⟶ ProjSpaceComplex.{u} N := subvarietyIncl η_Y ≫ eY.hom
    have hfP_comm : fP ≫ projSpaceToSpecC.{u} N = subvarietyToSpecC toSpecY η_Y := by
      dsimp only [fP, subvarietyToSpecC]; rw [Category.assoc, eY.comm]
    let UZ : Z_Y.Opens := fP ⁻¹ᵁ Ui
    have hUZ_aff : IsAffineOpen UZ := hUi_aff.preimage fP
    have hzY₁_UZ : zY₁.toSchemePoint ∈ UZ := by
      change fP.base zY₁.toSchemePoint ∈ Ui
      have h1 : fP.base zY₁.toSchemePoint =
          (ComplexPoints.map eY.hom eY.comm y₁.val.val).toSchemePoint := by
        rw [← hzY_eq y₁]; rfl
      rw [h1]; exact hi_src
    obtain ⟨s₁, s₂, hWY_eq, hzY₁_W⟩ :=
      exists_basicOpen_le_affine_inter hVY_aff hUZ_aff zY₁.toSchemePoint ⟨hzY_mem y₁, hzY₁_UZ⟩
    let W_Y : Z_Y.Opens := Z_Y.basicOpen s₁
    have hWY_le_VY : W_Y ≤ V_Y := Z_Y.basicOpen_le s₁
    have hWY_le_UZ : W_Y ≤ UZ := by dsimp only [W_Y]; rw [hWY_eq]; exact Z_Y.basicOpen_le s₂
    let resW_VY : Γ(Z_Y, V_Y) →+* Γ(Z_Y, W_Y) := (Z_Y.presheaf.map (homOfLE hWY_le_VY).op).hom
    let resW_UZ : Γ(Z_Y, UZ) →+* Γ(Z_Y, W_Y) := (Z_Y.presheaf.map (homOfLE hWY_le_UZ).op).hom
    let _ : Algebra Γ(Z_Y, V_Y) Γ(Z_Y, W_Y) := resW_VY.toAlgebra
    have hlocW : IsLocalization.Away s₁ Γ(Z_Y, W_Y) := hVY_aff.isLocalization_basicOpen s₁
    let eUi := Proj.basicOpenIsoAway (projGrading.{u} N) (MvPolynomial.X i)
      (mem_projGrading_X N i) Nat.zero_lt_one
    let x_sec : Fin N → Γ(Z_Y, UZ) := fun k ↦
      (eUi.hom ≫ fP.app Ui).hom (polyNToAwayEquiv.{u} N i (MvPolynomial.X k))
    have hcoord_repr : ∀ k : Fin N, ∃ (b_k : Γ(Z_Y, V_Y)) (m_k : ℕ),
        resW_UZ (x_sec k) * resW_VY (s₁ ^ m_k) = resW_VY b_k := fun k ↦ by
      obtain ⟨⟨b_k, ⟨_, m_k, rfl⟩⟩, hEq⟩ :=
        IsLocalization.surj (Submonoid.powers s₁) (resW_UZ (x_sec k))
      exact ⟨b_k, m_k, hEq⟩
    choose b_k m_k hbk_eq using hcoord_repr
    -- Holomorphicity of `x ↦ (complexPointEval (zY_of (σ j x)) V_Y _ b).down` in charts at `x₁`:
    let evB : Γ(Z_Y, V_Y) → O_X → ℂ := fun b x ↦
      if hx : x ∈ W then (complexPointEval (zY_of (σ j x)) V_Y (hzY_mem (σ j x)) b).down else 0
    have hevB_cd : ∀ (b : Γ(Z_Y, V_Y)) (c : OpenPartialHomeomorph ZX_reg (Fin (d_X - p_X) → ℂ)),
        c ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg → x₁.val ∈ c.source →
        ContDiffAt ℂ ω (fun w ↦ if hw : c.symm w ∈ O_X then evB b ⟨c.symm w, hw⟩ else 0)
          (c x₁.val) := by
      intro b c hc hx₁c
      obtain ⟨q, rfl⟩ := hsurj b
      let Fq : (Fin (d_X - p_X) → ℂ) → ℂ := fun w ↦
        ∑ r ∈ Finset.range (q.natDegree + 1),
          evA_reg (q.coeff r) (c.symm w) * (ρ j ((c.symm.trans cX₀) w)) ^ r
      have htr_cd : ContDiffAt ℂ ω (c.symm.trans cX₀) (c x₁.val) := by
        have hcd : ContDiffOn ℂ ω (c.symm.trans cX₀) (c.symm.trans cX₀).source := by
          simpa [contDiffPregroupoid] using
            ((contDiffGroupoid ω (𝓘(ℂ, Fin (d_X - p_X) → ℂ))).compatible hc hcX₀).1
        exact hcd.contDiffAt ((c.symm.trans cX₀).open_source.mem_nhds
          ⟨c.map_source hx₁c, by
            change c.symm (c x₁.val) ∈ cX₀.source; rw [c.left_inv hx₁c]; exact hx₁.1⟩)
      have hρ_at : ContDiffAt ℂ ω (ρ j) ((c.symm.trans cX₀) (c x₁.val)) :=
        (hρ_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds (by
          change cX₀ (c.symm (c x₁.val)) ∈ Metric.ball w₀ r₀
          rw [c.left_inv hx₁c]; exact Metric.ball_subset_ball hr₁_le0 hx₁.2))
      have hFq_cd : ContDiffAt ℂ ω Fq (c x₁.val) := by
        refine ContDiffAt.sum fun r _ ↦ ?_
        have h1 := regularSection_contDiffAt_subvarietySmooth (d := d_X) (p := p_X)
          (toSpecC := toSpecX) (f.base η_Y) hη_X V_X hVX_aff (q.coeff r)
          (evA_reg (q.coeff r)) (hevA_reg (q.coeff r)) c hc x₁.val hx₁c (zX_of x₁)
          (hzX_eq x₁) (hzX_mem x₁)
        exact h1.mul ((hρ_at.comp (c x₁.val) htr_cd).pow r)
      have hW_reg_open : IsOpen ((Subtype.val : O_X → ZX_reg) '' (W : Set O_X)) :=
        O_X.isOpen.isOpenMap_subtypeVal _ W.isOpen
      have ho := c.isOpen_inter_preimage_symm hW_reg_open
      have hev : (fun w ↦ if hw : c.symm w ∈ O_X then evB (q.eval₂ φ θ) ⟨c.symm w, hw⟩ else 0)
          =ᶠ[𝓝 (c x₁.val)] Fq := by
        filter_upwards [ho.mem_nhds ⟨c.map_source hx₁c, by
          change c.symm (c x₁.val) ∈ (Subtype.val : O_X → ZX_reg) '' (W : Set O_X)
          rw [c.left_inv hx₁c]; exact ⟨x₁, hx₁, rfl⟩⟩] with w hw
        obtain ⟨x, hxW, hx_eq⟩ := hw.2
        have hwO : c.symm w ∈ O_X := by rw [← hx_eq]; exact x.prop
        have hx_sub : (⟨c.symm w, hwO⟩ : O_X) = x := Subtype.ext hx_eq.symm
        have hxW' : x ∈ W := hxW
        simp only [hwO, ↓reduceDIte, hx_sub, evB, hxW']
        rw [hσ_eval j x hxW' q, Polynomial.eval_eq_sum_range'
          (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Polynomial.coeff_map]
        change (complexPointEval (zX_of x) V_X (hzX_mem x) (q.coeff r)).down *
            (ρ j (cX₀ x.val)) ^ r =
          evA_reg (q.coeff r) (c.symm w) * (ρ j (cX₀ (c.symm w))) ^ r
        rw [← hx_eq, hevA_reg (q.coeff r) x.val (zX_of x) (hzX_eq x) (hzX_mem x)]
      exact hFq_cd.congr_of_eventuallyEq hev
    have hevB_cont : ∀ b : Γ(Z_Y, V_Y), ContinuousAt (evB b) x₁ := fun b ↦ by
      let c := chartAt (Fin (d_X - p_X) → ℂ) x₁.val
      have hcd := hevB_cd b c (chart_mem_atlas _ _) (mem_chart_source _ _)
      have hcomp : ContinuousAt
          ((fun w ↦ if hw : c.symm w ∈ O_X then evB b ⟨c.symm w, hw⟩ else 0) ∘
            (c ∘ Subtype.val)) x₁ :=
        ContinuousAt.comp
          (g := fun w ↦ if hw : c.symm w ∈ O_X then evB b ⟨c.symm w, hw⟩ else 0)
          (f := c ∘ Subtype.val) hcd.continuousAt
          ((c.continuousAt (mem_chart_source (Fin (d_X - p_X) → ℂ) x₁.val)).comp
            continuous_subtypeVal.continuousAt)
      refine hcomp.congr ?_
      filter_upwards [(c.open_source.preimage continuous_subtypeVal).mem_nhds
        (mem_chart_source (Fin (d_X - p_X) → ℂ) x₁.val)] with x hx
      have hsym : c.symm (c x.val) = x.val := c.left_inv hx
      change (if hw : c.symm (c x.val) ∈ O_X then evB b ⟨c.symm (c x.val), hw⟩ else 0) = evB b x
      have hxO : c.symm (c x.val) ∈ O_X := by rw [hsym]; exact x.prop
      simp only [hxO, ↓reduceDIte]
      congr 1; exact Subtype.ext hsym
    have hs₁_ne : evB s₁ x₁ ≠ 0 := by
      dsimp only [evB]; simp only [hx₁, ↓reduceDIte]
      have hne := (mem_basicOpen_iff_complexPointEval_ne_zero zY₁ (hzY_mem y₁) s₁).mp hzY₁_W
      intro h0; exact hne (ULift.ext h0)
    -- On an open neighborhood `U_s₁ ⊆ W` of `x₁`, `evB s₁ x ≠ 0`, so `σ j x ∈ ιP⁻¹(chP.source)`
    -- and `chP (ιP (σ j x)) k = evB (b_k k) x / (evB s₁ x) ^ (m_k k)`!
    let chP := projSpaceOpenChart.{u} N i
    have hchP : chP ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
    have hUs₁_nhds : ((W : Set O_X) ∩ (evB s₁ ⁻¹' ({0}ᶜ))) ∈ 𝓝 x₁ :=
      Filter.inter_mem (W.isOpen.mem_nhds hx₁)
        ((hevB_cont s₁).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hs₁_ne))
    have hproj_rat : ∀ x : O_X, x ∈ W → evB s₁ x ≠ 0 →
        ιP.toFun (σ j x).val ∈ chP.source ∧
        ∀ k : Fin N, chP (ιP.toFun (σ j x).val) k = evB (b_k k) x / (evB s₁ x) ^ m_k k := by
      intro x hxW hs_ne
      let y := σ j x
      let z := zY_of y
      have hzWY : z.toSchemePoint ∈ W_Y := by
        rw [mem_basicOpen_iff_complexPointEval_ne_zero z (hzY_mem y) s₁]
        intro h0; apply hs_ne
        dsimp only [evB]; simp only [hxW, ↓reduceDIte]; exact congrArg ULift.down h0
      have hzUZ : z.toSchemePoint ∈ UZ := hWY_le_UZ hzWY
      have hcomp_P : ιP.toFun y.val = ComplexPoints.map fP hfP_comm z := by
        change ComplexPoints.map eY.hom eY.comm y.val.val = _
        rw [← hzY_eq y]
        exact (ComplexPoints.map_comp (subvarietyIncl η_Y) eY.hom rfl eY.comm z).symm
      have hsrc : ιP.toFun y.val ∈ chP.source := by rw [hcomp_P]; exact hzUZ
      refine ⟨hsrc, fun k ↦ ?_⟩
      have hxk_eval : (complexPointEval z UZ hzUZ (x_sec k)).down = chP (ιP.toFun y.val) k := by
        have hsrc' : ComplexPoints.map fP hfP_comm z ∈ projChartSet.{u} N i := hzUZ
        rw [hcomp_P]
        dsimp only [x_sec]
        rw [← complexPointEval_pullback_projChart z N i fP hfP_comm hzUZ]
        rw [polyNToAwayEquiv_X]
        change (projPointChartRingHom (ComplexPoints.map fP hfP_comm z) i hzUZ
          (coordRatio.{u} N i (i.succAbove k))).down = _
        dsimp only [chP]
        rw [projSpaceOpenChart, openPartialHomeomorphOfOpenSubtype_apply_of_mem _ _ hsrc']
        rfl
      have hmul := congrArg (fun t : Γ(Z_Y, W_Y) ↦ (complexPointEval z W_Y hzWY t).down) (hbk_eq k)
      rw [map_mul] at hmul
      change ((complexPointEval z W_Y hzWY (resW_UZ (x_sec k))) *
          (complexPointEval z W_Y hzWY (resW_VY (s₁ ^ m_k k)))).down =
        (complexPointEval z W_Y hzWY (resW_VY (b_k k))).down at hmul
      rw [complexPointEval_res z hWY_le_UZ hzWY, complexPointEval_res z hWY_le_VY hzWY,
        complexPointEval_res z hWY_le_VY hzWY] at hmul
      change (complexPointEval z UZ hzUZ (x_sec k)).down *
          (complexPointEval z V_Y (hzY_mem y) (s₁ ^ m_k k)).down =
        (complexPointEval z V_Y (hzY_mem y) (b_k k)).down at hmul
      have hpow_down : ((complexPointEval z V_Y (hzY_mem y) s₁) ^ m_k k).down =
          (complexPointEval z V_Y (hzY_mem y) s₁).down ^ m_k k :=
        (ULift.ringEquiv (R := ℂ)).toRingHom.map_pow (complexPointEval z V_Y (hzY_mem y) s₁) _
      rw [map_pow, hpow_down, hxk_eval] at hmul
      have hb_eq : (complexPointEval z V_Y (hzY_mem y) (b_k k)).down = evB (b_k k) x := by
        dsimp only [evB, z, y]; simp only [hxW, ↓reduceDIte]
      have hs_eq : (complexPointEval z V_Y (hzY_mem y) s₁).down = evB s₁ x := by
        dsimp only [evB, z, y]; simp only [hxW, ↓reduceDIte]
      rw [hb_eq, hs_eq] at hmul
      exact eq_div_of_mul_eq (pow_ne_zero _ hs_ne) hmul
    -- Deduce `ContinuousAt (σ j) x₁` from `IsInducing` of `chP ∘ ιP`:
    have hcont_P : ContinuousAt (fun x : O_X ↦ chP (ιP.toFun (σ j x).val)) x₁ := by
      have hrat_cont : ContinuousAt
          (fun x : O_X ↦ fun k : Fin N ↦ evB (b_k k) x / (evB s₁ x) ^ m_k k) x₁ :=
        continuousAt_pi.mpr fun k ↦ (hevB_cont (b_k k)).div
          ((hevB_cont s₁).pow (m_k k)) (pow_ne_zero _ hs₁_ne)
      refine hrat_cont.congr ?_
      filter_upwards [hUs₁_nhds] with x hx
      funext k; exact (hproj_rat x hx.1 hx.2).2 k |>.symm
    have hcont_σ : ContinuousAt (σ j) x₁ := by
      let emb : O_Y → ComplexPoints (projSpaceToSpecC.{u} N) := fun y ↦ ιP.toFun y.val
      have hemb_ind : Topology.IsInducing emb :=
        ((isClosedEmbedding_map_of_isClosedImmersion eY.hom eY.comm).isInducing.comp
          Topology.IsInducing.subtypeVal).comp Topology.IsInducing.subtypeVal
      rw [hemb_ind.continuousAt_iff]
      have hsrc₁ : emb (σ j x₁) ∈ chP.source := (hproj_rat x₁ hx₁ hs₁_ne).1
      have hinv_cont : ContinuousAt (chP.symm ∘ fun x : O_X ↦ chP (emb (σ j x))) x₁ :=
        ContinuousAt.comp (g := chP.symm) (f := fun x : O_X ↦ chP (emb (σ j x)))
          (chP.continuousOn_symm.continuousAt (chP.open_target.mem_nhds
            (chP.map_source hsrc₁))) hcont_P
      refine hinv_cont.congr ?_
      filter_upwards [hUs₁_nhds] with x hx
      exact chP.left_inv (hproj_rat x hx.1 hx.2).1
    refine ⟨hcont_σ, fun cX hcX hx₁X cY hcY hy₁Y ↦ ?_⟩
    rcases hcX with ⟨_, ⟨x0, rfl⟩, rfl⟩
    rcases hcY with ⟨_, ⟨y0, rfl⟩, rfl⟩
    let cX_reg := chartAt (Fin (d_X - p_X) → ℂ) x0.val
    have hcX_reg : cX_reg ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg := chart_mem_atlas _ _
    let cY_reg := chartAt (Fin (d_Y - p) → ℂ) y0.val
    have hcY_reg : cY_reg ∈ atlas (Fin (d_Y - p) → ℂ) ZY_reg := chart_mem_atlas _ _
    let cX' := cX_reg.subtypeRestr ⟨x0⟩
    let cY' := cY_reg.subtypeRestr ⟨y0⟩
    have hx₁_reg : x₁.val ∈ cX_reg.source := by
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx₁X
    have hy₁_reg : y₁.val ∈ cY_reg.source := by
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy₁Y
    let v₁ : Fin (d_Y - p) → ℂ := cY_reg y₁.val
    let H_emb : (Fin (d_Y - p) → ℂ) → (Fin N → ℂ) := chP ∘ ιP.toFun ∘ cY_reg.symm
    have hHemb_cd : ContDiffAt ℂ ω H_emb v₁ :=
      (ιP.toHolomorphicMap.contDiffOn_inCharts hcY_reg hchP).contDiffAt
        ((cY_reg.isOpen_inter_preimage_symm (chP.open_source.preimage ιP.contMDiff.continuous)
          ).mem_nhds ⟨cY_reg.map_source hy₁_reg, by
            change ιP.toFun (cY_reg.symm (cY_reg y₁.val)) ∈ chP.source
            rw [cY_reg.left_inv hy₁_reg]; exact (hproj_rat x₁ hx₁ hs₁_ne).1⟩)
    have hHemb_inj : Function.Injective (fderiv ℂ H_emb v₁) := by
      intro u₁ u₂ hEq
      have hdR := ((hHemb_cd.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
      have hinjR := ιP.fderiv_injective cY_reg hcY_reg chP hchP v₁ (cY_reg.map_source hy₁_reg)
        (by
          change ιP.toFun (cY_reg.symm (cY_reg y₁.val)) ∈ chP.source
          rw [cY_reg.left_inv hy₁_reg]; exact (hproj_rat x₁ hx₁ hs₁_ne).1)
      apply hinjR
      change (fderiv ℝ H_emb v₁) u₁ = (fderiv ℝ H_emb v₁) u₂
      rw [hdR]; exact hEq
    obtain ⟨π_L, hπ_L⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ H_emb v₁).toLinearMap
      (LinearMap.ker_eq_bot.mpr hHemb_inj)
    let π_CLM : (Fin N → ℂ) →L[ℂ] (Fin (d_Y - p) → ℂ) := π_L.toContinuousLinearMap
    let H : (Fin (d_Y - p) → ℂ) → (Fin (d_Y - p) → ℂ) := π_CLM ∘ H_emb
    have hH_cd : ContDiffAt ℂ ω H v₁ := π_CLM.contDiff.contDiffAt.comp v₁ hHemb_cd
    let idCLE : (Fin (d_Y - p) → ℂ) ≃L[ℂ] (Fin (d_Y - p) → ℂ) :=
      ContinuousLinearEquiv.refl ℂ (Fin (d_Y - p) → ℂ)
    have hH_fderiv : HasFDerivAt H (idCLE : (Fin (d_Y - p) → ℂ) →L[ℂ] (Fin (d_Y - p) → ℂ)) v₁ := by
      have h1 := π_CLM.hasFDerivAt.comp v₁ (hHemb_cd.differentiableAt (by simp)).hasFDerivAt
      have heq : π_CLM.comp (fderiv ℂ H_emb v₁) =
          (idCLE : (Fin (d_Y - p) → ℂ) →L[ℂ] (Fin (d_Y - p) → ℂ)) := by
        apply ContinuousLinearMap.ext; intro u; exact LinearMap.congr_fun hπ_L u
      rwa [heq] at h1
    have hH_strict : HasStrictFDerivAt H (idCLE : (Fin (d_Y - p) → ℂ) →L[ℂ] (Fin (d_Y - p) → ℂ))
        v₁ := hH_cd.hasStrictFDerivAt hH_fderiv (by simp)
    let hloc := hH_strict.localInverse H idCLE v₁
    have hhloc_cd : ContDiffAt ℂ ω hloc (H v₁) := hH_cd.to_localInverse hH_fderiv (by simp)
    -- Holomorphicity of `w ↦ chP (ιP (σ j (cX'.symm w)).val)` at `cX' x₁`:
    let G : (Fin (d_X - p_X) → ℂ) → (Fin N → ℂ) := fun w k ↦
      (if hw : cX_reg.symm w ∈ O_X then evB (b_k k) ⟨cX_reg.symm w, hw⟩ else 0) /
        (if hw : cX_reg.symm w ∈ O_X then evB s₁ ⟨cX_reg.symm w, hw⟩ else 0) ^ m_k k
    have hG_cd : ContDiffAt ℂ ω G (cX' x₁) := by
      refine contDiffAt_pi.mpr fun k ↦ ?_
      have hnum := hevB_cd (b_k k) cX_reg hcX_reg hx₁_reg
      have hden := (hevB_cd s₁ cX_reg hcX_reg hx₁_reg).pow (m_k k)
      have hden_ne : (if hw : cX_reg.symm (cX_reg x₁.val) ∈ O_X then
          evB s₁ ⟨cX_reg.symm (cX_reg x₁.val), hw⟩ else 0) ^ m_k k ≠ 0 := by
        have hsym := cX_reg.left_inv hx₁_reg
        have hwO : cX_reg.symm (cX_reg x₁.val) ∈ O_X := by rw [hsym]; exact x₁.prop
        simp only [hwO, ↓reduceDIte]
        have heq : (⟨cX_reg.symm (cX_reg x₁.val), hwO⟩ : O_X) = x₁ := Subtype.ext hsym
        rw [heq]; exact pow_ne_zero _ hs₁_ne
      exact hnum.div hden hden_ne
    have hG_pt : π_CLM (G (cX' x₁)) = H v₁ := by
      congr 1; funext k
      have hsym := cX_reg.left_inv hx₁_reg
      have hwO : cX_reg.symm (cX_reg x₁.val) ∈ O_X := by rw [hsym]; exact x₁.prop
      change (if hw : cX_reg.symm (cX_reg x₁.val) ∈ O_X then
          evB (b_k k) ⟨cX_reg.symm (cX_reg x₁.val), hw⟩ else 0) /
        (if hw : cX_reg.symm (cX_reg x₁.val) ∈ O_X then
          evB s₁ ⟨cX_reg.symm (cX_reg x₁.val), hw⟩ else 0) ^ m_k k =
        chP (ιP.toFun (cY_reg.symm (cY_reg y₁.val))) k
      simp only [hwO, ↓reduceDIte]
      have heq : (⟨cX_reg.symm (cX_reg x₁.val), hwO⟩ : O_X) = x₁ := Subtype.ext hsym
      rw [heq, cY_reg.left_inv hy₁_reg]
      exact ((hproj_rat x₁ hx₁ hs₁_ne).2 k).symm
    have hcont_cY : ContinuousAt (fun w ↦ cY' (σ j (cX'.symm w))) (cX' x₁) := by
      have h1 : ContinuousAt (cX'.symm) (cX' x₁) :=
        cX'.continuousOn_symm.continuousAt (cX'.open_target.mem_nhds (cX'.map_source hx₁X))
      have h2 : ContinuousAt (σ j) (cX'.symm (cX' x₁)) := by rw [cX'.left_inv hx₁X]; exact hcont_σ
      have h3 : ContinuousAt cY' (σ j (cX'.symm (cX' x₁))) := by
        rw [cX'.left_inv hx₁X]; exact cY'.continuousAt hy₁Y
      exact ContinuousAt.comp (g := cY') (f := σ j ∘ cX'.symm) h3
        (ContinuousAt.comp (g := σ j) (f := cX'.symm) h2 h1)
    have hnhds_H : ∀ᶠ w in 𝓝 (cX' x₁),
        cY' (σ j (cX'.symm w)) ∈ (hH_strict.toOpenPartialHomeomorph H).source :=
      hcont_cY.eventually ((hH_strict.toOpenPartialHomeomorph H).open_source.mem_nhds (by
        change cY' (σ j (cX'.symm (cX' x₁))) ∈ _
        rw [cX'.left_inv hx₁X]; exact hH_strict.mem_toOpenPartialHomeomorph_source))
    have hnhds_Us : ∀ᶠ w in 𝓝 (cX' x₁), cX'.symm w ∈ ((W : Set O_X) ∩ (evB s₁ ⁻¹' ({0}ᶜ))) :=
      (cX'.continuousOn_symm.continuousAt (cX'.open_target.mem_nhds
        (cX'.map_source hx₁X))).eventually (by rw [cX'.left_inv hx₁X]; exact hUs₁_nhds)
    have hnhds_srcY : ∀ᶠ w in 𝓝 (cX' x₁), σ j (cX'.symm w) ∈ cY'.source := by
      have h1 : ContinuousAt (cX'.symm) (cX' x₁) :=
        cX'.continuousOn_symm.continuousAt (cX'.open_target.mem_nhds (cX'.map_source hx₁X))
      have h2 : ContinuousAt (σ j) (cX'.symm (cX' x₁)) := by rw [cX'.left_inv hx₁X]; exact hcont_σ
      exact (ContinuousAt.comp (g := σ j) (f := cX'.symm) h2 h1).eventually
        (cY'.open_source.mem_nhds (by
          change σ j (cX'.symm (cX' x₁)) ∈ cY'.source
          rw [cX'.left_inv hx₁X]; exact hy₁Y))
    have hev_inv : (fun w ↦ cY' (σ j (cX'.symm w))) =ᶠ[𝓝 (cX' x₁)]
        (fun w ↦ hloc (π_CLM (G w))) := by
      filter_upwards [cX'.open_target.mem_nhds (cX'.map_source hx₁X), hnhds_H, hnhds_Us,
        hnhds_srcY] with w hwT hwH hwUs hwY
      have hsym_x : (cX'.symm w).val = cX_reg.symm w := cX_reg.subtypeRestr_symm_apply ⟨x0⟩ hwT
      have hwO : cX_reg.symm w ∈ O_X := by rw [← hsym_x]; exact (cX'.symm w).prop
      have hx_sub : (⟨cX_reg.symm w, hwO⟩ : O_X) = cX'.symm w := Subtype.ext hsym_x.symm
      have hy_reg : (σ j (cX'.symm w)).val ∈ cY_reg.source := by
        rwa [OpenPartialHomeomorph.subtypeRestr_source] at hwY
      have hGw : G w = H_emb (cY' (σ j (cX'.symm w))) := by
        funext k
        dsimp only [G, H_emb, cY']
        simp only [hwO, ↓reduceDIte, hx_sub]
        change evB (b_k k) (cX'.symm w) / evB s₁ (cX'.symm w) ^ m_k k =
          chP (ιP.toFun (cY_reg.symm (cY_reg (σ j (cX'.symm w)).val))) k
        rw [cY_reg.left_inv hy_reg]
        exact ((hproj_rat (cX'.symm w) hwUs.1 hwUs.2).2 k).symm
      rw [hGw]
      exact ((hH_strict.toOpenPartialHomeomorph H).left_inv hwH).symm
    have hcomp_cd : ContDiffAt ℂ ω (fun w ↦ cY' (σ j (cX'.symm w))) (cX' x₁) := by
      have h1 : ContDiffAt ℂ ω (hloc ∘ π_CLM ∘ G) (cX' x₁) := by
        rw [← hG_pt] at hhloc_cd
        exact hhloc_cd.comp (cX' x₁) (π_CLM.contDiff.contDiffAt.comp (cX' x₁) hG_cd)
      exact h1.congr_of_eventuallyEq hev_inv
    exact (((LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ)
      (finCongr hdim.symm)).toContinuousLinearMap.contDiff.contDiffAt).comp (cX' x₁) hcomp_cd)
  refine ⟨W, hx₀W, S, hS_disj, hS_pre, σ, hσ_mem, hσ_left,
    fun j x hxW ↦ (hσ_loc j x hxW).1.continuousWithinAt, fun j cX hcX cY hcY w hw ↦ ?_⟩
  have hxW : cX.symm w ∈ W := hw.2.1
  have h1 := (hσ_loc j (cX.symm w) hxW).2 cX hcX (cX.map_target hw.1) cY hcY hw.2.2
  rw [cX.right_inv hw.1] at h1
  exact ((h1.of_le le_top).restrict_scalars ℝ).contDiffWithinAt

/-- **Target Theorem 3 — Generically Finite Degree Formula for Arbitrary `Spec ℂ`-Morphisms**:
For ANY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties of ANY dimensions
`d_Y, d_X`, and ANY point `η_Y : Y` of codimension `p` whose image `f.base η_Y : X` has codimension
`p_X` with equal subvariety dimensions `d_X - p_X = d_Y - p`:
`f_*(cl_p([Z_Y])) = (f.residueDegree η_Y : ℚ) • cl_{p_X}([Z_X])`! -/
theorem smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism
    {Y X : Scheme.{u}} {d_Y d_X p p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (η_Y : Y) (hη_Y : Order.coheight η_Y = (p : ℕ∞))
    (hη_X : Order.coheight (f.base η_Y) = (p_X : ℕ∞))
    (hdim : d_X - p_X = d_Y - p) :
    have hp : p ≤ d_Y :=
      (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
    have hpX : p_X ≤ d_X :=
      (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX)
        (f.base η_Y) hη_X).1
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * p ≤ 2 * d_Y) (by omega : 2 * p_X ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * p = 2 * d_X - 2 * p_X)
        (irreducibleCycleClass (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y) =
      (f.residueDegree η_Y : ℚ) •
        irreducibleCycleClass (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y) hη_X := by
  classical
  let _ := smoothProjectiveChartedSpace d_Y toSpecY
  let _ := smoothProjectiveIsManifold d_Y toSpecY
  let _ := isManifold_real_infty d_Y (ComplexPoints toSpecY)
  let _ := smoothProjectiveChartedSpace d_X toSpecX
  let _ := smoothProjectiveIsManifold d_X toSpecX
  let _ := isManifold_real_infty d_X (ComplexPoints toSpecX)
  have hp : p ≤ d_Y :=
    (subvariety_smoothLocus_relativeDimension (d := d_Y) (toSpecC := toSpecY) η_Y hη_Y).1
  have hpX : p_X ≤ d_X :=
    (subvariety_smoothLocus_relativeDimension (d := d_X) (toSpecC := toSpecX) (f.base η_Y) hη_X).1
  let m := d_Y - p
  let _ := subvarietySmoothChartedSpace d_Y p toSpecY η_Y hη_Y
  let _ := subvarietySmoothIsManifold d_Y p toSpecY η_Y hη_Y
  let _ := isManifold_real_infty m (subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y)
  let _ := subvarietySmoothChartedSpace d_X p_X toSpecX (f.base η_Y) hη_X
  let _ := subvarietySmoothIsManifold d_X p_X toSpecX (f.base η_Y) hη_X
  let _ := isManifold_real_infty (d_X - p_X)
    (subvarietySmoothComplexPoints (toSpecC := toSpecX) (f.base η_Y))
  let M_Y := ComplexPoints toSpecY
  let M_X := ComplexPoints toSpecX
  let ZY_reg := subvarietySmoothComplexPoints (toSpecC := toSpecY) η_Y
  let ZX_reg := subvarietySmoothComplexPoints (toSpecC := toSpecX) (f.base η_Y)
  have _ : IsProper f := isProper_of_hom_specC f hi
  let Z_Y := subvarietyScheme η_Y
  let Z_X := subvarietyScheme (f.base η_Y)
  let f_Z := subvarietyMap f η_Y
  -- Step 1: Extract the monogenic finite étale open pair `(V_X, V_Y)` and covering `fO`:
  obtain ⟨V_X, hVX_aff, hgX_VX, hVX_reg, V_Y, hVY_aff, hVY_eq, hVY_reg, θ, P, u, v,
    hdeg_pos, hP_monic, hP_deg, hP_eval, hcop, hsurj, hker⟩ :=
    exists_etale_finite_open_of_eq_dim f hi η_Y hη_Y hη_X hdim
  obtain ⟨O_X, O_Y, fO, hOX_set, hOY_set, hfO_val, hfO_cont, hfO_holo, hfO_cov⟩ :=
    exists_evenlyCovered_biholomorphic_open_of_etale f hi η_Y hη_Y hη_X hdim
      V_X hVX_aff hgX_VX hVX_reg V_Y hVY_aff hVY_eq hVY_reg θ P u v
      hdeg_pos hP_monic hP_deg hP_eval hcop hsurj hker
  -- Step 2: Build the codimension `≥ p_X + 1` closed bad locus `B_X = ι_X(V_Xᶜ) ⊆ X`:
  let B_X : Set X := (subvarietyIncl (f.base η_Y)).base '' (V_X : Set Z_X)ᶜ
  have hBX_closed : IsClosed B_X :=
    (subvarietyIncl (f.base η_Y)).isClosedMap _ V_X.isOpen.isClosed_compl
  have hBX_codim : ∀ x ∈ B_X, ((p_X + 1 : ℕ) : ℕ∞) ≤ Order.coheight x := by
    rintro x ⟨z, hz_not, rfl⟩
    have hz_ne : z ≠ genericPoint Z_X := fun h ↦ hz_not (h ▸ hgX_VX)
    have hx_ne : (subvarietyIncl (f.base η_Y)).base z ≠ f.base η_Y := by
      intro h
      apply hz_ne
      exact (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective
        (h.trans (subvarietyIncl_genericPoint (toSpecC := toSpecX) (f.base η_Y)).symm)
    have hspec : f.base η_Y ⤳ (subvarietyIncl (f.base η_Y)).base z :=
      specializes_iff_mem_closure.mpr (by
        rw [← range_subvarietyIncl (f.base η_Y)]; exact Set.mem_range_self z)
    have hlt : (subvarietyIncl (f.base η_Y)).base z < f.base η_Y :=
      lt_iff_le_not_ge.mpr ⟨hspec, fun h ↦ hx_ne (hspec.antisymm h).eq.symm⟩
    have h1 := Order.coheight_add_one_le hlt
    rw [hη_X] at h1
    exact_mod_cast h1
  let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d_Y) (d₂ := d_X) f hi
  let fReal := holomorphic_toRealSmoothMap fHol
  let U_X := subvarietySmoothAmbientOpen (d := d_X) toSpecX (f.base η_Y)
  let U_Y := subvarietySmoothAmbientOpen (d := d_Y) toSpecY η_Y
  have hBX_cplx_closed : IsClosed (ComplexPoints.toSchemePoint (toSpecC := toSpecX) ⁻¹' B_X) :=
    hBX_closed.preimage (continuous_toSchemePoint_of_isProjective toSpecX)
  let U_X0 : Opens M_X :=
    ⟨(ComplexPoints.toSchemePoint (toSpecC := toSpecX) ⁻¹' B_X)ᶜ, hBX_cplx_closed.isOpen_compl⟩
  let U_Y0 : Opens M_Y :=
    ⟨fHol.toFun ⁻¹' (U_X0 : Set M_X), U_X0.isOpen.preimage fHol.contMDiff.continuous⟩
  have hUX0_le : U_X0 ≤ U_X := by
    intro x hx hsing
    obtain ⟨wX, hwX_not, hwX_eq⟩ := hsing
    apply hx
    refine ⟨wX, fun hwV ↦ hwX_not (hVX_reg hwV), hwX_eq⟩
  have hUY0_le : U_Y0 ≤ U_Y := by
    intro y hy hsing
    obtain ⟨wY, hwY_not, hwY_eq⟩ := hsing
    apply hy
    change (ComplexPoints.map f hi y).toSchemePoint ∈ B_X
    refine ⟨f_Z.base wY, fun hfV ↦ hwY_not (hVY_reg (hVY_eq.symm ▸ hfV)), ?_⟩
    change (f_Z ≫ subvarietyIncl (f.base η_Y)).base wY = _
    rw [subvarietyMap_fac]
    change f.base ((subvarietyIncl η_Y).base wY) = f.base y.toSchemePoint
    rw [hwY_eq]
  -- `U_X0 ∩ ZX_reg = O_X` and `U_Y0 ∩ ZY_reg = O_Y`!
  have hOX_iff : ∀ x : ZX_reg, x.val ∈ (U_X0 : Set M_X) ↔ x ∈ (O_X : Set ZX_reg) := by
    intro x; rw [hOX_set]; constructor
    · intro hxU
      have hxZ : x.val.toSchemePoint ∈ closure ({f.base η_Y} : Set X) := by
        have := x.prop.1; rwa [subvarietyComplexPoints_eq_preimage] at this
      have hker : (subvarietyIncl (f.base η_Y)).ker ≤ x.val.val.ker := by
        intro U
        have hrad : (x.val.val.ker.ideal U).IsRadical := by
          rw [Scheme.Hom.ker_apply]
          have : _root_.IsReduced Γ(SpecComplex.{u}, x.val.val ⁻¹ᵁ U.val) := inferInstance
          intro a ⟨n, hn⟩; rw [RingHom.mem_ker, map_pow] at hn
          exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
        have hsup : x.val.val.ker.support ≤ (subvarietyIncl (f.base η_Y)).ker.support := by
          change (x.val.val.ker.support : Set X) ⊆
            ((subvarietyIncl (f.base η_Y)).ker.support : Set X)
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
            (subvarietyIncl (f.base η_Y)).isClosedEmbedding.isClosed_range.closure_eq,
            range_subvarietyIncl (f.base η_Y)]
          have hrx : Set.range x.val.val = {x.val.toSchemePoint} := by
            ext t; exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
              fun ht ↦ ⟨default, ht.symm⟩⟩
          rw [hrx]; exact closure_minimal (Set.singleton_subset_iff.mpr hxZ) isClosed_closure
        have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
        rw [Scheme.IdealSheafData.vanishingIdeal_support,
          Scheme.IdealSheafData.vanishingIdeal_support] at hle
        exact Ideal.le_radical.trans ((hle U).trans (le_of_eq hrad.radical))
      let z_hom := IsClosedImmersion.lift (subvarietyIncl (f.base η_Y)) x.val.val hker
      have hz_fac : z_hom ≫ subvarietyIncl (f.base η_Y) = x.val.val :=
        IsClosedImmersion.lift_fac _ _ _
      let z : ComplexPoints (subvarietyToSpecC toSpecX (f.base η_Y)) :=
        ⟨z_hom, by
          dsimp only [subvarietyToSpecC]; rw [← Category.assoc, hz_fac, x.val.property]⟩
      refine ⟨z, Subtype.ext hz_fac, ?_⟩
      by_contra hnot
      exact hxU ⟨z.toSchemePoint, hnot, congrArg (fun m ↦ m.base default) hz_fac⟩
    · rintro ⟨z, hz_eq, hzV⟩ ⟨wX, hw_not, hw_eq⟩
      have heq : wX = z.toSchemePoint :=
        (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective
          (hw_eq.trans (by rw [← hz_eq]; rfl))
      exact hw_not (heq.symm ▸ hzV)
  have hOY_iff : ∀ y : ZY_reg, y.val ∈ (U_Y0 : Set M_Y) ↔ y ∈ (O_Y : Set ZY_reg) := by
    intro y; rw [hOY_set]; constructor
    · intro hyU
      have hyZ : y.val.toSchemePoint ∈ closure ({η_Y} : Set Y) := by
        have := y.prop.1; rwa [subvarietyComplexPoints_eq_preimage] at this
      have hker : (subvarietyIncl η_Y).ker ≤ y.val.val.ker := by
        intro U
        have hrad : (y.val.val.ker.ideal U).IsRadical := by
          rw [Scheme.Hom.ker_apply]
          have : _root_.IsReduced Γ(SpecComplex.{u}, y.val.val ⁻¹ᵁ U.val) := inferInstance
          intro a ⟨n, hn⟩; rw [RingHom.mem_ker, map_pow] at hn
          exact isNilpotent_iff_eq_zero.mp ⟨n, hn⟩
        have hsup : y.val.val.ker.support ≤ (subvarietyIncl η_Y).ker.support := by
          change (y.val.val.ker.support : Set Y) ⊆ ((subvarietyIncl η_Y).ker.support : Set Y)
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
            (subvarietyIncl η_Y).isClosedEmbedding.isClosed_range.closure_eq,
            range_subvarietyIncl η_Y]
          have hry : Set.range y.val.val = {y.val.toSchemePoint} := by
            ext t; exact ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, Subsingleton.elim s default]; rfl,
              fun ht ↦ ⟨default, ht.symm⟩⟩
          rw [hry]; exact closure_minimal (Set.singleton_subset_iff.mpr hyZ) isClosed_closure
        have hle := Scheme.IdealSheafData.vanishingIdeal_antimono hsup
        rw [Scheme.IdealSheafData.vanishingIdeal_support,
          Scheme.IdealSheafData.vanishingIdeal_support] at hle
        exact Ideal.le_radical.trans ((hle U).trans (le_of_eq hrad.radical))
      let z_hom := IsClosedImmersion.lift (subvarietyIncl η_Y) y.val.val hker
      have hz_fac : z_hom ≫ subvarietyIncl η_Y = y.val.val := IsClosedImmersion.lift_fac _ _ _
      let z : ComplexPoints (subvarietyToSpecC toSpecY η_Y) :=
        ⟨z_hom, by dsimp only [subvarietyToSpecC]; rw [← Category.assoc, hz_fac, y.val.property]⟩
      refine ⟨z, Subtype.ext hz_fac, ?_⟩
      rw [hVY_eq]
      by_contra hnot
      apply hyU
      change (ComplexPoints.map f hi y.val).toSchemePoint ∈ B_X
      refine ⟨f_Z.base z.toSchemePoint, hnot, ?_⟩
      change (f_Z ≫ subvarietyIncl (f.base η_Y)).base z.toSchemePoint = _
      rw [subvarietyMap_fac]
      change f.base ((z_hom ≫ subvarietyIncl η_Y).base default) = f.base (y.val.val.base default)
      rw [hz_fac]
    · rintro ⟨z, hz_eq, hzV⟩ ⟨wX, hw_not, hw_eq⟩
      have heq : wX = f_Z.base z.toSchemePoint := by
        apply (subvarietyIncl (f.base η_Y)).isClosedEmbedding.injective
        rw [hw_eq]
        change (ComplexPoints.map f hi y.val).toSchemePoint =
          (f_Z ≫ subvarietyIncl (f.base η_Y)).base z.toSchemePoint
        rw [subvarietyMap_fac, ← hz_eq]; rfl
      rw [hVY_eq] at hzV
      exact hw_not (heq.symm ▸ hzV)
  -- Step 3: Check equality via nondegeneracy of rational Poincaré pairing on `X`!
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d_X) (toSpecC := toSpecX)
    (by omega : 2 * p_X ≤ 2 * d_X)
  apply LinearMap.ext; intro β
  apply Rat.cast_injective (α := ℂ)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast,
    smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hi
      (by omega) (by omega) (by omega),
    smoothProjective_rationalPoincarePairing_cast (d := d_Y) (toSpecC := toSpecY),
    smoothProjective_rationalPoincarePairing_cast (d := d_X) (toSpecC := toSpecX)]
  -- Lift `1 ⊗ β` on `X` to a closed compactly supported form `β_c` on `U_X0`!
  let β_dR := (smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * d_X - 2 * p_X)).symm
    (complexificationMap _ β)
  obtain ⟨γ_X0, hγ_X0⟩ := exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
    (d := d_X) (c := p_X + 1) (k := 2 * p_X) (toSpecC := toSpecX)
    B_X hBX_closed hBX_codim U_X0 rfl (by omega) (by omega) β_dR
  let γ_X0' : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) :=
    compactCInfDeRhamCast (by omega : 2 * d_X - 2 * p_X = 2 * (d_X - p_X)) γ_X0
  obtain ⟨⟨β_c0, hβ_c0_cl⟩, hβ_c0_mk⟩ := Submodule.Quotient.mk_surjective _ γ_X0'
  -- Pull `β_c0` back along `fU0 : U_Y0 → U_X0` to a compactly supported form `β_cY0` on `U_Y0`!
  let fU0 : RealSmoothMap (Fin d_Y → ℂ) (Fin d_X → ℂ) U_Y0 U_X0 :=
    RealSmoothMap.ofLocalChart (fun y ↦ ⟨fHol.toFun y.val, y.prop⟩)
      ((fHol.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _) fun y ↦ by
      let c₁ := chartAt (Fin d_Y → ℂ) y.val
      let c₂ := chartAt (Fin d_X → ℂ) (fHol.toFun y.val)
      let e₁ := c₁.subtypeRestr ⟨y⟩
      let uX : U_X0 := ⟨fHol.toFun y.val, y.prop⟩
      let e₂ := c₂.subtypeRestr ⟨uX⟩
      refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ uX,
        mem_chart_source _ y, mem_chart_source _ uX, ?_⟩
      have hy_src : y.val ∈ c₁.source := mem_chart_source (Fin d_Y → ℂ) y.val
      have hcd := (fReal.contDiffOn_inCharts (chart_mem_atlas _ y.val)
        (chart_mem_atlas _ (fHol.toFun y.val))).contDiffAt
        ((c₁.isOpen_inter_preimage_symm (c₂.open_source.preimage fReal.continuous)).mem_nhds
          ⟨c₁.map_source hy_src, by
            change fReal.toFun (c₁.symm (c₁ y.val)) ∈ c₂.source
            rw [c₁.left_inv hy_src]; exact mem_chart_source (Fin d_X → ℂ) (fHol.toFun y.val)⟩)
      have hev : (e₂ ∘ (fun z : U_Y0 ↦ (⟨fHol.toFun z.val, z.prop⟩ : U_X0)) ∘ e₁.symm) =ᶠ[
          𝓝 (e₁ y)] (c₂ ∘ fReal.toFun ∘ c₁.symm) := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with t ht
        have hs : (e₁.symm t).val = c₁.symm t := c₁.subtypeRestr_symm_apply ⟨y⟩ ht
        change c₂ (fReal.toFun (e₁.symm t).val) = c₂ (fReal.toFun (c₁.symm t))
        rw [hs]
      exact hcd.congr_of_eventuallyEq hev
  let β_cY0 : CompactCInfForm (Fin d_Y → ℂ) U_Y0 (2 * m) :=
    ⟨realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
        (realCInfPullbackForm fU0 (2 * (d_X - p_X)) β_c0.val), by
      obtain ⟨K, hK, hβK⟩ := β_c0.prop
      let K_X : Set M_X := Subtype.val '' K
      have hKX_comp : IsCompact K_X := hK.image continuous_subtypeVal
      have hKY_comp : IsCompact (fHol.toFun ⁻¹' K_X) :=
        (hKX_comp.isClosed.preimage fHol.contMDiff.continuous).isCompact
      let K_Y : Set U_Y0 := Subtype.val ⁻¹' (fHol.toFun ⁻¹' K_X)
      have hKY_sub : fHol.toFun ⁻¹' K_X ⊆ (U_Y0 : Set M_Y) := by
        rintro y ⟨u, _, hu_eq⟩; change fHol.toFun y ∈ (U_X0 : Set M_X); rw [← hu_eq]; exact u.prop
      have hKY_comp' : IsCompact K_Y := by
        have himg : Subtype.val '' K_Y = fHol.toFun ⁻¹' K_X := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hy; exact ⟨⟨y, hKY_sub hy⟩, hy, rfl⟩
        exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hKY_comp)
      refine ⟨K_Y, hKY_comp', fun y hy e₁ he₁ hy₁ ↦ ?_⟩
      let e₂ := chartAt (Fin d_X → ℂ) (fU0.toFun y)
      rw [realCInfCastDeg_inChart,
        realCInfPullbackForm_inChart_of_mem fU0 β_c0.val he₁ (chart_mem_atlas _ _)
          (e₁.map_source hy₁) (by rw [e₁.left_inv hy₁]; exact mem_chart_source _ _),
        e₁.left_inv hy₁]
      have hnotK : fU0.toFun y ∉ K := fun hmem ↦ hy ⟨fU0.toFun y, hmem, rfl⟩
      rw [hβK (fU0.toFun y) hnotK e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext v; simp [altDomCast_apply]⟩
  have hβ_cY0_cl : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0 = 0 := by
    apply Subtype.ext
    change realCInfExtDeriv (Fin d_Y → ℂ) U_Y0 (2 * m)
        (realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
          (realCInfPullbackForm fU0 (2 * (d_X - p_X)) β_c0.val)) = 0
    have h0 : realCInfExtDeriv (Fin d_Y → ℂ) U_Y0 (2 * (d_X - p_X))
        (realCInfPullbackForm fU0 (2 * (d_X - p_X)) β_c0.val) = 0 := by
      rw [realCInfExtDeriv_pullbackForm]
      have hcl : realCInfExtDeriv (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0.val = 0 :=
        congrArg Subtype.val hβ_c0_cl
      rw [hcl, map_zero]
    have haux : ∀ {a b : ℕ} (hab : a = b) (η : RealCInfForm (Fin d_Y → ℂ) U_Y0 a),
        realCInfExtDeriv (Fin d_Y → ℂ) U_Y0 a η = 0 →
        realCInfExtDeriv (Fin d_Y → ℂ) U_Y0 b (realCInfCastDeg hab η) = 0 := by
      rintro a _ rfl η hη; exact hη
    exact haux (by omega) _ h0
  -- Identify the extended-by-zero class of `β_cY0` with `f^* β_dR` on `Y`!
  have hβY0_coh :
      compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY0 hβ_cY0_cl))) =
        cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi
                  (2 * d_X - 2 * p_X) β)))) := by
    have hpb_form :
        (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val =
          realCInfCastDeg (by omega : 2 * (d_X - p_X) = 2 * m)
            (realCInfPullbackForm fReal (2 * (d_X - p_X))
              (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val) := by
      apply RealCInfForm.ext; intro e₁ he₁ w
      by_cases hw : w ∈ e₁.target
      · let y := e₁.symm w
        let e₂ := chartAt (Fin d_X → ℂ) (fReal.toFun y)
        have he₂ : e₂ ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
        by_cases hyU : y ∈ (U_Y0 : Set M_Y)
        · have hfyU : fReal.toFun y ∈ (U_X0 : Set M_X) := hyU
          rw [compactCInfExtendByZeroForm_inChart_of_mem U_Y0 β_cY0 he₁ hw hyU,
            realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem fReal _ he₁ he₂ hw (mem_chart_source _ _),
            compactCInfExtendByZeroForm_inChart_of_mem U_X0 β_c0 he₂
              (e₂.map_source (mem_chart_source _ _))
              (by rwa [e₂.left_inv (mem_chart_source _ _)])]
          dsimp only
          let uY : U_Y0 := ⟨y, hyU⟩
          let uX : U_X0 := ⟨fReal.toFun y, hfyU⟩
          let cY := (chartAt (Fin d_Y → ℂ) y).subtypeRestr ⟨uY⟩
          let cX := (chartAt (Fin d_X → ℂ) (fReal.toFun y)).subtypeRestr ⟨uX⟩
          have hcY : cY ∈ atlas (Fin d_Y → ℂ) U_Y0 := chart_mem_atlas _ uY
          have hcX : cX ∈ atlas (Fin d_X → ℂ) U_X0 := chart_mem_atlas _ uX
          rw [realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem fU0 β_c0.val hcY hcX
              (cY.map_source (mem_chart_source _ uY))
              (by rw [cY.left_inv (mem_chart_source _ uY)]; exact mem_chart_source _ uX),
            cY.left_inv (mem_chart_source _ uY)]
          ext v
          simp only [altDomCast_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          have hsym2 : e₂.symm (e₂ (fReal.toFun y)) = fReal.toFun y :=
            e₂.left_inv (mem_chart_source _ _)
          have hfd_eq :
              (fderiv ℝ (cX ∘ fU0.toFun ∘ cY.symm) (cY uY)).comp
                (fderiv ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w) =
              (fderiv ℝ (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (fReal.toFun y))) ∘ e₂.symm)
                  (e₂ (fReal.toFun y))).comp
                (fderiv ℝ (e₂ ∘ fReal.toFun ∘ e₁.symm) w) := by
            have h1 : fderiv ℝ (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (fReal.toFun y))) ∘ e₂.symm)
                (e₂ (fReal.toFun y)) = ContinuousLinearMap.id ℝ (Fin d_X → ℂ) := by
              have hfun : (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (fReal.toFun y))) ∘ e₂.symm) =ᶠ[
                  𝓝 (e₂ (fReal.toFun y))] id := by
                filter_upwards [e₂.open_target.mem_nhds
                  (e₂.map_source (mem_chart_source _ _))] with t ht
                change (chartAt (Fin d_X → ℂ) (e₂.symm (e₂ (fReal.toFun y)))) (e₂.symm t) = t
                rw [hsym2]; exact e₂.right_inv ht
              rw [hfun.fderiv_eq, fderiv_id]
            rw [h1, ContinuousLinearMap.id_comp]
            have hopen_c : IsOpen ((e₁.target ∩ e₁.symm ⁻¹' (chartAt (Fin d_Y → ℂ) y).source) ∩
                (e₁.target ∩ e₁.symm ⁻¹' (U_Y0 : Set M_Y))) :=
              (e₁.isOpen_inter_preimage_symm (chartAt (Fin d_Y → ℂ) y).open_source).inter
                (e₁.isOpen_inter_preimage_symm U_Y0.isOpen)
            have hev_comp : (e₂ ∘ fReal.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
                (cX ∘ fU0.toFun ∘ cY.symm) ∘ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) := by
              filter_upwards [hopen_c.mem_nhds
                ⟨⟨hw, mem_chart_source (Fin d_Y → ℂ) y⟩, ⟨hw, hyU⟩⟩] with t ht
              have hsrc : (⟨e₁.symm t, ht.2.2⟩ : U_Y0) ∈ cY.source := by
                rw [OpenPartialHomeomorph.subtypeRestr_source]; exact ht.1.2
              have hinv : cY.symm ((chartAt (Fin d_Y → ℂ) y) (e₁.symm t)) =
                  ⟨e₁.symm t, ht.2.2⟩ := by
                have hcY_eq : (chartAt (Fin d_Y → ℂ) y) (e₁.symm t) =
                    cY ⟨e₁.symm t, ht.2.2⟩ := rfl
                rw [hcY_eq, cY.left_inv hsrc]
              simp only [Function.comp_apply, hinv]; rfl
            have hd1 : DifferentiableAt ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w :=
              ((realChartTransition_contDiffOn he₁ (chart_mem_atlas _ y)).contDiffAt
                ((e₁.symm.trans (chartAt (Fin d_Y → ℂ) y)).open_source.mem_nhds
                  ⟨hw, mem_chart_source (Fin d_Y → ℂ) y⟩)).differentiableAt (by simp)
            have hd2 : DifferentiableAt ℝ (cX ∘ fU0.toFun ∘ cY.symm) (cY uY) :=
              ((fU0.contDiffOn_inCharts hcY hcX).contDiffAt
                ((cY.isOpen_inter_preimage_symm
                  (cX.open_source.preimage fU0.continuous)).mem_nhds
                    ⟨cY.map_source (mem_chart_source _ uY), by
                      change fU0.toFun (cY.symm (cY uY)) ∈ cX.source
                      rw [cY.left_inv (mem_chart_source _ uY)]
                      exact mem_chart_source _ uX⟩)).differentiableAt (by simp)
            rw [hev_comp.fderiv_eq, fderiv_comp w hd2 hd1]; rfl
          have hpt : (⟨e₂.symm (e₂ (fReal.toFun y)), by rwa [hsym2]⟩ : U_X0) = uX :=
            Subtype.ext hsym2
          have hmatch : ∀ (a : U_X0) (_ : a = uX),
              β_c0.val.inChart ((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩)
                  (chart_mem_atlas _ a)
                  (((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩) a)
                  (fun r ↦ (fderiv ℝ (chartAt (Fin d_X → ℂ) a.val ∘ e₂.symm)
                    (e₂ (fReal.toFun y)))
                    ((fderiv ℝ (e₂ ∘ fReal.toFun ∘ e₁.symm) w)
                      (v (finCongr (by omega) r)))) =
                β_c0.val.inChart cX hcX (cX uX)
                  (fun r ↦ (fderiv ℝ (cX ∘ fU0.toFun ∘ cY.symm) (cY uY))
                    ((fderiv ℝ (chartAt (Fin d_Y → ℂ) y ∘ e₁.symm) w)
                      (v (finCongr (by omega) r)))) := by
            rintro _ rfl
            congr 1; funext r
            have := congrArg (fun L : (Fin d_Y → ℂ) →L[ℝ] (Fin d_X → ℂ) ↦
                L (v (finCongr (by omega) r))) hfd_eq.symm
            simpa [hsym2] using this
          exact (hmatch _ hpt).symm
        · have hnotX : fReal.toFun y ∉ (U_X0 : Set M_X) := hyU
          rw [compactCInfExtendByZeroForm_inChart_of_notMem U_Y0 β_cY0 he₁ hyU,
            realCInfCastDeg_inChart,
            realCInfPullbackForm_inChart_of_mem fReal _ he₁ he₂ hw (mem_chart_source _ _),
            compactCInfExtendByZeroForm_inChart_of_notMem U_X0 β_c0 he₂
              (by rwa [e₂.left_inv (mem_chart_source _ _)])]
          ext v; simp [altDomCast_apply]
      · rw [(compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val.zero_outside e₁ he₁
            w hw,
          (realCInfCastDeg _ _).zero_outside e₁ he₁ w hw]
    let realDRCast : ∀ {a b : ℕ} (_ : a = b),
        RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X a →ₗ[ℂ]
          RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X b := fun h ↦ by subst h; exact LinearMap.id
    apply (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm.injective
    apply (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d_Y)
      (toSpecC := toSpecY) (2 * d_Y - 2 * p)).1
    have hL : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        (compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY0 hβ_cY0_cl)))) =
        realSmoothSingularCohomologyPullback fReal (2 * d_Y - 2 * p)
          (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_Y - 2 * p)
            (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
              (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR))) := by
      have hcast_eq :
          compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
              (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 (2 * d_Y - 2 * p)
                (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
                  (compactCInfDeRhamClass β_cY0 hβ_cY0_cl))) =
            realCInfDeRhamPullback fReal (2 * d_Y - 2 * p)
              (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR)) := by
        rw [← hγ_X0]
        have hγ_eq : γ_X0 = compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
            (compactCInfDeRhamClass β_c0 hβ_c0_cl) := by
          change γ_X0 = compactCInfDeRhamCast _ (Submodule.Quotient.mk ⟨β_c0, hβ_c0_cl⟩)
          rw [hβ_c0_mk]
          have hinv : ∀ {a b : ℕ} (hab : a = b)
              (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X0 b),
              compactCInfDeRhamCast hab (compactCInfDeRhamCast hab.symm z) = z := by
            rintro a _ rfl z; rfl
          exact (hinv _ γ_X0).symm
        rw [hγ_eq]
        have haux : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c)
            (f₁ : CompactCInfForm (Fin d_Y → ℂ) U_Y0 a)
            (hf₁ : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y0 a f₁ = 0)
            (f₂ : CompactCInfForm (Fin d_X → ℂ) U_X0 b)
            (hf₂ : compactCInfExtDeriv (Fin d_X → ℂ) U_X0 b f₂ = 0),
            (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 a f₁).val =
              realCInfCastDeg hab.symm (realCInfPullbackForm fReal b
                (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 b f₂).val) →
            compactCInfDeRhamEquivOfCompact (Fin d_Y → ℂ) M_Y c
                (compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 c
                  (compactCInfDeRhamCast (hab.trans hbc) (compactCInfDeRhamClass f₁ hf₁))) =
              realCInfDeRhamPullback fReal c
                (realDRCast hbc
                  (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X b
                    (compactCInfExtendByZero (Fin d_X → ℂ) U_X0 b
                      (compactCInfDeRhamClass f₂ hf₂)))) := by
          rintro a _ _ rfl rfl f₁ hf₁ f₂ hf₂ hEq
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1; exact Subtype.ext hEq
        have htr := haux (by omega : 2 * m = 2 * (d_X - p_X))
          (by omega : 2 * (d_X - p_X) = 2 * d_Y - 2 * p) β_cY0 hβ_cY0_cl β_c0 hβ_c0_cl hpb_form
        have hcast2 : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c)
            (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X0 a),
            realDRCast hbc
                (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X b
                  (compactCInfExtendByZero (Fin d_X → ℂ) U_X0 b (compactCInfDeRhamCast hab z))) =
              realDRCast (hab.trans hbc)
                (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X a
                  (compactCInfExtendByZero (Fin d_X → ℂ) U_X0 a z)) := by
          rintro a _ _ rfl rfl z; rfl
        rw [hcast2]; exact htr
      rw [hcast_eq, realCInfDeRhamToSmoothSingular_pullback]
    have hR : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi
                  (2 * d_X - 2 * p_X) β))))) =
        realSmoothSingularCohomologyPullback fReal (2 * d_Y - 2 * p)
          (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_Y - 2 * p)
            (realDRCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
              (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR))) := by
      have hiso_Y : realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
          (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)
            ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
              (complexificationMap _
                (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                  (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi
                    (2 * d_X - 2 * p_X) β))))) =
          realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi
                  (2 * d_X - 2 * p_X) β))) := by
        dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.symm_trans_apply]
        exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_Y M_Y (2 * d_Y - 2 * p))
          (cinfDeRhamToSmoothSingular_bijective_of_goodCover (2 * d_Y - 2 * p)
            (exists_goodCover_smoothProjective (d := d_Y)
              (toSpecC := toSpecY)).choose_spec.choose_spec)).apply_symm_apply _
      have hiso_X : realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
          (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR) =
          realSingularToSmoothSingular (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
            (complexificationMap _ β) := by
        dsimp only [β_dR, smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover,
          LinearEquiv.symm_trans_apply]
        exact (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular d_X M_X (2 * d_X - 2 * p_X))
          (cinfDeRhamToSmoothSingular_bijective_of_goodCover (2 * d_X - 2 * p_X)
            (exists_goodCover_smoothProjective (d := d_X)
              (toSpecC := toSpecX)).choose_spec.choose_spec)).apply_symm_apply _
      have hcast_pb : ∀ {a b : ℕ} (hab : a = b)
          (z : RealCInfDeRhamCohomology (Fin d_X → ℂ) M_X a)
          (w : Complexification (RationalSingularCohomology (TopCat.of M_X) a)),
          realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X a z =
            realSingularToSmoothSingular (Fin d_X → ℂ) M_X a w →
          realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y b
              (LinearMap.baseChange ℂ (cohomCast hab)
                (LinearMap.baseChange ℂ
                  (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi a) w)) =
            realSmoothSingularCohomologyPullback fReal b
              (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X b (realDRCast hab z)) := by
        rintro a _ rfl z w hzw
        change realSingularToSmoothSingular (Fin d_Y → ℂ) M_Y a
            (LinearMap.baseChange ℂ LinearMap.id
              (LinearMap.baseChange ℂ
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi a) w)) =
          realSmoothSingularCohomologyPullback fReal a
            (realCInfDeRhamToSmoothSingular (Fin d_X → ℂ) M_X a z)
        rw [LinearMap.baseChange_id, LinearMap.id_apply, hzw]
        exact realSingularToSmoothSingular_pullback fReal w
      rw [hiso_Y]
      exact hcast_pb (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
        (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X) β_dR) (complexificationMap _ β) hiso_X
    change realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p))
          ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm _)) =
      realCInfDeRhamToSmoothSingular (Fin d_Y → ℂ) M_Y (2 * d_Y - 2 * p)
        ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p))
          ((cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm _))
    simp only [LinearEquiv.apply_symm_apply]
    exact hL.trans hR.symm
  -- Step 4: Extend `β_c0, β_cY0` by zero to `U_X, U_Y` and restrict their pullbacks to `O_X, O_Y`!
  let β_cX : CompactCInfForm (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) :=
    compactCInfExtendByZeroLeForm (Fin d_X → ℂ) hUX0_le (2 * (d_X - p_X)) β_c0
  let β_cY : CompactCInfForm (Fin d_Y → ℂ) U_Y (2 * m) :=
    compactCInfExtendByZeroLeForm (Fin d_Y → ℂ) hUY0_le (2 * m) β_cY0
  have hβ_cX_cl : compactCInfExtDeriv (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) β_cX = 0 := by
    have hβ_c0_cl' : compactCInfExtDeriv (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0 = 0 := hβ_c0_cl
    rw [compactCInfExtDeriv_extendByZeroLeForm hUX0_le β_c0, hβ_c0_cl', map_zero]
  have hβ_cY_cl : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * m) β_cY = 0 := by
    rw [compactCInfExtDeriv_extendByZeroLeForm hUY0_le β_cY0, hβ_cY0_cl, map_zero]
  have hL_pair :
      deRhamPoincarePairing d_Y M_Y (by omega : 2 * p ≤ 2 * d_Y)
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * p)).symm
            (complexificationMap _ (irreducibleCycleClass (d := d_Y) (p := p)
              (toSpecC := toSpecY) η_Y hη_Y)))
          ((smoothProjective_deRhamIso (d := d_Y) (toSpecC := toSpecY) (2 * d_Y - 2 * p)).symm
            (complexificationMap _
              (cohomCast (by omega : 2 * d_X - 2 * p_X = 2 * d_Y - 2 * p)
                (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hi
                  (2 * d_X - 2 * p_X) β)))) =
        compactManifoldIntegral m ZY_reg
          (subvarietySmoothPullbackCompactForm η_Y hη_Y (2 * m) β_cY) := by
    have heq := congrArg (cinfDeRhamEquivReal d_Y M_Y (2 * d_Y - 2 * p)).symm hβY0_coh
    rw [LinearEquiv.symm_apply_apply] at heq
    have hcomp_ext :
        compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY0 hβ_cY0_cl)) =
          compactCInfExtendByZero (Fin d_Y → ℂ) U_Y (2 * d_Y - 2 * p)
            (compactCInfDeRhamCast (by omega : 2 * m = 2 * d_Y - 2 * p)
              (compactCInfDeRhamClass β_cY hβ_cY_cl)) := by
      have haux : ∀ {a b : ℕ} (hab : a = b) (z : CompactCInfForm (Fin d_Y → ℂ) U_Y0 a)
          (hz : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y0 a z = 0)
          (hz' : compactCInfExtDeriv (Fin d_Y → ℂ) U_Y a
            (compactCInfExtendByZeroLeForm (Fin d_Y → ℂ) hUY0_le a z) = 0),
          compactCInfExtendByZero (Fin d_Y → ℂ) U_Y0 b
              (compactCInfDeRhamCast hab (compactCInfDeRhamClass z hz)) =
            compactCInfExtendByZero (Fin d_Y → ℂ) U_Y b
              (compactCInfDeRhamCast hab
                (compactCInfDeRhamClass (compactCInfExtendByZeroLeForm (Fin d_Y → ℂ) hUY0_le a z)
                  hz')) := by
        rintro a _ rfl z hz hz'
        have hc := LinearMap.congr_fun (compactCInfExtendByZero_comp (Fin d_Y → ℂ) hUY0_le a)
          (compactCInfDeRhamClass z hz)
        exact hc.symm
      exact haux (by omega) β_cY0 hβ_cY0_cl hβ_cY_cl
    rw [hcomp_ext] at heq
    rw [← heq, irreducibleCycleClass_pairing_compactSupport (d := d_Y) (p := p)
      (toSpecC := toSpecY) η_Y hη_Y (compactCInfDeRhamClass β_cY hβ_cY_cl)]
    dsimp only [m]
    exact compactDeRhamTraceTop_mkClass _
      ((subvarietySmoothPullbackCompactForm_extDeriv η_Y hη_Y (2 * (d_Y - p)) β_cY).trans
        (by rw [show compactCInfExtDeriv (Fin d_Y → ℂ) U_Y (2 * (d_Y - p)) β_cY = 0 from hβ_cY_cl,
              map_zero]))
  have hR_pair :
      deRhamPoincarePairing d_X M_X (by omega : 2 * p_X ≤ 2 * d_X)
          ((smoothProjective_deRhamIso (d := d_X) (toSpecC := toSpecX) (2 * p_X)).symm
            (complexificationMap _ (irreducibleCycleClass (d := d_X) (p := p_X)
              (toSpecC := toSpecX) (f.base η_Y) hη_X)))
          β_dR =
        compactManifoldIntegral (d_X - p_X) ZX_reg
          (subvarietySmoothPullbackCompactForm (f.base η_Y) hη_X (2 * (d_X - p_X)) β_cX) := by
    have heq : β_dR = (cinfDeRhamEquivReal d_X M_X (2 * d_X - 2 * p_X)).symm
        (compactCInfDeRhamEquivOfCompact (Fin d_X → ℂ) M_X (2 * d_X - 2 * p_X)
          (compactCInfExtendByZero (Fin d_X → ℂ) U_X (2 * d_X - 2 * p_X)
            (compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
              (compactCInfDeRhamClass β_cX hβ_cX_cl)))) := by
      have hcast_inv : compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
          (compactCInfDeRhamClass β_c0 hβ_c0_cl) = γ_X0 := by
        change compactCInfDeRhamCast _ (Submodule.Quotient.mk ⟨β_c0, hβ_c0_cl⟩) = γ_X0
        rw [hβ_c0_mk]
        have haux : ∀ {a b : ℕ} (hab : a = b)
            (z : CompactCInfDeRhamCohomology (Fin d_X → ℂ) U_X0 b),
            compactCInfDeRhamCast hab (compactCInfDeRhamCast hab.symm z) = z := by
          rintro a _ rfl z; rfl
        exact haux _ γ_X0
      have hcomp_ext :
          compactCInfExtendByZero (Fin d_X → ℂ) U_X (2 * d_X - 2 * p_X)
              (compactCInfDeRhamCast (by omega : 2 * (d_X - p_X) = 2 * d_X - 2 * p_X)
                (compactCInfDeRhamClass β_cX hβ_cX_cl)) =
            compactCInfExtendByZero (Fin d_X → ℂ) U_X0 (2 * d_X - 2 * p_X) γ_X0 := by
        rw [← hcast_inv]
        have haux : ∀ {a b : ℕ} (hab : a = b) (z : CompactCInfForm (Fin d_X → ℂ) U_X0 a)
            (hz : compactCInfExtDeriv (Fin d_X → ℂ) U_X0 a z = 0)
            (hz' : compactCInfExtDeriv (Fin d_X → ℂ) U_X a
              (compactCInfExtendByZeroLeForm (Fin d_X → ℂ) hUX0_le a z) = 0),
            compactCInfExtendByZero (Fin d_X → ℂ) U_X b
                (compactCInfDeRhamCast hab
                  (compactCInfDeRhamClass (compactCInfExtendByZeroLeForm (Fin d_X → ℂ) hUX0_le a z)
                    hz')) =
              compactCInfExtendByZero (Fin d_X → ℂ) U_X0 b
                (compactCInfDeRhamCast hab (compactCInfDeRhamClass z hz)) := by
          rintro a _ rfl z hz hz'
          exact LinearMap.congr_fun (compactCInfExtendByZero_comp (Fin d_X → ℂ) hUX0_le a)
            (compactCInfDeRhamClass z hz)
        exact haux (by omega) β_c0 hβ_c0_cl hβ_cX_cl
      rw [hcomp_ext, hγ_X0, LinearEquiv.symm_apply_apply]
    rw [heq, irreducibleCycleClass_pairing_compactSupport (d := d_X) (p := p_X)
      (toSpecC := toSpecX) (f.base η_Y) hη_X (compactCInfDeRhamClass β_cX hβ_cX_cl)]
    exact compactDeRhamTraceTop_mkClass _
      ((subvarietySmoothPullbackCompactForm_extDeriv (f.base η_Y) hη_X
          (2 * (d_X - p_X)) β_cX).trans
        (by rw [show compactCInfExtDeriv (Fin d_X → ℂ) U_X (2 * (d_X - p_X)) β_cX = 0 from hβ_cX_cl,
              map_zero]))
  rw [hL_pair, hR_pair]
  -- Restrict the compactly supported pullbacks from `ZY_reg, ZX_reg` to `O_Y, O_X`!
  let α_Y_reg := subvarietySmoothPullbackCompactForm η_Y hη_Y (2 * m) β_cY
  let α_X_reg := subvarietySmoothPullbackCompactForm (f.base η_Y) hη_X (2 * (d_X - p_X)) β_cX
  have hαX_supp_O : ∃ (C_X : Set ZX_reg), IsCompact C_X ∧ C_X ⊆ (O_X : Set ZX_reg) ∧
      ∀ x ∉ C_X, ∀ (e : OpenPartialHomeomorph ZX_reg (Fin (d_X - p_X) → ℂ))
        (he : e ∈ atlas (Fin (d_X - p_X) → ℂ) ZX_reg),
        x ∈ e.source → α_X_reg.val.inChart e he (e x) = 0 := by
    obtain ⟨K₀, hK₀, hβK₀⟩ := β_c0.prop
    let K_M : Set M_X := Subtype.val '' K₀
    have hKM_comp : IsCompact K_M := hK₀.image continuous_subtypeVal
    let C_X : Set ZX_reg := Subtype.val ⁻¹' K_M
    have hCX_sub : C_X ⊆ (O_X : Set ZX_reg) := by
      rintro x ⟨u, _, hu_eq⟩
      exact (hOX_iff x).mp (hu_eq ▸ u.prop)
    have hCX_comp : IsCompact C_X := by
      have hsub_closed : IsClosed ((subvarietyComplexPoints toSpecX (f.base η_Y)) ∩ K_M) :=
        (isClosed_subvarietyComplexPoints (toSpecC := toSpecX) (f.base η_Y)).inter hKM_comp.isClosed
      have himg : Subtype.val '' C_X = (subvarietyComplexPoints toSpecX (f.base η_Y)) ∩ K_M := by
        ext p; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.prop.1, hx⟩
        · rintro ⟨hpZ, ⟨u, hu, rfl⟩⟩
          have hpU : u.val ∈ (U_X : Set M_X) := hUX0_le u.prop
          exact ⟨⟨u.val, hpZ, hpU⟩, ⟨u, hu, rfl⟩, rfl⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (himg ▸ (hKM_comp.of_isClosed_subset hsub_closed Set.inter_subset_right))
    refine ⟨C_X, hCX_comp, hCX_sub, fun x hx e he hxe ↦ ?_⟩
    let ιX := subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y) hη_X
    let eU := chartAt (Fin d_X → ℂ) (ιX.toFun x)
    have heU : eU ∈ atlas (Fin d_X → ℂ) U_X := chart_mem_atlas _ _
    change (realCInfPullbackForm ιX (2 * (d_X - p_X)) β_cX.val).inChart e he (e x) = 0
    rw [realCInfPullbackForm_inChart_of_mem ιX β_cX.val he heU (e.map_source hxe)
      (by rw [e.left_inv hxe]; exact mem_chart_source _ _), e.left_inv hxe]
    have hβ_zero : β_cX.val.inChart eU heU (eU (ιX.toFun x)) = 0 := by
      let eM := chartAt (Fin d_X → ℂ) x.val
      have heM : eM ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
      change (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X)
          (2 * (d_X - p_X))
          (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val).inChart
        eU heU (eU (ιX.toFun x)) = 0
      rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM (eU.map_source (mem_chart_source _ _))
        (by rw [eU.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
        eU.left_inv (mem_chart_source _ _)]
      have hnot_M : x.val ∉ K_M := hx
      have hzero_M :
          (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val.inChart
          eM heM (eM x.val) = 0 := by
        by_cases hxU0 : x.val ∈ (U_X0 : Set M_X)
        · rw [compactCInfExtendByZeroForm_inChart_of_mem U_X0 β_c0 heM
            (eM.map_source (mem_chart_source _ _)) (by rwa [eM.left_inv (mem_chart_source _ _)])]
          let u0 : U_X0 := ⟨eM.symm (eM x.val), by rwa [eM.left_inv (mem_chart_source _ _)]⟩
          have hu0_not : u0 ∉ K₀ := fun h ↦ hnot_M ⟨u0, h, eM.left_inv (mem_chart_source _ _)⟩
          dsimp only
          rw [show β_c0.val.inChart ((chartAt (Fin d_X → ℂ) u0.val).subtypeRestr ⟨u0⟩)
              (chart_mem_atlas _ u0)
              (((chartAt (Fin d_X → ℂ) u0.val).subtypeRestr ⟨u0⟩) u0) = 0 from
            hβK₀ u0 hu0_not ((chartAt (Fin d_X → ℂ) u0.val).subtypeRestr ⟨u0⟩)
              (chart_mem_atlas _ u0) (mem_chart_source _ u0)]
          ext _; rfl
        · exact compactCInfExtendByZeroForm_inChart_of_notMem U_X0 β_c0 heM
            (by rwa [eM.left_inv (mem_chart_source _ _)])
      change ((compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val.inChart
        eM heM (eM x.val)).compContinuousLinearMap _ = 0
      rw [hzero_M]; ext _; rfl
    rw [hβ_zero]; ext _; rfl
  have hαY_supp_O : ∃ (C_Y : Set ZY_reg), IsCompact C_Y ∧ C_Y ⊆ (O_Y : Set ZY_reg) ∧
      ∀ y ∉ C_Y, ∀ (e : OpenPartialHomeomorph ZY_reg (Fin m → ℂ))
        (he : e ∈ atlas (Fin m → ℂ) ZY_reg),
        y ∈ e.source → α_Y_reg.val.inChart e he (e y) = 0 := by
    obtain ⟨K₀, hK₀, hβK₀⟩ := β_cY0.prop
    let K_M : Set M_Y := Subtype.val '' K₀
    have hKM_comp : IsCompact K_M := hK₀.image continuous_subtypeVal
    let C_Y : Set ZY_reg := Subtype.val ⁻¹' K_M
    have hCY_sub : C_Y ⊆ (O_Y : Set ZY_reg) := by
      rintro y ⟨u, _, hu_eq⟩
      exact (hOY_iff y).mp (hu_eq ▸ u.prop)
    have hCY_comp : IsCompact C_Y := by
      have hsub_closed : IsClosed ((subvarietyComplexPoints toSpecY η_Y) ∩ K_M) :=
        (isClosed_subvarietyComplexPoints (toSpecC := toSpecY) η_Y).inter hKM_comp.isClosed
      have himg : Subtype.val '' C_Y = (subvarietyComplexPoints toSpecY η_Y) ∩ K_M := by
        ext p; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.prop.1, hy⟩
        · rintro ⟨hpZ, ⟨u, hu, rfl⟩⟩
          have hpU : u.val ∈ (U_Y : Set M_Y) := hUY0_le u.prop
          exact ⟨⟨u.val, hpZ, hpU⟩, ⟨u, hu, rfl⟩, rfl⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (himg ▸ (hKM_comp.of_isClosed_subset hsub_closed Set.inter_subset_right))
    refine ⟨C_Y, hCY_comp, hCY_sub, fun y hy e he hye ↦ ?_⟩
    let ιY := subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y
    let eU := chartAt (Fin d_Y → ℂ) (ιY.toFun y)
    have heU : eU ∈ atlas (Fin d_Y → ℂ) U_Y := chart_mem_atlas _ _
    change (realCInfPullbackForm ιY (2 * m) β_cY.val).inChart e he (e y) = 0
    rw [realCInfPullbackForm_inChart_of_mem ιY β_cY.val he heU (e.map_source hye)
      (by rw [e.left_inv hye]; exact mem_chart_source _ _), e.left_inv hye]
    have hβ_zero : β_cY.val.inChart eU heU (eU (ιY.toFun y)) = 0 := by
      let eM := chartAt (Fin d_Y → ℂ) y.val
      have heM : eM ∈ atlas (Fin d_Y → ℂ) M_Y := chart_mem_atlas _ _
      change (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y) (2 * m)
          (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val).inChart
        eU heU (eU (ιY.toFun y)) = 0
      rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM (eU.map_source (mem_chart_source _ _))
        (by rw [eU.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
        eU.left_inv (mem_chart_source _ _)]
      have hnot_M : y.val ∉ K_M := hy
      have hzero_M : (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val.inChart
          eM heM (eM y.val) = 0 := by
        by_cases hyU0 : y.val ∈ (U_Y0 : Set M_Y)
        · rw [compactCInfExtendByZeroForm_inChart_of_mem U_Y0 β_cY0 heM
            (eM.map_source (mem_chart_source _ _)) (by rwa [eM.left_inv (mem_chart_source _ _)])]
          let u0 : U_Y0 := ⟨eM.symm (eM y.val), by rwa [eM.left_inv (mem_chart_source _ _)]⟩
          have hu0_not : u0 ∉ K₀ := fun h ↦ hnot_M ⟨u0, h, eM.left_inv (mem_chart_source _ _)⟩
          dsimp only
          rw [show β_cY0.val.inChart ((chartAt (Fin d_Y → ℂ) u0.val).subtypeRestr ⟨u0⟩)
              (chart_mem_atlas _ u0)
              (((chartAt (Fin d_Y → ℂ) u0.val).subtypeRestr ⟨u0⟩) u0) = 0 from
            hβK₀ u0 hu0_not ((chartAt (Fin d_Y → ℂ) u0.val).subtypeRestr ⟨u0⟩)
              (chart_mem_atlas _ u0) (mem_chart_source _ u0)]
          ext _; rfl
        · exact compactCInfExtendByZeroForm_inChart_of_notMem U_Y0 β_cY0 heM
            (by rwa [eM.left_inv (mem_chart_source _ _)])
      change ((compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val.inChart
        eM heM (eM y.val)).compContinuousLinearMap _ = 0
      rw [hzero_M]; ext _; rfl
    rw [hβ_zero]; ext _; rfl
  obtain ⟨C_X, hCX_comp, hCX_sub, hαX_C⟩ := hαX_supp_O
  obtain ⟨C_Y, hCY_comp, hCY_sub, hαY_C⟩ := hαY_supp_O
  let α_OX : CompactCInfForm (Fin (d_X - p_X) → ℂ) O_X (2 * (d_X - p_X)) :=
    restrictCompactCInfForm O_X α_X_reg.val hCX_comp hCX_sub hαX_C
  let α_OY : CompactCInfForm (Fin m → ℂ) O_Y (2 * m) :=
    restrictCompactCInfForm O_Y α_Y_reg.val hCY_comp hCY_sub hαY_C
  have hintX : compactManifoldIntegral (d_X - p_X) ZX_reg α_X_reg =
      compactManifoldIntegral (d_X - p_X) O_X α_OX := by
    rw [← compactManifoldIntegral_extendByZero O_X α_OX]
    congr 1; apply Subtype.ext
    exact (extendByZero_restrictCompactCInfForm O_X α_X_reg.val hCX_comp hCX_sub hαX_C).symm
  have hintY : compactManifoldIntegral m ZY_reg α_Y_reg =
      compactManifoldIntegral m O_Y α_OY := by
    rw [← compactManifoldIntegral_extendByZero O_Y α_OY]
    congr 1; apply Subtype.ext
    exact (extendByZero_restrictCompactCInfForm O_Y α_Y_reg.val hCY_comp hCY_sub hαY_C).symm
  rw [hintX, hintY]
  -- Express `α_OX` and `α_OY` as pullbacks of `β_c0` and `β_cY0` along `O_X → U_X0`, `O_Y → U_Y0`:
  let incOX : RealSmoothMap (Fin (d_X - p_X) → ℂ) (Fin d_X → ℂ) O_X U_X0 :=
    RealSmoothMap.codRestrictOpens
      ((RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X).comp
        ((subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y)
          hη_X).comp (RealSmoothMap.opensSubtypeVal (E := Fin (d_X - p_X) → ℂ) O_X)))
      U_X0 (fun x ↦ (hOX_iff x.val).mpr x.prop)
  let incOY : RealSmoothMap (Fin m → ℂ) (Fin d_Y → ℂ) O_Y U_Y0 :=
    RealSmoothMap.codRestrictOpens
      ((RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y).comp
        ((subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y).comp
          (RealSmoothMap.opensSubtypeVal (E := Fin m → ℂ) O_Y)))
      U_Y0 (fun y ↦ (hOY_iff y.val).mpr y.prop)
  have hαOX_eq : α_OX.val = realCInfPullbackForm incOX (2 * (d_X - p_X)) β_c0.val := by
    change realCInfPullbackForm (RealSmoothMap.opensSubtypeVal O_X) _
        (realCInfPullbackForm (subvarietySmoothInclusion (f.base η_Y) hη_X) _
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal U_X) _
            (compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val)) = _
    rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
    have hfac : (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X).comp
        ((subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y)
          hη_X).comp (RealSmoothMap.opensSubtypeVal (E := Fin (d_X - p_X) → ℂ) O_X)) =
        (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X0).comp incOX := by
      cases h1 : (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X).comp
          ((subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y)
            hη_X).comp (RealSmoothMap.opensSubtypeVal (E := Fin (d_X - p_X) → ℂ) O_X))
      cases h2 : (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X0).comp incOX
      have hfun : (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X |>.comp
          ((subvarietySmoothInclusion (d := d_X) (p := p_X) (toSpecC := toSpecX) (f.base η_Y)
            hη_X).comp (RealSmoothMap.opensSubtypeVal (E := Fin (d_X - p_X) → ℂ) O_X))).toFun =
          ((RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X0).comp incOX).toFun := rfl
      rw [h1, h2] at hfun; dsimp at hfun; subst hfun; rfl
    rw [hfac, realCInfPullbackForm_comp]
    congr 1
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · let u0 := e.symm w
      let eM := chartAt (Fin d_X → ℂ) u0.val
      have heM : eM ∈ atlas (Fin d_X → ℂ) M_X := chart_mem_atlas _ _
      rw [realCInfPullbackForm_inChart_of_mem _ _ he heM hw (mem_chart_source _ _)]
      change ((compactCInfExtendByZeroForm (Fin d_X → ℂ) U_X0 (2 * (d_X - p_X)) β_c0).val.inChart
          eM heM (eM u0.val)).compContinuousLinearMap
            (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X0).toFun ∘ e.symm)
              w) = β_c0.val.inChart e he w
      rw [compactCInfExtendByZeroForm_inChart_of_mem U_X0 β_c0 heM
          (eM.map_source (mem_chart_source _ _))
          (by rw [eM.left_inv (mem_chart_source _ _)]; exact u0.prop)]
      have hev_eq : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d_X → ℂ) U_X0).toFun ∘ e.symm)
          =ᶠ[𝓝 w] (eM.subtypeRestr ⟨u0⟩ ∘ e.symm) := by
        filter_upwards [e.open_target.mem_nhds hw] with t _; rfl
      have hsym : (⟨eM.symm (eM u0.val),
          by rw [eM.left_inv (mem_chart_source _ _)]; exact u0.prop⟩ : U_X0) = u0 :=
        Subtype.ext (eM.left_inv (mem_chart_source _ _))
      have hcompat := β_c0.val.pullback_compat e he (eM.subtypeRestr ⟨u0⟩) (chart_mem_atlas _ u0) w
        ⟨hw, show e.symm w ∈ (eM.subtypeRestr ⟨u0⟩).source from mem_chart_source (Fin d_X → ℂ) u0⟩
      rw [← hcompat, hev_eq.fderiv_eq]
      have hmatch : ∀ (a : U_X0) (_ : a = u0),
          ((β_c0.val.inChart ((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩) (chart_mem_atlas _ a)
            (((chartAt (Fin d_X → ℂ) a.val).subtypeRestr ⟨a⟩) a)).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d_X → ℂ) a.val ∘ eM.symm)
                (eM u0.val))).compContinuousLinearMap
                (fderiv ℝ (eM.subtypeRestr ⟨u0⟩ ∘ e.symm) w) =
            (β_c0.val.inChart (eM.subtypeRestr ⟨u0⟩) (chart_mem_atlas _ u0)
              ((eM.subtypeRestr ⟨u0⟩) (e.symm w))).compContinuousLinearMap
                (fderiv ℝ (e.symm.trans (eM.subtypeRestr ⟨u0⟩)) w) := by
        rintro _ rfl
        have hid : fderiv ℝ (eM ∘ eM.symm) (eM u0.val) =
            ContinuousLinearMap.id ℝ (Fin d_X → ℂ) := by
          have hfun : (eM ∘ eM.symm) =ᶠ[𝓝 (eM u0.val)] id := by
            filter_upwards [eM.open_target.mem_nhds
              (eM.map_source (mem_chart_source _ _))] with t ht
            exact eM.right_inv ht
          rw [hfun.fderiv_eq, fderiv_id]
        rw [hid]; ext v; rfl
      exact hmatch _ hsym
    · rw [(realCInfPullbackForm _ _ _).zero_outside e he w hw, β_c0.val.zero_outside e he w hw]
  have hαOY_eq : α_OY.val = realCInfPullbackForm incOY (2 * m) β_cY0.val := by
    change realCInfPullbackForm (RealSmoothMap.opensSubtypeVal O_Y) _
        (realCInfPullbackForm (subvarietySmoothInclusion η_Y hη_Y) _
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal U_Y) _
            (compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val)) = _
    rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
    have hfac : (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y).comp
        ((subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y).comp
          (RealSmoothMap.opensSubtypeVal (E := Fin m → ℂ) O_Y)) =
        (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y0).comp incOY := by
      cases h1 : (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y).comp
          ((subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y).comp
            (RealSmoothMap.opensSubtypeVal (E := Fin m → ℂ) O_Y))
      cases h2 : (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y0).comp incOY
      have hfun : ((RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y).comp
          ((subvarietySmoothInclusion (d := d_Y) (p := p) (toSpecC := toSpecY) η_Y hη_Y).comp
            (RealSmoothMap.opensSubtypeVal (E := Fin m → ℂ) O_Y))).toFun =
          ((RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y0).comp incOY).toFun := rfl
      rw [h1, h2] at hfun; dsimp at hfun; subst hfun; rfl
    rw [hfac, realCInfPullbackForm_comp]
    congr 1
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · let u0 := e.symm w
      let eM := chartAt (Fin d_Y → ℂ) u0.val
      have heM : eM ∈ atlas (Fin d_Y → ℂ) M_Y := chart_mem_atlas _ _
      rw [realCInfPullbackForm_inChart_of_mem _ _ he heM hw (mem_chart_source _ _)]
      change ((compactCInfExtendByZeroForm (Fin d_Y → ℂ) U_Y0 (2 * m) β_cY0).val.inChart
          eM heM (eM u0.val)).compContinuousLinearMap
            (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y0).toFun ∘ e.symm)
              w) = β_cY0.val.inChart e he w
      rw [compactCInfExtendByZeroForm_inChart_of_mem U_Y0 β_cY0 heM
          (eM.map_source (mem_chart_source _ _))
          (by rw [eM.left_inv (mem_chart_source _ _)]; exact u0.prop)]
      have hev_eq : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d_Y → ℂ) U_Y0).toFun ∘ e.symm)
          =ᶠ[𝓝 w] (eM.subtypeRestr ⟨u0⟩ ∘ e.symm) := by
        filter_upwards [e.open_target.mem_nhds hw] with t _; rfl
      have hsym : (⟨eM.symm (eM u0.val),
          by rw [eM.left_inv (mem_chart_source _ _)]; exact u0.prop⟩ : U_Y0) = u0 :=
        Subtype.ext (eM.left_inv (mem_chart_source _ _))
      have hcompat := β_cY0.val.pullback_compat e he (eM.subtypeRestr ⟨u0⟩) (chart_mem_atlas _ u0) w
        ⟨hw, show e.symm w ∈ (eM.subtypeRestr ⟨u0⟩).source from mem_chart_source (Fin d_Y → ℂ) u0⟩
      rw [← hcompat, hev_eq.fderiv_eq]
      have hmatch : ∀ (a : U_Y0) (_ : a = u0),
          ((β_cY0.val.inChart ((chartAt (Fin d_Y → ℂ) a.val).subtypeRestr ⟨a⟩) (chart_mem_atlas _ a)
            (((chartAt (Fin d_Y → ℂ) a.val).subtypeRestr ⟨a⟩) a)).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d_Y → ℂ) a.val ∘ eM.symm)
                (eM u0.val))).compContinuousLinearMap
                (fderiv ℝ (eM.subtypeRestr ⟨u0⟩ ∘ e.symm) w) =
            (β_cY0.val.inChart (eM.subtypeRestr ⟨u0⟩) (chart_mem_atlas _ u0)
              ((eM.subtypeRestr ⟨u0⟩) (e.symm w))).compContinuousLinearMap
                (fderiv ℝ (e.symm.trans (eM.subtypeRestr ⟨u0⟩)) w) := by
        rintro _ rfl
        have hid : fderiv ℝ (eM ∘ eM.symm) (eM u0.val) =
            ContinuousLinearMap.id ℝ (Fin d_Y → ℂ) := by
          have hfun : (eM ∘ eM.symm) =ᶠ[𝓝 (eM u0.val)] id := by
            filter_upwards [eM.open_target.mem_nhds
              (eM.map_source (mem_chart_source _ _))] with t ht
            exact eM.right_inv ht
          rw [hfun.fderiv_eq, fderiv_id]
        rw [hid]; ext v; rfl
      exact hmatch _ hsym
    · rw [(realCInfPullbackForm _ _ _).zero_outside e he w hw, β_cY0.val.zero_outside e he w hw]
  -- Step 5: Generalize `m = d_X - p_X` to eliminate dimension casts and apply Helper 4B-3!
  have hfinal : ∀ (n₁ n₂ : ℕ) (hn : n₂ = n₁)
      [ChartedSpace (Fin n₁ → ℂ) O_Y] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω O_Y]
      [ChartedSpace (Fin n₂ → ℂ) O_X] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω O_X],
      letI := isManifold_real_infty n₁ O_Y
      letI := isManifold_real_infty n₂ O_X
      ∀ (_hfO_h : ∀ (cY : OpenPartialHomeomorph O_Y (Fin n₁ → ℂ)),
          cY ∈ atlas (Fin n₁ → ℂ) O_Y →
          ∀ (cX : OpenPartialHomeomorph O_X (Fin n₂ → ℂ)),
          cX ∈ atlas (Fin n₂ → ℂ) O_X →
          ContDiffOn ℂ ω (fun w ↦ (cX (fO (cY.symm w))) ∘ finCongr hn.symm)
            (cY.target ∩ cY.symm ⁻¹' (fO ⁻¹' cX.source)))
        (_hfO_c : ∀ x₀ : O_X,
          ∃ (W : Opens O_X) (_ : x₀ ∈ W) (S : Fin (f.residueDegree η_Y) → Opens O_Y)
            (_ : Pairwise fun i j ↦ Disjoint (S i : Set O_Y) (S j : Set O_Y))
            (_ : fO ⁻¹' (W : Set O_X) = ⋃ j, (S j : Set O_Y))
            (σ : Fin (f.residueDegree η_Y) → O_X → O_Y),
            (∀ j x, x ∈ W → σ j x ∈ S j ∧ fO (σ j x) = x) ∧
            (∀ j y, y ∈ S j → σ j (fO y) = y) ∧
            (∀ j, ContinuousOn (σ j) (W : Set O_X)) ∧
            (∀ j (cX : OpenPartialHomeomorph O_X (Fin n₂ → ℂ)), cX ∈ atlas (Fin n₂ → ℂ) O_X →
              ∀ (cY : OpenPartialHomeomorph O_Y (Fin n₁ → ℂ)), cY ∈ atlas (Fin n₁ → ℂ) O_Y →
              ContDiffOn ℝ ∞ (fun w ↦ (cY (σ j (cX.symm w))) ∘ finCongr hn)
                (cX.target ∩ cX.symm ⁻¹' ((W : Set O_X) ∩ σ j ⁻¹' cY.source))))
        (a : RealSmoothMap (Fin n₁ → ℂ) (Fin d_Y → ℂ) O_Y U_Y0)
        (b : RealSmoothMap (Fin n₂ → ℂ) (Fin d_X → ℂ) O_X U_X0)
        (_hcomm : ∀ y : O_Y, fU0.toFun (a.toFun y) = b.toFun (fO y))
        (ω_X : CompactCInfForm (Fin d_X → ℂ) U_X0 (2 * n₂))
        (ω_Y : CompactCInfForm (Fin d_Y → ℂ) U_Y0 (2 * n₁))
        (_hω_eq : ω_Y.val = realCInfCastDeg (congrArg (2 * ·) hn)
          (realCInfPullbackForm fU0 (2 * n₂) ω_X.val))
        (γ_Y : CompactCInfForm (Fin n₁ → ℂ) O_Y (2 * n₁))
        (γ_X : CompactCInfForm (Fin n₂ → ℂ) O_X (2 * n₂))
        (_hγ_Y : γ_Y.val = realCInfPullbackForm a (2 * n₁) ω_Y.val)
        (_hγ_X : γ_X.val = realCInfPullbackForm b (2 * n₂) ω_X.val),
        compactManifoldIntegral n₁ O_Y γ_Y =
          ((f.residueDegree η_Y : ℚ) : ℂ) * compactManifoldIntegral n₂ O_X γ_X := by
    rintro _ n₁ rfl _ _ _ _ hfO_h hfO_c a b hcomm ω_X ω_Y hω_eq γ_Y γ_X hγ_Y hγ_X
    let _ := isManifold_real_infty n₁ O_Y
    let _ := isManifold_real_infty n₁ O_X
    let fMap : RealSmoothMap (Fin n₁ → ℂ) (Fin n₁ → ℂ) O_Y O_X :=
      { toFun := fO, continuous := hfO_cont
        contDiffOn_inCharts := fun {cY} hcY {cX} hcX ↦
          ((hfO_h cY hcY cX hcX).of_le le_top).restrict_scalars ℝ }
    have hpb_eq : γ_Y.val = realCInfPullbackForm fMap (2 * n₁) γ_X.val := by
      rw [hγ_Y, hγ_X, hω_eq]
      change realCInfPullbackForm a (2 * n₁) (realCInfPullbackForm fU0 (2 * n₁) ω_X.val) =
        realCInfPullbackForm fMap (2 * n₁) (realCInfPullbackForm b (2 * n₁) ω_X.val)
      rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
      have hmap : fU0.comp a = b.comp fMap := by
        have hfun : (fU0.comp a).toFun = (b.comp fMap).toFun := funext hcomm
        cases h1 : fU0.comp a; cases h2 : b.comp fMap
        rw [h1, h2] at hfun; dsimp at hfun; subst hfun; rfl
      rw [hmap]
    rw [Rat.cast_natCast]
    exact compactManifoldIntegral_pullback_eq_deg_mul_of_biholomorphic_cover fMap
      (fun cY hcY cX hcX w hw hfw ↦ by
        have hopen := cY.isOpen_inter_preimage_symm (cX.open_source.preimage hfO_cont)
        exact ((hfO_h cY hcY cX hcX).contDiffAt (hopen.mem_nhds ⟨hw, hfw⟩)).differentiableAt
          (by simp))
      hfO_c γ_X γ_Y hpb_eq
  exact hfinal m (d_X - p_X) hdim hfO_holo hfO_cov incOY incOX
    (fun y ↦ Subtype.ext (hfO_val y).symm) β_c0 β_cY0 rfl α_OY α_OX hαOY_eq hαOX_eq

end GenericallyFiniteDegreeFormula

-- === SECTION 5: Compatibility of `AlgebraicCycle.map` and Preservation of Canonical Algebraic Classes ===

section ProperCyclePushforwardAndCorollaries

/-- Helper: `AlgebraicCycle.map` evaluated on a single irreducible cycle `single η r`. -/
private lemma algebraicCycle_map_single {Y X : Scheme.{u}} [DecidableEq Y] [DecidableEq X]
    (f : Y ⟶ X) [QuasiCompact f] {N : Type*} [DecidableEq N] (wY : Y → N) (wX : X → N)
    (η : Y) (r : ℚ) :
    AlgebraicCycle.map f wY wX (Function.locallyFinsuppWithin.single η r) =
      Function.locallyFinsuppWithin.single (f.base η)
        ((AlgebraicCycle.mapCoeff f wY wX η : ℚ) * r) := by
  ext ξ
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hξ : ξ = f.base η
  · subst hξ
    simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte]
    rw [finsum_mem_def, finsum_eq_single _ η]
    · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, ↓reduceIte]
      ring
    · intro y hy
      simp [Set.indicator, hy]
  · simp only [Function.locallyFinsuppWithin.single_apply, hξ, ↓reduceIte]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy_ne : y ≠ η := fun h ↦ hξ (by rw [← h]; exact (Set.mem_singleton_iff.mp hy).symm)
    simp [hy_ne]

/-- Helper: `AlgebraicCycle.map` is additive on compact source schemes `Y`. -/
lemma algebraicCycle_map_add {Y X : Scheme.{u}} [CompactSpace Y] (f : Y ⟶ X)
    [QuasiCompact f] {N : Type*} [DecidableEq N] (wY : Y → N) (wX : X → N)
    (c₁ c₂ : AlgebraicCycle Y ℚ) :
    AlgebraicCycle.map f wY wX (c₁ + c₂) =
      AlgebraicCycle.map f wY wX c₁ + AlgebraicCycle.map f wY wX c₂ := by
  ext ξ
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
  have hf₁ : (f.base ⁻¹' {ξ} ∩ Function.support fun y ↦
      c₁ y * (AlgebraicCycle.mapCoeff f wY wX y : ℚ)).Finite :=
    (algebraicCycle_support_finite_of_compact c₁).subset fun y hy ↦ by
      intro h0; exact hy.2 (by simp [h0])
  have hf₂ : (f.base ⁻¹' {ξ} ∩ Function.support fun y ↦
      c₂ y * (AlgebraicCycle.mapCoeff f wY wX y : ℚ)).Finite :=
    (algebraicCycle_support_finite_of_compact c₂).subset fun y hy ↦ by
      intro h0; exact hy.2 (by simp [h0])
  exact finsum_mem_add_distrib' hf₁ hf₂

/-- Helper: `AlgebraicCycle.map` is `ℚ`-homogeneous on compact source schemes `Y`. -/
lemma algebraicCycle_map_smul {Y X : Scheme.{u}} [CompactSpace Y] (f : Y ⟶ X)
    [QuasiCompact f] {N : Type*} [DecidableEq N] (wY : Y → N) (wX : X → N)
    (q : ℚ) (c : AlgebraicCycle Y ℚ) :
    AlgebraicCycle.map f wY wX (q • c) = q • AlgebraicCycle.map f wY wX c := by
  ext ξ
  change (∑ᶠ y ∈ f.base ⁻¹' {ξ}, (q * c y) * (AlgebraicCycle.mapCoeff f wY wX y : ℚ)) =
    q * (∑ᶠ y ∈ f.base ⁻¹' {ξ}, c y * (AlgebraicCycle.mapCoeff f wY wX y : ℚ))
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun _ _ ↦ by ring

/-- **Proper Algebraic-Cycle Pushforward on Codimension Cycles** (`properCodimCyclePushforward`):
Given ANY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth projective varieties of dimensions `d_Y, d_X`
and codimensions `q ≤ d_Y`, `p_X ≤ d_X` with matching cycle dimension `d_Y - q = d_X - p_X`, pushes
`z ∈ RationalCodimCycle Y q` forward via Mathlib's `AlgebraicCycle.map` with dimension weights
`w_Y η = d_Y - coheight η`, `w_X ξ = d_X - coheight ξ` into `RationalCodimCycle X p_X`! -/
def properCodimCyclePushforward {Y X : Scheme.{u}} {d_Y d_X q p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hpX : p_X ≤ d_X) (hdim : d_Y - q = d_X - p_X) :
    RationalCodimCycle Y q →ₗ[ℚ] RationalCodimCycle X p_X :=
  have _ : IsProper f := isProper_of_hom_specC f hi
  have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
  have _ := hq
  let wY : Y → ℕ∞ := fun η ↦ (d_Y : ℕ∞) - Order.coheight η
  let wX : X → ℕ∞ := fun ξ ↦ (d_X : ℕ∞) - Order.coheight ξ
  { toFun := fun z ↦
      ⟨AlgebraicCycle.map f wY wX z.val, fun ξ hξ ↦ by
        have hξ' : AlgebraicCycle.map f wY wX z.val ξ ≠ 0 := hξ
        rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply] at hξ'
        have hex : ∃ η ∈ f.base ⁻¹' {ξ},
            z.val η * (AlgebraicCycle.mapCoeff f wY wX η : ℚ) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hξ' (finsum_mem_eq_zero_of_forall_eq_zero hall)
        obtain ⟨η, hη_pre, hη_ne⟩ := hex
        have hzη : z.val η ≠ 0 := fun h0 ↦ hη_ne (by simp [h0])
        have hmc : AlgebraicCycle.mapCoeff f wY wX η ≠ 0 := fun h0 ↦ hη_ne (by simp [h0])
        have hη_cod : Order.coheight η = (q : ℕ∞) := by
          have h1 := z.prop hzη
          exact WithTop.coe_inj.mp h1
        have hw_eq : wY η = wX (f.base η) := by
          by_contra hne
          rw [AlgebraicCycle.mapCoeff] at hmc
          simp [hne] at hmc
        have hξ_eq : f.base η = ξ := Set.mem_singleton_iff.mp hη_pre
        have hξ_fin : Order.coheight ξ ≤ (d_X : ℕ∞) :=
          coheight_le_dim_of_smooth (d := d_X) (toSpecC := toSpecX) ξ
        obtain ⟨r, hr_raw⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top hξ_fin)
        have hr_eq : Order.coheight ξ = (r : ℕ∞) := hr_raw.symm
        have hr_le : r ≤ d_X := ENat.natCast_le_natCast.mp (hr_eq ▸ hξ_fin)
        rw [hξ_eq] at hw_eq
        dsimp only [wY, wX] at hw_eq
        rw [hη_cod, hr_eq] at hw_eq
        have hsub_eq : d_Y - q = d_X - r := by
          have h1 : ((d_Y - q : ℕ) : ℕ∞) = ((d_X - r : ℕ) : ℕ∞) := by
            rw [ENat.natCast_sub, ENat.natCast_sub]; exact hw_eq
          exact Nat.cast_injective h1
        have hr_pX : r = p_X := by omega
        change ((Order.coheight ξ : ℕ∞) : WithTop ℕ∞) = (p_X : WithTop ℕ∞)
        rw [hr_eq, hr_pX]; rfl⟩
    map_add' := fun z₁ z₂ ↦ Subtype.ext (algebraicCycle_map_add f wY wX z₁.val z₂.val)
    map_smul' := fun r z ↦ Subtype.ext (algebraicCycle_map_smul f wY wX r z.val) }

/-- **Target Theorem 4 — Full Compatibility of Gysin Pushforward with `AlgebraicCycle.map`**:
For ANY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties of ANY dimensions
`d_Y, d_X`, and ANY codimensions `q ≤ d_Y`, `p_X ≤ d_X` with `d_Y - q = d_X - p_X`, the Gysin
pushforward `f_*` commutes identically with `smoothProjective_canonicalCycleClassMap` and Mathlib's
`AlgebraicCycle.map`! -/
theorem smoothProjective_gysinPushforward_cycleClassMap
    {Y X : Scheme.{u}} {d_Y d_X q p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hpX : p_X ≤ d_X) (hdim : d_Y - q = d_X - p_X)
    (z : RationalCodimCycle Y q) :
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p_X ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * q = 2 * d_X - 2 * p_X)
        (smoothProjective_canonicalCycleClassMap (d := d_Y) (toSpecC := toSpecY) q z) =
      smoothProjective_canonicalCycleClassMap (d := d_X) (toSpecC := toSpecX) p_X
        (properCodimCyclePushforward (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim z) := by
  classical
  have _ : IsProper f := isProper_of_hom_specC f hi
  have _ : CompactSpace Y := compactSpace_of_isProperToSpecC toSpecY
  have _ := hq
  let S : Finset Y := (algebraicCycle_support_finite_of_compact z.val).toFinset
  have hz_sum : z = ∑ η ∈ S,
      if hη : Order.coheight η = (q : ℕ∞) then singleCodimCycle η hη (z.val η) else 0 := by
    apply Subtype.ext; ext x
    rw [Submodule.coe_sum]
    change z.val x = (∑ η ∈ S, (if hη : Order.coheight η = (q : ℕ∞) then
      singleCodimCycle η hη (z.val η) else 0).val) x
    have hev : ∀ (t : Finset Y) (F : Y → AlgebraicCycle Y ℚ),
        (∑ η ∈ t, F η) x = ∑ η ∈ t, F η x := fun t F ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Function.locallyFinsuppWithin.coe_add,
          Pi.add_apply, ih]
    rw [hev]
    by_cases hx : z.val x = 0
    · rw [hx]; symm; refine Finset.sum_eq_zero fun η _ ↦ ?_
      split_ifs with hη
      · change Function.locallyFinsuppWithin.single η (z.val η) x = 0
        rw [Function.locallyFinsuppWithin.single_apply]
        split_ifs with hEq
        · subst hEq; exact hx
        · rfl
      · rfl
    · have hxS : x ∈ S := (Set.Finite.mem_toFinset _).mpr hx
      have hx_cod : Order.coheight x = (q : ℕ∞) := WithTop.coe_inj.mp (z.prop hx)
      rw [Finset.sum_eq_single x]
      · simp only [hx_cod, ↓reduceDIte]
        change z.val x = Function.locallyFinsuppWithin.single x (z.val x) x
        simp [Function.locallyFinsuppWithin.single_apply]
      · intro η _ hηx
        split_ifs with hη
        · change Function.locallyFinsuppWithin.single η (z.val η) x = 0
          simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hηx]
        · rfl
      · intro h; exact (h hxS).elim
  rw [hz_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  split_ifs with hη
  · rw [smoothProjective_canonicalCycleClassMap_single, map_smul]
    obtain ⟨r, hr_le, hr_eq, hdim_le⟩ :=
      smoothProjective_dominant_dim_le (d_Y := d_Y) (d_X := d_X) f hi η hη
    let wY : Y → ℕ∞ := fun y ↦ (d_Y : ℕ∞) - Order.coheight y
    let wX : X → ℕ∞ := fun x ↦ (d_X : ℕ∞) - Order.coheight x
    have hpush_single : (properCodimCyclePushforward (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim
        (singleCodimCycle η hη (z.val η))).val =
        Function.locallyFinsuppWithin.single (f.base η)
          ((AlgebraicCycle.mapCoeff f wY wX η : ℚ) * z.val η) :=
      algebraicCycle_map_single f wY wX η (z.val η)
    have hw_iff : wY η = wX (f.base η) ↔ d_X - r = d_Y - q := by
      dsimp only [wY, wX]; rw [hη, hr_eq]
      constructor
      · intro h
        have h1 : ((d_Y - q : ℕ) : ℕ∞) = ((d_X - r : ℕ) : ℕ∞) := by
          rw [ENat.natCast_sub, ENat.natCast_sub]; exact h
        exact (Nat.cast_injective h1).symm
      · intro h
        rw [← ENat.natCast_sub, ← ENat.natCast_sub, h]
    rcases lt_or_eq_of_le hdim_le with hdrop | heq_dim
    · have hmc0 : AlgebraicCycle.mapCoeff f wY wX η = 0 := by
        have hne : wY η ≠ wX (f.base η) := fun hw ↦ by have := hw_iff.mp hw; omega
        simp [AlgebraicCycle.mapCoeff, hne]
      have hcycle0 : properCodimCyclePushforward (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim
          (singleCodimCycle η hη (z.val η)) = 0 := by
        apply Subtype.ext; rw [hpush_single, hmc0, Nat.cast_zero, zero_mul]
        ext x; simp
      rw [hcycle0, map_zero]
      have hvan := smoothProjective_gysinPushforward_irreducibleCycleClass_of_dim_drop
        (d_Y := d_Y) (d_X := d_X) f hi η hη hr_eq hdrop (by omega)
      have haux : ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a ≤ 2 * d_X) (hb : 2 * b ≤ 2 * d_X)
          (hda : 2 * d_Y - 2 * q = 2 * d_X - 2 * a) (hdb : 2 * d_Y - 2 * q = 2 * d_X - 2 * b),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
              (by omega : 2 * q ≤ 2 * d_Y) ha hda
              (irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη) = 0 →
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
              (by omega : 2 * q ≤ 2 * d_Y) hb hdb
              (irreducibleCycleClass (d := d_Y) (p := q) (toSpecC := toSpecY) η hη) = 0 := by
        rintro a _ rfl _ _ _ _ h; exact h
      rw [haux (by omega : d_X - (d_Y - q) = p_X) _ _ _ _ hvan, smul_zero]
    · have hr_pX : r = p_X := by omega
      have hηX : Order.coheight (f.base η) = (p_X : ℕ∞) := hr_pX ▸ hr_eq
      have hmc : AlgebraicCycle.mapCoeff f wY wX η = f.residueDegree η := by
        simp [AlgebraicCycle.mapCoeff, hw_iff.mpr heq_dim]
      have hcycle_eq : properCodimCyclePushforward (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim
          (singleCodimCycle η hη (z.val η)) =
          singleCodimCycle (f.base η) hηX ((f.residueDegree η : ℚ) * z.val η) := by
        apply Subtype.ext; rw [hpush_single, hmc]; rfl
      rw [hcycle_eq, smoothProjective_canonicalCycleClassMap_single,
        smoothProjective_gysinPushforward_irreducibleCycleClass_of_morphism
          (d_Y := d_Y) (d_X := d_X) f hi η hη hηX (by omega),
        smul_smul, mul_comm (z.val η)]
  · simp

/-- **Target Theorem 5 — Arbitrary Proper Morphism Gysin Pushforward Preserves Canonical Algebraic
Classes** (`smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism`):
For ANY `Spec ℂ`-morphism `f : Y ⟶ X` between smooth complex projective varieties of ANY dimensions
`d_Y, d_X` and ANY codimensions `q ≤ d_Y`, `p_X ≤ d_X` with `d_Y - q = d_X - p_X`, the Gysin
pushforward `f_*` maps `canonicalAlgebraicClasses d_Y toSpecY q` into
`canonicalAlgebraicClasses d_X toSpecX p_X`! -/
theorem smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    {Y X : Scheme.{u}} {d_Y d_X q p_X : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hpX : p_X ≤ d_X) (hdim : d_Y - q = d_X - p_X)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d_Y toSpecY q) :
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p_X ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * q = 2 * d_X - 2 * p_X) β ∈
      canonicalAlgebraicClasses d_X toSpecX p_X := by
  rcases hβ with ⟨z, rfl⟩
  exact ⟨properCodimCyclePushforward (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim z,
    (smoothProjective_gysinPushforward_cycleClassMap (d_Y := d_Y) (d_X := d_X) f hi hq hpX hdim
      z).symm⟩

/-- **Corollary 5A (`d_Y ≤ d_X`, Arbitrary Morphisms — Resolutions, Alterations, Projections,
Closed Immersions)**:
For ANY `Spec ℂ`-morphism `f : Y ⟶ X` with `d_Y ≤ d_X` (NO `[IsClosedImmersion]`!), `f_*` maps
`canonicalAlgebraicClasses d_Y toSpecY q` into
`canonicalAlgebraicClasses d_X toSpecX (q + (d_X - d_Y))`! -/
theorem smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
    {Y X : Scheme.{u}} {d_Y d_X q : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (hd : d_Y ≤ d_X) (hq : q ≤ d_Y)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d_Y toSpecY q) :
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * q ≤ 2 * d_Y)
        (by omega : 2 * (q + (d_X - d_Y)) ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * q = 2 * d_X - 2 * (q + (d_X - d_Y))) β ∈
      canonicalAlgebraicClasses d_X toSpecX (q + (d_X - d_Y)) :=
  smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := d_Y) (d_X := d_X) (q := q) (p_X := q + (d_X - d_Y)) f hi hq (by omega) (by omega) hβ

/-- **Corollary 5B (Birational / Blowup Pushforward `d_Y = d_X`)**:
For ANY equidimensional `Spec ℂ`-morphism `f : Y ⟶ X` (`d_Y = d_X`, e.g. blowups and finite covers),
`f_*` preserves `canonicalAlgebraicClasses` in every codimension `q ≤ d`! -/
theorem smoothProjective_blowup_preserves_canonicalAlgebraicClasses
    {Y X : Scheme.{u}} {d q : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecY] [SmoothOfRelativeDimension d toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY) (hq : q ≤ d)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d toSpecY q) :
    smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) f hi
        (by omega : 2 * q ≤ 2 * d) (by omega : 2 * q ≤ 2 * d) rfl β ∈
      canonicalAlgebraicClasses d toSpecX q :=
  smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := d) (d_X := d) (q := q) (p_X := q) f hi hq hq rfl hβ

/-- **Corollary 5C (Projection Pushforward `d_Y ≥ d_X`)**:
For ANY `Spec ℂ`-morphism `f : Y ⟶ X` with `d_X ≤ d_Y` (e.g., projections `X × Z → X` and
fibrations), and ANY `q` with `d_Y - d_X ≤ q ≤ d_Y`, `f_*` maps
`canonicalAlgebraicClasses d_Y toSpecY q` into
`canonicalAlgebraicClasses d_X toSpecX (q - (d_Y - d_X))`! -/
theorem smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
    {Y X : Scheme.{u}} {d_Y d_X q : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hi : f ≫ toSpecX = toSpecY)
    (hd : d_X ≤ d_Y) (hq_lo : d_Y - d_X ≤ q) (hq_hi : q ≤ d_Y)
    {β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q)}
    (hβ : β ∈ canonicalAlgebraicClasses d_Y toSpecY q) :
    smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hi
        (by omega : 2 * q ≤ 2 * d_Y)
        (by omega : 2 * (q - (d_Y - d_X)) ≤ 2 * d_X)
        (by omega : 2 * d_Y - 2 * q = 2 * d_X - 2 * (q - (d_Y - d_X))) β ∈
      canonicalAlgebraicClasses d_X toSpecX (q - (d_Y - d_X)) :=
  smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_morphism
    (d_Y := d_Y) (d_X := d_X) (q := q) (p_X := q - (d_Y - d_X)) f hi hq_hi (by omega) (by omega) hβ

end ProperCyclePushforwardAndCorollaries

end HodgeConjecture.Cohomology
