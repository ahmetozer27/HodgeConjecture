/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.ConiveauGeneralClosure
public import HodgeConjecture.Cohomology.FermatQuarticNonCollapse

/-!
# Phase 43A: Unconditional Leray–Hirsch, Full Clay Hodge on Uniruled 4-Folds, and
  Phantom Vanishing in `2m`-Folds (`UniruledFourfoldClayHodge`)

This module proves, **without defining any new `structure`** (`0 structure`, `0 sorry`, `0 axiom`,
`0 opaque`), the following **unconditional** results built solely on basic singular Mayer–Vietoris +
linear homotopy + Phase 27B Fubini trace + Phase 43B Lefschetz-B-free coniveau closure:

1. **Universal Rational Singular Mayer–Vietoris and Exact-5 Dimension Formula (`SECTION 1`)**:
   - For an arbitrary topological space `M` and open cover `U ⊔ V = ⊤`, the exact `ℚ`-singular
     Mayer–Vietoris long sequence (`mvRatI`, `mvRatP`, `mvRatDelta`), disjoint union isomorphism,
     and contractible-factor homotopy invariance (`rationalCohom_prod_contractible_equiv`).
2. **`M × ℙ¹(ℂ)` Dimension Formula via 2-Step Mayer–Vietoris and `B × ℙ¹` Leray–Hirsch Isomorphism
   (`SECTION 2`)**:
   - Via `M × ℂ^\times` (`U_+`, `U_-` star-shaped cover) and `M × ℙ¹(ℂ)` (`U₀`, `U₁` affine chart cover),
     `finrank H^{n+2}(M × ℙ¹(ℂ), ℚ) = b_{n+2}(M) + b_n(M)`.
   - For every smooth projective `B^{d_B}` and every `k ≥ 2`, the explicit Leray–Hirsch isomorphism
     `Φ_k : H^k(B, ℚ) × H^{k-2}(B, ℚ) ≃ₗ[ℚ] H^k(B × ℙ¹, ℚ)`,
     `(β₀, β₁) ↦ pr₁^* β₀ + pr₁^* β₁ ⌣ pr₂^* τ`.
   - Section pushforward identity `(i₀)_*(1_B) = pr₂^* τ` and horizontal Gysin commutation
     `pr₁^*(f_* u) = (f × id_{ℙ¹})_*(pr₁^* u)`.
3. **`N^1_sm = ⊤` in All Even Dimensions, Phantom Vanishing, and Unconditional Full Clay Hodge on 4-Folds
   (`SECTION 3`)**:
   - **`prod_projLine_coniveauOne_eq_top`** & **`prod_projLine_unpolarizedPhantom_eq_bot`**:
     For EVERY `m ≥ 1` and EVERY smooth projective `B^{2m+1}` (without requiring irreducibility!),
     `N^1_sm H^{2(m+1)}(B^{2m+1} × ℙ¹) = ⊤` and `unpolarizedPhantomSubspace (m + 1) = ⊥`!
   - **`dominated_by_prod_projLine_coniveauOne_eq_top`** &
     **`dominated_by_prod_projLine_unpolarizedPhantom_eq_bot`**:
     For **EVERY** smooth uniruled `X^{2(m+1)}` admitting a nonzero-degree morphism
     (`h_*(1) = d • 1`, `d ≠ 0`) from any `B^{2m+1} × ℙ¹`, `N^1_sm = ⊤` and `Phantom = ⊥`!
   - **`fourfold_clayHodge_of_prod_projLine`**: For EVERY smooth projective 3-fold `B³`,
     `SatisfiesClayHodgeConjecture 4 (B³ × ℙ¹)` **UNCONDITIONALLY**!
   - **`fourfold_clayHodge_of_dominated_by_prod_projLine`**: For EVERY smooth projective 4-fold `X⁴`
     dominated by any `B³ × ℙ¹`, `SatisfiesClayHodgeConjecture 4 X⁴` **UNCONDITIONALLY**!
   - **`fermatQuartic_prod_projLine_sq_clayHodge`**: An **UNCONDITIONAL** full
     `SatisfiesClayHodgeConjecture 4` witness on the concrete, zero-hypothesis, non-rational 4-fold
     `((fermatQuarticScheme × ℙ¹) × ℙ¹)`!
   - **`prod_projLine_sixfold_hodge_equiv_fivefold`**: The `m = 2` (`d = 6`) contrast —
     while `Phantom_3(B⁵ × ℙ¹) = ⊥` unconditionally, `∀ B⁵, HC(B⁵ × ℙ¹, 3) ↔ ∀ B⁵, HC(B⁵, 2)`.
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Statement HodgeConjecture.Cohomology HodgeConjecture.Cycles
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace SimplexCategory
open scoped BigOperators

universe u

-- === SECTION 1: Universal Rational Singular Mayer–Vietoris and Exact-5 Dimension Formula ===

section UniversalRationalMV

/-- Canonical `ℚ`-linear equivalence between `((contSimplexFamily M).restrictOpens W).cochainComplex ℚ`
and `H^k(W, ℚ)`. -/
def contOpensRatEquiv {M : Type u} [TopologicalSpace M] (W : Opens M) (k : ℕ) :
    (((contSimplexFamily M).restrictOpens W).cochainComplex ℚ).H k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of W) k :=
  (singularCohomologyGroupEquivFamily W k).symm.trans
    (singularCohomologyEquivRational (TopCat.of W) k)

/-- Compatibility of continuous nerve pullback with `contCohomEquivRationalSingular`. -/
private lemma contCohomEquivRationalSingular_pullback {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [TopologicalSpace M₂] (f : C(M₁, M₂)) (k : ℕ)
    (x : ((contSimplexFamily M₂).cochainComplex ℚ).H k) :
    contCohomEquivRationalSingular M₁ k
        (((SimplexFamilyMap.ofContinuous f f.continuous).pullbackCochainHom ℚ).cohom k x) =
      singularCohomologyPullback (TopCat.ofHom f : TopCat.of M₁ ⟶ TopCat.of M₂) k
        (contCohomEquivRationalSingular M₂ k x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change singularCohomologyEquivRational (TopCat.of M₁) k
      ((singularCohomologyGroupEquivFamily M₁ k).symm
        (((SimplexFamilyMap.ofContinuous f f.continuous).pullbackCochainHom ℚ).cohom k
          (Submodule.Quotient.mk z))) =
    singularCohomologyPullback (TopCat.ofHom f : TopCat.of M₁ ⟶ TopCat.of M₂) k
      (singularCohomologyEquivRational (TopCat.of M₂) k
        ((singularCohomologyGroupEquivFamily M₂ k).symm (Submodule.Quotient.mk z)))
  rw [← singularCohomologyEquivRational_pullback
    (TopCat.ofHom f : TopCat.of M₁ ⟶ TopCat.of M₂) k]
  rfl

/-- Restriction morphism `TopCat.of W ⟶ TopCat.of M` along the open embedding `W ↪ M`. -/
def opensValTop {M : Type u} [TopologicalSpace M] (W : Opens M) :
    TopCat.of W ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- Morphism `TopCat.of W₁ ⟶ TopCat.of W₂` along the open inclusion `W₁ ≤ W₂`. -/
def opensInclTop {M : Type u} [TopologicalSpace M] {W₁ W₂ : Opens M} (h : W₁ ≤ W₂) :
    TopCat.of W₁ ⟶ TopCat.of W₂ :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Rational singular Mayer–Vietoris restriction map
`i_k : H^k(M, ℚ) →ₗ[ℚ] H^k(U, ℚ) × H^k(V, ℚ)`. -/
def mvRatI {M : Type u} [TopologicalSpace M] (U V : Opens M) (k : ℕ) :
    RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of U) k ×
        RationalSingularCohomology (TopCat.of V) k :=
  (singularCohomologyPullback (opensValTop U) k).prod
    (singularCohomologyPullback (opensValTop V) k)

/-- Rational singular Mayer–Vietoris difference map
`p_k : H^k(U, ℚ) × H^k(V, ℚ) →ₗ[ℚ] H^k(U ⊓ V, ℚ)`. -/
def mvRatP {M : Type u} [TopologicalSpace M] (U V : Opens M) (k : ℕ) :
    RationalSingularCohomology (TopCat.of U) k ×
        RationalSingularCohomology (TopCat.of V) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (U ⊓ V : Opens M)) k :=
  (singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k).comp
    (LinearMap.fst ℚ _ _) -
  (singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k).comp
    (LinearMap.snd ℚ _ _)

/-- Rational singular Mayer–Vietoris connecting homomorphism
`δ_k : H^k(U ⊓ V, ℚ) →ₗ[ℚ] H^{k+1}(M, ℚ)`. -/
def mvRatDelta {M : Type u} [TopologicalSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) (k : ℕ) :
    RationalSingularCohomology (TopCat.of (U ⊓ V : Opens M)) k →ₗ[ℚ]
      RationalSingularCohomology (TopCat.of M) (k + 1) :=
  let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let eA : RationalSingularCohomology (TopCat.of M) (k + 1) ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H (k + 1) :=
    (contCohomEquivRationalSingular M (k + 1)).symm.trans
      (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V (k + 1))
        (contSmallRestrictCohom_bijective hUV (k + 1)))
  let eC := contOpensRatEquiv (U ⊓ V) k
  eA.symm.toLinearMap.comp ((S.δ k).comp eC.symm.toLinearMap)

private lemma mvRatI_eq_transport {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (x : RationalSingularCohomology (TopCat.of M) k) :
    let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
    let eA : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
        ((contSimplexFamily M).smallCochainComplex ℚ U V).H k :=
      (contCohomEquivRationalSingular M k).symm.trans
        (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V k)
          (contSmallRestrictCohom_bijective hUV k))
    let eB := (SimpleCochainComplex.prodCohomEquiv
        (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).trans
      (LinearEquiv.prodCongr (contOpensRatEquiv U k) (contOpensRatEquiv V k))
    eB (S.i.cohom k (eA x)) = mvRatI U V k x := by
  intro S eA eB
  let y : ((contSimplexFamily M).cochainComplex ℚ).H k :=
    (contCohomEquivRationalSingular M k).symm x
  have hx : x = contCohomEquivRationalSingular M k y :=
    ((contCohomEquivRationalSingular M k).apply_symm_apply x).symm
  rw [hx]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← hz]
  have hA : eA (contCohomEquivRationalSingular M k (Submodule.Quotient.mk z)) =
      (contSimplexFamily M).smallRestrictCohom ℚ U V k (Submodule.Quotient.mk z) := by
    change (contSimplexFamily M).smallRestrictCohom ℚ U V k
      ((contCohomEquivRationalSingular M k).symm
        (contCohomEquivRationalSingular M k (Submodule.Quotient.mk z))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hL := contCohomEquivRationalSingular_pullback (M₁ := U) (M₂ := M)
    ⟨Subtype.val, continuous_subtypeVal⟩ k (Submodule.Quotient.mk z)
  have hR := contCohomEquivRationalSingular_pullback (M₁ := V) (M₂ := M)
    ⟨Subtype.val, continuous_subtypeVal⟩ k (Submodule.Quotient.mk z)
  rw [hA]
  refine Prod.ext (Eq.trans ?_ hL) (Eq.trans ?_ hR)
  · exact congrArg (contCohomEquivRationalSingular U k)
      (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ rfl)))
  · exact congrArg (contCohomEquivRationalSingular V k)
      (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ rfl)))

private lemma mvRatP_eq_transport {M : Type u} [TopologicalSpace M]
    (U V : Opens M) (k : ℕ)
    (y : RationalSingularCohomology (TopCat.of U) k ×
      RationalSingularCohomology (TopCat.of V) k) :
    let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
    let eB := (SimpleCochainComplex.prodCohomEquiv
        (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).trans
      (LinearEquiv.prodCongr (contOpensRatEquiv U k) (contOpensRatEquiv V k))
    let eC := contOpensRatEquiv (U ⊓ V) k
    eC (S.p.cohom k (eB.symm y)) = mvRatP U V k y := by
  intro S eB eC
  rcases y with ⟨yU, yV⟩
  let u := (contOpensRatEquiv U k).symm yU
  let v := (contOpensRatEquiv V k).symm yV
  have hu : yU = contOpensRatEquiv U k u := ((contOpensRatEquiv U k).apply_symm_apply yU).symm
  have hv : yV = contOpensRatEquiv V k v := ((contOpensRatEquiv V k).apply_symm_apply yV).symm
  rw [hu, hv]
  obtain ⟨zU, hzU⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨zV, hzV⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← hzU, ← hzV]
  dsimp only [mvRatP, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply]
  have hleL : ((U ⊓ V : Opens M) : Set M) ⊆ (U : Set M) := inf_le_left
  have hleR : ((U ⊓ V : Opens M) : Set M) ⊆ (V : Set M) := inf_le_right
  let zU' : ((contSimplexFamily U).cochainComplex ℚ).Z k := zU
  let zV' : ((contSimplexFamily V).cochainComplex ℚ).Z k := zV
  have h1 : singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k
        (contOpensRatEquiv U k (Submodule.Quotient.mk zU)) =
      contCohomEquivRationalSingular (U ⊓ V : Opens M) k
        (((SimplexFamilyMap.ofContinuous (Set.inclusion hleL)
          (continuous_inclusion hleL)).pullbackCochainHom ℚ).cohom k
          (Submodule.Quotient.mk zU')) :=
    (contCohomEquivRationalSingular_pullback ⟨Set.inclusion hleL,
      continuous_inclusion hleL⟩ k (Submodule.Quotient.mk zU')).symm
  have h2 : singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k
        (contOpensRatEquiv V k (Submodule.Quotient.mk zV)) =
      contCohomEquivRationalSingular (U ⊓ V : Opens M) k
        (((SimplexFamilyMap.ofContinuous (Set.inclusion hleR)
          (continuous_inclusion hleR)).pullbackCochainHom ℚ).cohom k
          (Submodule.Quotient.mk zV')) :=
    (contCohomEquivRationalSingular_pullback ⟨Set.inclusion hleR,
      continuous_inclusion hleR⟩ k (Submodule.Quotient.mk zV')).symm
  have hB : eB.symm (contOpensRatEquiv U k (Submodule.Quotient.mk zU),
        contOpensRatEquiv V k (Submodule.Quotient.mk zV)) =
      (SimpleCochainComplex.prodCohomEquiv
        (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).symm
        (Submodule.Quotient.mk zU, Submodule.Quotient.mk zV) := by
    simp only [eB, LinearEquiv.symm_trans_apply, LinearEquiv.prodCongr_symm,
      LinearEquiv.prodCongr_apply, LinearEquiv.symm_apply_apply]
  rw [hB]
  let zU0 : ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).Z k :=
    ⟨(zU.val, 0), Prod.ext zU.prop
      (map_zero ((((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).d k))⟩
  let z0V : ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).Z k :=
    ⟨(0, zV.val), Prod.ext
      (map_zero ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).d k)) zV.prop⟩
  have hsplit : eC (S.p.cohom k
      ((SimpleCochainComplex.prodCohomEquiv
        (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).symm
        (Submodule.Quotient.mk zU, Submodule.Quotient.mk zV))) =
      eC (S.p.cohom k (Submodule.Quotient.mk zU0)) +
      eC (S.p.cohom k (Submodule.Quotient.mk z0V)) := by
    change eC (S.p.cohom k (Submodule.Quotient.mk zU0 + Submodule.Quotient.mk z0V)) = _
    rw [map_add, map_add]
  have hL_term : eC (S.p.cohom k (Submodule.Quotient.mk zU0)) =
      contCohomEquivRationalSingular (U ⊓ V : Opens M) k
        (((SimplexFamilyMap.ofContinuous (Set.inclusion hleL)
          (continuous_inclusion hleL)).pullbackCochainHom ℚ).cohom k
          (Submodule.Quotient.mk zU')) := by
    exact congrArg (contCohomEquivRationalSingular (U ⊓ V : Opens M) k)
      (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ by
        change zU.val _ - 0 = zU.val _
        rw [sub_zero]
        exact congrArg zU.val (Subtype.ext rfl))))
  have hR_term : eC (S.p.cohom k (Submodule.Quotient.mk z0V)) =
      -(contCohomEquivRationalSingular (U ⊓ V : Opens M) k
        (((SimplexFamilyMap.ofContinuous (Set.inclusion hleR)
          (continuous_inclusion hleR)).pullbackCochainHom ℚ).cohom k
          (Submodule.Quotient.mk zV'))) := by
    have hneg : eC (S.p.cohom k (Submodule.Quotient.mk (-z0V))) =
        contCohomEquivRationalSingular (U ⊓ V : Opens M) k
          (((SimplexFamilyMap.ofContinuous (Set.inclusion hleR)
            (continuous_inclusion hleR)).pullbackCochainHom ℚ).cohom k
            (Submodule.Quotient.mk zV')) :=
      congrArg (contCohomEquivRationalSingular (U ⊓ V : Opens M) k)
        (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ by
          change (-0 : ℚ) - (-(zV.val _)) = zV.val _
          rw [neg_zero, sub_neg_eq_add, zero_add]
          exact congrArg zV.val (Subtype.ext rfl))))
    rw [← hneg, Submodule.Quotient.mk_neg, map_neg, map_neg, neg_neg]
  rw [hsplit, hL_term, hR_term, ← sub_eq_add_neg, ← h1, ← h2]

lemma mvRatI_zero_injective {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) :
    Function.Injective (mvRatI U V 0) := by
  let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let eA : RationalSingularCohomology (TopCat.of M) 0 ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H 0 :=
    (contCohomEquivRationalSingular M 0).symm.trans
      (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V 0)
        (contSmallRestrictCohom_bijective hUV 0))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) 0).trans
    (LinearEquiv.prodCongr (contOpensRatEquiv U 0) (contOpensRatEquiv V 0))
  intro x₁ x₂ hEq
  rw [← mvRatI_eq_transport hUV 0 x₁, ← mvRatI_eq_transport hUV 0 x₂] at hEq
  exact eA.injective (S.i_cohom_zero_injective (eB.injective hEq))

lemma mvRat_exact_ip {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvRatI U V k) (mvRatP U V k) := by
  let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let eA : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H k :=
    (contCohomEquivRationalSingular M k).symm.trans
      (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V k)
        (contSmallRestrictCohom_bijective hUV k))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).trans
    (LinearEquiv.prodCongr (contOpensRatEquiv U k) (contOpensRatEquiv V k))
  let eC := contOpensRatEquiv (U ⊓ V) k
  intro y
  constructor
  · intro hp0
    rw [← mvRatP_eq_transport U V k y] at hp0
    have h0 : S.p.cohom k (eB.symm y) = 0 := eC.injective (by rwa [map_zero])
    obtain ⟨a, ha⟩ := (S.exact_i_p k (eB.symm y)).mp h0
    refine ⟨eA.symm a, ?_⟩
    rw [← mvRatI_eq_transport hUV k, eA.apply_symm_apply, ha, eB.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [← mvRatP_eq_transport U V k, ← mvRatI_eq_transport hUV k, eB.symm_apply_apply,
      (S.exact_i_p k _).mpr ⟨eA x, rfl⟩, map_zero]

lemma mvRat_exact_pδ {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvRatP U V k) (mvRatDelta hUV k) := by
  let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let eA : RationalSingularCohomology (TopCat.of M) (k + 1) ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H (k + 1) :=
    (contCohomEquivRationalSingular M (k + 1)).symm.trans
      (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V (k + 1))
        (contSmallRestrictCohom_bijective hUV (k + 1)))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) k).trans
    (LinearEquiv.prodCongr (contOpensRatEquiv U k) (contOpensRatEquiv V k))
  let eC := contOpensRatEquiv (U ⊓ V) k
  intro z
  constructor
  · intro hδ0
    have h0 : S.δ k (eC.symm z) = 0 := eA.symm.injective (by simpa [mvRatDelta] using hδ0)
    obtain ⟨b, hb⟩ := (S.exact_p_δ k (eC.symm z)).mp h0
    refine ⟨eB b, ?_⟩
    rw [← mvRatP_eq_transport U V k, eB.symm_apply_apply, hb, eC.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    rw [← mvRatP_eq_transport U V k]
    change eA.symm (S.δ k (eC.symm (eC (S.p.cohom k (eB.symm y))))) = 0
    rw [eC.symm_apply_apply, (S.exact_p_δ k _).mpr ⟨eB.symm y, rfl⟩, map_zero]

lemma mvRat_exact_δi {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvRatDelta hUV k) (mvRatI U V (k + 1)) := by
  let S := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let eA : RationalSingularCohomology (TopCat.of M) (k + 1) ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H (k + 1) :=
    (contCohomEquivRationalSingular M (k + 1)).symm.trans
      (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V (k + 1))
        (contSmallRestrictCohom_bijective hUV (k + 1)))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) (k + 1)).trans
    (LinearEquiv.prodCongr (contOpensRatEquiv U (k + 1)) (contOpensRatEquiv V (k + 1)))
  let eC := contOpensRatEquiv (U ⊓ V) k
  intro x
  constructor
  · intro hi0
    rw [← mvRatI_eq_transport hUV (k + 1) x] at hi0
    have h0 : S.i.cohom (k + 1) (eA x) = 0 := eB.injective (by rwa [map_zero])
    obtain ⟨c, hc⟩ := (S.exact_δ_i k (eA x)).mp h0
    refine ⟨eC c, ?_⟩
    change eA.symm (S.δ k (eC.symm (eC c))) = x
    rw [eC.symm_apply_apply, hc, eA.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    rw [← mvRatI_eq_transport hUV (k + 1)]
    change eB (S.i.cohom (k + 1) (eA (eA.symm (S.δ k (eC.symm z))))) = 0
    rw [eA.apply_symm_apply, (S.exact_δ_i k _).mpr ⟨eC.symm z, rfl⟩, map_zero]

/-- Finite-dimensionality of the middle space and exact `finrank` formula for an exact-5 sequence
`A -f→ B -g→ C -h→ D -k→ E`: `dim C = (dim B - dim (im f)) + dim (ker k)`. -/
lemma finrank_middle_of_exact_five {A B C D E : Type*}
    [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
    [AddCommGroup B] [Module ℚ B] [Module.Finite ℚ B]
    [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [Module.Finite ℚ D]
    [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] D) (k : D →ₗ[ℚ] E)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hhk : Function.Exact h k) :
    Module.Finite ℚ C ∧
      Module.finrank ℚ C =
        (Module.finrank ℚ B - Module.finrank ℚ (LinearMap.range f)) +
          Module.finrank ℚ (LinearMap.ker k) := by
  have hker_g : LinearMap.ker g = LinearMap.range f := by
    ext b; exact hfg b
  have hker_h : LinearMap.ker h = LinearMap.range g := by
    ext c; exact hgh c
  have hrange_h : LinearMap.range h = LinearMap.ker k := by
    ext d; exact (hhk d).symm
  have hfin_ker : Module.Finite ℚ (LinearMap.ker h) := by
    rw [hker_h]
    exact Module.Finite.of_surjective g.rangeRestrict (LinearMap.surjective_rangeRestrict g)
  have hfin_quot : Module.Finite ℚ (C ⧸ LinearMap.ker h) :=
    Module.Finite.equiv (h.quotKerEquivRange).symm
  have : Module.Finite ℚ C := Module.Finite.of_submodule_quotient (LinearMap.ker h)
  refine ⟨inferInstance, ?_⟩
  have hC := LinearMap.finrank_range_add_finrank_ker h
  have hB := LinearMap.finrank_range_add_finrank_ker g
  rw [hker_g] at hB
  rw [hrange_h, hker_h] at hC
  omega

/-- Rational singular cohomology equivalence under a homeomorphism. -/
def rationalCohomEquivOfHomeomorph {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [TopologicalSpace M₂] (e : M₁ ≃ₜ M₂) (k : ℕ) :
    RationalSingularCohomology (TopCat.of M₂) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of M₁) k :=
  LinearEquiv.ofLinearMap
    (singularCohomologyPullback (TopCat.ofHom ⟨e, e.continuous⟩ :
      TopCat.of M₁ ⟶ TopCat.of M₂) k)
    (singularCohomologyPullback (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ :
      TopCat.of M₂ ⟶ TopCat.of M₁) k)
    (by
      apply LinearMap.ext; intro α
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Cohomology.singularCohomologyPullback_comp]
      have hid : (TopCat.ofHom ⟨e, e.continuous⟩ : TopCat.of M₁ ⟶ TopCat.of M₂) ≫
          (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ : TopCat.of M₂ ⟶ TopCat.of M₁) =
          𝟙 (TopCat.of M₁) := by ext x; exact e.symm_apply_apply x
      rw [hid, Cohomology.singularCohomologyPullback_id])
    (by
      apply LinearMap.ext; intro α
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Cohomology.singularCohomologyPullback_comp]
      have hid : (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩ : TopCat.of M₂ ⟶ TopCat.of M₁) ≫
          (TopCat.ofHom ⟨e, e.continuous⟩ : TopCat.of M₁ ⟶ TopCat.of M₂) =
          𝟙 (TopCat.of M₂) := by ext y; exact e.apply_symm_apply y
      rw [hid, Cohomology.singularCohomologyPullback_id])

/-- On the empty space, rational singular cohomology vanishes in all degrees. -/
private lemma rationalCohom_subsingleton_of_isEmpty {M : Type u} [TopologicalSpace M]
    [IsEmpty M] (k : ℕ) :
    Subsingleton (RationalSingularCohomology (TopCat.of M) k) := by
  have hsub : Subsingleton (((contSimplexFamily M).cochainComplex ℚ).H k) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk z = Submodule.Quotient.mk 0
    congr 1; apply Subtype.ext; funext σ
    let v0 : Convexity.StdSimplex ℝ (Fin (k + 1)) :=
      ⟨Finsupp.single 0 (1 : ℝ),
        fun i ↦ by
          change 0 ≤ Finsupp.single (0 : Fin (k + 1)) (1 : ℝ) i
          rw [Finsupp.single_apply]; split_ifs <;> norm_num,
        by simp⟩
    exact IsEmpty.elim ‹IsEmpty M›
      (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k)) σ.val v0)
  exact (contCohomEquivRationalSingular M k).symm.injective.subsingleton

/-- On the union of two disjoint open sets, rational singular cohomology splits into a direct product. -/
private def rationalCohomDisjointUnionEquiv {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (hEmpty : IsEmpty (U ⊓ V : Opens M)) (k : ℕ) :
    RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of U) k ×
        RationalSingularCohomology (TopCat.of V) k := by
  have : IsEmpty (U ⊓ V : Opens M) := hEmpty
  have hsub_k : Subsingleton (RationalSingularCohomology (TopCat.of (U ⊓ V : Opens M)) k) :=
    rationalCohom_subsingleton_of_isEmpty k
  refine LinearEquiv.ofBijective (mvRatI U V k) ⟨?_, ?_⟩
  · cases k with
    | zero => exact mvRatI_zero_injective hUV
    | succ k' =>
      have hsub_prev :
          Subsingleton (RationalSingularCohomology (TopCat.of (U ⊓ V : Opens M)) k') :=
        rationalCohom_subsingleton_of_isEmpty k'
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := (mvRat_exact_δi hUV k' x).mp hx
      rw [Subsingleton.elim z 0, map_zero]
  · intro y
    have hp0 : mvRatP U V k y = 0 := Subsingleton.elim _ _
    exact (mvRat_exact_ip hUV k y).mp hp0

/-- Under product with a contractible factor, `pr₁^* : H^k(M, ℚ) → H^k(M × W, ℚ)` is an isomorphism,
with inverse given by pullback along the constant slice `x ↦ (x, w₀)`. -/
def rationalCohomProdContractibleEquiv {M W : Type u}
    [TopologicalSpace M] [TopologicalSpace W] (w₀ : W)
    (H : C(unitInterval × W, W))
    (h0 : ∀ w, H (0, w) = w) (h1 : ∀ w, H (1, w) = w₀) (k : ℕ) :
    RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of (M × W)) k := by
  let pr₁ : TopCat.of (M × W) ⟶ TopCat.of M := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let s₀ : TopCat.of M ⟶ TopCat.of (M × W) :=
    TopCat.ofHom ⟨fun x ↦ (x, w₀), continuous_id.prodMk continuous_const⟩
  have hcomp₁ : s₀ ≫ pr₁ = 𝟙 (TopCat.of M) := by ext x; rfl
  let Htop : TopCat.Homotopy (𝟙 (TopCat.of (M × W))) (pr₁ ≫ s₀) :=
    { toFun := fun p ↦ (p.2.1, H (p.1, p.2.2))
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun p ↦ Prod.ext rfl (h0 p.2)
      map_one_left := fun p ↦ Prod.ext rfl (h1 p.2) }
  refine LinearEquiv.ofLinearMap
    (singularCohomologyPullback pr₁ k) (singularCohomologyPullback s₀ k) ?_ ?_
  · apply LinearMap.ext; intro α
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← Cohomology.singularCohomologyPullback_comp]
    have hEq := singular_homotopy_invariance_top Htop k
    rw [← hEq, Cohomology.singularCohomologyPullback_id]
  · apply LinearMap.ext; intro α
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← Cohomology.singularCohomologyPullback_comp,
      hcomp₁, Cohomology.singularCohomologyPullback_id]

/-- On the one-point space `PUnit`, `H^2(PUnit, ℚ) = 0`. -/
private lemma rationalCohom_punit_two_subsingleton :
    Subsingleton (RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 2) := by
  have hsub : Subsingleton (((contSimplexFamily PUnit.{u + 1}).cochainComplex ℚ).H 2) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk z = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let c0 : ((contSimplexFamily PUnit.{u + 1}).Simplex 2) :=
      ⟨(TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1}) (op (SimplexCategory.mk 2))).symm
        ⟨fun _ ↦ PUnit.unit, continuous_const⟩, trivial⟩
    refine ⟨fun _ ↦ z.val c0, ?_⟩
    funext σ
    have hσ : σ = c0 := by
      apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1})
        (op (SimplexCategory.mk 2))).injective
      ext t
    rw [hσ]
    change ∑ i : Fin 3, ((-1 : ℚ) ^ i.val) * z.val c0 = z.val c0
    rw [Fin.sum_univ_three]; norm_num
  exact (contCohomEquivRationalSingular PUnit.{u + 1} 2).symm.injective.subsingleton

end UniversalRationalMV

-- === SECTION 2: `M × ℙ¹(ℂ)` Dimension Formula and `B × ℙ¹` Leray–Hirsch Isomorphism ===

section ProjLineLerayHirsch

/-- Universe-`u` punctured complex plane `ℂ^\times`. -/
abbrev PuncturedPlaneU : Type u := { z : ULift.{u} ℂ // z.down ≠ 0 }

/-- Cohomology dimension formula for `M × PuncturedPlaneU` (`b_{n+1}(M × ℂ^\times) = b_{n+1}(M) + b_n(M)`
and `b_0(M × ℂ^\times) = b_0(M)`). -/
lemma prod_puncturedPlane_finrank {M : Type u} [TopologicalSpace M]
    (hfin : ∀ k, Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) k)) :
    (∀ k, Module.Finite ℚ (RationalSingularCohomology (TopCat.of (M × PuncturedPlaneU.{u})) k)) ∧
    Module.finrank ℚ (RationalSingularCohomology (TopCat.of (M × PuncturedPlaneU.{u})) 0) =
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) ∧
    ∀ n : ℕ,
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (M × PuncturedPlaneU.{u})) (n + 1)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) (n + 1)) +
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
  let P := PuncturedPlaneU.{u}
  let Vp_set : Set P := { z | ¬(z.val.down.re ≤ 0 ∧ z.val.down.im = 0) }
  let Vm_set : Set P := { z | ¬(0 ≤ z.val.down.re ∧ z.val.down.im = 0) }
  have hVp_open : IsOpen Vp_set := by
    have hcl : IsClosed { z : P | z.val.down.re ≤ 0 ∧ z.val.down.im = 0 } :=
      (isClosed_le (Complex.continuous_re.comp (continuous_uliftDown.comp continuous_subtypeVal))
        continuous_const).inter
        (isClosed_eq (Complex.continuous_im.comp (continuous_uliftDown.comp continuous_subtypeVal))
          continuous_const)
    exact hcl.isOpen_compl
  have hVm_open : IsOpen Vm_set := by
    have hcl : IsClosed { z : P | 0 ≤ z.val.down.re ∧ z.val.down.im = 0 } :=
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_uliftDown.comp continuous_subtypeVal))).inter
        (isClosed_eq (Complex.continuous_im.comp (continuous_uliftDown.comp continuous_subtypeVal))
          continuous_const)
    exact hcl.isOpen_compl
  let U : Opens (M × P) := ⟨Prod.snd ⁻¹' Vp_set, hVp_open.preimage continuous_snd⟩
  let V : Opens (M × P) := ⟨Prod.snd ⁻¹' Vm_set, hVm_open.preimage continuous_snd⟩
  have hUV : U ⊔ V = ⊤ := by
    apply Opens.ext; ext ⟨x, ⟨⟨z⟩, hz⟩⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    by_cases him : z.im = 0
    · by_cases hre : z.re ≤ 0
      · right; change ¬(0 ≤ z.re ∧ z.im = 0)
        rintro ⟨hge, _⟩; exact hz (Complex.ext (le_antisymm hre hge) him)
      · left; change ¬(z.re ≤ 0 ∧ z.im = 0); rintro ⟨hle, _⟩; exact hre hle
    · left; change ¬(z.re ≤ 0 ∧ z.im = 0); rintro ⟨_, h0⟩; exact him h0
  -- `U ≃ₜ M × Vp` and `Vp` is star-shaped around `1`:
  let eU_prod : (U : Type u) ≃ₜ M × Vp_set :=
    { toFun := fun p ↦ (p.val.1, ⟨p.val.2, p.prop⟩)
      invFun := fun q ↦ ⟨(q.1, q.2.val), q.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _ }
  let eV_prod : (V : Type u) ≃ₜ M × Vm_set :=
    { toFun := fun p ↦ (p.val.1, ⟨p.val.2, p.prop⟩)
      invFun := fun q ↦ ⟨(q.1, q.2.val), q.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _ }
  let oneP : Vp_set := ⟨⟨ULift.up (1 : ℂ), one_ne_zero⟩, by
    change ¬((1 : ℂ).re ≤ 0 ∧ (1 : ℂ).im = 0); simp⟩
  let negOneP : Vm_set := ⟨⟨ULift.up (-1 : ℂ), neg_ne_zero.mpr one_ne_zero⟩, by
    change ¬(0 ≤ (-1 : ℂ).re ∧ (-1 : ℂ).im = 0); simp⟩
  have hstar_p : ∀ (t : unitInterval) (z : Vp_set),
      let w : ℂ := ((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (1 : ℂ)
      w ≠ 0 ∧ ¬(w.re ≤ 0 ∧ w.im = 0) := fun t z ↦ by
    have ht0 : (0 : ℝ) ≤ t := t.prop.1
    have ht1 : (t : ℝ) ≤ 1 := t.prop.2
    have hre : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (1 : ℂ)).re =
        (1 - (t : ℝ)) * z.val.val.down.re + (t : ℝ) := by simp
    have him : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (1 : ℂ)).im =
        (1 - (t : ℝ)) * z.val.val.down.im := by simp
    have hnot : ¬((((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (1 : ℂ)).re ≤ 0 ∧
        (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (1 : ℂ)).im = 0) := by
      rintro ⟨hwre, hwim⟩
      rw [hre] at hwre; rw [him] at hwim
      rcases mul_eq_zero.mp hwim with h1t | hzim
      · rw [h1t, zero_mul, zero_add] at hwre; linarith
      · have hzre : 0 < z.val.val.down.re := by
          by_contra hle; exact z.prop ⟨not_lt.mp hle, hzim⟩
        rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
        · rw [← ht0'] at hwre; linarith
        · have hmul : 0 ≤ (1 - (t : ℝ)) * z.val.val.down.re :=
            mul_nonneg (by linarith) (le_of_lt hzre)
          linarith
    exact ⟨fun hw0 ↦ hnot ⟨by rw [hw0]; simp, by rw [hw0]; simp⟩, hnot⟩
  have hstar_m : ∀ (t : unitInterval) (z : Vm_set),
      let w : ℂ := ((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-1 : ℂ)
      w ≠ 0 ∧ ¬(0 ≤ w.re ∧ w.im = 0) := fun t z ↦ by
    have ht0 : (0 : ℝ) ≤ t := t.prop.1
    have ht1 : (t : ℝ) ≤ 1 := t.prop.2
    have hre : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-1 : ℂ)).re =
        (1 - (t : ℝ)) * z.val.val.down.re - (t : ℝ) := by simp; ring
    have him : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-1 : ℂ)).im =
        (1 - (t : ℝ)) * z.val.val.down.im := by simp
    have hnot : ¬(0 ≤ (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-1 : ℂ)).re ∧
        (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-1 : ℂ)).im = 0) := by
      rintro ⟨hwre, hwim⟩
      rw [hre] at hwre; rw [him] at hwim
      rcases mul_eq_zero.mp hwim with h1t | hzim
      · rw [h1t, zero_mul, zero_sub] at hwre; linarith
      · have hzre : z.val.val.down.re < 0 := by
          by_contra hge; exact z.prop ⟨not_lt.mp hge, hzim⟩
        rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
        · rw [← ht0'] at hwre; linarith
        · have hmul : (1 - (t : ℝ)) * z.val.val.down.re ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hzre)
          linarith
    exact ⟨fun hw0 ↦ hnot ⟨by rw [hw0]; simp, by rw [hw0]; simp⟩, hnot⟩
  let Hp : C(unitInterval × Vp_set, Vp_set) :=
    ⟨fun p ↦ ⟨⟨ULift.up (((1 - (p.1 : ℝ)) : ℝ) • p.2.val.val.down + (p.1 : ℝ) • (1 : ℂ)),
        (hstar_p p.1 p.2).1⟩, (hstar_p p.1 p.2).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_uliftUp.comp ?_) _) _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_uliftDown.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_snd)))).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)⟩
  let Hm : C(unitInterval × Vm_set, Vm_set) :=
    ⟨fun p ↦ ⟨⟨ULift.up (((1 - (p.1 : ℝ)) : ℝ) • p.2.val.val.down + (p.1 : ℝ) • (-1 : ℂ)),
        (hstar_m p.1 p.2).1⟩, (hstar_m p.1 p.2).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_uliftUp.comp ?_) _) _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_uliftDown.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_snd)))).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)⟩
  let eU_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of U) k :=
    (rationalCohomProdContractibleEquiv oneP Hp
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hp])
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hp, oneP]) k).trans
      (rationalCohomEquivOfHomeomorph eU_prod k)
  let eV_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of V) k :=
    (rationalCohomProdContractibleEquiv negOneP Hm
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hm])
      (fun w ↦ by
        apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hm, negOneP]) k).trans
      (rationalCohomEquivOfHomeomorph eV_prod k)
  -- `U ⊓ V = H_+ ⊔ H_-` (disjoint open upper/lower half-planes, each star-shaped around `±I`):
  let W := (U ⊓ V : Opens (M × P))
  let Wp : Opens W := ⟨{ q | 0 < q.val.2.val.down.im },
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_uliftDown.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))))⟩
  let Wm : Opens W := ⟨{ q | q.val.2.val.down.im < 0 },
    isOpen_lt (Complex.continuous_im.comp (continuous_uliftDown.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))) continuous_const⟩
  have hWcov : Wp ⊔ Wm = ⊤ := by
    apply Opens.ext; ext ⟨⟨x, ⟨⟨z⟩, hz⟩⟩, ⟨h1, h2⟩⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    have him : z.im ≠ 0 := by
      intro him0
      rcases le_or_gt z.re 0 with hle | hgt
      · exact h1 ⟨hle, him0⟩
      · exact h2 ⟨le_of_lt hgt, him0⟩
    exact (lt_or_gt_of_ne him).symm
  have hWempty : IsEmpty (Wp ⊓ Wm : Opens W) :=
    ⟨fun p ↦ lt_asymm (show 0 < p.val.val.2.val.down.im from p.prop.1)
      (show p.val.val.2.val.down.im < 0 from p.prop.2)⟩
  let Hp_set : Set P := { z | 0 < z.val.down.im }
  let Hm_set : Set P := { z | z.val.down.im < 0 }
  let eWp_prod : (Wp : Type u) ≃ₜ M × Hp_set :=
    { toFun := fun q ↦ (q.val.val.1, ⟨q.val.val.2, q.prop⟩)
      invFun := fun r ↦ ⟨⟨(r.1, r.2.val),
        ⟨fun h ↦ ne_of_gt r.2.prop h.2, fun h ↦ ne_of_gt r.2.prop h.2⟩⟩, r.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).prodMk
          ((continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
      continuous_invFun := ((continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).subtype_mk _ }
  let eWm_prod : (Wm : Type u) ≃ₜ M × Hm_set :=
    { toFun := fun q ↦ (q.val.val.1, ⟨q.val.val.2, q.prop⟩)
      invFun := fun r ↦ ⟨⟨(r.1, r.2.val),
        ⟨fun h ↦ ne_of_lt r.2.prop h.2, fun h ↦ ne_of_lt r.2.prop h.2⟩⟩, r.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).prodMk
          ((continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
      continuous_invFun := ((continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).subtype_mk _ }
  let iPos : Hp_set :=
    ⟨⟨ULift.up Complex.I, Complex.I_ne_zero⟩, by change 0 < Complex.I.im; simp⟩
  let iNeg : Hm_set :=
    ⟨⟨ULift.up (-Complex.I), neg_ne_zero.mpr Complex.I_ne_zero⟩,
      by change (-Complex.I).im < 0; simp⟩
  have hstar_hp : ∀ (t : unitInterval) (z : Hp_set),
      let w : ℂ := ((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • Complex.I
      w ≠ 0 ∧ 0 < w.im := fun t z ↦ by
    have ht0 : (0 : ℝ) ≤ t := t.prop.1
    have ht1 : (t : ℝ) ≤ 1 := t.prop.2
    have him : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • Complex.I).im =
        (1 - (t : ℝ)) * z.val.val.down.im + (t : ℝ) := by simp
    have hpos : 0 < (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • Complex.I).im := by
      rw [him]; have hzim : 0 < z.val.val.down.im := z.prop
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · rw [← ht0']; linarith
      · have hmul : 0 ≤ (1 - (t : ℝ)) * z.val.val.down.im :=
          mul_nonneg (by linarith) (le_of_lt hzim)
        linarith
    exact ⟨fun hw0 ↦ by rw [hw0] at hpos; simp at hpos, hpos⟩
  have hstar_hm : ∀ (t : unitInterval) (z : Hm_set),
      let w : ℂ := ((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-Complex.I)
      w ≠ 0 ∧ w.im < 0 := fun t z ↦ by
    have ht0 : (0 : ℝ) ≤ t := t.prop.1
    have ht1 : (t : ℝ) ≤ 1 := t.prop.2
    have him : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-Complex.I)).im =
        (1 - (t : ℝ)) * z.val.val.down.im - (t : ℝ) := by simp; ring
    have hneg : (((1 - (t : ℝ)) : ℝ) • z.val.val.down + (t : ℝ) • (-Complex.I)).im < 0 := by
      rw [him]; have hzim : z.val.val.down.im < 0 := z.prop
      rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
      · rw [← ht0']; linarith
      · have hmul : (1 - (t : ℝ)) * z.val.val.down.im ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hzim)
        linarith
    exact ⟨fun hw0 ↦ by rw [hw0] at hneg; simp at hneg, hneg⟩
  let Hhp : C(unitInterval × Hp_set, Hp_set) :=
    ⟨fun p ↦ ⟨⟨ULift.up (((1 - (p.1 : ℝ)) : ℝ) • p.2.val.val.down + (p.1 : ℝ) • Complex.I),
        (hstar_hp p.1 p.2).1⟩, (hstar_hp p.1 p.2).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_uliftUp.comp ?_) _) _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_uliftDown.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_snd)))).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)⟩
  let Hhm : C(unitInterval × Hm_set, Hm_set) :=
    ⟨fun p ↦ ⟨⟨ULift.up (((1 - (p.1 : ℝ)) : ℝ) • p.2.val.val.down + (p.1 : ℝ) • (-Complex.I)),
        (hstar_hm p.1 p.2).1⟩, (hstar_hm p.1 p.2).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_uliftUp.comp ?_) _) _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_uliftDown.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_snd)))).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)⟩
  let eWp_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of Wp) k :=
    (rationalCohomProdContractibleEquiv iPos Hhp
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hhp])
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hhp, iPos]) k).trans
      (rationalCohomEquivOfHomeomorph eWp_prod k)
  let eWm_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of Wm) k :=
    (rationalCohomProdContractibleEquiv iNeg Hhm
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hhm])
      (fun w ↦ by apply Subtype.ext; apply Subtype.ext; apply ULift.ext; simp [Hhm, iNeg]) k).trans
      (rationalCohomEquivOfHomeomorph eWm_prod k)
  let eW_M2 (k : ℕ) : RationalSingularCohomology (TopCat.of W) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of M) k × RationalSingularCohomology (TopCat.of M) k :=
    (rationalCohomDisjointUnionEquiv hWcov hWempty k).trans
      (LinearEquiv.prodCongr (eWp_M k).symm (eWm_M k).symm)
  -- Under `(eU_M, eV_M)` and `eW_M2`, `mvRatP` is `(a, b) ↦ (a - b, a - b)`!
  have hP_formula : ∀ (k : ℕ)
      (a b : RationalSingularCohomology (TopCat.of M) k),
      eW_M2 k (mvRatP U V k (eU_M k a, eV_M k b)) = (a - b, a - b) := by
    intro k a b
    have hpull_U_p : singularCohomologyPullback (opensValTop Wp) k
          (singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k (eU_M k a)) =
        eWp_M k a := by
      dsimp only [eU_M, eWp_M, LinearEquiv.trans_apply, rationalCohomEquivOfHomeomorph,
        rationalCohomProdContractibleEquiv, LinearEquiv.coe_ofLinearMap]
      rw [← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp]
      rfl
    have hpull_V_p : singularCohomologyPullback (opensValTop Wp) k
          (singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k (eV_M k b)) =
        eWp_M k b := by
      dsimp only [eV_M, eWp_M, LinearEquiv.trans_apply, rationalCohomEquivOfHomeomorph,
        rationalCohomProdContractibleEquiv, LinearEquiv.coe_ofLinearMap]
      rw [← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp]
      rfl
    have hpull_U_m : singularCohomologyPullback (opensValTop Wm) k
          (singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k (eU_M k a)) =
        eWm_M k a := by
      dsimp only [eU_M, eWm_M, LinearEquiv.trans_apply, rationalCohomEquivOfHomeomorph,
        rationalCohomProdContractibleEquiv, LinearEquiv.coe_ofLinearMap]
      rw [← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp]
      rfl
    have hpull_V_m : singularCohomologyPullback (opensValTop Wm) k
          (singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k (eV_M k b)) =
        eWm_M k b := by
      dsimp only [eV_M, eWm_M, LinearEquiv.trans_apply, rationalCohomEquivOfHomeomorph,
        rationalCohomProdContractibleEquiv, LinearEquiv.coe_ofLinearMap]
      rw [← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp,
        ← Cohomology.singularCohomologyPullback_comp]
      rfl
    refine Prod.ext ?_ ?_
    · change (eWp_M k).symm (singularCohomologyPullback (opensValTop Wp) k
        (singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k (eU_M k a) -
         singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k (eV_M k b))) = _
      rw [map_sub, hpull_U_p, hpull_V_p, ← map_sub, LinearEquiv.symm_apply_apply]
    · change (eWm_M k).symm (singularCohomologyPullback (opensValTop Wm) k
        (singularCohomologyPullback (opensInclTop (inf_le_left : U ⊓ V ≤ U)) k (eU_M k a) -
         singularCohomologyPullback (opensInclTop (inf_le_right : U ⊓ V ≤ V)) k (eV_M k b))) = _
      rw [map_sub, hpull_U_m, hpull_V_m, ← map_sub, LinearEquiv.symm_apply_apply]
  -- Exact finrank of `ker (mvRatP U V k)` and `range (mvRatP U V k)` = `b_k(M)`!
  have hP_dims : ∀ k,
      Module.finrank ℚ (LinearMap.ker (mvRatP U V k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) ∧
      Module.finrank ℚ (LinearMap.range (mvRatP U V k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) := by
    intro k
    have := hfin k
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U) k) :=
      Module.Finite.equiv (eU_M k)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of V) k) :=
      Module.Finite.equiv (eV_M k)
    let diag : RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ]
        LinearMap.ker (mvRatP U V k) :=
      { toFun := fun a ↦ ⟨(eU_M k a, eV_M k a), by
          rw [LinearMap.mem_ker]
          apply (eW_M2 k).injective
          rw [hP_formula k a a, sub_self, map_zero]; rfl⟩
        map_add' := fun a₁ a₂ ↦ by apply Subtype.ext; ext <;> simp
        map_smul' := fun c a ↦ by apply Subtype.ext; ext <;> simp }
    have hdiag_bij : Function.Bijective diag := by
      constructor
      · intro a₁ a₂ hEq
        exact (eU_M k).injective (congrArg (fun p ↦ p.val.1) hEq)
      · rintro ⟨⟨xU, xV⟩, hx⟩
        let a := (eU_M k).symm xU
        let b := (eV_M k).symm xV
        have hEq : eW_M2 k (mvRatP U V k (eU_M k a, eV_M k b)) = 0 := by
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            LinearMap.mem_ker.mp hx, map_zero]
        rw [hP_formula k a b] at hEq
        have hab : a = b := sub_eq_zero.mp (congrArg Prod.fst hEq)
        refine ⟨a, Subtype.ext (Prod.ext ?_ ?_)⟩
        · exact (eU_M k).apply_symm_apply xU
        · rw [hab]; exact (eV_M k).apply_symm_apply xV
    have hker_dim : Module.finrank ℚ (LinearMap.ker (mvRatP U V k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) :=
      (LinearEquiv.ofBijective diag hdiag_bij).finrank_eq.symm
    have hrk := LinearMap.finrank_range_add_finrank_ker (mvRatP U V k)
    have hprod_dim : Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of U) k ×
          RationalSingularCohomology (TopCat.of V) k) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) +
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) := by
      rw [Module.finrank_prod, ← (eU_M k).finrank_eq, ← (eV_M k).finrank_eq]
    rw [hprod_dim, hker_dim] at hrk
    exact ⟨hker_dim, by omega⟩
  have h0 : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (M × P)) 0) ∧
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (M × P)) 0) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) 0) := by
    have := hfin 0
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U) 0) :=
      Module.Finite.equiv (eU_M 0)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of V) 0) :=
      Module.Finite.equiv (eV_M 0)
    have hrange : LinearMap.range (mvRatI U V 0) = LinearMap.ker (mvRatP U V 0) := by
      ext y; exact (mvRat_exact_ip hUV 0 y).symm
    let e0 : RationalSingularCohomology (TopCat.of (M × P)) 0 ≃ₗ[ℚ]
        LinearMap.ker (mvRatP U V 0) :=
      (LinearEquiv.ofInjective (mvRatI U V 0) (mvRatI_zero_injective hUV)).trans
        (LinearEquiv.ofEq _ _ hrange)
    exact ⟨Module.Finite.equiv e0.symm, e0.finrank_eq.trans (hP_dims 0).1⟩
  have hsucc : ∀ n : ℕ,
      Module.Finite ℚ (RationalSingularCohomology (TopCat.of (M × P)) (n + 1)) ∧
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of (M × P)) (n + 1)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) (n + 1)) +
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
    intro n
    have := hfin n
    have := hfin (n + 1)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U) n) :=
      Module.Finite.equiv (eU_M n)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of V) n) :=
      Module.Finite.equiv (eV_M n)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of W) n) :=
      Module.Finite.equiv (eW_M2 n).symm
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U) (n + 1)) :=
      Module.Finite.equiv (eU_M (n + 1))
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of V) (n + 1)) :=
      Module.Finite.equiv (eV_M (n + 1))
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of W) (n + 1)) :=
      Module.Finite.equiv (eW_M2 (n + 1)).symm
    obtain ⟨hfin_m, hdim_m⟩ := finrank_middle_of_exact_five
      (mvRatP U V n) (mvRatDelta hUV n) (mvRatI U V (n + 1)) (mvRatP U V (n + 1))
      (mvRat_exact_pδ hUV n) (mvRat_exact_δi hUV n) (mvRat_exact_ip hUV (n + 1))
    have hW_dim : Module.finrank ℚ (RationalSingularCohomology (TopCat.of W) n) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) +
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
      rw [(eW_M2 n).finrank_eq, Module.finrank_prod]
    rw [hW_dim, (hP_dims n).2, (hP_dims (n + 1)).1] at hdim_m
    exact ⟨hfin_m, by omega⟩
  refine ⟨fun k ↦ ?_, h0.2, fun n ↦ (hsucc n).2⟩
  cases k with
  | zero => exact h0.1
  | succ n => exact (hsucc n).1

/-- 2-step Mayer–Vietoris `finrank` formula for `M × ℙ¹(ℂ)`:
`dim H^{n+2}(M × ℙ¹(ℂ), ℚ) = dim H^{n+2}(M, ℚ) + dim H^n(M, ℚ)`. -/
private lemma prod_projLine_top_finrank {M : Type u} [TopologicalSpace M]
    (hfin : ∀ k, Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) k))
    (n : ℕ) :
    Module.finrank ℚ (RationalSingularCohomology
        (TopCat.of (M × ComplexPoints (projSpaceToSpecC.{u} 1))) (n + 2)) =
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) (n + 2)) +
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
  let P1 := ComplexPoints (projSpaceToSpecC.{u} 1)
  let V0 : Set P1 := projChartSet.{u} 1 0
  let V1 : Set P1 := projChartSet.{u} 1 1
  let U0 : Opens (M × P1) := ⟨Prod.snd ⁻¹' V0, (isOpen_projChartSet 1 0).preimage continuous_snd⟩
  let U1 : Opens (M × P1) := ⟨Prod.snd ⁻¹' V1, (isOpen_projChartSet 1 1).preimage continuous_snd⟩
  have hcov : U0 ⊔ U1 = ⊤ := by
    apply Opens.ext; ext ⟨x, y⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := exists_chart_projComplexPoint y
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  -- `V0 ≃ₜ ULift ℂ` and `V1 ≃ₜ ULift ℂ` (both contractible!):
  let eFin1 : (Fin 1 → ℂ) ≃ₜ ULift.{u} ℂ :=
    { toFun := fun f ↦ ULift.up (f 0)
      invFun := fun z _ ↦ z.down
      left_inv := fun f ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_uliftUp.comp (continuous_apply 0)
      continuous_invFun := continuous_pi fun _ ↦ continuous_uliftDown }
  let eV0_C : V0 ≃ₜ ULift.{u} ℂ := (projChartHomeomorph.{u} 1 0).trans eFin1
  let eV1_C : V1 ≃ₜ ULift.{u} ℂ := (projChartHomeomorph.{u} 1 1).trans eFin1
  let eU0_C : (U0 : Type u) ≃ₜ M × ULift.{u} ℂ :=
    { toFun := fun p ↦ (p.val.1, eV0_C ⟨p.val.2, p.prop⟩)
      invFun := fun q ↦ ⟨(q.1, (eV0_C.symm q.2).val), (eV0_C.symm q.2).prop⟩
      left_inv := fun p ↦
        Subtype.ext (Prod.ext rfl (congrArg Subtype.val (eV0_C.symm_apply_apply ⟨p.val.2, p.prop⟩)))
      right_inv := fun q ↦ Prod.ext rfl (eV0_C.apply_symm_apply q.2)
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        (eV0_C.continuous.comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtypeVal.comp (eV0_C.symm.continuous.comp continuous_snd))).subtype_mk _ }
  let eU1_C : (U1 : Type u) ≃ₜ M × ULift.{u} ℂ :=
    { toFun := fun p ↦ (p.val.1, eV1_C ⟨p.val.2, p.prop⟩)
      invFun := fun q ↦ ⟨(q.1, (eV1_C.symm q.2).val), (eV1_C.symm q.2).prop⟩
      left_inv := fun p ↦
        Subtype.ext (Prod.ext rfl (congrArg Subtype.val (eV1_C.symm_apply_apply ⟨p.val.2, p.prop⟩)))
      right_inv := fun q ↦ Prod.ext rfl (eV1_C.apply_symm_apply q.2)
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        (eV1_C.continuous.comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtypeVal.comp (eV1_C.symm.continuous.comp continuous_snd))).subtype_mk _ }
  let HC : C(unitInterval × ULift.{u} ℂ, ULift.{u} ℂ) :=
    ⟨fun p ↦ ULift.up (((1 - (p.1 : ℝ)) : ℝ) • p.2.down),
      continuous_uliftUp.comp ((continuous_const.sub
        (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_uliftDown.comp continuous_snd))⟩
  let eU0_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of U0) k :=
    (rationalCohomProdContractibleEquiv (ULift.up (0 : ℂ)) HC
      (fun w ↦ by apply ULift.ext; simp [HC])
      (fun w ↦ by apply ULift.ext; simp [HC]) k).trans
      (rationalCohomEquivOfHomeomorph eU0_C k)
  let eU1_M (k : ℕ) : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of U1) k :=
    (rationalCohomProdContractibleEquiv (ULift.up (0 : ℂ)) HC
      (fun w ↦ by apply ULift.ext; simp [HC])
      (fun w ↦ by apply ULift.ext; simp [HC]) k).trans
      (rationalCohomEquivOfHomeomorph eU1_C k)
  -- `U0 ⊓ U1 ≃ₜ M × PuncturedPlaneU`:
  let W := (U0 ⊓ U1 : Opens (M × P1))
  have hmem_V1_iff : ∀ y : V0, y.val ∈ V1 ↔ (eV0_C y).down ≠ 0 := by
    intro y
    let w : Fin 1 → ℂ := projChartHomeomorph.{u} 1 0 y
    have hy_eq : y.val = (projSpaceOpenChart.{u} 1 0).symm w := by
      have h1 := congrArg Subtype.val ((projChartHomeomorph.{u} 1 0).symm_apply_apply y)
      exact h1.symm
    have hw0 : (eV0_C y).down = w 0 := rfl
    rw [hw0]
    constructor
    · intro hy1
      have hw_src : w ∈ ((projSpaceOpenChart.{u} 1 0).symm.trans
          (projSpaceOpenChart.{u} 1 1)).source :=
        ⟨trivial, by
          change (projSpaceOpenChart.{u} 1 0).symm w ∈ projChartSet.{u} 1 1
          rw [← hy_eq]; exact hy1⟩
      have htr := (projSpaceOpenChart_transition_eq (N := 1) 0 1 hw_src).1
      simpa using htr
    · intro hw_ne
      let w' : Fin 1 → ℂ := fun _ ↦ (w 0)⁻¹
      have hp'_mem : (projSpaceOpenChart.{u} 1 1).symm w' ∈ V1 :=
        (projSpaceOpenChart.{u} 1 1).map_target (Set.mem_univ w')
      have hp'_eq : y.val = (projSpaceOpenChart.{u} 1 1).symm w' := by
        rw [hy_eq, projSpaceOpenChart_symm_apply, projSpaceOpenChart_symm_apply]
        congr 1
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (w 0) hw_ne, ?_⟩
        ext i; fin_cases i
        · change w 0 * Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) (1 : ℂ) w'
            (Fin.succAbove 1 0) = 1
          rw [Fin.insertNth_apply_succAbove]
          exact mul_inv_cancel₀ hw_ne
        · simp [w']
      rw [hp'_eq]; exact hp'_mem
  let eW_P : (W : Type u) ≃ₜ M × PuncturedPlaneU.{u} :=
    { toFun := fun q ↦ (q.val.1, ⟨eV0_C ⟨q.val.2, q.prop.1⟩,
        (hmem_V1_iff ⟨q.val.2, q.prop.1⟩).mp q.prop.2⟩)
      invFun := fun r ↦ ⟨(r.1, (eV0_C.symm r.2.val).val),
        ⟨(eV0_C.symm r.2.val).prop, (hmem_V1_iff (eV0_C.symm r.2.val)).mpr (by
          rw [eV0_C.apply_symm_apply]; exact r.2.prop)⟩⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext rfl
        (congrArg Subtype.val (eV0_C.symm_apply_apply ⟨q.val.2, q.prop.1⟩)))
      right_inv := fun r ↦ Prod.ext rfl (Subtype.ext (eV0_C.apply_symm_apply r.2.val))
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
        ((eV0_C.continuous.comp
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk (continuous_subtypeVal.comp
        (eV0_C.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _ }
  obtain ⟨hP_fin, _, hP_succ⟩ := prod_puncturedPlane_finrank hfin
  -- Compute `ker` and `range` of `mvRatP U0 U1 k`:
  let pr₁W : TopCat.of W ⟶ TopCat.of M :=
    TopCat.ofHom ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtypeVal⟩
  let pt1 : P1 := (eV0_C.symm (ULift.up (1 : ℂ))).val
  have hpt1_W : ∀ x : M, (x, pt1) ∈ (U0 ⊓ U1 : Opens (M × P1)) := fun x ↦
    ⟨(eV0_C.symm (ULift.up (1 : ℂ))).prop, (hmem_V1_iff (eV0_C.symm (ULift.up (1 : ℂ)))).mpr (by
      rw [eV0_C.apply_symm_apply]; exact one_ne_zero)⟩
  let secW : TopCat.of M ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun x ↦ ⟨(x, pt1), hpt1_W x⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hpr₁W_inj : ∀ k, Function.Injective (singularCohomologyPullback pr₁W k) := by
    intro k a₁ a₂ hEq
    have h1 := congrArg (singularCohomologyPullback secW k) hEq
    rw [← Cohomology.singularCohomologyPullback_comp,
      ← Cohomology.singularCohomologyPullback_comp] at h1
    have hid : secW ≫ pr₁W = 𝟙 (TopCat.of M) := by ext x; rfl
    rwa [hid, Cohomology.singularCohomologyPullback_id,
      Cohomology.singularCohomologyPullback_id] at h1
  have hP_formula : ∀ (k : ℕ)
      (a b : RationalSingularCohomology (TopCat.of M) k),
      mvRatP U0 U1 k (eU0_M k a, eU1_M k b) = singularCohomologyPullback pr₁W k (a - b) := by
    intro k a b
    dsimp only [mvRatP, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, eU0_M, eU1_M, LinearEquiv.trans_apply, rationalCohomEquivOfHomeomorph,
      rationalCohomProdContractibleEquiv, LinearEquiv.coe_ofLinearMap]
    rw [← Cohomology.singularCohomologyPullback_comp,
      ← Cohomology.singularCohomologyPullback_comp,
      ← Cohomology.singularCohomologyPullback_comp,
      ← Cohomology.singularCohomologyPullback_comp, map_sub]
    rfl
  have hP_dims : ∀ k,
      Module.finrank ℚ (LinearMap.ker (mvRatP U0 U1 k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) ∧
      Module.finrank ℚ (LinearMap.range (mvRatP U0 U1 k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) := by
    intro k
    have := hfin k
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U0) k) :=
      Module.Finite.equiv (eU0_M k)
    have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U1) k) :=
      Module.Finite.equiv (eU1_M k)
    let diag : RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ]
        LinearMap.ker (mvRatP U0 U1 k) :=
      { toFun := fun a ↦ ⟨(eU0_M k a, eU1_M k a), by
          rw [LinearMap.mem_ker, hP_formula k a a, sub_self, map_zero]⟩
        map_add' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp
        map_smul' := fun _ _ ↦ by apply Subtype.ext; ext <;> simp }
    have hdiag_bij : Function.Bijective diag := by
      constructor
      · intro a₁ a₂ hEq; exact (eU0_M k).injective (congrArg (fun p ↦ p.val.1) hEq)
      · rintro ⟨⟨x0, x1⟩, hx⟩
        let a := (eU0_M k).symm x0
        let b := (eU1_M k).symm x1
        have hEq : mvRatP U0 U1 k (eU0_M k a, eU1_M k b) = 0 := by
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          exact LinearMap.mem_ker.mp hx
        rw [hP_formula k a b] at hEq
        have hab : a = b := sub_eq_zero.mp (hpr₁W_inj k (hEq.trans (map_zero _).symm))
        refine ⟨a, Subtype.ext (Prod.ext ((eU0_M k).apply_symm_apply x0) ?_)⟩
        rw [hab]; exact (eU1_M k).apply_symm_apply x1
    have hker_dim : Module.finrank ℚ (LinearMap.ker (mvRatP U0 U1 k)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) :=
      (LinearEquiv.ofBijective diag hdiag_bij).finrank_eq.symm
    have hrk := LinearMap.finrank_range_add_finrank_ker (mvRatP U0 U1 k)
    have hprod_dim : Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of U0) k ×
          RationalSingularCohomology (TopCat.of U1) k) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) +
          Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) k) := by
      rw [Module.finrank_prod, ← (eU0_M k).finrank_eq, ← (eU1_M k).finrank_eq]
    rw [hprod_dim, hker_dim] at hrk
    exact ⟨hker_dim, by omega⟩
  have := hfin (n + 1)
  have := hfin (n + 2)
  have := hP_fin (n + 1)
  have := hP_fin (n + 2)
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U0) (n + 1)) :=
    Module.Finite.equiv (eU0_M (n + 1))
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U1) (n + 1)) :=
    Module.Finite.equiv (eU1_M (n + 1))
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of W) (n + 1)) :=
    Module.Finite.equiv (rationalCohomEquivOfHomeomorph eW_P (n + 1))
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U0) (n + 2)) :=
    Module.Finite.equiv (eU0_M (n + 2))
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of U1) (n + 2)) :=
    Module.Finite.equiv (eU1_M (n + 2))
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of W) (n + 2)) :=
    Module.Finite.equiv (rationalCohomEquivOfHomeomorph eW_P (n + 2))
  have hfive := (finrank_middle_of_exact_five
    (mvRatP U0 U1 (n + 1)) (mvRatDelta hcov (n + 1)) (mvRatI U0 U1 (n + 2)) (mvRatP U0 U1 (n + 2))
    (mvRat_exact_pδ hcov (n + 1)) (mvRat_exact_δi hcov (n + 1)) (mvRat_exact_ip hcov (n + 2))).2
  have hW_dim : Module.finrank ℚ (RationalSingularCohomology (TopCat.of W) (n + 1)) =
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) (n + 1)) +
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
    rw [(rationalCohomEquivOfHomeomorph eW_P (n + 1)).symm.finrank_eq]
    exact hP_succ n
  rw [hW_dim, (hP_dims (n + 1)).2, (hP_dims (n + 2)).1] at hfive
  have hgoal : Module.finrank ℚ (RationalSingularCohomology (TopCat.of (M × P1)) (n + 2)) =
      Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) (n + 2)) +
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) n) := by
    rw [hfive]; omega
  exact hgoal

/-- Sabit `y₀ : ℙ¹(ℂ)` dilimi boyunca `i₀^*(pr₂^* τ) = 0` (`deg τ = 2`). -/
private lemma sliceRight_pullback_snd_two_eq_zero {B : Scheme.{u}} {d_B : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (y₀ : ComplexPoints (projSpaceToSpecC.{u} 1))
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2) :
    smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1)
        (toSpecX := toSpecB) (toSpecY := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
        (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀)
        (fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀) 2
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
          (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
          (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ) = 0 := by
  rw [← smoothProjective_pullback_comp (d₁ := d_B) (d₂ := d_B + 1) (d₃ := 1)
    (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀)
    (fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀)
    (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
    (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1))
    (by rw [Category.assoc, fiberProdSnd_comm, fiberProdSliceRight_comm]) 2 τ]
  let toPt : TopCat.of (ComplexPoints toSpecB) ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let fromPt : TopCat.of PUnit.{u + 1} ⟶ TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1)) :=
    TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩
  have hmap_eq : smoothProjective_pullbackTopMap (d₁ := d_B) (d₂ := 1)
      (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀ ≫
        fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
      (by rw [Category.assoc, fiberProdSnd_comm, fiberProdSliceRight_comm]) =
      toPt ≫ fromPt := by
    ext x
    change x.val ≫ (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀ ≫
        fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1)) = y₀.val
    rw [fiberProdSliceRight_snd, ← Category.assoc, x.property, Category.id_comp]
  change singularCohomologyPullback _ 2 τ = 0
  rw [hmap_eq, Cohomology.singularCohomologyPullback_comp]
  have := rationalCohom_punit_two_subsingleton.{u}
  rw [Subsingleton.elim (singularCohomologyPullback fromPt 2 τ) 0, map_zero]

/-- A canonical point `y₀ = [1 : 0]` on `ℙ¹(ℂ)`. -/
private noncomputable def projLineBasePoint : ComplexPoints (projSpaceToSpecC.{u} 1) :=
  (projComplexPointsEquiv.{u} 1).symm
    (Projectivization.mk ℂ (Pi.single (0 : Fin 2) 1) (fun h ↦ by
      have := congrFun h 0; simp at this))

/-- **UNCONDITIONAL `B × ℙ¹` LERAY–HIRSCH ISOMORPHISM (`prod_projLine_lerayHirsch_equiv`)**:
For every smooth projective `B^{d_B}`, every `n : ℕ` (`n + 2 ≤ 2 * (d_B + 1)`), and every
`τ ∈ H²(ℙ¹, ℚ)` with `Tr_{ℙ¹}(τ) = 1`:
$$\Phi_{n+2} : H^{n+2}(B, \mathbb{Q}) \times H^n(B, \mathbb{Q}) \xrightarrow{\;\sim\;}
  H^{n+2}(B \times \mathbb{P}^1, \mathbb{Q}),$$
$$(\beta_0, \beta_1) \longmapsto \mathrm{pr}_1^*\beta_0 +
  \mathrm{pr}_1^*\beta_1 \smile \mathrm{pr}_2^*\tau.$$ -/
theorem prod_projLine_lerayHirsch_equiv {B : Scheme.{u}} {d_B : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (n : ℕ)
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2)
    (hτ : smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) τ = 1) :
    let toSpecP := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
    let Φ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (n + 2) ×
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) n →ₗ[ℚ]
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) (n + 2) :=
      (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
        (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
        (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) (n + 2)).comp
          (LinearMap.fst ℚ _ _) +
      { toFun := fun p ↦
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
              (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
              (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) n p.2)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
              (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
              (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ)
        map_add' := fun p q ↦ by simp only [Prod.snd_add, map_add, LinearMap.add_apply]
        map_smul' := fun c p ↦ by simp only [Prod.smul_snd, map_smul, LinearMap.smul_apply]; rfl }
    Function.Bijective Φ := by
  intro toSpecP Φ
  have : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) n) :=
    smoothProjective_rationalSingularCohomology_finite (d := d_B) (toSpecC := toSpecB) n
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (n + 2)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d_B) (toSpecC := toSpecB) (n + 2)
  have : Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) (n + 2)) :=
    smoothProjective_rationalSingularCohomology_finite (d := d_B + 1) (toSpecC := toSpecP) (n + 2)
  -- Step 1: `Φ` is injective!
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨β₀, β₁⟩ hEq
    -- First pull back along horizontal slice `i₀` to recover `β₀ = 0`:
    let y₀ := projLineBasePoint.{u}
    let i₀ := fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀
    have hi₀ := fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀
    have hpull := congrArg (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (n + 2))
      hEq
    rw [map_zero] at hpull
    have hterm1 : smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (n + 2)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
          (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
          (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) (n + 2) β₀) = β₀ := by
      rw [← smoothProjective_pullback_comp (d₁ := d_B) (d₂ := d_B + 1) (d₃ := d_B)
        i₀ hi₀ (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
        (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1))
        (by rw [Category.assoc, fiberProdFst_comm, hi₀]) (n + 2) β₀]
      have hid := fiberProdSliceRight_fst toSpecB (projSpaceToSpecC.{u} 1) y₀
      have haux : ∀ (f : B ⟶ B) (hf : f ≫ toSpecB = toSpecB), f = 𝟙 B →
          smoothProjective_pullback (d₁ := d_B) (d₂ := d_B) f hf (n + 2) β₀ = β₀ := by
        rintro _ _ rfl; exact smoothProjective_pullback_id (n + 2) β₀
      exact haux _ _ hid
    have hterm2 : smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (n + 2)
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
            (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
            (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) n β₁)
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
            (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
            (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ)) = 0 := by
      rw [smoothProjective_pullback_cup (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ n 2,
        sliceRight_pullback_snd_two_eq_zero toSpecB y₀ τ, map_zero]
    have hβ₀ : β₀ = 0 := by
      dsimp only [Φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.coe_mk, AddHom.coe_mk] at hpull
      rw [map_add, hterm1, hterm2, add_zero] at hpull
      exact hpull
    -- Now `β₀ = 0`, so `pr₁^* β₁ ⌣ pr₂^* τ = 0`; push forward by `(pr₁)_*` if `n ≤ 2 * d_B`!
    have hβ₁ : β₁ = 0 := by
      by_cases hn : n ≤ 2 * d_B
      · have hcup0 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
              (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
              (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) n β₁)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
              (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
              (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ) = 0 := by
          simpa [Φ, hβ₀] using hEq
        have hpush := congrArg (smoothProjective_gysinPushforward (d₁ := d_B + 1) (d₂ := d_B)
          (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
          (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1))
          (by omega : n + 2 ≤ 2 * (d_B + 1)) hn (by omega)) hcup0
        rw [smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := d_B) (d₂ := 1)
          (toSpecX := toSpecB) (toSpecY := projSpaceToSpecC.{u} 1) hn β₁ τ,
          hτ, one_smul, map_zero] at hpush
        exact hpush
      · have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) n) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_B)
            (toSpecC := toSpecB) (by omega)
        exact Subsingleton.elim β₁ 0
    exact Prod.ext hβ₀ hβ₁
  -- Step 2: Equal finranks via `complexPointsFiberProdHomeo` + `prod_projLine_top_finrank`!
  have hfin_eq : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (n + 2) ×
        RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) n) =
      Module.finrank ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) (n + 2)) := by
    rw [Module.finrank_prod]
    let eHomeo := complexPointsFiberProdHomeo (d₁ := d_B) (d₂ := 1)
      (toSpecX := toSpecB) (toSpecY := projSpaceToSpecC.{u} 1)
    rw [← (rationalCohomEquivOfHomeomorph eHomeo (n + 2)).finrank_eq]
    exact (prod_projLine_top_finrank
      (fun k ↦ smoothProjective_rationalSingularCohomology_finite (d := d_B)
        (toSpecC := toSpecB) k) n).symm
  exact ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩

/-- **SECTION PUSHFORWARD IDENTITY (`sliceRight_gysinPushforward_one_eq_snd_tau`)**:
For every smooth projective `B^{d_B}`, every point `y₀ : ℙ¹(ℂ)`, and every `τ ∈ H²(ℙ¹, ℚ)` with
`Tr_{ℙ¹}(τ) = 1`, under the horizontal slice `i₀ : B ⟶ B × ℙ¹`, `(i₀)_*(1_B) = pr₂^* τ`! -/
theorem sliceRight_gysinPushforward_one_eq_snd_tau {B : Scheme.{u}} {d_B : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (y₀ : ComplexPoints (projSpaceToSpecC.{u} 1))
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2)
    (hτ : smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) τ = 1) :
    smoothProjective_gysinPushforward (d₁ := d_B) (d₂ := d_B + 1)
        (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀)
        (fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀)
        (Nat.zero_le (2 * d_B)) (by omega : 2 ≤ 2 * (d_B + 1)) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB))) =
      smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
        (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
        (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ := by
  let toSpecP := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
  let i₀ := fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀
  have hi₀ := fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀
  let pr₁ := fiberProdFst toSpecB (projSpaceToSpecC.{u} 1)
  have hpr₁ := fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)
  let pr₂ := fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1)
  have hpr₂ := fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)
  -- Use Poincaré duality on `B × ℙ¹` (`H^{2 d_B}(B × ℙ¹)` spanned by `Φ_{2 d_B}`!):
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d_B + 1) (toSpecC := toSpecP)
    (by omega : 2 ≤ 2 * (d_B + 1))
  apply LinearMap.ext; intro ω
  -- Write `ω' = cohomCast ... ω ∈ H^{2 d_B}(B × ℙ¹)`!
  have hLHS : smoothProjective_rationalPoincarePairing (d := d_B + 1) (toSpecC := toSpecP)
      (by omega : 2 ≤ 2 * (d_B + 1))
      (smoothProjective_gysinPushforward (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀
        (Nat.zero_le (2 * d_B)) (by omega) (by omega)
        (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB)))) ω =
      smoothProjective_canonicalTraceTop (d := d_B) (toSpecC := toSpecB)
        (cohomCast (by omega : 2 * (d_B + 1) - 2 = 2 * d_B)
          (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀
            (2 * (d_B + 1) - 2) ω)) := by
    rw [smoothProjective_gysinPushforward_pairing (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀
      (Nat.zero_le (2 * d_B)) (by omega : 2 ≤ 2 * (d_B + 1)) (by omega)]
    change smoothProjective_canonicalTraceTop (d := d_B) (toSpecC := toSpecB)
      (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * d_B)))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecB)) 0 (2 * d_B - 0)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB))) _)) = _
    have h1 := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecB)) (2 * d_B - 0)
      (cohomCast (by omega : 2 * (d_B + 1) - 2 = 2 * d_B - 0)
        (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (2 * (d_B + 1) - 2) ω))
    have h2 := congrArg (cohomCast (by omega : 2 * d_B - 0 = 2 * d_B)) h1
    rw [cohomCast_comp, cohomCast_comp] at h2
    exact congrArg (smoothProjective_canonicalTraceTop (d := d_B) (toSpecC := toSpecB)) h2
  rw [hLHS]
  by_cases hd0 : d_B = 0
  · subst hd0
    have : SmoothOfRelativeDimension 1 (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
      instSmoothOfRelativeDimension_fiberProd (d₁ := 0) (d₂ := 1)
    let α0 := smoothProjective_gysinPushforward (d₁ := 0) (d₂ := 1) i₀ hi₀
      (Nat.zero_le 0) (by omega : 2 ≤ 2 * 1) (by omega)
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB)))
    have hsurj2 := (prod_projLine_lerayHirsch_equiv (d_B := 0) toSpecB 0 τ hτ).2
    obtain ⟨⟨u, v⟩, huv⟩ := hsurj2 α0
    have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) 2) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := 0)
        (toSpecC := toSpecB) (by omega)
    have hu0 : u = 0 := Subsingleton.elim u 0
    have huv' : smoothProjective_pullback (d₁ := 1) (d₂ := 0) pr₁ hpr₁ 2 u +
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 0 2
          (smoothProjective_pullback (d₁ := 1) (d₂ := 0) pr₁ hpr₁ 0 v)
          (smoothProjective_pullback (d₁ := 1) (d₂ := 1) pr₂ hpr₂ 2 τ) = α0 := huv
    have hv1 : v = rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB)) := by
      have hpush := congrArg (smoothProjective_gysinPushforward (d₁ := 1) (d₂ := 0) pr₁ hpr₁
        (by omega : 2 ≤ 2 * 1) (by omega : 0 ≤ 2 * 0) (by omega)) huv'
      rw [hu0, map_zero, zero_add,
        smoothProjective_prodFst_gysinPushforward_cup_snd (d₁ := 0) (d₂ := 1)
          (toSpecX := toSpecB) (toSpecY := projSpaceToSpecC.{u} 1) (le_refl 0) v τ,
        hτ, one_smul] at hpush
      rw [hpush]
      dsimp only [α0]
      rw [← smoothProjective_gysinPushforward_comp (d₁ := 0) (d₂ := 1) (d₃ := 0)
        (k₁ := 0) (k₂ := 2) (k₃ := 0)
        i₀ hi₀ pr₁ hpr₁ (by rw [Category.assoc, hpr₁, hi₀])
        (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hid := fiberProdSliceRight_fst toSpecB (projSpaceToSpecC.{u} 1) y₀
      have haux : ∀ (f : B ⟶ B) (hf : f ≫ toSpecB = toSpecB), f = 𝟙 B →
          smoothProjective_gysinPushforward (d₁ := 0) (d₂ := 0) f hf (by omega) (by omega)
            rfl (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB))) =
          rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB)) := by
        rintro _ _ rfl; exact smoothProjective_gysinPushforward_id (by omega) _
      exact haux _ _ hid
    have hEq_d0 : α0 = smoothProjective_pullback (d₁ := 1) (d₂ := 1) pr₂ hpr₂ 2 τ := by
      rw [← huv', hu0, map_zero, zero_add, hv1]
      have h1pull : smoothProjective_pullback (d₁ := 1) (d₂ := 0) pr₁ hpr₁ 0
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB))) =
          rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecP)) :=
        singularCohomologyPullback_cupUnit _
      rw [h1pull]
      exact rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecP)) 2
        (smoothProjective_pullback (d₁ := 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
    -- Rewrite back via `hEq_d0`!
    rw [← hLHS]; exact congrArg (fun z ↦ smoothProjective_rationalPoincarePairing
      (d := 1) (toSpecC := toSpecP) (by omega : 2 ≤ 2 * 1) z ω) hEq_d0
  · -- For `d_B ≥ 1`, `2 * d_B = (2 * d_B - 2) + 2`, so `Φ_{2 d_B}` surjects onto `H^{2 d_B}`!
    let n := 2 * d_B - 2
    have hn2 : 2 * (d_B + 1) - 2 = n + 2 := by omega
    let ω' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) (n + 2) :=
      cohomCast hn2 ω
    obtain ⟨⟨β₀, β₁⟩, hω'⟩ := (prod_projLine_lerayHirsch_equiv (d_B := d_B) toSpecB n τ hτ).2 ω'
    -- Compute `i₀^* ω' = β₀`:
    have hi₀_ω' : smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (n + 2) ω' = β₀ := by
      rw [← hω']
      change smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (n + 2)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (n + 2) β₀ +
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) = β₀
      rw [map_add, ← smoothProjective_pullback_comp (d₁ := d_B) (d₂ := d_B + 1) (d₃ := d_B)
        i₀ hi₀ pr₁ hpr₁ (by rw [Category.assoc, hpr₁, hi₀]) (n + 2) β₀,
        smoothProjective_pullback_cup (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ n 2,
        sliceRight_pullback_snd_two_eq_zero toSpecB y₀ τ, map_zero, add_zero]
      have hid := fiberProdSliceRight_fst toSpecB (projSpaceToSpecC.{u} 1) y₀
      have haux : ∀ (f : B ⟶ B) (hf : f ≫ toSpecB = toSpecB), f = 𝟙 B →
          smoothProjective_pullback (d₁ := d_B) (d₂ := d_B) f hf (n + 2) β₀ = β₀ := by
        rintro _ _ rfl; exact smoothProjective_pullback_id (n + 2) β₀
      exact haux _ _ hid
    have hLHS_eq : cohomCast (by omega : 2 * (d_B + 1) - 2 = 2 * d_B)
        (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ (2 * (d_B + 1) - 2) ω) =
        cohomCast (by omega : n + 2 = 2 * d_B) β₀ := by
      have haux : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * d_B)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) a),
          cohomCast (hab.trans hb) (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1)
            i₀ hi₀ a u) =
          cohomCast hb (smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ b
            (cohomCast hab u)) := by rintro _ _ rfl _ _; rfl
      rw [haux hn2 (by omega : n + 2 = 2 * d_B) ω, hi₀_ω']
    rw [hLHS_eq]
    -- Compute RHS `⟨pr₂^* τ, ω⟩_{B × ℙ¹} = Tr_B(β₀) * Tr_{ℙ¹}(τ) = Tr_B(β₀)`!
    have hω_eq : ω = cohomCast hn2.symm
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (n + 2) β₀ +
          rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) := by
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.coe_mk, AddHom.coe_mk] at hω'
      rw [hω']; exact (cohomCast_comp hn2 hn2.symm ω).symm
    -- Expand `⟨pr₂^* τ, ω⟩ = ⟨pr₂^* τ, pr₁^* β₀⟩ + ⟨pr₂^* τ, pr₁^* β₁ ⌣ pr₂^* τ⟩`:
    have hRHS_split :
        smoothProjective_rationalPoincarePairing (d := d_B + 1) (toSpecC := toSpecP)
          (by omega : 2 ≤ 2 * (d_B + 1))
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ) ω =
        smoothProjective_canonicalTraceTop (d := d_B + 1) (toSpecC := toSpecP)
          (cohomCast (by omega : 2 + (n + 2) = 2 * (d_B + 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 2 (n + 2)
              (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
              (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (n + 2) β₀))) +
        smoothProjective_canonicalTraceTop (d := d_B + 1) (toSpecC := toSpecP)
          (cohomCast (by omega : 2 + (n + 2) = 2 * (d_B + 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 2 (n + 2)
              (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
                (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
                (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)))) := by
      rw [hω_eq, map_add, map_add]
      congr 1 <;>
      · change smoothProjective_canonicalTraceTop (d := d_B + 1) (toSpecC := toSpecP)
          (cohomCast _ (rationalSingularCupProduct _ 2 _ _ (cohomCast hn2.symm _))) = _
        have haux : ∀ {a b : ℕ} (hab : a = b) (hb : 2 + b = 2 * (d_B + 1))
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) 2)
            (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) a),
            cohomCast hb (rationalSingularCupProduct _ 2 b u (cohomCast hab v)) =
              cohomCast (by omega : 2 + a = 2 * (d_B + 1))
                (rationalSingularCupProduct _ 2 a u v) := by
          rintro _ _ rfl _ _ _; rfl
        rw [haux hn2.symm _ _ _]
    rw [hRHS_split]
    -- Second term vanishes since `τ ⌣ τ ∈ H^4(ℙ¹) = 0`!
    have hterm2_zero :
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 2 (n + 2)
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) n 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) = 0 := by
      -- Commute `pr₁^* β₁ ⌣ pr₂^* τ = pr₂^* τ ⌣ pr₁^* β₁` (since `2` is even), then reassociate!
      have hcomm := smoothProjective_cup_comm (d := d_B + 1) (toSpecC := toSpecP)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
      have heven : (-1 : ℚ) ^ (n * 2) = 1 := by
        rw [mul_comm, pow_mul]; norm_num
      rw [heven, one_smul] at hcomm
      rw [← hcomm]
      have hassoc := smoothProjective_cup_assoc (d := d_B + 1) (toSpecC := toSpecP)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ n β₁)
      have hτ2 : rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 2 2
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ) = 0 := by
        rw [← smoothProjective_pullback_cup (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 2 τ τ]
        have : Subsingleton
            (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 4) :=
          smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := 1)
            (toSpecC := projSpaceToSpecC.{u} 1) (by omega)
        rw [Subsingleton.elim (rationalSingularCupProduct _ 2 2 τ τ) 0, map_zero]
      rw [hτ2, map_zero, LinearMap.zero_apply] at hassoc
      have haux : ∀ {a : ℕ} (ha : 2 + n = a)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) 2)
          (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) (2 + n)),
          rationalSingularCupProduct _ 2 a u (cohomCast ha v) =
            cohomCast (by omega : 2 + (2 + n) = 2 + a)
              (rationalSingularCupProduct _ 2 (2 + n) u v) := by
        rintro _ rfl _ _; rfl
      rw [haux (by omega : 2 + n = n + 2), ← hassoc, map_zero, map_zero]
    rw [hterm2_zero, map_zero, map_zero, add_zero]
    -- First term equals `Tr_B(β₀) * Tr_{ℙ¹}(τ) = Tr_B(β₀)` via Fubini!
    let β₀' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (2 * d_B) :=
      cohomCast (by omega : n + 2 = 2 * d_B) β₀
    have hcomm2 := smoothProjective_cup_comm (d := d_B + 1) (toSpecC := toSpecP)
      (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
      (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (n + 2) β₀)
    have heven2 : (-1 : ℚ) ^ (2 * (n + 2)) = 1 := by rw [pow_mul]; norm_num
    rw [heven2, one_smul] at hcomm2
    have hcast_eq : cohomCast (by omega : 2 + (n + 2) = 2 * (d_B + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) 2 (n + 2)
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
          (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (n + 2) β₀)) =
        cohomCast (by omega : 2 * d_B + 2 = 2 * (d_B + 1))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) (2 * d_B) 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ (2 * d_B) β₀')
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) := by
      rw [← hcomm2, cohomCast_comp]
      have haux : ∀ {a b : ℕ} (hab : a = b) (ha : a + 2 = 2 * (d_B + 1))
          (hb : b + 2 = 2 * (d_B + 1))
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) a),
          cohomCast ha (rationalSingularCupProduct _ a 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ a u)
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) =
          cohomCast hb (rationalSingularCupProduct _ b 2
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ b (cohomCast hab u))
            (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)) := by
        rintro _ _ rfl _ _ _; rfl
      exact haux (by omega : n + 2 = 2 * d_B) (by omega) (by omega) β₀
    rw [hcast_eq, smoothProjective_traceTop_prod_cup (d₁ := d_B) (d₂ := 1)
      (toSpecX := toSpecB) (toSpecY := projSpaceToSpecC.{u} 1) β₀' τ, hτ, mul_one]

/-- Yatay dilim Gysin itmesi formülü: `(i₀)_*(β₁) = pr₁^* β₁ ⌣ pr₂^* τ`! -/
private lemma sliceRight_gysinPushforward_eq_cup_snd_tau {B : Scheme.{u}} {d_B k : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d_B toSpecB]
    [IsProjectiveOverSpecC toSpecB] (y₀ : ComplexPoints (projSpaceToSpecC.{u} 1))
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} 1))) 2)
    (hτ : smoothProjective_canonicalTraceTop (d := 1) (toSpecC := projSpaceToSpecC.{u} 1) τ = 1)
    (hk : k ≤ 2 * d_B)
    (β₁ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) k) :
    let toSpecP := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
    smoothProjective_gysinPushforward (d₁ := d_B) (d₂ := d_B + 1)
        (fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀)
        (fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀)
        hk (by omega : k + 2 ≤ 2 * (d_B + 1)) (by omega) β₁ =
      rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) k 2
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B)
          (fiberProdFst toSpecB (projSpaceToSpecC.{u} 1))
          (fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)) k β₁)
        (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1)
          (fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1))
          (fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)) 2 τ) := by
  intro toSpecP
  let i₀ := fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀
  have hi₀ := fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀
  let pr₁ := fiberProdFst toSpecB (projSpaceToSpecC.{u} 1)
  have hpr₁ := fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)
  let pr₂ := fiberProdSnd toSpecB (projSpaceToSpecC.{u} 1)
  have hpr₂ := fiberProdSnd_comm toSpecB (projSpaceToSpecC.{u} 1)
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d_B) (d₂ := d_B + 1)
    (k₁ := 0) (k₂ := 2) (m := k) i₀ hi₀ (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecB)))
    (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ k β₁)
  rw [sliceRight_gysinPushforward_one_eq_snd_tau toSpecB y₀ τ hτ] at hproj
  have hi₀_pr₁ : smoothProjective_pullback (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀ k
      (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ k β₁) = β₁ := by
    rw [← smoothProjective_pullback_comp (d₁ := d_B) (d₂ := d_B + 1) (d₃ := d_B)
      i₀ hi₀ pr₁ hpr₁ (by rw [Category.assoc, hpr₁, hi₀]) k β₁]
    have hid := fiberProdSliceRight_fst toSpecB (projSpaceToSpecC.{u} 1) y₀
    have haux : ∀ (f : B ⟶ B) (hf : f ≫ toSpecB = toSpecB), f = 𝟙 B →
        smoothProjective_pullback (d₁ := d_B) (d₂ := d_B) f hf k β₁ = β₁ := by
      rintro _ _ rfl; exact smoothProjective_pullback_id k β₁
    exact haux _ _ hid
  rw [hi₀_pr₁] at hproj
  have hcomm := smoothProjective_cup_comm (d := d_B + 1) (toSpecC := toSpecP)
    (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := d_B) pr₁ hpr₁ k β₁)
    (smoothProjective_pullback (d₁ := d_B + 1) (d₂ := 1) pr₂ hpr₂ 2 τ)
  have heven : (-1 : ℚ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  rw [heven, one_smul] at hcomm
  have h1 := congrArg (cohomCast (by omega : 2 + k = k + 2)) hproj
  rw [hcomm] at h1
  have hcast_push : ∀ {a b : ℕ} (ha : a = k) (hb : b = k + 2)
      (h1a : a ≤ 2 * d_B) (h2b : b ≤ 2 * (d_B + 1)) (hd : 2 * d_B - a = 2 * (d_B + 1) - b)
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) a),
      cohomCast hb (smoothProjective_gysinPushforward (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀
          h1a h2b hd u) =
        smoothProjective_gysinPushforward (d₁ := d_B) (d₂ := d_B + 1) i₀ hi₀
          hk (by omega) (by omega) (cohomCast ha u) := by
    rintro _ _ rfl rfl _ _ _ _; rfl
  rw [hcast_push (Nat.zero_add k) (by omega : 2 + k = k + 2),
    rationalSingularCupProduct_one_left] at h1
  exact h1

/-- **HORIZONTAL GYSIN COMMUTATION (`prod_projLine_pullback_gysinPushforward_eq`)**:
For every morphism `f : D^{d_D} ⟶ B^{d_B}` (`d_D + 1 = d_B`) and every `u ∈ H^{2p-2}(D, ℚ)`
(`p ≤ d_B`, `1 ≤ p`):
$$\mathrm{pr}_1^*(f_* u) = (f \times \mathrm{id}_{\mathbb{P}^1})_*(\mathrm{pr}_{1,D}^* u)
  \in H^{2p}(B \times \mathbb{P}^1, \mathbb{Q}).$$ -/
private lemma prod_projLine_pullback_gysinPushforward_eq {D B : Scheme.{u}} {d_D p : ℕ}
    {toSpecD : D ⟶ SpecComplex.{u}} {toSpecB : B ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_D toSpecD] [SmoothOfRelativeDimension (d_D + 1) toSpecB]
    [IsProjectiveOverSpecC toSpecD] [IsProjectiveOverSpecC toSpecB]
    (f : D ⟶ B) (hf : f ≫ toSpecB = toSpecD)
    (hp1 : 1 ≤ p) (hpd : p ≤ d_D + 1)
    (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD)) (2 * (p - 1))) :
    let toSpecP1 := projSpaceToSpecC.{u} 1
    let fP : fiberProdSpecComplex toSpecD toSpecP1 ⟶ fiberProdSpecComplex toSpecB toSpecP1 :=
      fiberProdMap f (𝟙 (ProjSpaceComplex.{u} 1)) hf (Category.id_comp toSpecP1)
    smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
        (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p)
        (smoothProjective_gysinPushforward (d₁ := d_D) (d₂ := d_D + 1) f hf
          (by omega : 2 * (p - 1) ≤ 2 * d_D) (by omega : 2 * p ≤ 2 * (d_D + 1)) (by omega) u) =
      smoothProjective_gysinPushforward (d₁ := d_D + 1) (d₂ := d_D + 1 + 1)
        fP (fiberProdMap_comm f (𝟙 _) hf (Category.id_comp toSpecP1))
        (by omega : 2 * (p - 1) ≤ 2 * (d_D + 1)) (by omega : 2 * p ≤ 2 * (d_D + 1 + 1)) (by omega)
        (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1)
          (2 * (p - 1)) u) := by
  intro toSpecP1 fP
  let toSpecDP := fiberProdToSpecC toSpecD toSpecP1
  let toSpecBP := fiberProdToSpecC toSpecB toSpecP1
  have hfP : fP ≫ toSpecBP = toSpecDP := fiberProdMap_comm f (𝟙 _) hf (Category.id_comp toSpecP1)
  obtain ⟨τ, _, hτ⟩ := projSpace_exists_unitTrace_algebraicPointClass.{u} 1
  -- Verify via Poincaré pairing against `ω ∈ H^{2(d_D+2) - 2p}(B × ℙ¹)` spanned by `Φ`!
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d_D + 1 + 1)
    (toSpecC := toSpecBP) (by omega : 2 * p ≤ 2 * (d_D + 1 + 1))
  apply LinearMap.ext; intro ω
  let m := 2 * (d_D + 1) - 2 * p
  have hm2 : 2 * (d_D + 1 + 1) - 2 * p = m + 2 := by omega
  let ω' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) (m + 2) :=
    cohomCast hm2 ω
  obtain ⟨⟨β₀, β₁⟩, hω'⟩ := (prod_projLine_lerayHirsch_equiv (d_B := d_D + 1) toSpecB m τ hτ).2 ω'
  have hω_eq : ω = cohomCast hm2.symm
      (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (m + 2) β₀ +
        rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecBP)) m 2
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
            (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) m β₁)
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
            (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ)) := by
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.coe_mk, AddHom.coe_mk] at hω'
    rw [hω']; exact (cohomCast_comp hm2 hm2.symm ω).symm
  -- Helper: `fP ≫ pr₁B = pr₁D ≫ f` and `fP ≫ pr₂B = pr₂D`!
  have hfP_fst : fP ≫ fiberProdFst toSpecB toSpecP1 = fiberProdFst toSpecD toSpecP1 ≫ f := by
    dsimp only [fP, fiberProdMap, fiberProdFst]; exact Limits.pullback.lift_fst _ _ _
  have hfP_snd : fP ≫ fiberProdSnd toSpecB toSpecP1 = fiberProdSnd toSpecD toSpecP1 := by
    dsimp only [fP, fiberProdMap, fiberProdSnd]; simp
  have hpull_fP_fst : ∀ (k : ℕ)
      (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) k),
      smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP k
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
            (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) k γ) =
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) k
          (smoothProjective_pullback (d₁ := d_D) (d₂ := d_D + 1) f hf k γ) := by
    intro k γ
    rw [← smoothProjective_pullback_comp (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) (d₃ := d_D + 1)
      fP hfP (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1)
      (by rw [Category.assoc, fiberProdFst_comm, hfP]) k γ,
      ← smoothProjective_pullback_comp (d₁ := d_D + 1) (d₂ := d_D) (d₃ := d_D + 1)
      (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) f hf
      (by rw [Category.assoc, hf, fiberProdFst_comm]) k γ]
    have haux : ∀ (g₁ g₂ : fiberProdSpecComplex toSpecD toSpecP1 ⟶ B)
        (hg₁ : g₁ ≫ toSpecB = toSpecDP) (hg₂ : g₂ ≫ toSpecB = toSpecDP), g₁ = g₂ →
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1) g₁ hg₁ k γ =
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1) g₂ hg₂ k γ := by
      rintro _ _ _ _ rfl; rfl
    exact haux _ _ _ _ hfP_fst
  have hpull_fP_snd :
      smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP 2
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
            (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ) =
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1)
          (fiberProdSnd toSpecD toSpecP1) (fiberProdSnd_comm toSpecD toSpecP1) 2 τ := by
    rw [← smoothProjective_pullback_comp (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) (d₃ := 1)
      fP hfP (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1)
      (by rw [Category.assoc, fiberProdSnd_comm, hfP]) 2 τ]
    have haux : ∀ (g₁ g₂ : fiberProdSpecComplex toSpecD toSpecP1 ⟶ ProjSpaceComplex.{u} 1)
        (hg₁ : g₁ ≫ toSpecP1 = toSpecDP) (hg₂ : g₂ ≫ toSpecP1 = toSpecDP), g₁ = g₂ →
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1) g₁ hg₁ 2 τ =
        smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1) g₂ hg₂ 2 τ := by
      rintro _ _ _ _ rfl; rfl
    exact haux _ _ _ _ hfP_snd
  -- Split both LHS and RHS linearly on `ω = pr₁^* β₀ + pr₁^* β₁ ⌣ pr₂^* τ`:
  rw [hω_eq, map_add, map_add, map_add]
  congr 1
  · -- Against `pr₁^* β₀`: BOTH sides vanish since `2 * p + (m + 2) > 2 * (d_D + 1)` on `B`
    -- (and `2 * (p - 1) + (m + 2) = 2 * d_D + 2 > 2 * d_D` on `D`)!
    have hL0 : smoothProjective_rationalPoincarePairing (d := d_D + 1 + 1) (toSpecC := toSpecBP)
        (by omega : 2 * p ≤ 2 * (d_D + 1 + 1))
        (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p)
          (smoothProjective_gysinPushforward (d₁ := d_D) (d₂ := d_D + 1) f hf
            (by omega) (by omega) (by omega) u))
        (cohomCast hm2.symm
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
            (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (m + 2) β₀)) =
        0 := by
      change smoothProjective_canonicalTraceTop (d := d_D + 1 + 1) (toSpecC := toSpecBP)
        (cohomCast _ (rationalSingularCupProduct _ (2 * p) _ _ (cohomCast hm2.symm _))) = 0
      have haux : ∀ {a b : ℕ} (hab : a = b) (hb : 2 * p + b = 2 * (d_D + 1 + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) (2 * p))
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) a),
          cohomCast hb (rationalSingularCupProduct _ (2 * p) b x (cohomCast hab y)) =
            cohomCast (by omega : 2 * p + a = 2 * (d_D + 1 + 1))
              (rationalSingularCupProduct _ (2 * p) a x y) := by rintro _ _ rfl _ _ _; rfl
      rw [haux hm2.symm _ _ _, ← smoothProjective_pullback_cup (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
        (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p) (m + 2)]
      have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB))
          (2 * p + (m + 2))) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_D + 1)
          (toSpecC := toSpecB) (by omega)
      rw [Subsingleton.elim (rationalSingularCupProduct _ (2 * p) (m + 2) _ β₀) 0,
        map_zero, map_zero, map_zero]
    have hR0 : smoothProjective_rationalPoincarePairing (d := d_D + 1 + 1) (toSpecC := toSpecBP)
        (by omega : 2 * p ≤ 2 * (d_D + 1 + 1))
        (smoothProjective_gysinPushforward (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
          (by omega) (by omega) (by omega)
          (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
            (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (2 * (p - 1)) u))
        (cohomCast hm2.symm
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
            (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (m + 2) β₀)) =
        0 := by
      rw [smoothProjective_gysinPushforward_pairing (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
        (by omega) (by omega) (by omega)]
      have hcast_pb : cohomCast (by omega : 2 * (d_D + 1 + 1) - 2 * p = 2 * (d_D + 1) - 2 * (p - 1))
          (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
            (2 * (d_D + 1 + 1) - 2 * p)
            (cohomCast hm2.symm
              (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
                (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (m + 2) β₀))) =
          cohomCast (by omega : m + 2 = 2 * (d_D + 1) - 2 * (p - 1))
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
              (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (m + 2)
              (smoothProjective_pullback (d₁ := d_D) (d₂ := d_D + 1) f hf (m + 2) β₀)) := by
        have haux : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * (d_D + 1) - 2 * (p - 1))
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) a),
            cohomCast hb (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP b
              (cohomCast hab x)) =
            cohomCast (hab.trans hb) (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1)
              fP hfP a x) := by rintro _ _ rfl _ _; rfl
        rw [haux hm2.symm _ _, hpull_fP_fst (m + 2) β₀]
      rw [hcast_pb]
      change smoothProjective_canonicalTraceTop (d := d_D + 1) (toSpecC := toSpecDP)
        (cohomCast _ (rationalSingularCupProduct _ (2 * (p - 1)) _ _ (cohomCast _ _))) = 0
      have haux : ∀ {a b : ℕ} (hab : a = b) (hb : 2 * (p - 1) + b = 2 * (d_D + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecDP)) (2 * (p - 1)))
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecDP)) a),
          cohomCast hb (rationalSingularCupProduct _ (2 * (p - 1)) b x (cohomCast hab y)) =
            cohomCast (by omega : 2 * (p - 1) + a = 2 * (d_D + 1))
              (rationalSingularCupProduct _ (2 * (p - 1)) a x y) := by rintro _ _ rfl _ _ _; rfl
      rw [haux (by omega : m + 2 = 2 * (d_D + 1) - 2 * (p - 1)) _ _ _,
        ← smoothProjective_pullback_cup (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1)
          (2 * (p - 1)) (m + 2)]
      have : Subsingleton (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD))
          (2 * (p - 1) + (m + 2))) :=
        smoothProjective_rationalSingularCohomology_subsingleton_of_gt (d := d_D)
          (toSpecC := toSpecD) (by omega)
      rw [Subsingleton.elim (rationalSingularCupProduct _ (2 * (p - 1)) (m + 2) u _) 0,
        map_zero, map_zero, map_zero]
    rw [hL0, hR0]
  · -- Against `pr₁^* β₁ ⌣ pr₂^* τ`: BOTH sides equal `⟨f_* u, β₁⟩_B = ⟨u, f^* β₁⟩_D` via Fubini!
    have hL_fub :
        smoothProjective_rationalPoincarePairing (d := d_D + 1 + 1) (toSpecC := toSpecBP)
          (by omega : 2 * p ≤ 2 * (d_D + 1 + 1))
          (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
            (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p)
            (smoothProjective_gysinPushforward (d₁ := d_D) (d₂ := d_D + 1) f hf
              (by omega) (by omega) (by omega) u))
          (cohomCast hm2.symm
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecBP)) m 2
              (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
                (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) m β₁)
              (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
                (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ))) =
        smoothProjective_rationalPoincarePairing (d := d_D + 1) (toSpecC := toSpecB)
          (by omega : 2 * p ≤ 2 * (d_D + 1))
          (smoothProjective_gysinPushforward (d₁ := d_D) (d₂ := d_D + 1) f hf
            (by omega) (by omega) (by omega) u) β₁ := by
      change smoothProjective_canonicalTraceTop (d := d_D + 1 + 1) (toSpecC := toSpecBP)
        (cohomCast _ (rationalSingularCupProduct _ (2 * p) _ _ (cohomCast hm2.symm _))) = _
      have haux : ∀ {a b : ℕ} (hab : a = b) (hb : 2 * p + b = 2 * (d_D + 1 + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) (2 * p))
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) a),
          cohomCast hb (rationalSingularCupProduct _ (2 * p) b x (cohomCast hab y)) =
            cohomCast (by omega : 2 * p + a = 2 * (d_D + 1 + 1))
              (rationalSingularCupProduct _ (2 * p) a x y) := by rintro _ _ rfl _ _ _; rfl
      rw [haux hm2.symm _ _ _]
      have hassoc := smoothProjective_cup_assoc (d := d_D + 1 + 1) (toSpecC := toSpecBP)
        (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p)
          (smoothProjective_gysinPushforward (d₁ := d_D) (d₂ := d_D + 1) f hf
            (by omega) (by omega) (by omega) u))
        (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) m β₁)
        (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
          (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ)
      rw [← hassoc, cohomCast_comp,
        ← smoothProjective_pullback_cup (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * p) m]
      have hcast_pb : ∀ {a b : ℕ} (hab : a = b) (ha : a + 2 = 2 * (d_D + 1 + 1))
          (hb : b + 2 = 2 * (d_D + 1 + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) a),
          cohomCast ha (rationalSingularCupProduct _ a 2
            (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
              (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) a x)
            (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
              (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ)) =
          cohomCast hb (rationalSingularCupProduct _ b 2
            (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
              (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) b
              (cohomCast hab x))
            (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
              (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ)) := by
        rintro _ _ rfl _ _ _; rfl
      rw [hcast_pb (by omega : 2 * p + m = 2 * (d_D + 1)) (by omega) (by omega),
        smoothProjective_traceTop_prod_cup (d₁ := d_D + 1) (d₂ := 1)
          (toSpecX := toSpecB) (toSpecY := toSpecP1) _ τ, hτ, mul_one]
      rfl
    have hR_fub :
        smoothProjective_rationalPoincarePairing (d := d_D + 1 + 1) (toSpecC := toSpecBP)
          (by omega : 2 * p ≤ 2 * (d_D + 1 + 1))
          (smoothProjective_gysinPushforward (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
            (by omega) (by omega) (by omega)
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
              (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (2 * (p - 1)) u))
          (cohomCast hm2.symm
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecBP)) m 2
              (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
                (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) m β₁)
              (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
                (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ))) =
        smoothProjective_rationalPoincarePairing (d := d_D) (toSpecC := toSpecD)
          (by omega : 2 * (p - 1) ≤ 2 * d_D) u
          (cohomCast (by omega : m = 2 * d_D - 2 * (p - 1))
            (smoothProjective_pullback (d₁ := d_D) (d₂ := d_D + 1) f hf m β₁)) := by
      rw [smoothProjective_gysinPushforward_pairing (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
        (by omega) (by omega) (by omega)]
      have hcast_pb : cohomCast (by omega : 2 * (d_D + 1 + 1) - 2 * p = 2 * (d_D + 1) - 2 * (p - 1))
          (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP
            (2 * (d_D + 1 + 1) - 2 * p)
            (cohomCast hm2.symm
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecBP)) m 2
                (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := d_D + 1)
                  (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) m β₁)
                (smoothProjective_pullback (d₁ := d_D + 1 + 1) (d₂ := 1)
                  (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ)))) =
          cohomCast (by omega : m + 2 = 2 * (d_D + 1) - 2 * (p - 1))
            (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecDP)) m 2
              (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
                (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) m
                (smoothProjective_pullback (d₁ := d_D) (d₂ := d_D + 1) f hf m β₁))
              (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1)
                (fiberProdSnd toSpecD toSpecP1) (fiberProdSnd_comm toSpecD toSpecP1) 2 τ)) := by
        have haux : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * (d_D + 1) - 2 * (p - 1))
            (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecBP)) a),
            cohomCast hb (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP b
              (cohomCast hab x)) =
            cohomCast (hab.trans hb) (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D + 1 + 1)
              fP hfP a x) := by rintro _ _ rfl _ _; rfl
        rw [haux hm2.symm _ _,
          smoothProjective_pullback_cup (d₁ := d_D + 1) (d₂ := d_D + 1 + 1) fP hfP m 2,
          hpull_fP_fst m β₁, hpull_fP_snd]
      rw [hcast_pb]
      change smoothProjective_canonicalTraceTop (d := d_D + 1) (toSpecC := toSpecDP)
        (cohomCast _ (rationalSingularCupProduct _ (2 * (p - 1)) _ _ (cohomCast _ _))) = _
      have haux : ∀ {a b : ℕ} (hab : a = b) (hb : 2 * (p - 1) + b = 2 * (d_D + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecDP)) (2 * (p - 1)))
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecDP)) a),
          cohomCast hb (rationalSingularCupProduct _ (2 * (p - 1)) b x (cohomCast hab y)) =
            cohomCast (by omega : 2 * (p - 1) + a = 2 * (d_D + 1))
              (rationalSingularCupProduct _ (2 * (p - 1)) a x y) := by rintro _ _ rfl _ _ _; rfl
      rw [haux (by omega : m + 2 = 2 * (d_D + 1) - 2 * (p - 1)) _ _ _]
      have hassoc := smoothProjective_cup_assoc (d := d_D + 1) (toSpecC := toSpecDP)
        (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (2 * (p - 1)) u)
        (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) m
          (smoothProjective_pullback (d₁ := d_D) (d₂ := d_D + 1) f hf m β₁))
        (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1)
          (fiberProdSnd toSpecD toSpecP1) (fiberProdSnd_comm toSpecD toSpecP1) 2 τ)
      rw [← hassoc, cohomCast_comp,
        ← smoothProjective_pullback_cup (d₁ := d_D + 1) (d₂ := d_D)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (2 * (p - 1)) m]
      have hcast_pb2 : ∀ {a b : ℕ} (hab : a = b) (ha : a + 2 = 2 * (d_D + 1))
          (hb : b + 2 = 2 * (d_D + 1))
          (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD)) a),
          cohomCast ha (rationalSingularCupProduct _ a 2
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
              (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) a x)
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1)
              (fiberProdSnd toSpecD toSpecP1) (fiberProdSnd_comm toSpecD toSpecP1) 2 τ)) =
          cohomCast hb (rationalSingularCupProduct _ b 2
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := d_D)
              (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) b
              (cohomCast hab x))
            (smoothProjective_pullback (d₁ := d_D + 1) (d₂ := 1)
              (fiberProdSnd toSpecD toSpecP1) (fiberProdSnd_comm toSpecD toSpecP1) 2 τ)) := by
        rintro _ _ rfl _ _ _; rfl
      rw [hcast_pb2 (by omega : 2 * (p - 1) + m = 2 * d_D) (by omega) (by omega),
        smoothProjective_traceTop_prod_cup (d₁ := d_D) (d₂ := 1)
          (toSpecX := toSpecD) (toSpecY := toSpecP1) _ τ, hτ, mul_one]
      have hcast_cup : ∀ {a b : ℕ} (hab : a = b) (hb : 2 * (p - 1) + b = 2 * d_D)
          (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD)) a),
          cohomCast hb (rationalSingularCupProduct _ (2 * (p - 1)) b u (cohomCast hab y)) =
            cohomCast (by omega : 2 * (p - 1) + a = 2 * d_D)
              (rationalSingularCupProduct _ (2 * (p - 1)) a u y) := by rintro _ _ rfl _ _; rfl
      change _ = smoothProjective_canonicalTraceTop (d := d_D) (toSpecC := toSpecD)
        (cohomCast _ (rationalSingularCupProduct _ (2 * (p - 1)) _ u (cohomCast _ _)))
      rw [hcast_cup (by omega : m = 2 * d_D - 2 * (p - 1))]
    rw [hL_fub, hR_fub]
    exact smoothProjective_gysinPushforward_pairing (d₁ := d_D) (d₂ := d_D + 1) f hf
      (by omega : 2 * (p - 1) ≤ 2 * d_D) (by omega : 2 * p ≤ 2 * (d_D + 1)) (by omega) u β₁

end ProjLineLerayHirsch

-- === SECTION 3: `N^1_sm = ⊤` in Even Dimensions, Phantom Vanishing, and Full Clay Hodge on 4-Folds ===

section UniruledFourfoldAndEvenDim

/-- Typeclass helper: `B^{2m+1} × ℙ¹` has smooth relative dimension `2 * (m + 1)`. -/
instance instSmoothOfRelativeDimension_prodProjLine_even {B : Scheme.{u}} {m : ℕ}
    {toSpecB : B ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension (2 * m + 1) toSpecB] :
    SmoothOfRelativeDimension (2 * (m + 1)) (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
  instSmoothOfRelativeDimension_fiberProd (d₁ := 2 * m + 1) (d₂ := 1)

/-- Typeclass helper: `S² × ℙ¹` has smooth relative dimension `3`. -/
instance instSmoothOfRelativeDimension_prodProjLine_three {S : Scheme.{u}}
    {toSpecS : S ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 2 toSpecS] :
    SmoothOfRelativeDimension 3 (fiberProdToSpecC toSpecS (projSpaceToSpecC.{u} 1)) :=
  instSmoothOfRelativeDimension_fiberProd (d₁ := 2) (d₂ := 1)

/-- Typeclass helper: `B³ × ℙ¹` has smooth relative dimension `4`. -/
instance instSmoothOfRelativeDimension_prodProjLine_four {B : Scheme.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 3 toSpecB] :
    SmoothOfRelativeDimension 4 (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
  instSmoothOfRelativeDimension_fiberProd (d₁ := 3) (d₂ := 1)

/-- Typeclass helper: `B⁵ × ℙ¹` has smooth relative dimension `6`. -/
instance instSmoothOfRelativeDimension_prodProjLine_six {B : Scheme.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension 5 toSpecB] :
    SmoothOfRelativeDimension 6 (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
  instSmoothOfRelativeDimension_fiberProd (d₁ := 5) (d₂ := 1)

/-- Helper: if `N¹_sm H^{2m}(X) = ⊤`, then `unpolarizedPhantomSubspace m X = ⊥`. -/
private lemma unpolarizedPhantom_eq_bot_of_coniveauOne_eq_top {X : Scheme.{u}} {m : ℕ}
    (toSpecX : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m) toSpecX]
    [IsProjectiveOverSpecC toSpecX]
    (htop : smoothConiveauSubspace 1 (2 * m) m toSpecX = ⊤) :
    unpolarizedPhantomSubspace m toSpecX = ⊥ := by
  have hmid_top : smoothConiveauOneMiddleSubspace m toSpecX = ⊤ := by
    rw [← smoothConiveauSubspace_one_middle_eq m toSpecX]; exact htop
  rw [eq_bot_iff]; intro α hα
  rw [Submodule.mem_bot]
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := 2 * m) (toSpecC := toSpecX)
    (by omega : 2 * m ≤ 2 * (2 * m))
  apply LinearMap.ext; intro β
  rw [map_zero, LinearMap.zero_apply]
  let β' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * m) :=
    cohomCast (by omega : 2 * (2 * m) - 2 * m = 2 * m) β
  have hβ_mem : β' ∈ smoothConiveauOneMiddleSubspace m toSpecX := by rw [hmid_top]; trivial
  have h0 : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) β' α = 0 :=
    hα.2 β' hβ_mem
  have hcomm := smoothProjective_cup_comm (d := 2 * m) (toSpecC := toSpecX) β' α
  have heven : (-1 : ℚ) ^ (2 * m * (2 * m)) = 1 := by
    have : 2 * m * (2 * m) = 2 * (2 * m * m) := by ring
    rw [this, pow_mul]; norm_num
  rw [heven, one_smul] at hcomm
  have hsymm : smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α β' = 0 := by
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX)
      (cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct _ (2 * m) (2 * m) α β')) = 0
    have h1 : cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) (2 * m) (2 * m) α β') =
        cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX))
            (2 * m) (2 * m) β' α) := by
      rw [← hcomm, cohomCast_comp]
    rw [h1]; exact h0
  have hEq : smoothProjective_rationalPoincarePairing (d := 2 * m) (toSpecC := toSpecX)
      (by omega : 2 * m ≤ 2 * (2 * m)) α β =
      smoothProjective_middlePairing (m := m) (toSpecX := toSpecX) α β' := by
    change smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _ =
      smoothProjective_canonicalTraceTop (d := 2 * m) (toSpecC := toSpecX) _
    congr 1
    have haux : ∀ {b : ℕ} (hb : b = 2 * m) (hsum : 2 * m + b = 2 * (2 * m))
        (y : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) b),
        cohomCast hsum (rationalSingularCupProduct _ (2 * m) b α y) =
          cohomCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
            (rationalSingularCupProduct _ (2 * m) (2 * m) α (cohomCast hb y)) := by
      rintro _ rfl hsum y; rfl
    exact haux (by omega : 2 * (2 * m) - 2 * m = 2 * m) _ β
  rw [hEq, hsymm]

/-- Helper: for an irreducible smooth projective `(2m + 1)`-fold `Z`, every `γZ ∈ H^{2(m+1)}(Z)`
is the Gysin pushforward from a smooth Bertini hyperplane section `i : D^{2m} ↪ Z`. -/
private lemma irred_oddDim_upperMiddle_eq_hyperplanePushforward {Z : Scheme.{u}} {m : ℕ}
    (toSpecZ : Z ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m + 1) toSpecZ]
    [hprojZ : IsProjectiveOverSpecC toSpecZ] [IrreducibleSpace Z]
    (γZ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * (m + 1))) :
    ∃ (D : Scheme.{u}) (i : D ⟶ Z) (_ : SmoothOfRelativeDimension (2 * m) (i ≫ toSpecZ))
      (_ : IsProjectiveOverSpecC (i ≫ toSpecZ))
      (u : RationalSingularCohomology (TopCat.of (ComplexPoints (i ≫ toSpecZ))) (2 * m)),
      smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 1)
        (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
        (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) (by omega) u = γZ := by
  let eZ : ProjectiveEmbedding toSpecZ := Classical.choice hprojZ.exists_closedImmersion
  obtain ⟨D, i, _, _, _, hi_push⟩ :=
    exists_smooth_hyperplane_section_bertini (d' := 2 * m) (toSpecC := toSpecZ) eZ
  have hHL := (smoothProjective_hardLefschetz_bijective (d := 2 * m + 1) (toSpecC := toSpecZ) eZ
    (k := 2 * m) (by omega)).2
  have hHL_deg : 2 * m + 2 * (2 * m + 1 - 2 * m) = 2 * (m + 1) := by omega
  obtain ⟨α, hα⟩ := hHL (cohomCast hHL_deg.symm γZ)
  refine ⟨D, i, inferInstance, inferInstance,
    smoothProjective_pullback (d₁ := 2 * m) (d₂ := 2 * m + 1)
      (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl (2 * m) α, ?_⟩
  have hL1 : γZ = cohomCast (by omega : 2 + 2 * m = 2 * (m + 1))
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) 2 (2 * m)
        eZ.hyperplaneClass α) := by
    have h1 := congrArg (cohomCast hHL_deg) hα
    rw [cohomCast_comp] at h1
    have hpow1 : eZ.canonicalLefschetzPowGeneral (2 * m) (2 * m + 1 - 2 * m) α =
        cohomCast (by omega : 2 * m + 2 = 2 * m + 2 * (2 * m + 1 - 2 * m))
          (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * m) 2
            α eZ.hyperplaneClass) := by
      have haux : ∀ {r : ℕ} (hr : r = 1),
          eZ.canonicalLefschetzPowGeneral (2 * m) r α =
            cohomCast (by omega : 2 * m + 2 = 2 * m + 2 * r)
              (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * m) 2
                α eZ.hyperplaneClass) := by rintro _ rfl; rfl
      exact haux (by omega : 2 * m + 1 - 2 * m = 1)
    rw [hpow1, cohomCast_comp] at h1
    have hcomm := smoothProjective_cup_comm (d := 2 * m + 1) (toSpecC := toSpecZ)
      α eZ.hyperplaneClass
    have heven : (-1 : ℚ) ^ (2 * m * 2) = 1 := by
      have : 2 * m * 2 = 2 * (2 * m) := by ring
      rw [this, pow_mul]; norm_num
    rw [heven, one_smul] at hcomm
    have h1' : cohomCast (by omega : 2 * m + 2 = 2 * (m + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecZ)) (2 * m) 2
          α eZ.hyperplaneClass) = γZ := h1
    rw [← h1', ← hcomm, cohomCast_comp]
  have hproj_i := smoothProjective_gysinPushforward_projection (d₁ := 2 * m) (d₂ := 2 * m + 1)
    (k₁ := 0) (k₂ := 2) (m := 2 * m) (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
    (by omega) (by omega) (by omega)
    (rationalSingularCupUnit (TopCat.of (ComplexPoints (i ≫ toSpecZ)))) α
  rw [hi_push] at hproj_i
  rw [hL1, ← hproj_i]
  have hcast_push : ∀ {a b : ℕ} (ha : a = 2 * m) (hb : b = 2 * (m + 1))
      (h1a : a ≤ 2 * (2 * m)) (h2b : b ≤ 2 * (2 * m + 1))
      (hd : 2 * (2 * m) - a = 2 * (2 * m + 1) - b)
      (x : RationalSingularCohomology (TopCat.of (ComplexPoints (i ≫ toSpecZ))) a),
      cohomCast hb (smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 1)
          (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl h1a h2b hd x) =
        smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 1)
          (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) i rfl
          (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) (by omega)
          (cohomCast ha x) := by rintro _ _ rfl rfl _ _ _ _; rfl
  rw [hcast_push (Nat.zero_add (2 * m)) (by omega : 2 + 2 * m = 2 * (m + 1)),
    rationalSingularCupProduct_one_left]

/-- Helper: for every smooth projective `(2m + 1)`-fold `B` (without requiring irreducibility!),
EVERY class `β₀ ∈ H^{2(m+1)}(B, ℚ)` in upper-middle cohomology is a finite sum of Gysin
pushforwards from smooth projective `(2m)`-folds (`D^{2m} ⟶ B`)! -/
lemma oddDim_upperMiddle_mem_hyperplanePushforwards {B : Scheme.{u}} {m : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m + 1) toSpecB]
    [IsProjectiveOverSpecC toSpecB]
    (β₀ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (2 * (m + 1))) :
    β₀ ∈ Submodule.span ℚ
      (Set.ofPred fun γ ↦
        ∃ (D : Scheme.{u}) (toSpecD : D ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension (2 * m) toSpecD) (_ : IsProjectiveOverSpecC toSpecD)
          (f : D ⟶ B) (hf : f ≫ toSpecB = toSpecD)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD)) (2 * m)),
          smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 1) f hf
            (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) (by omega) u = γ) := by
  classical
  -- Decompose `B` into its finitely many smooth projective irreducible components `Z_η`:
  obtain ⟨hM₀_fin, _, _, hM₀_sm⟩ :=
    minimalPoints_partition_and_smooth (d := 2 * m + 1) (toSpecC := toSpecB)
  let S₀ : Finset B := hM₀_fin.toFinset
  have hS₀ : ∀ η : B, η ∈ S₀ ↔ Order.coheight η = ((0 : ℕ) : ℕ∞) := fun η ↦ hM₀_fin.mem_toFinset
  have hβ_sum : β₀ = ∑ η ∈ S₀.attach,
      cohomCast (by omega : 0 + 2 * (m + 1) = 2 * (m + 1))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecB)) 0 (2 * (m + 1))
          (irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecB)
            η.val ((hS₀ η.val).mp η.prop)) β₀) := by
    have hone := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecB))
      (2 * (m + 1)) β₀
    rw [rationalSingularCupUnit_eq_sum_codimZero (d := 2 * m + 1) (toSpecC := toSpecB) S₀ hS₀,
      map_sum, LinearMap.sum_apply, map_sum] at hone
    exact hone.symm
  rw [hβ_sum]
  refine Submodule.sum_mem _ fun η _ ↦ ?_
  have hη : Order.coheight η.val = ((0 : ℕ) : ℕ∞) := (hS₀ η.val).mp η.prop
  let Z := subvarietyScheme η.val
  let j : Z ⟶ B := subvarietyIncl η.val
  let toSpecZ : Z ⟶ SpecComplex.{u} := subvarietyToSpecC toSpecB η.val
  have : SmoothOfRelativeDimension (2 * m + 1) toSpecZ := hM₀_sm η.val hη
  -- `j_*(1_Z) = cl_0([η])`:
  have hj_one : smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
      (toSpecX := toSpecZ) j rfl (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) =
      irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecB) η.val hη := by
    let ηZ : Z := genericPoint Z
    have hηZ_coh : Order.coheight ηZ = ((0 : ℕ) : ℕ∞) := by
      change Order.coheight ηZ = (0 : ℕ∞)
      rw [Order.coheight_eq_zero]
      intro y _
      exact specializes_iff_mem_closure.mpr (by rw [genericPoint_spec Z]; exact Set.mem_univ y)
    have hunit_Z : irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecZ) ηZ
          hηZ_coh =
        rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ)) := by
      have hS_Z : ∀ z : Z, z ∈ ({ηZ} : Finset Z) ↔ Order.coheight z = ((0 : ℕ) : ℕ∞) := by
        intro z
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hηZ_coh
        · intro hz0
          obtain ⟨_, huniq, _, _⟩ :=
            minimalPoints_partition_and_smooth (d := 2 * m + 1) (toSpecC := toSpecZ)
          obtain ⟨η', _, hη'_uniq⟩ := huniq z
          have h1 : z = η' := hη'_uniq z ⟨hz0, subset_closure (Set.mem_singleton z)⟩
          have h2 : ηZ = η' :=
            hη'_uniq ηZ ⟨hηZ_coh, by rw [genericPoint_spec Z]; exact Set.mem_univ z⟩
          exact h1.trans h2.symm
      rw [rationalSingularCupUnit_eq_sum_codimZero (d := 2 * m + 1) (toSpecC := toSpecZ)
        {ηZ} hS_Z]
      rw [Finset.sum_eq_single (⟨ηZ, Finset.mem_singleton_self ηZ⟩ : ({ηZ} : Finset Z))]
      · intro b _ hne
        exact (hne (Subtype.ext (Finset.mem_singleton.mp b.prop))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hunit_Z]
    have hgi := smoothProjective_gysinPushforward_irreducibleCycleClass
      (d_Y := 2 * m + 1) (d_X := 2 * m + 1) (p := 0)
      (toSpecY := toSpecZ) (toSpecX := toSpecB) j rfl ηZ hηZ_coh
    have hbase : j.base ηZ = η.val := subvarietyIncl_genericPoint (toSpecC := toSpecB) η.val
    have haux : ∀ {a : ℕ} (ha : a = 0) {ξ : B} (hξ : ξ = η.val)
        (hcoh : Order.coheight ξ = (a : ℕ∞))
        (hle : 2 * a ≤ 2 * (2 * m + 1)) (hd : 2 * (2 * m + 1) - 2 * 0 = 2 * (2 * m + 1) - 2 * a),
        smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
            (toSpecX := toSpecZ) j rfl (Nat.zero_le _) hle hd
            (irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecZ) ηZ hηZ_coh) =
          irreducibleCycleClass (d := 2 * m + 1) (p := a) (toSpecC := toSpecB) ξ hcoh →
        smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
            (toSpecX := toSpecZ) j rfl (Nat.zero_le _) (Nat.zero_le _) rfl
            (irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecZ) ηZ hηZ_coh) =
          irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecB) η.val hη := by
      rintro _ rfl _ rfl hcoh hle hd h; exact h
    exact haux (by omega : 2 * m + 1 - (2 * m + 1 - 0) = 0) hbase _ _ _ hgi
  -- By projection formula on `j : Z ↪ B`, `cl_0([η]) ⌣ β₀ = j_*(j^* β₀)`!
  have hterm_j : cohomCast (by omega : 0 + 2 * (m + 1) = 2 * (m + 1))
      (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecB)) 0 (2 * (m + 1))
        (irreducibleCycleClass (d := 2 * m + 1) (p := 0) (toSpecC := toSpecB) η.val hη) β₀) =
      smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
        (toSpecX := toSpecZ) j rfl (by omega) (by omega) rfl
        (smoothProjective_pullback (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
          (toSpecX := toSpecZ) j rfl (2 * (m + 1)) β₀) := by
    have hproj := smoothProjective_gysinPushforward_projection
      (d₁ := 2 * m + 1) (d₂ := 2 * m + 1) (k₁ := 0) (k₂ := 0) (m := 2 * (m + 1))
      (toSpecX := toSpecZ) j rfl (by omega) (by omega) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecZ))) β₀
    rw [hj_one] at hproj
    have h1 := congrArg (cohomCast (Nat.zero_add (2 * (m + 1)))) hproj.symm
    have hcast_push : ∀ {a : ℕ} (ha : a = 2 * (m + 1)) (h1a : a ≤ 2 * (2 * m + 1))
        (hd : 2 * (2 * m + 1) - a = 2 * (2 * m + 1) - a)
        (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) a),
        cohomCast ha (smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
            (toSpecX := toSpecZ) j rfl h1a h1a hd x) =
          smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
            (toSpecX := toSpecZ) j rfl (by omega) (by omega) rfl (cohomCast ha x) := by
      rintro _ rfl _ _ _; rfl
    rw [hcast_push (Nat.zero_add (2 * (m + 1))), rationalSingularCupProduct_one_left] at h1
    exact h1
  rw [hterm_j]
  obtain ⟨D, i, _, _, u, hu⟩ := irred_oddDim_upperMiddle_eq_hyperplanePushforward toSpecZ
    (smoothProjective_pullback (d₁ := 2 * m + 1) (d₂ := 2 * m + 1)
      (toSpecX := toSpecZ) j rfl (2 * (m + 1)) β₀)
  rw [← hu, ← smoothProjective_gysinPushforward_comp (d₁ := 2 * m) (d₂ := 2 * m + 1)
    (d₃ := 2 * m + 1) (toSpecX := i ≫ toSpecZ) (toSpecY := toSpecZ) (toSpecZ := toSpecB)
    i rfl j rfl (by rw [Category.assoc]; rfl) (by omega) (by omega) (by omega) (by omega) rfl]
  exact Submodule.subset_span ⟨D, i ≫ toSpecZ, inferInstance, inferInstance, i ≫ j,
    by rw [Category.assoc]; rfl, u, rfl⟩

/-- **UNIVERSAL `B^{2m+1} × ℙ¹` CONIVEAU-1 CLOSURE (`prod_projLine_coniveauOne_eq_top`)**:
For EVERY `m : ℕ` and EVERY smooth projective `(2m + 1)`-fold `B` (without irreducibility
hypothesis!), ALL middle-degree rational cohomology on `B × ℙ¹` lies in `N¹_sm`:
$$N^1_{\mathrm{sm}} H^{2(m+1)}(B^{2m+1} \times \mathbb{P}^1, \mathbb{Q}) = \top!$$ -/
theorem prod_projLine_coniveauOne_eq_top {B : Scheme.{u}} {m : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m + 1) toSpecB]
    [IsProjectiveOverSpecC toSpecB] :
    smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1)
      (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) = ⊤ := by
  let toSpecP1 := projSpaceToSpecC.{u} 1
  let toSpecP := fiberProdToSpecC toSpecB toSpecP1
  obtain ⟨τ, _, hτ⟩ := projSpace_exists_unitTrace_algebraicPointClass.{u} 1
  rw [eq_top_iff]; intro ω _
  obtain ⟨⟨β₀, β₁⟩, hω⟩ :=
    (prod_projLine_lerayHirsch_equiv (d_B := 2 * m + 1) toSpecB (2 * m) τ hτ).2 ω
  rw [← hω]
  change smoothProjective_pullback (d₁ := 2 * m + 1 + 1) (d₂ := 2 * m + 1)
      (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * (m + 1)) β₀ +
    rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecP)) (2 * m) 2
      (smoothProjective_pullback (d₁ := 2 * m + 1 + 1) (d₂ := 2 * m + 1)
        (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * m) β₁)
      (smoothProjective_pullback (d₁ := 2 * m + 1 + 1) (d₂ := 1)
        (fiberProdSnd toSpecB toSpecP1) (fiberProdSnd_comm toSpecB toSpecP1) 2 τ) ∈
    smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecP
  have hcast_push : ∀ {Y : Scheme.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension (2 * m + 1) toSpecY] [IsProjectiveOverSpecC toSpecY]
      (g : Y ⟶ fiberProdSpecComplex toSpecB toSpecP1) (hg : g ≫ toSpecP = toSpecY)
      {a : ℕ} (ha : a = 2 * m) (h1a : a ≤ 2 * (2 * m + 1))
      (hd : 2 * (2 * m + 1) - a = 2 * (2 * (m + 1)) - 2 * (m + 1))
      (v : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * m)),
      smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * (m + 1)) g hg
          h1a (by omega : 2 * (m + 1) ≤ 2 * (2 * (m + 1))) hd (cohomCast ha.symm v) =
        smoothProjective_gysinPushforward (d₁ := 2 * m + 1) (d₂ := 2 * m + 1 + 1) g hg
          (by omega : 2 * m ≤ 2 * (2 * m + 1)) (by omega) (by omega) v := by
    rintro Y toSpecY _ _ g hg _ rfl _ _ v; rfl
  refine Submodule.add_mem _ ?_ ?_
  · -- First summand `pr₁^* β₀` pushed forward from `(f × id_{ℙ¹}) : D^{2m} × ℙ¹ ⟶ B^{2m+1} × ℙ¹`:
    have hmem_span := oddDim_upperMiddle_mem_hyperplanePushforwards toSpecB β₀
    have hpull_le : Submodule.map
        (smoothProjective_pullback (d₁ := 2 * m + 1 + 1) (d₂ := 2 * m + 1)
          (fiberProdFst toSpecB toSpecP1) (fiberProdFst_comm toSpecB toSpecP1) (2 * (m + 1)))
        (Submodule.span ℚ (Set.ofPred fun γ ↦
          ∃ (D : Scheme.{u}) (toSpecD : D ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension (2 * m) toSpecD) (_ : IsProjectiveOverSpecC toSpecD)
            (f : D ⟶ B) (hf : f ≫ toSpecB = toSpecD)
            (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecD)) (2 * m)),
            smoothProjective_gysinPushforward (d₁ := 2 * m) (d₂ := 2 * m + 1) f hf
              (by omega : 2 * m ≤ 2 * (2 * m)) (by omega) (by omega) u = γ)) ≤
        smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecP := by
      rw [Submodule.map_span_le]
      rintro γ ⟨D, toSpecD, _, _, f, hf, u, rfl⟩
      rw [prod_projLine_pullback_gysinPushforward_eq (d_D := 2 * m) (p := m + 1) f hf
        (by omega) (by omega) u]
      have hdeg_eq : 2 * (m + 1 - (2 * (m + 1) - (2 * m + 1))) = 2 * m := by omega
      refine Submodule.subset_span ⟨fiberProdSpecComplex toSpecD toSpecP1, 2 * m + 1,
        fiberProdToSpecC toSpecD toSpecP1, inferInstance, inferInstance,
        fiberProdMap f (𝟙 _) hf (Category.id_comp toSpecP1),
        fiberProdMap_comm f (𝟙 _) hf (Category.id_comp toSpecP1),
        by omega, by omega, by omega,
        cohomCast hdeg_eq.symm (smoothProjective_pullback (d₁ := 2 * m + 1) (d₂ := 2 * m)
          (fiberProdFst toSpecD toSpecP1) (fiberProdFst_comm toSpecD toSpecP1) (2 * m) u), ?_⟩
      exact hcast_push (fiberProdMap f (𝟙 _) hf (Category.id_comp toSpecP1))
        (fiberProdMap_comm f (𝟙 _) hf (Category.id_comp toSpecP1)) hdeg_eq _ _ _
    exact hpull_le ⟨β₀, hmem_span, rfl⟩
  · -- Second summand `pr₁^* β₁ ⌣ pr₂^* τ = (i₀)_*(β₁)` from slice `i₀ : B^{2m+1} ⟶ B^{2m+1} × ℙ¹`:
    let y₀ := projLineBasePoint.{u}
    rw [← sliceRight_gysinPushforward_eq_cup_snd_tau toSpecB y₀ τ hτ
      (by omega : 2 * m ≤ 2 * (2 * m + 1)) β₁]
    have hdeg_eq : 2 * (m + 1 - (2 * (m + 1) - (2 * m + 1))) = 2 * m := by omega
    refine Submodule.subset_span ⟨B, 2 * m + 1, toSpecB, inferInstance, inferInstance,
      fiberProdSliceRight toSpecB toSpecP1 y₀, fiberProdSliceRight_comm toSpecB toSpecP1 y₀,
      by omega, by omega, by omega, cohomCast hdeg_eq.symm β₁, ?_⟩
    exact hcast_push (fiberProdSliceRight toSpecB toSpecP1 y₀)
      (fiberProdSliceRight_comm toSpecB toSpecP1 y₀) hdeg_eq _ _ β₁

/-- **UNIVERSAL `B^{2m+1} × ℙ¹` PHANTOM VANISHING (`prod_projLine_unpolarizedPhantom_eq_bot`)**:
For EVERY `m ≥ 1` (`d = 2(m + 1) ≥ 4`, i.e., ALL dimensions `4, 6, 8, ...`!), and EVERY smooth
projective `B^{2m+1}`, the unpolarized phantom subspace on `B^{2m+1} × ℙ¹` vanishes identically:
$$\mathrm{Phantom}_{m+1}(B^{2m+1} \times \mathbb{P}^1) = \perp!$$ -/
theorem prod_projLine_unpolarizedPhantom_eq_bot {B : Scheme.{u}} {m : ℕ}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension (2 * m + 1) toSpecB]
    [IsProjectiveOverSpecC toSpecB] :
    unpolarizedPhantomSubspace (m + 1) (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) = ⊥ :=
  unpolarizedPhantom_eq_bot_of_coniveauOne_eq_top _ (prod_projLine_coniveauOne_eq_top toSpecB)

/-- **`N^1_sm = ⊤` ON EVERY DOMINATED UNIRULED `2(m+1)`-FOLD
(`dominated_by_prod_projLine_coniveauOne_eq_top`)**:
For **EVERY** smooth projective `X^{2(m+1)}` admitting a morphism
`h : B^{2m+1} × ℙ¹ ⟶ X^{2(m+1)}` with `h_*(1) = deg • 1` (`deg ≠ 0`) from any `B^{2m+1} × ℙ¹`
product, `N^1_sm H^{2(m+1)}(X, ℚ) = ⊤`! -/
theorem dominated_by_prod_projLine_coniveauOne_eq_top {B X : Scheme.{u}} {m : ℕ}
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m + 1) toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension (2 * (m + 1)) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} 1) ⟶ X)
    (hh : h ≫ toSpecX = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) :
    smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecX = ⊤ := by
  let toSpecP := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
  rw [eq_top_iff]; intro α _
  -- Projection formula: `h_*(h^* α) = h_*(1) ⌣ α = deg • α`, so `α = deg⁻¹ • h_*(h^* α)`!
  have hproj := smoothProjective_gysinPushforward_projection
    (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) (k₁ := 0) (k₂ := 0) (m := 2 * (m + 1)) h hh
    (by omega) (by omega) rfl (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecP))) α
  rw [hdom, map_smul, LinearMap.smul_apply] at hproj
  have hα_eq : α = deg⁻¹ • smoothProjective_gysinPushforward
      (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh (by omega) (by omega) rfl
      (smoothProjective_pullback (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh (2 * (m + 1)) α) := by
    have h1 := congrArg (cohomCast (Nat.zero_add (2 * (m + 1)))) hproj
    have hcast_push : ∀ {a : ℕ} (ha : a = 2 * (m + 1)) (h1a : a ≤ 2 * (2 * (m + 1)))
        (hd : 2 * (2 * (m + 1)) - a = 2 * (2 * (m + 1)) - a)
        (x : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecP)) a),
        cohomCast ha (smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1))
            h hh h1a h1a hd x) =
          smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
            (by omega) (by omega) rfl (cohomCast ha x) := by rintro _ rfl _ _ _; rfl
    rw [hcast_push (Nat.zero_add (2 * (m + 1))), rationalSingularCupProduct_one_left,
      map_smul, rationalSingularCupProduct_one_left] at h1
    rw [h1, inv_smul_smul₀ hdeg]
  rw [hα_eq]
  refine Submodule.smul_mem _ _ ?_
  have hpull_mem : smoothProjective_pullback (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
      (2 * (m + 1)) α ∈ smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecP := by
    rw [prod_projLine_coniveauOne_eq_top toSpecB]; trivial
  have hmap_le : Submodule.map
      (smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
        (by omega) (by omega) rfl)
      (smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecP) ≤
      smoothConiveauSubspace 1 (2 * (m + 1)) (m + 1) toSpecX := by
    rw [smoothConiveauSubspace, Submodule.map_span_le]
    rintro _ ⟨Y, d_Y, toSpecY, _, _, f, hf, hdrop, hcod, hpd, γ, rfl⟩
    rw [← smoothProjective_gysinPushforward_comp (d₁ := d_Y) (d₂ := 2 * (m + 1))
      (d₃ := 2 * (m + 1)) f hf h hh (by rw [Category.assoc, hh, hf])
      (by omega) (by omega) (by omega) (by omega) rfl]
    exact Submodule.subset_span ⟨Y, d_Y, toSpecY, inferInstance, inferInstance, f ≫ h,
      by rw [Category.assoc, hh, hf], hdrop, hcod, hpd, γ, rfl⟩
  exact hmap_le ⟨_, hpull_mem, rfl⟩

/-- **PHANTOM VANISHING ON EVERY DOMINATED UNIRULED `2(m+1)`-FOLD
(`dominated_by_prod_projLine_unpolarizedPhantom_eq_bot`)**: -/
theorem dominated_by_prod_projLine_unpolarizedPhantom_eq_bot {B X : Scheme.{u}} {m : ℕ}
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension (2 * m + 1) toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension (2 * (m + 1)) toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} 1) ⟶ X)
    (hh : h ≫ toSpecX = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := 2 * (m + 1)) (d₂ := 2 * (m + 1)) h hh
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) :
    unpolarizedPhantomSubspace (m + 1) toSpecX = ⊥ :=
  unpolarizedPhantom_eq_bot_of_coniveauOne_eq_top toSpecX
    (dominated_by_prod_projLine_coniveauOne_eq_top h hh deg hdeg hdom)

/-- **UNCONDITIONAL FULL 4-FOLD CLAY HODGE THEOREM — THE `B³ × ℙ¹` FAMILY
(`fourfold_clayHodge_of_prod_projLine`)**:
For **EVERY** smooth projective 3-fold `B³`, the 4-fold `B³ × ℙ¹` **UNCONDITIONALLY** satisfies
the official zero-free-field **FULL Clay Hodge Conjecture** (`SatisfiesClayHodgeConjecture 4`)! -/
theorem fourfold_clayHodge_of_prod_projLine {B : Scheme.{u}}
    (toSpecB : B ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension 3 toSpecB]
    [IsProjectiveOverSpecC toSpecB] :
    SatisfiesClayHodgeConjecture 4 (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) := by
  refine satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne
    (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) ?_
  rw [prod_projLine_coniveauOne_eq_top (m := 1) toSpecB]
  exact le_top

/-- **UNCONDITIONAL FULL 4-FOLD CLAY HODGE THEOREM — SMOOTH UNIRULED 4-FOLDS
(`fourfold_clayHodge_of_dominated_by_prod_projLine`)**:
**EVERY** smooth projective 4-fold `X⁴` admitting a nonzero-degree morphism (`h_*(1) = deg • 1`,
`deg ≠ 0`) from any `B³ × ℙ¹` product **UNCONDITIONALLY** satisfies the official zero-free-field
**FULL Clay Hodge Conjecture** (`SatisfiesClayHodgeConjecture 4 toSpecX`)! -/
theorem fourfold_clayHodge_of_dominated_by_prod_projLine {B X : Scheme.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 3 toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension 4 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} 1) ⟶ X)
    (hh : h ≫ toSpecX = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom : smoothProjective_gysinPushforward (d₁ := 4) (d₂ := 4) h hh
        (Nat.zero_le _) (Nat.zero_le _) rfl
        (rationalSingularCupUnit
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))))) =
      deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) :
    SatisfiesClayHodgeConjecture 4 toSpecX := by
  refine satisfiesClayHodgeConjecture_fourfold_of_hodge_le_coniveauOne toSpecX ?_
  rw [dominated_by_prod_projLine_coniveauOne_eq_top (m := 1) h hh deg hdeg hdom]
  exact le_top

/-- **CONCRETE ZERO-HYPOTHESIS NON-RATIONAL 4-FOLD WITNESS
(`fermatQuartic_prod_projLine_sq_clayHodge`)**:
The concrete smooth projective 4-fold `(X_4^2 × ℙ¹) × ℙ¹`, formed by the product of the Fermat
quartic K3 surface with `ℙ¹ × ℙ¹`, **WITHOUT ANY additional hypothesis**, satisfies the official
full `SatisfiesClayHodgeConjecture 4`! -/
theorem fermatQuartic_prod_projLine_sq_clayHodge :
    SatisfiesClayHodgeConjecture 4
      (fiberProdToSpecC
        (fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1))
        (projSpaceToSpecC.{u} 1)) :=
  fourfold_clayHodge_of_prod_projLine
    (fiberProdToSpecC fermatQuarticToSpecC.{u} (projSpaceToSpecC.{u} 1))

/-- **SHARP 6-FOLD vs 5-FOLD CONTRAST (`prod_projLine_sixfold_hodge_equiv_fivefold`)**:
Although in dimension `m = 2` (`d = 6`), `unpolarizedPhantomSubspace 3 (B⁵ × ℙ¹) = ⊥` holds
unconditionally for `B⁵ × ℙ¹`, the middle Clay Hodge Conjecture on the `B⁵ × ℙ¹` family is
equivalent precisely to the **codimension-2 Clay Hodge Conjecture on all 5-folds**:
$$\bigl(\forall B^5,\;\mathrm{HC}(B^5 \times \mathbb{P}^1, 3)\bigr)
  \;\Longleftrightarrow\;
  \bigl(\forall B^5,\;\mathrm{HC}(B^5, 2)\bigr).$$ -/
theorem prod_projLine_sixfold_hodge_equiv_fivefold :
    (∀ (B : Scheme.{u}) (toSpecB : B ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension 5 toSpecB] [IsProjectiveOverSpecC toSpecB],
        SatisfiesClayHodgeConjectureAt 6
          (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) 3) ↔
    (∀ (B : Scheme.{u}) (toSpecB : B ⟶ SpecComplex.{u})
        [SmoothOfRelativeDimension 5 toSpecB] [IsProjectiveOverSpecC toSpecB],
        SatisfiesClayHodgeConjectureAt 5 toSpecB 2) := by
  constructor
  · intro hSix B toSpecB _ _ α hα
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecB)) (2 * 2) := α
    let y₀ := projLineBasePoint.{u}
    let i₀ := fiberProdSliceRight toSpecB (projSpaceToSpecC.{u} 1) y₀
    have hi₀ := fiberProdSliceRight_comm toSpecB (projSpaceToSpecC.{u} 1) y₀
    let pr₁ := fiberProdFst toSpecB (projSpaceToSpecC.{u} 1)
    have hpr₁ := fiberProdFst_comm toSpecB (projSpaceToSpecC.{u} 1)
    let β := smoothProjective_gysinPushforward (d₁ := 5) (d₂ := 6) i₀ hi₀
      (by omega : 2 * 2 ≤ 2 * 5) (by omega : 2 * 3 ≤ 2 * 6) (by omega) α'
    have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := 6)
        (toSpecC := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) 3).hodgeClasses := by
      have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := 5) (d₂ := 6)
        (toSpecX := toSpecB) (toSpecY := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))
        i₀ hi₀ (by omega : 2 * 2 ≤ 2 * 5) (by omega : 2 * 3 ≤ 2 * 6) (by omega) 2
        (complexificationMap _ α') hα
      change (1 : ℂ) ⊗ₜ[ℚ] β ∈ (smoothProjective_canonicalPureHodgeStructure (d := 6)
        (toSpecC := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) (2 * 3)).hodgePiece 3
      rw [show (3 : ℤ) = (2 : ℤ) + ((6 : ℤ) - (5 : ℤ)) by norm_num, ← LinearMap.baseChange_tmul]
      exact h1
    have hβ_alg : β ∈ canonicalAlgebraicClasses 6
        (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) 3 :=
      hSix B toSpecB β hβ_hdg
    have hpush := smoothProjective_projection_pushforward_mem_canonicalAlgebraicClasses
      (d_Y := 6) (d_X := 5) (q := 3) pr₁ hpr₁ (by omega) (by omega) (by omega) hβ_alg
    have hid_eq : smoothProjective_gysinPushforward (d₁ := 6) (d₂ := 5) pr₁ hpr₁
        (by omega : 2 * 3 ≤ 2 * 6) (by omega : 2 * (3 - (6 - 5)) ≤ 2 * 5) (by omega) β = α' := by
      rw [← smoothProjective_gysinPushforward_comp (d₁ := 5) (d₂ := 6) (d₃ := 5)
        (k₁ := 2 * 2) (k₂ := 2 * 3) (k₃ := 2 * 2)
        i₀ hi₀ pr₁ hpr₁ (by rw [Category.assoc, hpr₁, hi₀])
        (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hid := fiberProdSliceRight_fst toSpecB (projSpaceToSpecC.{u} 1) y₀
      have haux : ∀ (f : B ⟶ B) (hf : f ≫ toSpecB = toSpecB), f = 𝟙 B →
          smoothProjective_gysinPushforward (d₁ := 5) (d₂ := 5) f hf
            (by omega : 2 * 2 ≤ 2 * 5) (by omega : 2 * 2 ≤ 2 * 5) rfl α' = α' := by
        rintro _ _ rfl; exact smoothProjective_gysinPushforward_id (by omega) α'
      exact haux _ _ hid
    rw [hid_eq] at hpush
    exact hpush
  · intro hFive B toSpecB _ _ α hα
    have hα_con : α ∈ smoothConiveauSubspace 1 6 3
        (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) := by
      rw [prod_projLine_coniveauOne_eq_top (m := 2) toSpecB]; trivial
    refine hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := 1) (d := 6) (p := 3)
      (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) ?_ hα hα_con
    intro Y d_Y toSpecY _ _ hdrop hcod _
    have hq_le : 3 - (6 - d_Y) ≤ 2 := by omega
    by_cases hq0 : 3 - (6 - d_Y) = 0
    · rw [hq0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
    · by_cases hq1 : 3 - (6 - d_Y) = 1
      · rw [hq1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY
      · have hd5 : d_Y = 5 := by omega
        subst hd5
        exact hFive Y toSpecY

end UniruledFourfoldAndEvenDim

end HodgeConjecture.Research
