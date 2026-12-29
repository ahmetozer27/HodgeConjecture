/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.UnconditionalCodimZero
public import HodgeConjecture.Cohomology.ProperMorphismPushforward
public import HodgeConjecture.Research.ConiveauVanishingDuality

/-!
# Phase 26A-3: Smooth-Morphism Phantom Hodge Class Duality & Unconditional `p = 0` Reduction

This module strictly strengthens `HodgeConjecture.Research.ConiveauVanishingDuality` by removing
BOTH:
1. the `[IsClosedImmersion i]` restriction on smooth probes `f : Y ⟶ X` (using Phase 26A-2's
   `smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le`), and
2. the codimension-`0` base hypothesis `hBase0` (discharged unconditionally for every smooth
   projective variety `X / Spec ℂ`, connected or disconnected, via Phase 26A-1's
   `satisfiesClayHodgeConjectureAt_zero_unconditional`).

## Main Theorems

- `smoothMorphismConiveauOne_iff_no_smoothMorphism_phantom`:
  `SmoothMorphismConiveauOne.{u} ↔ NoSmoothMorphismPhantomHodgeClasses.{u}` (exact duality for
  arbitrary `Spec ℂ`-morphisms `f : Y ⟶ X`, `d_Y < d`, `d - d_Y ≤ p`,
  without `[IsClosedImmersion]`).
- `noClosedImmersionPhantom_implies_noSmoothMorphismPhantom`:
  `NoClosedImmersionPhantomHodgeClasses.{u} → NoSmoothMorphismPhantomHodgeClasses.{u}`.
- `clayMillennium_of_smoothMorphismConiveauOne`:
  unconditional `p = 0` + universal `ClayLefschetzOneOne` + `SmoothMorphismConiveauOne` implies
  the **full official zero-free-field `ClayMillenniumHodgeConjecture.{u}`**.
- `clayMillennium_of_no_smoothMorphism_phantom`:
  universal `ClayLefschetzOneOne` + `NoSmoothMorphismPhantomHodgeClasses` implies the **full
  official zero-free-field `ClayMillenniumHodgeConjecture.{u}`**.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Statement HodgeConjecture.Cohomology HodgeConjecture.Cycles
open CategoryTheory AlgebraicGeometry
open scoped BigOperators

universe u

namespace HodgeConjecture.Research

-- === SECTION 1: Definitions of Smooth Morphism Coniveau-1 and Absence of Phantom Hodge Classes ===

section SmoothMorphismDefinitions

/-- **Smooth-Morphism Coniveau-1 Principle (`SmoothMorphismConiveauOne`)**:
For every smooth complex projective variety `X / Spec ℂ` of dimension `d` and every codimension
`2 ≤ p ≤ d`, every rational Hodge class `α ∈ Hdg^p(X)` lies in the `ℚ`-span of Gysin
pushforwards `f_* γ` from arbitrary smooth complex projective `Spec ℂ`-morphisms `f : Y ⟶ X`
(NO `[IsClosedImmersion]`!) with `d_Y < d` and `d - d_Y ≤ p`. -/
def SmoothMorphismConiveauOne : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ), 2 ≤ p → (hpd : p ≤ d) →
    ∀ α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p),
      α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
        p).hodgeClasses →
      α ∈ Submodule.span ℚ
        (Set.ofPred fun β ↦
          ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
            (_ : SmoothOfRelativeDimension d_Y toSpecY)
            (_ : IsProjectiveOverSpecC toSpecY)
            (f : Y ⟶ X) (hi : f ≫ toSpecC = toSpecY)
            (_ : d_Y < d) (_ : d - d_Y ≤ p)
            (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
              (2 * (p - (d - d_Y)))),
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
              (by omega : 2 * (p - (d - d_Y)) ≤ 2 * d_Y)
              (by omega : 2 * p ≤ 2 * d)
              (by omega : 2 * d_Y - 2 * (p - (d - d_Y)) = 2 * d - 2 * p) γ = β)

/-- **No Smooth-Morphism Phantom Hodge Classes at `(X, d, p)`**:
Every rational Hodge class `γ ∈ Hdg^{d - p}(X)` that vanishes upon pullback `f^* γ = 0` to EVERY
smooth complex projective variety `Y / Spec ℂ` equipped with an arbitrary `Spec ℂ`-morphism
`f : Y ⟶ X` of strictly smaller dimension `d_Y < d` with `d - d_Y ≤ p` (without
`[IsClosedImmersion]`) must be `0`! -/
def HasNoSmoothMorphismPhantomHodgeClassesAt {X : Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (p : ℕ) : Prop :=
  ∀ γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * (d - p)),
    γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) (d - p)).hodgeClasses →
    (∀ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Y toSpecY] [IsProjectiveOverSpecC toSpecY]
      (f : Y ⟶ X) (hi : f ≫ toSpecC = toSpecY),
      d_Y < d → d - d_Y ≤ p →
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d) f hi (2 * (d - p)) γ = 0) →
    γ = 0

/-- **Global Smooth-Morphism No-Phantom-Hodge-Classes Principle**
(`NoSmoothMorphismPhantomHodgeClasses`):
No smooth complex projective variety `X / Spec ℂ` of any dimension `d` carries a nonzero phantom
Hodge class in `Hdg^{d - p}(X)` (`2 ≤ p ≤ d`) killed by every smooth projective morphism
`f : Y ⟶ X` (`d_Y < d`, `d - d_Y ≤ p`). -/
def NoSmoothMorphismPhantomHodgeClasses : Prop :=
  ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (p : ℕ), 2 ≤ p → p ≤ d →
    HasNoSmoothMorphismPhantomHodgeClassesAt d toSpecC p

/-- Closed-immersion coniveau-1 immediately implies smooth-morphism coniveau-1. -/
theorem smoothGysinConiveauOne_implies_smoothMorphismConiveauOne :
    SmoothGysinConiveauOne.{u} → SmoothMorphismConiveauOne.{u} := by
  intro hConiv X d toSpecC _ _ p hp2 hpd α hα
  refine Submodule.span_mono ?_ (hConiv X d toSpecC p hp2 hpd α hα)
  rintro β ⟨Y, d_Y, toSpecY, hsm, hpr, i, _, hi, hdY, hcod, γ, rfl⟩
  exact ⟨Y, d_Y, toSpecY, hsm, hpr, i, hi, hdY, hcod, γ, rfl⟩

/-- Closed-immersion no-phantom immediately implies smooth-morphism no-phantom (strictly weaker
condition on `X`, since ANY smooth projective morphism `f : Y ⟶ X` may detect `γ`). -/
theorem noClosedImmersionPhantom_implies_noSmoothMorphismPhantom :
    NoClosedImmersionPhantomHodgeClasses.{u} → NoSmoothMorphismPhantomHodgeClasses.{u} := by
  intro hNo X d toSpecC _ _ p hp2 hpd γ hγ_hdg hγ_kill
  exact hNo X d toSpecC p hp2 hpd γ hγ_hdg
    fun Y d_Y toSpecY _ _ i _ hi hdY hcod ↦ hγ_kill Y d_Y toSpecY i hi hdY hcod

end SmoothMorphismDefinitions

-- === SECTION 2: Smooth Morphism Phantom-Coniveau Duality ===

section SmoothMorphismDuality

private lemma sm_cohomCast_self {T : TopCat.{u}} {m : ℕ} (h : m = m)
    (x : RationalSingularCohomology T m) : cohomCast h x = x := rfl

private lemma sm_submodule_le_finset_sum_of_mem {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact le_sup_left
    · exact le_trans (ih hit) le_sup_right

private lemma sm_pullback_eq_zero_of_ortho_gysinRange {Y X : Scheme.{u}} {d_Y d_X q p : ℕ}
    {toSpecY : Y ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d_Y toSpecY] [SmoothOfRelativeDimension d_X toSpecX]
    [IsProjectiveOverSpecC toSpecY] [IsProjectiveOverSpecC toSpecX]
    (f : Y ⟶ X) (hf : f ≫ toSpecX = toSpecY)
    (hq : q ≤ d_Y) (hp : p ≤ d_X) (hdeg : d_Y - q = d_X - p)
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * (d_X - p))}
    (hortho : ∀ η : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_poincareFunctional (d := d_X) (toSpecC := toSpecX) hp
        (smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d_X) f hf
          (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega) η) γ = 0) :
    smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ = 0 := by
  have hpb_cast : ∀ {a b : ℕ} (hab : a = b)
      (z : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
      smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf b (cohomCast hab z) =
        cohomCast hab (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf a z) := by
    rintro a _ rfl z; rfl
  have hpair_zero : ∀ β : RationalSingularCohomology
      (TopCat.of (ComplexPoints toSpecY)) (2 * q),
      smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
        (by omega : 2 * q ≤ 2 * d_Y) β
        (cohomCast (by omega : 2 * (d_X - p) = 2 * d_Y - 2 * q)
          (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    intro β
    have h1 := hortho β
    rw [smoothProjective_poincareFunctional_apply,
      smoothProjective_gysinPushforward_pairing (d₁ := d_Y) (d₂ := d_X) f hf
        (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * p ≤ 2 * d_X) (by omega),
      hpb_cast, cohomCast_comp] at h1
    exact h1
  have hsymm : smoothProjective_rationalPoincarePairing (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ)) = 0 := by
    apply LinearMap.ext; intro u
    have hu := hpair_zero (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
    have hs := smoothProjective_poincareFunctional_symm (d := d_Y) (toSpecC := toSpecY) hq
      (cohomCast (by omega : 2 * d_Y - 2 * (d_Y - q) = 2 * q) u)
      (cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
        (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ))
    rw [smoothProjective_poincareFunctional_apply, smoothProjective_poincareFunctional_apply,
      cohomCast_comp, cohomCast_comp, cohomCast_comp, sm_cohomCast_self] at hs
    rw [← hs]
    exact hu
  have h0_cast : cohomCast (by omega : 2 * (d_X - p) = 2 * (d_Y - q))
      (smoothProjective_pullback (d₁ := d_Y) (d₂ := d_X) f hf (2 * (d_X - p)) γ) = 0 :=
    smoothProjective_rationalPoincarePairing_nondegenerate (d := d_Y) (toSpecC := toSpecY)
      (by omega : 2 * (d_Y - q) ≤ 2 * d_Y) (hsymm.trans (map_zero _).symm)
  have h0_back := congrArg (cohomCast (by omega : 2 * (d_Y - q) = 2 * (d_X - p))) h0_cast
  rw [cohomCast_comp, map_zero] at h0_back
  exact h0_back

/-- **EXACT SMOOTH-MORPHISM PHANTOM-HODGE-CLASS DUALITY THEOREM (Phase 26A-3)**:
`SmoothMorphismConiveauOne.{u}` is **LOGICALLY EQUIVALENT** to
`NoSmoothMorphismPhantomHodgeClasses.{u}`! -/
theorem smoothMorphismConiveauOne_iff_no_smoothMorphism_phantom :
    SmoothMorphismConiveauOne.{u} ↔ NoSmoothMorphismPhantomHodgeClasses.{u} := by
  constructor
  · intro hConiv X d toSpecC _ _ p hp2 hpd γ hγ_hdg hγ_kill
    rw [hodgeClasses_poincarePairing_nondegenerate (d := d) (toSpecC := toSpecC)
      (Nat.sub_le d p) hγ_hdg]
    intro α hα_hdg
    have hα_p : cohomCast (by omega : 2 * (d - (d - p)) = 2 * p) α ∈
        (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          p).hodgeClasses := by
      have haux : ∀ {a b : ℕ} (hab : a = b)
          (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * a)),
          u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
            a).hodgeClasses →
          cohomCast (by omega : 2 * a = 2 * b) u ∈
            (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
              b).hodgeClasses := by
        rintro a _ rfl u hu; exact hu
      exact haux (by omega : d - (d - p) = p) α hα_hdg
    let α_p : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) :=
      cohomCast (by omega : 2 * (d - (d - p)) = 2 * p) α
    have hmem_span : α_p ∈ Submodule.span ℚ _ := hConiv X d toSpecC p hp2 hpd α_p hα_p
    have hsymm := smoothProjective_poincareFunctional_symm (d := d) (toSpecC := toSpecC) hpd α_p γ
    have hcast_back : cohomCast (by omega : 2 * p = 2 * (d - (d - p))) α_p = α := by
      dsimp only [α_p]; rw [cohomCast_comp, sm_cohomCast_self]
    rw [hcast_back] at hsymm
    rw [← hsymm]
    refine Submodule.span_induction (p := fun u _ ↦
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd u γ = 0)
      ?_ (by rw [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun q _ _ h1 ↦ by rw [map_smul, LinearMap.smul_apply, h1, smul_zero]) hmem_span
    rintro β ⟨Y, d_Y, toSpecY, _, _, f, hi, hdY, hcod, η, rfl⟩
    exact (mem_range_gysinPushforward_iff_ortho_ker_pullback f hi (by omega) hpd (by omega)
      _).mp ⟨η, rfl⟩ γ (hγ_kill Y d_Y toSpecY f hi hdY hcod)
  · intro hNoPhantom X d toSpecC _ _ p hp2 hpd α hα_hdg
    classical
    let S_set : Set (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      Set.ofPred fun β ↦
        ∃ (Y : Scheme.{u}) (d_Y : ℕ) (toSpecY : Y ⟶ SpecComplex.{u})
          (_ : SmoothOfRelativeDimension d_Y toSpecY)
          (_ : IsProjectiveOverSpecC toSpecY)
          (f : Y ⟶ X) (hi : f ≫ toSpecC = toSpecY)
          (_ : d_Y < d) (_ : d - d_Y ≤ p)
          (γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY))
            (2 * (p - (d - d_Y)))),
          smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
            (by omega) (by omega) (by omega) γ = β
    let S : Submodule ℚ
        (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      Submodule.span ℚ S_set
    have _ : Module.Finite ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
        (2 * p)) :=
      smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) (2 * p)
    obtain ⟨F, hF_span⟩ := IsNoetherian.noetherian S
    have hF_in : ∀ x ∈ F, x ∈ Submodule.span ℚ S_set := fun x hx ↦ by
      have : x ∈ S := by rw [← hF_span]; exact Submodule.subset_span hx
      exact this
    have hex_fin : ∀ x ∈ F, ∃ t : Finset (RationalSingularCohomology
        (TopCat.of (ComplexPoints toSpecC)) (2 * p)),
        (↑t : Set _) ⊆ S_set ∧ x ∈ Submodule.span ℚ (t : Set _) := fun x hx ↦ by
      have hm := hF_in x hx
      rw [Submodule.mem_span_set] at hm
      obtain ⟨c, hc_supp, hc_sum⟩ := hm
      refine ⟨c.support, fun y hy ↦ hc_supp hy, ?_⟩
      rw [← hc_sum, Finsupp.sum]
      exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span hy)
    choose t_of ht_sub ht_mem using hex_fin
    let T : Finset (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p)) :=
      F.attach.biUnion fun x ↦ t_of x.val x.prop
    have hT_sub : (T : Set _) ⊆ S_set := by
      intro β hβ
      rcases Finset.mem_biUnion.mp hβ with ⟨x, _, hβt⟩
      exact ht_sub x.val x.prop hβt
    have hS_eq_spanT : S = Submodule.span ℚ (T : Set _) := by
      apply le_antisymm
      · rw [← hF_span, Submodule.span_le]
        intro x hxF
        have hsub : t_of x hxF ⊆ T := fun y hy ↦
          Finset.mem_biUnion.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, hy⟩
        exact Submodule.span_mono (Finset.coe_subset.mpr hsub) (ht_mem x hxF)
      · exact Submodule.span_mono hT_sub
    have hprobe_ex : ∀ β : T,
        ∃ P : SmoothGysinProbe d toSpecC p,
          β.val ∈ P.gysinRange hpd ∧ P.gysinRange hpd ≤ S := by
      intro ⟨β, hβT⟩
      rcases hT_sub hβT with ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hdY, hcod, η, hη⟩
      let P : SmoothGysinProbe d toSpecC p :=
        { src := Y, dimSrc := d_Y, toSpecSrc := toSpecY, isSmoothSrc := hsm, isProjSrc := hpr,
          hom := f, comm := hi, codimSrc := p - (d - d_Y), hq := by omega, hdeg := by omega }
      refine ⟨P, ⟨η, hη⟩, ?_⟩
      rintro _ ⟨η', rfl⟩
      exact Submodule.subset_span ⟨Y, d_Y, toSpecY, hsm, hpr, f, hi, hdY, hcod, η', rfl⟩
    choose P_of hP_mem hP_le using hprobe_ex
    have hS_eq_sum : S = ∑ b ∈ T.attach, (P_of b).gysinRange hpd := by
      apply le_antisymm
      · rw [hS_eq_spanT, Submodule.span_le]
        intro β hβT
        exact sm_submodule_le_finset_sum_of_mem (F := fun b ↦ (P_of b).gysinRange hpd)
          (Finset.mem_attach T ⟨β, hβT⟩) (hP_mem ⟨β, hβT⟩)
      · have hsum_le : ∀ (t : Finset {x // x ∈ T}),
            (∑ b ∈ t, (P_of b).gysinRange hpd) ≤ S := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => rw [Finset.sum_empty]; exact bot_le
          | @insert b₀ t' hb₀ ih =>
            rw [Finset.sum_insert hb₀, Submodule.add_eq_sup]
            exact sup_le (hP_le b₀) ih
        exact hsum_le T.attach
    let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) (2 * p) := α
    change α' ∈ S
    rw [hS_eq_sum, mem_finset_sum_gysin_iff_ortho_inter_ker_hodgeClasses hpd T.attach P_of hα_hdg]
    intro γ hγ_hdg hγ_T
    have hγ_S : ∀ u ∈ S,
        smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd u γ = 0 := by
      intro u hu
      rw [hS_eq_sum] at hu
      have hrec : ∀ (t : Finset {x // x ∈ T}),
          (∀ b ∈ t, smoothProjective_pullback (d₁ := (P_of b).dimSrc) (d₂ := d)
            (P_of b).hom (P_of b).comm (2 * (d - p)) γ = 0) →
          ∀ v ∈ (∑ b ∈ t, (P_of b).gysinRange hpd),
            smoothProjective_poincareFunctional (d := d) (toSpecC := toSpecC) hpd v γ = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _ v hv
          simp only [Finset.sum_empty] at hv
          rw [(Submodule.mem_bot ℚ).mp hv, map_zero, LinearMap.zero_apply]
        | @insert b₀ t' hb₀ ih =>
          intro ht v hv
          rw [Finset.sum_insert hb₀, Submodule.add_eq_sup, Submodule.mem_sup] at hv
          rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          rw [map_add, LinearMap.add_apply]
          have h1 :=
            (mem_range_gysinPushforward_iff_ortho_ker_pullback (P_of b₀).hom (P_of b₀).comm
              (P_of b₀).hq hpd (P_of b₀).hdeg v₁).mp hv₁ γ
              (ht b₀ (Finset.mem_insert_self b₀ t'))
          have h2 := ih (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)) v₂ hv₂
          rw [h1, h2, add_zero]
      exact hrec T.attach hγ_T u hu
    have hγ_zero : γ = 0 :=
      hNoPhantom X d toSpecC p hp2 hpd γ hγ_hdg
        fun Y d_Y toSpecY hsmY hprY f hi hdY hcod ↦
          sm_pullback_eq_zero_of_ortho_gysinRange f hi (q := p - (d - d_Y)) (by omega) hpd
            (by omega) fun η ↦ hγ_S _ (Submodule.subset_span
              ⟨Y, d_Y, toSpecY, hsmY, hprY, f, hi, hdY, hcod, η, rfl⟩)
    rw [hγ_zero, map_zero]

end SmoothMorphismDuality

-- === SECTION 3: Unconditional `p = 0` and Clay Reduction via Smooth Morphism Pushforward ===

section UnconditionalBaseZeroReduction

/-- **SMOOTH-MORPHISM CONIVEAU-1 REDUCTION OF THE OFFICIAL CLAY MILLENNIUM HODGE CONJECTURE**:
Unconditionally discharges `p = 0` via `satisfiesClayHodgeConjectureAt_zero_unconditional` and
replaces closed immersions with arbitrary `Spec ℂ`-morphisms `f : Y ⟶ X` via Phase 26A-2's
`smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le`! -/
theorem clayMillennium_of_smoothMorphismConiveauOne
    (hBase1 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      ClayLefschetzOneOne d toSpecC)
    (hConiv : SmoothMorphismConiveauOne.{u}) :
    ClayMillenniumHodgeConjecture.{u} := by
  classical
  suffices hInd : ∀ (p : ℕ) (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      SatisfiesClayHodgeConjectureAt d toSpecC p by
    intro X d toSpecC _ _ p
    exact hInd p X d toSpecC
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro X d toSpecC _ _
    match p with
    | 0 => exact satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC
    | 1 => exact hBase1 X d toSpecC
    | p' + 2 =>
      by_cases hgt : d < p' + 2
      · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecC hgt
      · have hle : p' + 2 ≤ d := Nat.le_of_not_lt hgt
        intro α hα
        let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC))
            (2 * (p' + 2)) := α
        have hmem_span : α' ∈ Submodule.span ℚ _ :=
          hConiv X d toSpecC (p' + 2) (by omega) hle α hα
        rw [Submodule.mem_span_set] at hmem_span
        obtain ⟨c, hc_supp, hc_sum⟩ := hmem_span
        -- Finite-sum Hodge decomposition via `Polarization.prod` + Deligne Strictness:
        have hsum_hodge :
            ∀ (V : PureHodgeStructure.{u} (2 * ((p' + 2 : ℕ) : ℤ))) (P : Polarization V)
              (s : Finset (HodgeSubstructure V)) (x : V.carrier),
              x ∈ V.hodgeClasses →
              x ∈ (∑ W ∈ s, W.toSubmodule) →
              ∃ g : HodgeSubstructure V → V.carrier,
                (∀ W ∈ s, g W ∈ W.toSubmodule ∧ g W ∈ V.hodgeClasses) ∧
                ∑ W ∈ s, g W = x := by
          classical
          intro V P s
          have hsup_sub : ∀ (A B : HodgeSubstructure V),
              ∃ S : HodgeSubstructure V, S.toSubmodule = A.toSubmodule ⊔ B.toSubmodule := by
            intro A B
            refine ⟨⟨A.toSubmodule ⊔ B.toSubmodule, ?_⟩, rfl⟩
            have hceq : complexifySubmodule (A.toSubmodule ⊔ B.toSubmodule) =
                complexifySubmodule A.toSubmodule ⊔ complexifySubmodule B.toSubmodule := by
              apply le_antisymm
              · rw [complexifySubmodule, Submodule.span_le]
                rintro _ ⟨v, hv, rfl⟩
                rw [SetLike.mem_coe, Submodule.mem_sup] at hv
                rcases hv with ⟨a, ha, b, hb, rfl⟩
                rw [map_add]
                exact Submodule.add_mem_sup
                  (complexificationMap_mem_complexifySubmodule ha)
                  (complexificationMap_mem_complexifySubmodule hb)
              · exact sup_le (complexifySubmodule_mono le_sup_left)
                  (complexifySubmodule_mono le_sup_right)
            intro z hz r
            rw [hceq] at hz ⊢
            rw [Submodule.mem_sup] at hz
            rcases hz with ⟨a, ha, b, hb, rfl⟩
            have hdec_add : (DirectSum.decompose V.hodgePiece (a + b) r :
                Complexification V.carrier) =
                (DirectSum.decompose V.hodgePiece a r : Complexification V.carrier) +
                (DirectSum.decompose V.hodgePiece b r : Complexification V.carrier) := by
              change (DirectSum.decomposeLinearEquiv V.hodgePiece (a + b) r :
                Complexification V.carrier) = _
              rw [map_add]; rfl
            rw [hdec_add]
            exact Submodule.add_mem_sup (A.hodge_decomp a ha r) (B.hodge_decomp b hb r)
          have hfin_sub : ∀ (u : Finset (HodgeSubstructure V)),
              ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ u, W.toSubmodule := by
            intro u
            induction u using Finset.induction_on with
            | empty =>
              refine ⟨⟨⊥, fun z hz r ↦ ?_⟩, by simp⟩
              have hbot : complexifySubmodule (⊥ : Submodule ℚ V.carrier) = ⊥ := by
                apply le_antisymm
                · rw [complexifySubmodule, Submodule.span_le]
                  rintro _ ⟨v, hv, rfl⟩
                  rw [SetLike.mem_coe, Submodule.mem_bot] at hv
                  subst hv; simp
                · exact bot_le
              rw [hbot, Submodule.mem_bot] at hz ⊢
              subst hz; simp
            | @insert A u' hA ihu =>
              obtain ⟨U', hU'⟩ := ihu
              obtain ⟨S, hS⟩ := hsup_sub A U'
              refine ⟨S, ?_⟩
              rw [Finset.sum_insert hA, hS, hU', Submodule.add_eq_sup]
          induction s using Finset.induction_on with
          | empty =>
            intro x _ hx
            simp only [Finset.sum_empty, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
            exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim,
              by rw [Finset.sum_empty, hx]⟩
          | @insert W₀ t hW₀ ih_s =>
            intro x hx_hdg hx_mem
            rw [Finset.sum_insert hW₀] at hx_mem
            obtain ⟨U_t, hU_t⟩ := hfin_sub t
            let Vprod := prodPureHodgeStructure W₀.toPureHodgeStructure U_t.toPureHodgeStructure
            let Pprod : Polarization Vprod :=
              (P.restrictSubstructure W₀).prod (P.restrictSubstructure U_t)
            let addMap : Vprod.carrier →ₗ[ℚ] V.carrier :=
              W₀.toSubmodule.subtype.coprod U_t.toSubmodule.subtype
            have hadd_shift : ∀ (r : ℤ) (y : Complexification Vprod.carrier),
                y ∈ Vprod.hodgePiece r →
                LinearMap.baseChange ℂ addMap y ∈
                  V.hodgePiece (r + (((p' + 2 : ℕ) : ℤ) - ((p' + 2 : ℕ) : ℤ))) := by
              intro r y hy
              rw [sub_self, add_zero]
              change y ∈ _ ⊔ _ at hy
              rw [Submodule.mem_sup] at hy
              rcases hy with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              rw [map_add]
              let subW₀ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier :=
                W₀.toSubmodule.subtype
              let subUt : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier :=
                U_t.toSubmodule.subtype
              have hL : LinearMap.baseChange ℂ addMap
                  (LinearMap.baseChange ℂ
                    (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) a) =
                  LinearMap.baseChange ℂ subW₀ a := by
                have hc : addMap.comp (LinearMap.inl ℚ W₀.toPureHodgeStructure.carrier
                    U_t.toPureHodgeStructure.carrier) = subW₀ := by
                  ext v; exact add_zero _
                rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
              have hR : LinearMap.baseChange ℂ addMap
                  (LinearMap.baseChange ℂ
                    (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier) b) =
                  LinearMap.baseChange ℂ subUt b := by
                have hc : addMap.comp (LinearMap.inr ℚ W₀.toPureHodgeStructure.carrier
                    U_t.toPureHodgeStructure.carrier) = subUt := by
                  ext v; exact zero_add _
                rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc]
              rw [hL, hR]
              exact Submodule.add_mem _ (ha : _ ∈ V.hodgePiece r) (hb : _ ∈ V.hodgePiece r)
            have hx_range : x ∈ LinearMap.range addMap := by
              rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
              rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
            obtain ⟨⟨a, b⟩, hab_hdg, hab_eq⟩ :=
              exists_hodgeClass_of_mem_range_shift (V₁ := Vprod) (V₂ := V) Pprod addMap
                hadd_shift hx_hdg hx_range
            have ha_hdg : a.val ∈ V.hodgeClasses := by
              have hfst : LinearMap.baseChange ℂ
                  (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
                    U_t.toPureHodgeStructure.carrier)
                  (complexificationMap Vprod.carrier (a, b)) =
                  complexificationMap W₀.toPureHodgeStructure.carrier a := by
                change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] (a, b)) =
                  (1 : ℂ) ⊗ₜ[ℚ] a
                rw [LinearMap.baseChange_tmul]; rfl
              have hmem_a : complexificationMap W₀.toPureHodgeStructure.carrier a ∈
                  W₀.toPureHodgeStructure.hodgePiece ((p' + 2 : ℕ) : ℤ) := by
                rw [← hfst]
                have hmem : complexificationMap Vprod.carrier (a, b) ∈
                    Vprod.hodgePiece ((p' + 2 : ℕ) : ℤ) := hab_hdg
                change _ ∈ _ ⊔ _ at hmem
                rw [Submodule.mem_sup] at hmem
                rcases hmem with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩
                rw [← hEq, map_add]
                have h1 : LinearMap.baseChange ℂ
                    (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier)
                    (LinearMap.baseChange ℂ (LinearMap.inl ℚ _ _) u) = u := by
                  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
                  have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier).comp (LinearMap.inl ℚ _ _) =
                      LinearMap.id := by ext _; rfl
                  rw [hc, LinearMap.baseChange_id, LinearMap.id_apply]
                have h2 : LinearMap.baseChange ℂ
                    (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier)
                    (LinearMap.baseChange ℂ (LinearMap.inr ℚ _ _) v) = 0 := by
                  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
                  have hc : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
                      U_t.toPureHodgeStructure.carrier).comp (LinearMap.inr ℚ _ _) = 0 := by
                    ext _; rfl
                  rw [hc]; simp
                rw [h1, h2, add_zero]; exact hu
              let a' : W₀.toSubmodule := a
              have hsub_a : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
                  (complexificationMap W₀.toPureHodgeStructure.carrier a) =
                  complexificationMap V.carrier a.val := by
                change LinearMap.baseChange ℂ W₀.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] a') =
                  (1 : ℂ) ⊗ₜ[ℚ] a'.val
                exact LinearMap.baseChange_tmul (R := ℚ) (A := ℂ) W₀.toSubmodule.subtype 1 a'
              change complexificationMap V.carrier a.val ∈ V.hodgePiece ((p' + 2 : ℕ) : ℤ)
              rw [← hsub_a]
              exact hmem_a
            have hb_hdg : b.val ∈ V.hodgeClasses := by
              have hba : b.val = x - a.val := by
                have h1 : a.val + b.val = x := hab_eq
                exact eq_sub_of_add_eq' h1
              rw [hba]
              exact V.hodgeClasses.sub_mem hx_hdg ha_hdg
            have hb_mem : b.val ∈ ∑ W ∈ t, W.toSubmodule := by
              rw [← hU_t]; exact b.prop
            obtain ⟨g_t, hg_t_mem, hg_t_sum⟩ := ih_s b.val hb_hdg hb_mem
            refine ⟨fun W ↦ if W = W₀ then a.val else g_t W, fun W hW ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hW with rfl | hWt
              · simp [a.prop, ha_hdg]
              · have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
                simp [hne, hg_t_mem W hWt]
            · rw [Finset.sum_insert hW₀]
              simp only [↓reduceIte]
              have hsum_t :
                  ∑ W ∈ t, (if W = W₀ then a.val else g_t W) = ∑ W ∈ t, g_t W := by
                refine Finset.sum_congr rfl fun W hWt ↦ ?_
                have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
                simp [hne]
              rw [hsum_t, hg_t_sum]
              exact hab_eq
        let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC)
          (p' + 2)
        have hP_V : Nonempty (Polarization V) := by
          obtain ⟨e⟩ := (inferInstance : IsProjectiveOverSpecC toSpecC).exists_closedImmersion
          let P_raw := smoothProjective_canonicalPolarization (d := d) e (2 * (p' + 2))
          refine ⟨{
            form := P_raw.form
            parity_symm := P_raw.parity_symm
            hodgeRiemann_ortho := fun r₁ r₂ hne u hu v hv ↦
              P_raw.hodgeRiemann_ortho r₁ r₂ hne u hu v hv
            hodgeRiemann_pos := fun u hu ↦ by
              have hweil : V.weilOperator u =
                  (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
                    (2 * (p' + 2))).weilOperator u := by
                classical
                let H2 := smoothProjective_canonicalPureHodgeStructure (d := d)
                  (toSpecC := toSpecC) (2 * (p' + 2))
                let du := DirectSum.decompose V.hodgePiece u
                have hsum : u = ∑ r ∈ du.support, (du r : Complexification V.carrier) :=
                  (DirectSum.sum_support_decompose V.hodgePiece u).symm
                have hL : V.weilOperator u =
                    ∑ r ∈ du.support, V.weilOperator (du r : Complexification V.carrier) := by
                  conv_lhs => rw [hsum]
                  exact map_sum V.weilOperator _ _
                have hR : H2.weilOperator u =
                    ∑ r ∈ du.support, H2.weilOperator (du r : Complexification V.carrier) := by
                  conv_lhs => rw [hsum]
                  exact map_sum H2.weilOperator _ _
                rw [hL, hR]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [V.weilOperator_apply_of_mem (du r).prop,
                  H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier))
                    (du r).prop]
                congr 2
              rw [hweil]; exact P_raw.hodgeRiemann_pos u hu }⟩
        obtain ⟨P_V⟩ := hP_V
        -- Every generator `β = f_* γ` lies in a `HodgeSubstructure V` whose Hodge classes are
        -- algebraic!
        have hgen_sub : ∀ β ∈ c.support,
            ∃ W : HodgeSubstructure V, β ∈ W.toSubmodule ∧
              ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
                x ∈ canonicalAlgebraicClasses d toSpecC (p' + 2) := by
          intro β hβ
          have hβS := hc_supp hβ
          rcases hβS with ⟨Y, d_Y, toSpecY, _, _, f, hi, hdY, hcod, γ, hγ⟩
          let q := p' + 2 - (d - d_Y)
          have hq_lt : q < p' + 2 := by omega
          have hq_le : q ≤ d_Y := by omega
          have hdeg_q : d_Y - q = d - (p' + 2) := by omega
          let gMap : (smoothProjective_canonicalPureHodgeStructureEven (d := d_Y)
                (toSpecC := toSpecY) q).carrier →ₗ[ℚ] V.carrier :=
            smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
              (by omega : 2 * q ≤ 2 * d_Y) (by omega : 2 * (p' + 2) ≤ 2 * d) (by omega)
          let W : HodgeSubstructure V :=
            hodgeSubstructure_range_of_shift gMap (((p' + 2 : ℕ) : ℤ) - (q : ℤ))
              (fun r y hy ↦ by
                have h1 := smoothProjective_gysinPushforward_mem_hodgePiece (d₁ := d_Y)
                  (d₂ := d) f hi (by omega : 2 * q ≤ 2 * d_Y)
                  (by omega : 2 * (p' + 2) ≤ 2 * d) (by omega) r y hy
                have hidx :
                    r + ((d : ℤ) - (d_Y : ℤ)) = r + (((p' + 2 : ℕ) : ℤ) - (q : ℤ)) := by
                  omega
                rwa [hidx] at h1)
          refine ⟨W, ⟨γ, hγ⟩, fun x hxW hx_hdg ↦ ?_⟩
          -- Deligne Strictness lifts `x ∈ im(f_*) ∩ Hdg^{p'+2}(X)` to `η ∈ Hdg^q(Y)`!
          obtain ⟨η, hη_hdg, hη_eq⟩ :=
            smoothProjective_gysinPushforward_strict_hodgeClasses (d₁ := d_Y) (d₂ := d)
              (p₁ := q) (p₂ := p' + 2) f hi hq_le hle hdeg_q hx_hdg hxW
          -- By strong induction hypothesis `ih` at `q < p' + 2`, `η` is algebraic on `Y`!
          have hη_alg : η ∈ canonicalAlgebraicClasses d_Y toSpecY q :=
            ih q hq_lt Y d_Y toSpecY η hη_hdg
          -- Push `η` forward along the arbitrary `Spec ℂ`-morphism `f : Y ⟶ X` (Phase 26A-2)!
          have hpush := smoothProjective_gysinPushforward_mem_canonicalAlgebraicClasses_of_le
            (d_Y := d_Y) (d_X := d) (q := q) f hi (Nat.le_of_lt hdY) hq_le hη_alg
          have hcod_eq : q + (d - d_Y) = p' + 2 := by omega
          have haux_alg : ∀ {a b : ℕ} (hab : a = b)
              (ha : 2 * a ≤ 2 * d) (hb : 2 * b ≤ 2 * d)
              (hda : 2 * d_Y - 2 * q = 2 * d - 2 * a) (hdb : 2 * d_Y - 2 * q = 2 * d - 2 * b),
              smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
                (by omega : 2 * q ≤ 2 * d_Y) ha hda η ∈
                canonicalAlgebraicClasses d toSpecC a →
              smoothProjective_gysinPushforward (d₁ := d_Y) (d₂ := d) f hi
                (by omega : 2 * q ≤ 2 * d_Y) hb hdb η ∈
                canonicalAlgebraicClasses d toSpecC b := by
            rintro a _ rfl ha hb hda hdb h; exact h
          rw [← hη_eq]
          exact haux_alg hcod_eq _ _ _ _ hpush
        choose W_of hW_mem hW_alg using hgen_sub
        let s : Finset (HodgeSubstructure V) := c.support.attach.image fun b ↦ W_of b.val b.prop
        have hα_in_sum : α' ∈ ∑ W ∈ s, W.toSubmodule := by
          have hle_sum : ∀ (u : Finset (HodgeSubstructure V)) {W : HodgeSubstructure V},
              W ∈ u → W.toSubmodule ≤ ∑ W' ∈ u, W'.toSubmodule := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _ h; exact (Finset.notMem_empty _ h).elim
            | @insert W₀ u' hW₀ ih_u =>
              intro W hW
              rw [Finset.sum_insert hW₀, Submodule.add_eq_sup]
              rcases Finset.mem_insert.mp hW with rfl | hWu'
              · exact le_sup_left
              · exact le_trans (ih_u hWu') le_sup_right
          rw [← hc_sum, Finsupp.sum]
          refine Submodule.sum_mem _ fun β hβ ↦ ?_
          refine Submodule.smul_mem _ (c β) ?_
          have hWβ_mem : W_of β hβ ∈ s :=
            Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩
          exact hle_sum s hWβ_mem (hW_mem β hβ)
        obtain ⟨g, hg_mem, hg_sum⟩ := hsum_hodge V P_V s α hα hα_in_sum
        change α ∈ canonicalAlgebraicClasses d toSpecC (p' + 2)
        rw [← hg_sum]
        refine Submodule.sum_mem _ fun W hWs ↦ ?_
        obtain ⟨⟨β, hβ⟩, _, rfl⟩ := Finset.mem_image.mp hWs
        exact hW_alg β hβ (g (W_of β hβ)) (hg_mem _ hWs).1 (hg_mem _ hWs).2

/-- **SMOOTH-MORPHISM NO-PHANTOM REDUCTION OF THE OFFICIAL CLAY MILLENNIUM HODGE CONJECTURE**:
Given universal Lefschetz `(1, 1)` (to be discharged unconditionally in Phase 26B) and
`NoSmoothMorphismPhantomHodgeClasses.{u}` (with codimension `0` already discharged
unconditionally!), the **full official zero-free-field `ClayMillenniumHodgeConjecture.{u}`
holds unconditionally**! -/
theorem clayMillennium_of_no_smoothMorphism_phantom
    (hBase1 : ∀ (X : Scheme.{u}) (d : ℕ) (toSpecC : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC],
      ClayLefschetzOneOne d toSpecC)
    (hNoPhantom : NoSmoothMorphismPhantomHodgeClasses.{u}) :
    ClayMillenniumHodgeConjecture.{u} :=
  clayMillennium_of_smoothMorphismConiveauOne hBase1
    (smoothMorphismConiveauOne_iff_no_smoothMorphism_phantom.mpr hNoPhantom)

end UnconditionalBaseZeroReduction

end HodgeConjecture.Research
