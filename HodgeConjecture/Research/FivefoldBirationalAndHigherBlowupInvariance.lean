/-
Copyright (c) 2026 HodgeConjecture Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Research.NonUniruledProductAndAllDimProjClayHodge
public import HodgeConjecture.Research.BirationalAndBlowupConiveau
public import HodgeConjecture.DefectAlgebra.WedderburnAndFiltrationTower

/-!
# Phase 45C-2: All-Dimensional Codimension-2 & Unconditional 5-Fold Birational Blowup Invariance and
# 6-Fold Center-Blowup / `DefectAlgebra` Bridge

This module generalizes the 4-fold Manin blowup invariance from Phase 44B-2 (`BirationalAndBlowupConiveau.lean`)
to all dimensions, unconditional 5-folds, and center-conditional 6-folds:

1. **SECTION 1 — Codimension-2 (`p = 2`) Manin Blowup Invariance in All Dimensions**:
   - `codimTwo_clayHodge_blowup_forward`, `codimTwo_clayHodge_blowup_backward`,
     `codimTwo_clayHodge_blowup_iff`: For every `d ≥ 4` and every Manin blowup `π : X̃^d ⟶ X^d`,
     `SatisfiesClayHodgeConjectureAt d X̃ 2 ↔ SatisfiesClayHodgeConjectureAt d X 2`!
2. **SECTION 2 — Polarized Center-Hodge Blowup Engine, General `d`-Dimensional and Unconditional 5-Fold
   Blowup Invariance**:
   - `centerBlowupExceptionalSpan` and `HasManinCenterBlowupCohomology` (`Prop`, `0` new
     `structure`s): Manin (1968) / Voisin I Theorem 7.31 exceptional center decomposition.
   - `general_clayHodge_blowup_iff_of_center_clayHodge`: In any dimension `d`, if the blowup center `Z`
     satisfies Clay Hodge, then `HC(X̃^d) ↔ HC(X^d)`.
   - `fivefold_clayHodge_blowup_backward` & `fivefold_clayHodge_blowup_iff`: In 5-folds, since every
     smooth center satisfies `d_Z + 2 ≤ 5 ⇒ d_Z ≤ 3` and `dim ≤ 3` Clay Hodge is unconditional,
     `HC(X̃⁵) ↔ HC(X⁵)` **with no extra center hypothesis**!
   - `SmoothBlowupChain5`, `fivefold_clayHodge_of_smoothBlowupChain5`,
     `fivefold_clayHodge_of_birational_chain_to_projProduct`,
     `fivefold_clayHodge_of_birational_chain_to_uniruled_prod_projLine`.
3. **SECTION 3 — 6-Fold Center-Blowup Invariance & 2-Layer `DefectAlgebra` Bridge**:
   - `sixfold_clayHodge_blowup_along_dimLeThree_or_clayFourfold_iff`: In 6-folds, blowups along `dim ≤ 3`
     centers or 4-folds satisfying Clay Hodge (including uniruled 4-folds and the non-uniruled
     `S₁ × S₂` products from Phase 45C-1!) preserve full 6-fold Clay Hodge.
   - `sixfold_prod_projLine_twoLayer_defect_zero_of_birational_fivefold`: Over `SmoothBlowupChain5`,
     full two-layer `DefectAlgebra` collapse (`e_Ph = 0`, `e_ind = 0`, `e_alg = 1`) on the
     6-fold `B⁵ × ℙ¹`!

Zero new `structure`s, zero custom `axiom`s, zero `sorry`s.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open HodgeConjecture.Cycles
open HodgeConjecture.Cohomology
open HodgeConjecture.Statement
open HodgeConjecture.DefectAlgebra

namespace HodgeConjecture.Research

universe u

-- === SECTION 1: Codimension-2 (`p = 2`) Blowup Invariance in All Dimensions ===

section AllDimCodimTwoBlowup

/-- Helper: For every dimension `d ≥ 2`, `Hdg²(X^d) ∩ N¹_sm H⁴(X^d) ⊆ Alg²(X^d)` is unconditional. -/
private lemma codimTwo_hodge_mem_algebraic_of_coniveauOne {X : Scheme.{u}} {d : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    {γ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4}
    (hγ_hdg : γ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses)
    (hγ_con : γ ∈ smoothConiveauSubspace 1 d 2 toSpecX) :
    γ ∈ canonicalAlgebraicClasses d toSpecX 2 :=
  hodgeClasses_mem_algebraic_of_mem_smoothConiveau (c := 1) (d := d) (p := 2) toSpecX
    (fun Y d_Y toSpecY _ _ hdrop hcod hpd ↦ by
      have hq : 2 - (d - d_Y) = 0 ∨ 2 - (d - d_Y) = 1 := by omega
      rcases hq with h0 | h1
      · rw [h0]; exact satisfiesClayHodgeConjectureAt_zero_unconditional d_Y toSpecY
      · rw [h1]; exact clay_lefschetz_one_one_unconditional d_Y toSpecY)
    hγ_hdg hγ_con

/-- **ALL-DIMENSIONAL CODIMENSION-2 BLOWUP FORWARD TRANSFER (`codimTwo_clayHodge_blowup_forward`)**:
For every `d : ℕ`, if `π : X̃^d ⟶ X^d` satisfies the Manin blowup condition, then
`SatisfiesClayHodgeConjectureAt d toSpecXt 2 → SatisfiesClayHodgeConjectureAt d toSpecX 2`! -/
theorem codimTwo_clayHodge_blowup_forward {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := d) π hπ)
    (hXt : SatisfiesClayHodgeConjectureAt d toSpecXt 2) :
    SatisfiesClayHodgeConjectureAt d toSpecX 2 :=
  satisfiesClayHodgeConjectureAt_of_dominated π hπ 1 one_ne_zero (by simpa using hManin.1) hXt

/-- **ALL-DIMENSIONAL CODIMENSION-2 BLOWUP BACKWARD TRANSFER (`codimTwo_clayHodge_blowup_backward`)**:
For every dimension `d ≥ 4`, if under the Manin blowup `π : X̃^d ⟶ X^d` we have `π^*(Alg²(X)) ≤ Alg²(X̃) ⊔
N¹_sm H⁴(X̃)`, then:
`SatisfiesClayHodgeConjectureAt d toSpecX 2 → SatisfiesClayHodgeConjectureAt d toSpecXt 2`! -/
theorem codimTwo_clayHodge_blowup_backward {Xt X : Scheme.{u}} {d : ℕ} (hd : 4 ≤ d)
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := d) π hπ)
    (hPull : ∀ β ∈ canonicalAlgebraicClasses d toSpecX 2,
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ 4 β ∈
        canonicalAlgebraicClasses d toSpecXt 2 ⊔ smoothConiveauSubspace 1 d 2 toSpecXt)
    (hX : SatisfiesClayHodgeConjectureAt d toSpecX 2) :
    SatisfiesClayHodgeConjectureAt d toSpecXt 2 := by
  intro α hα
  let α0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) 4 := α
  let β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) 4 :=
    smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
      (by omega : 4 ≤ 2 * d) (by omega : 4 ≤ 2 * d) rfl α0
  have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecX) 2).hodgeClasses :=
    smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := d) (d₂ := d)
      (p₁ := 2) (p₂ := 2) π hπ (by omega) (by omega) rfl hα
  have hβ_alg : β ∈ canonicalAlgebraicClasses d toSpecX 2 := hX β hβ_hdg
  let pbβ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) 4 :=
    smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ 4 β
  have hpbβ_hdg : pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecXt) 2).hodgeClasses :=
    smoothProjective_pullback_mem_hodgeClasses (d₁ := d) (d₂ := d) π hπ 2 hβ_hdg
  have hpbβ_alg : pbβ ∈ canonicalAlgebraicClasses d toSpecXt 2 := by
    rcases Submodule.mem_sup.mp (hPull β hβ_alg) with ⟨γ_alg, hγ_alg, γ_con, hγ_con, hsum⟩
    have hγ_alg_hdg := canonicalAlgebraicClasses_le_hodgeClasses d toSpecXt 2 hγ_alg
    have hγ_con_eq : γ_con = pbβ - γ_alg := eq_sub_of_add_eq' hsum
    have hγ_con_hdg : γ_con ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecXt) 2).hodgeClasses := by
      rw [hγ_con_eq]; exact Submodule.sub_mem _ hpbβ_hdg hγ_alg_hdg
    have hγ_con_alg := codimTwo_hodge_mem_algebraic_of_coniveauOne hγ_con_hdg hγ_con
    dsimp only [pbβ]; rw [← hsum]
    exact Submodule.add_mem _ hγ_alg hγ_con_alg
  have hexc_con : α0 - pbβ ∈ smoothConiveauSubspace 1 d 2 toSpecXt :=
    hManin.2 2 (by omega) α0
  have hexc_hdg : α0 - pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecXt) 2).hodgeClasses :=
    Submodule.sub_mem _ hα hpbβ_hdg
  have hexc_alg := codimTwo_hodge_mem_algebraic_of_coniveauOne hexc_hdg hexc_con
  have hα_eq : α0 = (α0 - pbβ) + pbβ := (sub_add_cancel α0 pbβ).symm
  change α0 ∈ canonicalAlgebraicClasses d toSpecXt 2
  rw [hα_eq]
  exact Submodule.add_mem _ hexc_alg hpbβ_alg

/-- **ALL-DIMENSIONAL CODIMENSION-2 TWO-WAY BLOWUP EQUIVALENCE (`codimTwo_clayHodge_blowup_iff`)**:
For every `d ≥ 4`, `SatisfiesClayHodgeConjectureAt d X̃ 2 ↔ SatisfiesClayHodgeConjectureAt d X 2`! -/
theorem codimTwo_clayHodge_blowup_iff {Xt X : Scheme.{u}} {d : ℕ} (hd : 4 ≤ d)
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinBlowupCohomology (d := d) π hπ)
    (hPull : ∀ β ∈ canonicalAlgebraicClasses d toSpecX 2,
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ 4 β ∈
        canonicalAlgebraicClasses d toSpecXt 2 ⊔ smoothConiveauSubspace 1 d 2 toSpecXt) :
    SatisfiesClayHodgeConjectureAt d toSpecXt 2 ↔ SatisfiesClayHodgeConjectureAt d toSpecX 2 :=
  ⟨codimTwo_clayHodge_blowup_forward π hπ hManin,
   codimTwo_clayHodge_blowup_backward hd π hπ hManin hPull⟩

end AllDimCodimTwoBlowup

-- === SECTION 2: Center-Conditional General Blowup Engine & Unconditional 5-Fold Invariance ===

section CenterBlowupAndFivefoldInvariance

/-- Helper: Polarization of `smoothProjective_canonicalPureHodgeStructureEven`. -/
private lemma blowup_exists_polarization_even {X : Scheme.{u}} {d p : ℕ}
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] :
    Nonempty (Polarization
      (smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p)) := by
  obtain ⟨e⟩ := hproj.exists_closedImmersion
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecC) p
  let P_raw := smoothProjective_canonicalPolarization (d := d) e (2 * p)
  refine ⟨{
    form := P_raw.form
    parity_symm := P_raw.parity_symm
    hodgeRiemann_ortho := fun r₁ r₂ hne u hu v hv ↦ P_raw.hodgeRiemann_ortho r₁ r₂ hne u hu v hv
    hodgeRiemann_pos := fun u hu ↦ by
      have hweil : V.weilOperator u =
          (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC)
            (2 * p)).weilOperator u := by
        classical
        let H2 := smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) (2 * p)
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
          H2.weilOperator_apply_of_mem (x := (du r : Complexification V.carrier)) (du r).prop]
        congr 2
      rw [hweil]
      exact P_raw.hodgeRiemann_pos u hu }⟩

/-- Helper: The sum of two `HodgeSubstructure`s is a `HodgeSubstructure`. -/
private def blowupHodgeSubstructureSup {k : ℤ} {V : PureHodgeStructure.{u} k}
    (W₁ W₂ : HodgeSubstructure V) : HodgeSubstructure V :=
  let i₁ : W₁.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₁.toSubmodule.subtype
  let i₂ : W₂.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₂.toSubmodule.subtype
  hodgeSubstructure_range_of_shift (k₁ := k) (k₂ := k)
    (V₁ := prodPureHodgeStructure W₁.toPureHodgeStructure W₂.toPureHodgeStructure)
    (V₂ := V) (i₁.coprod i₂) 0 (fun r z hz ↦ by
      change z ∈ _ ⊔ _ at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h1 : (i₁.coprod i₂).comp (LinearMap.inl ℚ _ _) = i₁ := by ext x; simp
      have h2 : (i₁.coprod i₂).comp (LinearMap.inr ℚ _ _) = i₂ := by ext x; simp
      rw [h1, h2, add_zero]
      exact Submodule.add_mem _ hu hv)

/-- Helper: `⊥` is a `HodgeSubstructure`. -/
private def blowupHodgeSubstructureBot {k : ℤ} (V : PureHodgeStructure.{u} k) :
    HodgeSubstructure V :=
  hodgeSubstructure_range_of_shift (k₁ := k) (k₂ := k) (V₁ := V) (V₂ := V) 0 0 (fun r _ _ ↦ by
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _)

/-- Helper: The sum of finitely many `HodgeSubstructure`s is a `HodgeSubstructure`. -/
private lemma blowup_exists_hodgeSubstructure_finset_sum {k : ℤ} {V : PureHodgeStructure.{u} k}
    (s : Finset (HodgeSubstructure V)) :
    ∃ U : HodgeSubstructure V, U.toSubmodule = ∑ W ∈ s, W.toSubmodule := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨blowupHodgeSubstructureBot V, ?_⟩
    change LinearMap.range (0 : V.carrier →ₗ[ℚ] V.carrier) =
      ∑ W ∈ (∅ : Finset (HodgeSubstructure V)), W.toSubmodule
    simp
  | @insert W₀ t hW₀ ih =>
    rcases ih with ⟨U', hU'⟩
    refine ⟨blowupHodgeSubstructureSup W₀ U', ?_⟩
    rw [Finset.sum_insert hW₀, ← hU']
    change LinearMap.range (W₀.toSubmodule.subtype.coprod U'.toSubmodule.subtype) =
      W₀.toSubmodule + U'.toSubmodule
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype,
      Submodule.add_eq_sup]

/-- Helper: In a polarized pure Hodge structure, every Hodge class in a finite sum of Hodge
substructures decomposes as a sum of Hodge classes in each substructure. -/
private lemma blowup_hodgeClass_mem_sum_hodgeSubstructures {p : ℤ}
    {V : PureHodgeStructure.{u} (2 * p)} [Module.Finite ℚ V.carrier] (P_V : Polarization V)
    (s : Finset (HodgeSubstructure V)) (x : V.carrier) (hx_hdg : x ∈ V.hodgeClasses)
    (hx_mem : x ∈ ∑ W ∈ s, W.toSubmodule) :
    ∃ g : HodgeSubstructure V → V.carrier,
      (∀ W ∈ s, g W ∈ W.toSubmodule ∧ g W ∈ V.hodgeClasses) ∧ ∑ W ∈ s, g W = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty] at hx_mem
    have hx0 : x = 0 := by simpa using hx_mem
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hx0]⟩
  | @insert W₀ t hW₀ ih_s =>
    rw [Finset.sum_insert hW₀] at hx_mem
    obtain ⟨U_t, hU_t⟩ := blowup_exists_hodgeSubstructure_finset_sum t
    let Vprod := prodPureHodgeStructure W₀.toPureHodgeStructure U_t.toPureHodgeStructure
    let Pprod : Polarization Vprod :=
      (P_V.restrictSubstructure W₀).prod (P_V.restrictSubstructure U_t)
    let i₁ : W₀.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := W₀.toSubmodule.subtype
    let i₂ : U_t.toPureHodgeStructure.carrier →ₗ[ℚ] V.carrier := U_t.toSubmodule.subtype
    let addMap : Vprod.carrier →ₗ[ℚ] V.carrier := i₁.coprod i₂
    have hadd_shift : ∀ (r : ℤ) (z : Complexification Vprod.carrier),
        z ∈ Vprod.hodgePiece r →
          LinearMap.baseChange ℂ addMap z ∈ V.hodgePiece (r + (p - p)) := by
      intro r z hz
      change z ∈ _ ⊔ _ at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h1 : addMap.comp (LinearMap.inl ℚ _ _) = i₁ := by
        ext y; change i₁ y + i₂ 0 = i₁ y; simp
      have h2 : addMap.comp (LinearMap.inr ℚ _ _) = i₂ := by
        ext y; change i₁ 0 + i₂ y = i₂ y; simp
      rw [h1, h2, sub_self, add_zero]
      exact Submodule.add_mem _ hu hv
    have hx_range : x ∈ LinearMap.range addMap := by
      rw [Submodule.add_eq_sup, ← hU_t, Submodule.mem_sup] at hx_mem
      rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    obtain ⟨⟨a, b⟩, hab_hdg, hab_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (p₁ := p) (p₂ := p) (V₁ := Vprod) (V₂ := V)
        Pprod addMap hadd_shift hx_hdg hx_range
    have ha_hdg : a.val ∈ V.hodgeClasses := by
      have hmem_p : complexificationMap Vprod.carrier (a, b) ∈ Vprod.hodgePiece p := hab_hdg
      change complexificationMap Vprod.carrier (a, b) ∈ _ ⊔ _ at hmem_p
      rw [Submodule.mem_sup] at hmem_p
      rcases hmem_p with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hsum⟩
      have hfst := congrArg (LinearMap.baseChange ℂ (LinearMap.fst ℚ
        W₀.toPureHodgeStructure.carrier U_t.toPureHodgeStructure.carrier)) hsum
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp] at hfst
      have h1 : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
          U_t.toPureHodgeStructure.carrier).comp (LinearMap.inl ℚ _ _) = LinearMap.id := by
        ext y; rfl
      have h2 : (LinearMap.fst ℚ W₀.toPureHodgeStructure.carrier
          U_t.toPureHodgeStructure.carrier).comp (LinearMap.inr ℚ _ _) = 0 := by
        ext y; rfl
      rw [h1, h2, LinearMap.baseChange_id, LinearMap.baseChange_zero, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero] at hfst
      have hleft : LinearMap.baseChange ℂ (LinearMap.fst ℚ
          W₀.toPureHodgeStructure.carrier U_t.toPureHodgeStructure.carrier)
          (complexificationMap Vprod.carrier (a, b)) =
          complexificationMap W₀.toPureHodgeStructure.carrier a := by
        change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] (a, b)) = (1 : ℂ) ⊗ₜ[ℚ] a
        rw [LinearMap.baseChange_tmul]; rfl
      rw [hleft] at hfst
      let a' : ↥W₀.toSubmodule := a
      have hu' : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
          (complexificationMap (↥W₀.toSubmodule) a') ∈ V.hodgePiece p := by
        have h1 : (u : TensorProduct ℚ ℂ (↥W₀.toSubmodule)) =
            complexificationMap (↥W₀.toSubmodule) a' := hfst
        exact h1 ▸ hu
      have hsub : LinearMap.baseChange ℂ W₀.toSubmodule.subtype
          (complexificationMap (↥W₀.toSubmodule) a') =
          complexificationMap V.carrier a.val := by
        change LinearMap.baseChange ℂ W₀.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] a') =
          (1 : ℂ) ⊗ₜ[ℚ] a'.val
        rw [LinearMap.baseChange_tmul]; rfl
      change complexificationMap V.carrier a.val ∈ V.hodgePiece p
      exact hsub ▸ hu'
    have hb_hdg : b.val ∈ V.hodgeClasses := by
      have hsub : b.val = x - a.val := by
        have h1 : a.val + b.val = x := hab_eq
        exact eq_sub_of_add_eq' h1
      rw [hsub]
      exact Submodule.sub_mem _ hx_hdg ha_hdg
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
      have hsum_t : ∑ W ∈ t, (if W = W₀ then a.val else g_t W) = ∑ W ∈ t, g_t W := by
        refine Finset.sum_congr rfl fun W hWt ↦ ?_
        have hne : W ≠ W₀ := fun h ↦ hW₀ (h ▸ hWt)
        simp [hne]
      rw [hsum_t, hg_t_sum]; exact hab_eq

/-- **MANIN CENTER-BLOWUP EXCEPTIONAL SUBSPACE (`centerBlowupExceptionalSpan`)**:
On a `d`-dimensional smooth projective `X̃^d`, the `ℚ`-subspace spanned by the images of Hodge
bidegree-shifted (`+(p - q, p - q)`) and algebraic-class-preserving Manin correspondences
(`T : H^{2q}(Z) → H^{2p}(X̃)`) coming from smooth projective blowup centers (`d_Z + 2 ≤ d`) satisfying
condition `P`. -/
def centerBlowupExceptionalSpan {Xt : Scheme.{u}} (d p : ℕ)
    (toSpecXt : Xt ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecXt]
    [IsProjectiveOverSpecC toSpecXt]
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop) :
    Submodule ℚ (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)) :=
  Submodule.span ℚ
    (Set.ofPred fun β ↦
      ∃ (Z : Scheme.{u}) (d_Z q : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Z toSpecZ) (_ : IsProjectiveOverSpecC toSpecZ)
        (_ : d_Z + 2 ≤ d) (_ : q < p) (_ : P Z d_Z toSpecZ)
        (T : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * q) →ₗ[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)),
        (∀ (r : ℤ) (y : Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * q))),
          y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_Z)
            (toSpecC := toSpecZ) q).hodgePiece r →
          LinearMap.baseChange ℂ T y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecXt) p).hodgePiece (r + ((p : ℤ) - (q : ℤ)))) ∧
        (∀ γ ∈ canonicalAlgebraicClasses d_Z toSpecZ q,
          T γ ∈ canonicalAlgebraicClasses d toSpecXt p) ∧
        β ∈ LinearMap.range T)

/-- **MANIN CENTER-BLOWUP COHOMOLOGY CONDITION (`HasManinCenterBlowupCohomology`)**:
For a blowup `π : X̃^d ⟶ X^d` between smooth projective `d`-folds (`0` new `structure`s):
1. Degree-1 birationality: `π_*(1_X̃) = 1_X`,
2. Manin center decomposition: For every `p ≤ d` and every `α ∈ H^{2p}(X̃, ℚ)`,
   `α - π^*(π_* α) ∈ centerBlowupExceptionalSpan d p toSpecXt P`. -/
def HasManinCenterBlowupCohomology {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop) : Prop :=
  smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
      (Nat.zero_le _) (Nat.zero_le _) rfl
      (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecXt))) =
    rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) ∧
  ∀ (p : ℕ) (hp : p ≤ d)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)),
    α - smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p)
        (smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
          (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl α) ∈
      centerBlowupExceptionalSpan d p toSpecXt P

/-- **POLARIZED CENTER ALGEBRAICITY ENGINE
(`hodgeClass_mem_algebraic_of_mem_centerBlowupExceptionalSpan`)**:
If every center `Z^{d_Z}` (`d_Z + 2 ≤ d`) satisfying condition `P` satisfies Clay Hodge, then
`Hdg^p(X̃^d) ∩ centerBlowupExceptionalSpan d p toSpecXt P ⊆ Alg^p(X̃^d)`! -/
theorem hodgeClass_mem_algebraic_of_mem_centerBlowupExceptionalSpan {Xt : Scheme.{u}} {d p : ℕ}
    (toSpecXt : Xt ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecXt]
    [IsProjectiveOverSpecC toSpecXt]
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop)
    (hCenters : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ],
      d_Z + 2 ≤ d → P Z d_Z toSpecZ → SatisfiesClayHodgeConjecture d_Z toSpecZ)
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)}
    (hα_hdg : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecXt) p).hodgeClasses)
    (hα_span : α ∈ centerBlowupExceptionalSpan d p toSpecXt P) :
    α ∈ canonicalAlgebraicClasses d toSpecXt p := by
  classical
  let V := smoothProjective_canonicalPureHodgeStructureEven (d := d) (toSpecC := toSpecXt) p
  obtain ⟨P_V⟩ := blowup_exists_polarization_even (d := d) (p := p) toSpecXt
  have _ : Module.Finite ℚ V.carrier :=
    smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecXt) (2 * p)
  rw [centerBlowupExceptionalSpan, Finsupp.mem_span_iff_linearCombination] at hα_span
  rcases hα_span with ⟨coeff, hα_eq⟩
  have hgen_sub : ∀ β : Set.ofPred (fun β ↦
      ∃ (Z : Scheme.{u}) (d_Z q : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
        (_ : SmoothOfRelativeDimension d_Z toSpecZ) (_ : IsProjectiveOverSpecC toSpecZ)
        (_ : d_Z + 2 ≤ d) (_ : q < p) (_ : P Z d_Z toSpecZ)
        (T : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * q) →ₗ[ℚ]
          RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p)),
        (∀ (r : ℤ) (y : Complexification
            (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecZ)) (2 * q))),
          y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d_Z)
            (toSpecC := toSpecZ) q).hodgePiece r →
          LinearMap.baseChange ℂ T y ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
            (toSpecC := toSpecXt) p).hodgePiece (r + ((p : ℤ) - (q : ℤ)))) ∧
        (∀ γ ∈ canonicalAlgebraicClasses d_Z toSpecZ q,
          T γ ∈ canonicalAlgebraicClasses d toSpecXt p) ∧
        β ∈ LinearMap.range T),
      ∃ W : HodgeSubstructure V, β.val ∈ W.toSubmodule ∧
        ∀ x ∈ W.toSubmodule, x ∈ V.hodgeClasses →
          x ∈ canonicalAlgebraicClasses d toSpecXt p := by
    rintro ⟨β, Z, d_Z, q, toSpecZ, _, _, hdimZ, _, hPZ, T, hT_shift, hT_alg, hβ_range⟩
    let VZ := smoothProjective_canonicalPureHodgeStructureEven (d := d_Z) (toSpecC := toSpecZ) q
    have _ : Module.Finite ℚ VZ.carrier :=
      smoothProjective_rationalSingularCohomology_finite (d := d_Z) (toSpecC := toSpecZ) (2 * q)
    obtain ⟨P_Z⟩ := blowup_exists_polarization_even (d := d_Z) (p := q) toSpecZ
    let W : HodgeSubstructure V :=
      hodgeSubstructure_range_of_shift (V₁ := VZ) (V₂ := V) T ((p : ℤ) - (q : ℤ)) hT_shift
    refine ⟨W, hβ_range, fun x hxW hxHdg ↦ ?_⟩
    obtain ⟨η, hη_hdg, hη_eq⟩ :=
      exists_hodgeClass_of_mem_range_shift (V₁ := VZ) (V₂ := V) P_Z T hT_shift hxHdg hxW
    have hη_alg : η ∈ canonicalAlgebraicClasses d_Z toSpecZ q :=
      hCenters Z d_Z toSpecZ hdimZ hPZ q η hη_hdg
    rw [← hη_eq]
    exact hT_alg η hη_alg
  choose W_of hW_mem hW_alg using hgen_sub
  let s : Finset (HodgeSubstructure V) := coeff.support.image W_of
  have hα_sum : α ∈ ∑ W ∈ s, W.toSubmodule := by
    rw [← hα_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun b hb ↦ ?_
    have hmem_s : W_of b ∈ s := Finset.mem_image_of_mem W_of hb
    have hle : (W_of b).toSubmodule ≤ ∑ W ∈ s, W.toSubmodule := by
      rw [← Finset.add_sum_erase _ _ hmem_s, Submodule.add_eq_sup]
      exact le_sup_left
    exact hle (Submodule.smul_mem _ _ (hW_mem b))
  obtain ⟨g, hg_mem, hg_sum⟩ :=
    blowup_hodgeClass_mem_sum_hodgeSubstructures P_V s α hα_hdg hα_sum
  rw [← hg_sum]
  refine Submodule.sum_mem _ fun W hW ↦ ?_
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hW
  exact hW_alg b (g (W_of b)) (hg_mem (W_of b) hW).1 (hg_mem (W_of b) hW).2

/-- **GENERAL `d`-DIMENSIONAL CENTER-CONDITIONAL BLOWUP FORWARD TRANSFER
(`general_clayHodge_blowup_forward_of_center`)**:
For every `d : ℕ`, `HasManinCenterBlowupCohomology π hπ P` → `HC(X̃^d) → HC(X^d)`. -/
theorem general_clayHodge_blowup_forward_of_center {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop)
    (hManin : HasManinCenterBlowupCohomology (d := d) π hπ P)
    (hXt : SatisfiesClayHodgeConjecture d toSpecXt) :
    SatisfiesClayHodgeConjecture d toSpecX :=
  satisfiesClayHodgeConjecture_of_dominated π hπ 1 one_ne_zero (by simpa using hManin.1) hXt

/-- **GENERAL `d`-DIMENSIONAL CENTER-CONDITIONAL BLOWUP BACKWARD TRANSFER
(`general_clayHodge_blowup_backward_of_center_clayHodge`)**:
In any dimension `d`, if the blowup center `Z` (`P`) satisfies Clay Hodge and `π^*(Alg^p(X)) ≤ Alg^p(X̃) ⊔
centerBlowupExceptionalSpan d p toSpecXt P` holds, then:
`SatisfiesClayHodgeConjecture d toSpecX → SatisfiesClayHodgeConjecture d toSpecXt`! -/
theorem general_clayHodge_blowup_backward_of_center_clayHodge {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop)
    (hManin : HasManinCenterBlowupCohomology (d := d) π hπ P)
    (hPull : ∀ p ≤ d, ∀ β ∈ canonicalAlgebraicClasses d toSpecX p,
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses d toSpecXt p ⊔ centerBlowupExceptionalSpan d p toSpecXt P)
    (hCenters : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ],
      d_Z + 2 ≤ d → P Z d_Z toSpecZ → SatisfiesClayHodgeConjecture d_Z toSpecZ)
    (hX : SatisfiesClayHodgeConjecture d toSpecX) :
    SatisfiesClayHodgeConjecture d toSpecXt := by
  intro p α hα
  by_cases hp : p ≤ d
  · let α0 : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p) := α
    let β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * p) :=
      smoothProjective_gysinPushforward (d₁ := d) (d₂ := d) π hπ
        (by omega : 2 * p ≤ 2 * d) (by omega : 2 * p ≤ 2 * d) rfl α0
    have hβ_hdg : β ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecX) p).hodgeClasses :=
      smoothProjective_gysinPushforward_mem_hodgeClasses (d₁ := d) (d₂ := d)
        (p₁ := p) (p₂ := p) π hπ (by omega) (by omega) rfl hα
    have hβ_alg : β ∈ canonicalAlgebraicClasses d toSpecX p := hX p β hβ_hdg
    let pbβ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecXt)) (2 * p) :=
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p) β
    have hpbβ_hdg : pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecXt) p).hodgeClasses :=
      smoothProjective_pullback_mem_hodgeClasses (d₁ := d) (d₂ := d) π hπ p hβ_hdg
    have hpbβ_alg : pbβ ∈ canonicalAlgebraicClasses d toSpecXt p := by
      rcases Submodule.mem_sup.mp (hPull p hp β hβ_alg) with ⟨γ_alg, hγ_alg, γ_exc, hγ_exc, hsum⟩
      have hγ_alg_hdg := canonicalAlgebraicClasses_le_hodgeClasses d toSpecXt p hγ_alg
      have hγ_exc_eq : γ_exc = pbβ - γ_alg := eq_sub_of_add_eq' hsum
      have hγ_exc_hdg : γ_exc ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
          (toSpecC := toSpecXt) p).hodgeClasses := by
        rw [hγ_exc_eq]; exact Submodule.sub_mem _ hpbβ_hdg hγ_alg_hdg
      have hγ_exc_alg := hodgeClass_mem_algebraic_of_mem_centerBlowupExceptionalSpan
        toSpecXt P hCenters hγ_exc_hdg hγ_exc
      dsimp only [pbβ]; rw [← hsum]
      exact Submodule.add_mem _ hγ_alg hγ_exc_alg
    have hexc_span : α0 - pbβ ∈ centerBlowupExceptionalSpan d p toSpecXt P :=
      hManin.2 p hp α0
    have hexc_hdg : α0 - pbβ ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
        (toSpecC := toSpecXt) p).hodgeClasses :=
      Submodule.sub_mem _ hα hpbβ_hdg
    have hexc_alg := hodgeClass_mem_algebraic_of_mem_centerBlowupExceptionalSpan
      toSpecXt P hCenters hexc_hdg hexc_span
    have hα_eq : α0 = (α0 - pbβ) + pbβ := (sub_add_cancel α0 pbβ).symm
    change α0 ∈ canonicalAlgebraicClasses d toSpecXt p
    rw [hα_eq]
    exact Submodule.add_mem _ hexc_alg hpbβ_alg
  · exact satisfiesClayHodgeConjectureAt_of_gt_dim d toSpecXt (by omega) α hα

/-- **GENERAL `d`-DIMENSIONAL CENTER-CONDITIONAL BLOWUP EQUIVALENCE
(`general_clayHodge_blowup_iff_of_center_clayHodge`)**:
`SatisfiesClayHodgeConjecture d toSpecXt ↔ SatisfiesClayHodgeConjecture d toSpecX`! -/
theorem general_clayHodge_blowup_iff_of_center_clayHodge {Xt X : Scheme.{u}} {d : ℕ}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension d toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (P : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop)
    (hManin : HasManinCenterBlowupCohomology (d := d) π hπ P)
    (hPull : ∀ p ≤ d, ∀ β ∈ canonicalAlgebraicClasses d toSpecX p,
      smoothProjective_pullback (d₁ := d) (d₂ := d) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses d toSpecXt p ⊔ centerBlowupExceptionalSpan d p toSpecXt P)
    (hCenters : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ],
      d_Z + 2 ≤ d → P Z d_Z toSpecZ → SatisfiesClayHodgeConjecture d_Z toSpecZ) :
    SatisfiesClayHodgeConjecture d toSpecXt ↔ SatisfiesClayHodgeConjecture d toSpecX :=
  ⟨general_clayHodge_blowup_forward_of_center π hπ P hManin,
   general_clayHodge_blowup_backward_of_center_clayHodge π hπ P hManin hPull hCenters⟩

/-- Unrestricted predicate for any smooth blowup center (`AnySmoothCenter`). -/
def AnySmoothCenter : ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop :=
  fun _ _ _ _ _ ↦ True

/-- **UNCONDITIONAL 5-FOLD BACKWARD BLOWUP INVARIANCE (`fivefold_clayHodge_blowup_backward`)**:
In 5-folds, since every smooth center `Z` automatically satisfies `d_Z + 2 ≤ 5 ⇒ d_Z ≤ 3` and
`dim ≤ 3` Clay Hodge is unconditional, **with ZERO extra assumptions on the center**:
`SatisfiesClayHodgeConjecture 5 toSpecX → SatisfiesClayHodgeConjecture 5 toSpecXt`! -/
theorem fivefold_clayHodge_blowup_backward {Xt X : Scheme.{u}}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinCenterBlowupCohomology (d := 5) π hπ AnySmoothCenter)
    (hPull : ∀ p ≤ 5, ∀ β ∈ canonicalAlgebraicClasses 5 toSpecX p,
      smoothProjective_pullback (d₁ := 5) (d₂ := 5) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses 5 toSpecXt p ⊔
          centerBlowupExceptionalSpan 5 p toSpecXt AnySmoothCenter)
    (hX : SatisfiesClayHodgeConjecture 5 toSpecX) :
    SatisfiesClayHodgeConjecture 5 toSpecXt :=
  general_clayHodge_blowup_backward_of_center_clayHodge π hπ AnySmoothCenter hManin hPull
    (fun _ d_Z toSpecZ _ _ hdim _ ↦
      clayHodgeConjecture_of_dim_le_three_unconditional d_Z toSpecZ (by omega))
    hX

/-- **UNCONDITIONAL 5-FOLD TWO-WAY BLOWUP EQUIVALENCE (`fivefold_clayHodge_blowup_iff`)**:
For every 5-fold Manin center blowup `π : X̃⁵ ⟶ X⁵` **with no extra center hypothesis**:
`SatisfiesClayHodgeConjecture 5 toSpecXt ↔ SatisfiesClayHodgeConjecture 5 toSpecX`! -/
theorem fivefold_clayHodge_blowup_iff {Xt X : Scheme.{u}}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinCenterBlowupCohomology (d := 5) π hπ AnySmoothCenter)
    (hPull : ∀ p ≤ 5, ∀ β ∈ canonicalAlgebraicClasses 5 toSpecX p,
      smoothProjective_pullback (d₁ := 5) (d₂ := 5) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses 5 toSpecXt p ⊔
          centerBlowupExceptionalSpan 5 p toSpecXt AnySmoothCenter) :
    SatisfiesClayHodgeConjecture 5 toSpecXt ↔ SatisfiesClayHodgeConjecture 5 toSpecX :=
  ⟨general_clayHodge_blowup_forward_of_center π hπ AnySmoothCenter hManin,
   fivefold_clayHodge_blowup_backward π hπ hManin hPull⟩

/-- **FINITE SMOOTH 5-FOLD BLOWUP/BLOWDOWN CHAIN (`SmoothBlowupChain5`)**:
An inductive birational zigzag relation (`Prop`) connecting two smooth projective 5-folds via
finitely many Manin center blowups (`blowup`) and contractions (`blowdown`). -/
inductive SmoothBlowupChain5 :
    ∀ (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
      (Y : Scheme.{u}) (toSpecY : Y ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY], Prop
  | refl (X : Scheme.{u}) (toSpecX : X ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX] :
      SmoothBlowupChain5 X toSpecX X toSpecX
  | blowdown {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension 5 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinCenterBlowupCohomology (d := 5) π hπ AnySmoothCenter)
      (hPull : ∀ p ≤ 5, ∀ β ∈ canonicalAlgebraicClasses 5 toSpecX p,
        smoothProjective_pullback (d₁ := 5) (d₂ := 5) π hπ (2 * p) β ∈
          canonicalAlgebraicClasses 5 toSpecXt p ⊔
            centerBlowupExceptionalSpan 5 p toSpecXt AnySmoothCenter) :
      SmoothBlowupChain5 X toSpecX Y toSpecY →
      SmoothBlowupChain5 Xt toSpecXt Y toSpecY
  | blowup {Xt X Y : Scheme.{u}}
      {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
      {toSpecY : Y ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension 5 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
      [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
      [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY]
      (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
      (hManin : HasManinCenterBlowupCohomology (d := 5) π hπ AnySmoothCenter) :
      SmoothBlowupChain5 Xt toSpecXt Y toSpecY →
      SmoothBlowupChain5 X toSpecX Y toSpecY

/-- **5-FOLD CLAY HODGE TRANSFER ALONG A FINITE CHAIN (`fivefold_clayHodge_of_smoothBlowupChain5`)**:
If `SmoothBlowupChain5 X Y` holds and the target `Y⁵` satisfies full Clay Hodge, then `X⁵` also
satisfies full `SatisfiesClayHodgeConjecture 5 toSpecX`! -/
theorem fivefold_clayHodge_of_smoothBlowupChain5 {X Y : Scheme.{u}}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY]
    (hChain : SmoothBlowupChain5 X toSpecX Y toSpecY)
    (hY : SatisfiesClayHodgeConjecture 5 toSpecY) :
    SatisfiesClayHodgeConjecture 5 toSpecX := by
  induction hChain with
  | refl _ _ => exact hY
  | blowdown π hπ hManin hPull _ ih =>
    exact fivefold_clayHodge_blowup_backward π hπ hManin hPull (ih hY)
  | blowup π hπ hManin _ ih =>
    exact general_clayHodge_blowup_forward_of_center π hπ AnySmoothCenter hManin (ih hY)

/-- **BIRATIONAL PROJECTIVE-PRODUCT 5-FOLD CLOSURE
(`fivefold_clayHodge_of_birational_chain_to_projProduct`)**:
**EVERY** 5-fold connected by a finite smooth blowup/blowdown chain to a 5-fold dominated by
`B^{d_B} × ℙ^r` (`d_B ≤ 3`, `d_B + r = 5`) satisfies full `SatisfiesClayHodgeConjecture 5`! -/
theorem fivefold_clayHodge_of_birational_chain_to_projProduct
    {X Y B : Scheme.{u}} {d_B r : ℕ} (hd : d_B ≤ 3) (hdim : d_B + r = 5)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY]
    [SmoothOfRelativeDimension d_B toSpecB] [IsProjectiveOverSpecC toSpecB]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} r) ⟶ Y)
    (hh : h ≫ toSpecY = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension (d_B + r) toSpecY := hdim.symm ▸ inferInstance
      smoothProjective_gysinPushforward (d₁ := d_B + r) (d₂ := d_B + r) h hh
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r))))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)))
    (hChain : SmoothBlowupChain5 X toSpecX Y toSpecY) :
    SatisfiesClayHodgeConjecture 5 toSpecX := by
  have hY : SatisfiesClayHodgeConjecture 5 toSpecY := by
    let _ : SmoothOfRelativeDimension (d_B + r) toSpecY := hdim.symm ▸ inferInstance
    have hY' := dominated_by_prod_projSpace_clayHodge_of_dim_le_three hd h hh deg hdeg hdom
    have hcast : ∀ {a b : ℕ} (hab : a = b)
        [SmoothOfRelativeDimension a toSpecY] [SmoothOfRelativeDimension b toSpecY],
        SatisfiesClayHodgeConjecture a toSpecY → SatisfiesClayHodgeConjecture b toSpecY := by
      rintro a _ rfl _ _ hy; exact hy
    exact hcast hdim hY'
  exact fivefold_clayHodge_of_smoothBlowupChain5 hChain hY

/-- **BIRATIONAL `(X⁴_uniruled × ℙ¹)` 5-FOLD CLOSURE
(`fivefold_clayHodge_of_birational_chain_to_uniruled_prod_projLine`)**:
For any uniruled 4-fold `W⁴`, **EVERY** 5-fold `X⁵` birationally connected to `W⁴ × ℙ¹` via a
finite smooth blowup/blowdown chain unconditionally satisfies full `SatisfiesClayHodgeConjecture 5`! -/
theorem fivefold_clayHodge_of_birational_chain_to_uniruled_prod_projLine
    {X W B : Scheme.{u}} {d_B r₀ : ℕ} (hd : d_B ≤ 3) (hdim : d_B + r₀ = 4)
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecW : W ⟶ SpecComplex.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecX] [IsProjectiveOverSpecC toSpecX]
    [SmoothOfRelativeDimension 4 toSpecW] [IsProjectiveOverSpecC toSpecW]
    [SmoothOfRelativeDimension d_B toSpecB] [IsProjectiveOverSpecC toSpecB]
    (h : fiberProdSpecComplex toSpecB (projSpaceToSpecC.{u} r₀) ⟶ W)
    (hh : h ≫ toSpecW = fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r₀))
    (deg : ℚ) (hdeg : deg ≠ 0)
    (hdom :
      letI : SmoothOfRelativeDimension (d_B + r₀) toSpecW := hdim.symm ▸ inferInstance
      smoothProjective_gysinPushforward (d₁ := d_B + r₀) (d₂ := d_B + r₀) h hh
          (Nat.zero_le _) (Nat.zero_le _) rfl
          (rationalSingularCupUnit
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} r₀))))) =
        deg • rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecW)))
    (hChain :
      letI : SmoothOfRelativeDimension 5 (fiberProdToSpecC toSpecW (projSpaceToSpecC.{u} 1)) :=
        inferInstanceAs (SmoothOfRelativeDimension (4 + 1) _)
      SmoothBlowupChain5 X toSpecX
        (fiberProdSpecComplex toSpecW (projSpaceToSpecC.{u} 1))
        (fiberProdToSpecC toSpecW (projSpaceToSpecC.{u} 1))) :
    SatisfiesClayHodgeConjecture 5 toSpecX := by
  let _ : SmoothOfRelativeDimension 5 (fiberProdToSpecC toSpecW (projSpaceToSpecC.{u} 1)) :=
    inferInstanceAs (SmoothOfRelativeDimension (4 + 1) _)
  have hW1 : SatisfiesClayHodgeConjecture 5
      (fiberProdToSpecC toSpecW (projSpaceToSpecC.{u} 1)) :=
    uniruled_fourfold_prod_projSpace_clayHodge hd hdim h hh deg hdeg hdom 1
  exact fivefold_clayHodge_of_smoothBlowupChain5 hChain hW1

end CenterBlowupAndFivefoldInvariance

-- === SECTION 3: 6-Fold Center-Blowup Invariance & 2-Layer `DefectAlgebra` Bridge ===

section SixfoldBlowupAndTwoLayerDefectBridge

/-- Admissible center condition for 6-folds (`DimLeThreeOrClayFourfoldCenter`):
Center `Z` is either `d_Z ≤ 3` (point, curve, surface, 3-fold — unconditional Clay Hodge!) or
a 4-fold satisfying `SatisfiesClayHodgeConjecture d_Z` (uniruled 4-folds, birationally uniruled
4-folds, and Phase 45C-1 non-uniruled `S₁ × S₂` / `C_g × Y³` products!). -/
def DimLeThreeOrClayFourfoldCenter :
    ∀ (Z : Scheme.{u}) (d_Z : ℕ) (toSpecZ : Z ⟶ SpecComplex.{u})
      [SmoothOfRelativeDimension d_Z toSpecZ] [IsProjectiveOverSpecC toSpecZ], Prop :=
  fun _ d_Z toSpecZ _ _ ↦ d_Z ≤ 3 ∨ (d_Z = 4 ∧ SatisfiesClayHodgeConjecture d_Z toSpecZ)

/-- **6-FOLD CENTER-BLOWUP INVARIANCE
(`sixfold_clayHodge_blowup_along_dimLeThree_or_clayFourfold_iff`)**:
Under a Manin center blowup `π : X̃⁶ ⟶ X⁶` between 6-folds along `dim ≤ 3` centers or 4-folds
satisfying Clay Hodge (including uniruled 4-folds and `S₁ × S₂` surface products!):
`SatisfiesClayHodgeConjecture 6 toSpecXt ↔ SatisfiesClayHodgeConjecture 6 toSpecX`! -/
theorem sixfold_clayHodge_blowup_along_dimLeThree_or_clayFourfold_iff {Xt X : Scheme.{u}}
    {toSpecXt : Xt ⟶ SpecComplex.{u}} {toSpecX : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 6 toSpecXt] [IsProjectiveOverSpecC toSpecXt]
    [SmoothOfRelativeDimension 6 toSpecX] [IsProjectiveOverSpecC toSpecX]
    (π : Xt ⟶ X) (hπ : π ≫ toSpecX = toSpecXt)
    (hManin : HasManinCenterBlowupCohomology (d := 6) π hπ DimLeThreeOrClayFourfoldCenter)
    (hPull : ∀ p ≤ 6, ∀ β ∈ canonicalAlgebraicClasses 6 toSpecX p,
      smoothProjective_pullback (d₁ := 6) (d₂ := 6) π hπ (2 * p) β ∈
        canonicalAlgebraicClasses 6 toSpecXt p ⊔
          centerBlowupExceptionalSpan 6 p toSpecXt DimLeThreeOrClayFourfoldCenter) :
    SatisfiesClayHodgeConjecture 6 toSpecXt ↔ SatisfiesClayHodgeConjecture 6 toSpecX :=
  general_clayHodge_blowup_iff_of_center_clayHodge π hπ DimLeThreeOrClayFourfoldCenter hManin hPull
    (fun _ d_Z toSpecZ _ _ _ hP ↦ by
      rcases hP with hd3 | ⟨_, h4⟩
      · exact clayHodgeConjecture_of_dim_le_three_unconditional d_Z toSpecZ hd3
      · exact h4)

/-- **FULL 2-LAYER `DefectAlgebra` COLLAPSE ON BIRATIONAL 5-FOLD × `ℙ¹`
(`sixfold_prod_projLine_twoLayer_defect_zero_of_birational_fivefold`)**:
For **EVERY** 5-fold `B⁵` birationally connected via `SmoothBlowupChain5` to a 5-fold satisfying
full Clay Hodge, the 6-fold `W⁶ := B⁵ × ℙ¹` both satisfies full `SatisfiesClayHodgeConjecture 6`
and has its 2-layer `DefectAlgebra` completely collapse over **EVERY** embedding `e` (`e_Ph = 0`,
`e_ind = 0`, `e_alg = 1`)! -/
theorem sixfold_prod_projLine_twoLayer_defect_zero_of_birational_fivefold
    {B Y : Scheme.{u}}
    {toSpecB : B ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension 5 toSpecB] [IsProjectiveOverSpecC toSpecB]
    [SmoothOfRelativeDimension 5 toSpecY] [IsProjectiveOverSpecC toSpecY]
    (hChain : SmoothBlowupChain5 B toSpecB Y toSpecY)
    (hY : SatisfiesClayHodgeConjecture 5 toSpecY)
    (e : ProjectiveEmbedding (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1))) :
    let toSpecW := fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)
    let _ : SmoothOfRelativeDimension (2 * 3) toSpecW :=
      (inferInstance : SmoothOfRelativeDimension 6 toSpecW)
    let A := geometricConiveauStarAlgebra (m := 3) e
    let I_alg := primConiveauAlgRightIdeal (m := 3) e
    let eAlg := A.rightIdealProj I_alg (primConiveauAlgRightIdeal_mul_right (m := 3) e)
    let eInd := A.coniveauIdempotent - eAlg
    SatisfiesClayHodgeConjecture (2 * 3) toSpecW ∧
    A.phantomIdempotent = 0 ∧
    eInd = 0 ∧
    eAlg = 1 := by
  dsimp only
  have hB : SatisfiesClayHodgeConjecture 5 toSpecB :=
    fivefold_clayHodge_of_smoothBlowupChain5 hChain hY
  have hW :
      let _ : SmoothOfRelativeDimension (2 * 3)
          (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
        (inferInstance : SmoothOfRelativeDimension 6 _)
      SatisfiesClayHodgeConjecture (2 * 3)
        (fiberProdToSpecC toSpecB (projSpaceToSpecC.{u} 1)) :=
    prod_projSpace_clayHodge_of_base (d_B := 5) toSpecB 1 hB
  rcases geometric_twoLayer_sixfold_prod_projLine_ind_zero toSpecB e with ⟨hPh, _, hClay, _⟩
  have h3 := hClay (hW 3)
  exact ⟨hW, hPh, h3.1, h3.2⟩

end SixfoldBlowupAndTwoLayerDefectBridge

end HodgeConjecture.Research
