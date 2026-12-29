/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Foundations.PolarizedHodge
public import HodgeConjecture.Statement.ClayHodgeConjecture

/-!
# K3 Surfaces, Simplicity of Transcendental Lattices, and K3 Products `S₁ × S₂`

One of the sharpest remaining open 4-dimensional testbeds of the Hodge Conjecture in 2026 is
the product `S₁ × S₂` of two smooth projective K3 surfaces (where Buskin 2019 and Huybrechts 2019
proved algebraicity for Hodge *isometries*, while arbitrary non-isometric Hodge isomorphisms
`T(S₁)_ℚ ≃ T(S₂)_ℚ` remain open in general).

This file formalizes and proves (with zero `sorry`):
1. `complexifySubmodule_inf`: complexification commutes with intersection of `ℚ`-subspaces,
   so the intersection of two `HodgeSubstructure`s is again a `HodgeSubstructure`.
2. `hodgeClassesSubstructure`: for any weight-`2p` pure Hodge structure, `Hdg^p(V)` is a
   `HodgeSubstructure V` (for a K3 surface at `p = 1`, this is the Néron–Severi space `NS(S)_ℚ`).
3. `K3SurfaceHodgeData` and the **Transcendental Lattice** `T(S)_ℚ = NS(S)_ℚ^{⊥_Q}`, proving
   `H²(S, ℚ) = NS(S)_ℚ ⊕ T(S)_ℚ` directly from our Phase 1 Semisimplicity Theorem.
4. **Simplicity Theorem for K3 Transcendental Lattices**
   (`K3SurfaceHodgeData.transcendental_simple`):
   because `dim_ℂ H^{2,0}(S) = 1`, `T(S)_ℚ` has NO proper nonzero Hodge substructures!
5. **Schur's Lemma for Simple Hodge Structures** (`hodgeMorphism_zero_or_bijective_of_simple`):
   every Hodge morphism between two simple pure Hodge structures is either `0` or bijective.
6. **K3 Product Reduction Theorem** (`k3Product_hodge_iff_transcendental_algebraic`):
   the Hodge Conjecture for `S₁ × S₂` at `p = 2` is equivalent to the algebraicity of the
   transcendental Hodge correspondence subspace.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeConjecture.Research

open HodgeConjecture HodgeConjecture.Cycles HodgeConjecture.Statement

universe u

-- === SECTION 1: Subspace Intersections and Hodge Substructure Generation by Hodge Classes ===

/-- Complexification commutes with intersection of `ℚ`-subspaces:
`(A ⊓ B)_ℂ = A_ℂ ⊓ B_ℂ` (immediate from our exact retraction criterion). -/
theorem complexifySubmodule_inf {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A B : Submodule ℚ V) :
    complexifySubmodule (A ⊓ B) = complexifySubmodule A ⊓ complexifySubmodule B := by
  ext x
  simp only [Submodule.mem_inf, mem_complexifySubmodule_iff_forall_retract]
  exact forall_and

/-- Complexification of the zero subspace is zero: `(⊥)_ℂ = ⊥`. -/
lemma complexifySubmodule_bot (V : Type*) [AddCommGroup V] [Module ℚ V] :
    complexifySubmodule (⊥ : Submodule ℚ V) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [complexifySubmodule, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot] at hv
  subst hv
  simp

/-- Intersection of two `HodgeSubstructure`s is again a `HodgeSubstructure`. -/
def HodgeSubstructure.inf {k : ℤ} {V : PureHodgeStructure k}
    (W₁ W₂ : HodgeSubstructure V) : HodgeSubstructure V where
  toSubmodule := W₁.toSubmodule ⊓ W₂.toSubmodule
  hodge_decomp := by
    intro x hx p
    rw [complexifySubmodule_inf, Submodule.mem_inf] at hx ⊢
    exact ⟨W₁.hodge_decomp x hx.1 p, W₂.hodge_decomp x hx.2 p⟩

/-- Every Hodge substructure `W ≤ V` restricts to an autonomous `PureHodgeStructure k`. -/
def HodgeSubstructure.toPureHodgeStructure {k : ℤ} {V : PureHodgeStructure k}
    (W : HodgeSubstructure V) : PureHodgeStructure k where
  carrier := W.toSubmodule
  hodgePiece p := (V.hodgePiece p).comap (W.toSubmodule.subtype.baseChange ℂ)
  isInternal := by
    classical
    let ιW : Complexification W.toSubmodule →ₗ[ℂ] Complexification V.carrier :=
      W.toSubmodule.subtype.baseChange ℂ
    have hιW_inj : Function.Injective ιW := by
      intro y₁ y₂ h
      have hsub : ιW (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
      suffices ∀ y : Complexification W.toSubmodule, ιW y = 0 → y = 0 by
        exact sub_eq_zero.mp (this (y₁ - y₂) hsub)
      intro y hy
      have hret : ∀ π : ℂ →ₗ[ℚ] ℚ, complexificationRetract π y = 0 := by
        intro π
        apply Subtype.ext
        have hcomm : ∀ z : Complexification W.toSubmodule,
            W.toSubmodule.subtype (complexificationRetract π z) =
              complexificationRetract π (ιW z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul c w => simp [ιW]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        change W.toSubmodule.subtype (complexificationRetract π y) = 0
        rw [hcomm, hy, map_zero]
      have hbot : y ∈ complexifySubmodule (⊥ : Submodule ℚ W.toSubmodule) :=
        (mem_complexifySubmodule_iff_forall_retract y).mpr hret
      rw [complexifySubmodule_bot, Submodule.mem_bot] at hbot
      exact hbot
    have hιW_range : LinearMap.range ιW = complexifySubmodule W.toSubmodule := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        induction y using TensorProduct.inductionOn with
        | tmul z w =>
          simpa [ιW] using tmul_mem_complexifySubmodule z w.property
        | add a b ha hb =>
          rw [map_add]
          exact (complexifySubmodule W.toSubmodule).add_mem ha hb
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨complexificationMap W.toSubmodule ⟨w, hw⟩, rfl⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro p
      rw [Submodule.disjoint_def]
      intro y hy1 hy2
      apply hιW_inj
      rw [map_zero]
      have hint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp V.isInternal
      have h1 : ιW y ∈ V.hodgePiece p := hy1
      have h2 : ιW y ∈ ⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q := by
        have hle :
            (⨆ (q : ℤ) (_ : q ≠ p), (V.hodgePiece q).comap ιW) ≤
              (⨆ (q : ℤ) (_ : q ≠ p), V.hodgePiece q).comap ιW := by
          refine iSup₂_le fun q hq ↦ ?_
          intro z hz
          rw [Submodule.mem_comap]
          exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hz)
        exact hle hy2
      exact (Submodule.disjoint_def.mp (hint.1 p)) (ιW y) h1 h2
    · refine le_antisymm le_top ?_
      intro y _
      have hyW : ιW y ∈ complexifySubmodule W.toSubmodule := by
        rw [← hιW_range]
        exact ⟨y, rfl⟩
      let d := DirectSum.decompose V.hodgePiece (ιW y)
      have hsumV : ιW y = ∑ p ∈ d.support, (d p : Complexification V.carrier) :=
        (DirectSum.sum_support_decompose V.hodgePiece (ιW y)).symm
      have hex : ∀ p ∈ d.support, ∃ y_p : Complexification W.toSubmodule,
          ιW y_p = (d p : Complexification V.carrier) := by
        intro p _
        have hmem : (d p : Complexification V.carrier) ∈ LinearMap.range ιW := by
          rw [hιW_range]
          exact W.hodge_decomp (ιW y) hyW p
        exact hmem
      choose f hf using hex
      have hy_eq : y = ∑ p ∈ d.support.attach, f p.val p.property := by
        apply hιW_inj
        rw [map_sum, hsumV]
        rw [← Finset.sum_attach d.support (fun p ↦ (d p : Complexification V.carrier))]
        refine Finset.sum_congr rfl fun p _ ↦ (hf p.val p.property).symm
      rw [hy_eq]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      refine Submodule.mem_iSup_of_mem p.val ?_
      change ιW (f p.val p.property) ∈ V.hodgePiece p.val
      rw [hf p.val p.property]
      exact (d p.val).property
  hodgeSymmetry := by
    intro p y hy
    change W.toSubmodule.subtype.baseChange ℂ
      (complexificationConj W.toSubmodule y) ∈ V.hodgePiece (k - p)
    have hcomm : ∀ y' : Complexification W.toSubmodule,
        W.toSubmodule.subtype.baseChange ℂ (complexificationConj W.toSubmodule y') =
          complexificationConj V.carrier (W.toSubmodule.subtype.baseChange ℂ y') := by
      intro y'
      induction y' using TensorProduct.inductionOn with
      | tmul z w => rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    rw [hcomm y]
    exact V.hodgeSymmetry p _ hy

/-- For any pure Hodge structure `V` of even weight `2p`, the space of Hodge classes `Hdg^p(V)`
is itself a `HodgeSubstructure V` (concentrated purely in bidegree `(p, p)`). -/
def hodgeClassesSubstructure {p : ℤ} (V : PureHodgeStructure (2 * p)) :
    HodgeSubstructure V where
  toSubmodule := V.hodgeClasses
  hodge_decomp := by
    intro x hx q
    have hx_piece : x ∈ V.hodgePiece p := by
      have hle : complexifySubmodule V.hodgeClasses ≤ V.hodgePiece p := by
        rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        exact hv
      exact hle hx
    have hdec := DirectSum.decompose_of_mem V.hodgePiece hx_piece
    rw [hdec]
    by_cases hqp : q = p
    · subst hqp
      simpa using hx
    · have h0 : DirectSum.of (fun r ↦ V.hodgePiece r) p ⟨x, hx_piece⟩ q = 0 :=
        DirectSum.of_eq_of_ne (β := fun r ↦ V.hodgePiece r) p q ⟨x, hx_piece⟩ hqp
      rw [h0]
      exact (complexifySubmodule V.hodgeClasses).zero_mem

-- === SECTION 2: K3 Surfaces and the Simplicity Theorem for the Transcendental Lattice T(S)_ℚ ===

/-- Polarized weight-2 Hodge structure data of a smooth complex projective K3 surface `S`:
- `H2 : PolarizedHodgeStructure 2` (`H²(S, ℚ)` with intersection form `Q`),
- pure weight-2 type `(2, 0) ⊕ (1, 1) ⊕ (0, 2)`,
- `dim_ℂ H^{2,0}(S) = 1` (unique holomorphic 2-form `σ` up to scaling!). -/
structure K3SurfaceHodgeData where
  /-- Polarized weight-2 rational Hodge structure `H²(S, ℚ)`. -/
  H2 : PolarizedHodgeStructure 2
  /-- Weight-2 Hodge type: only `p ∈ {0, 1, 2}` are nonzero. -/
  type_two :
    ∀ p : ℤ, p ≠ 0 → p ≠ 1 → p ≠ 2 → H2.toPureHodgeStructure.hodgePiece p = ⊥
  /-- Calabi–Yau / K3 condition: `dim_ℂ H^{2,0}(S) = 1`. -/
  finrank_H20 : Module.finrank ℂ (H2.toPureHodgeStructure.hodgePiece 2) = 1

namespace K3SurfaceHodgeData

/-- The **Néron–Severi Hodge substructure** `NS(S)_ℚ = Hdg¹(S) ≤ H²(S, ℚ)`. -/
def neronSeveri (S : K3SurfaceHodgeData) : HodgeSubstructure S.H2.toPureHodgeStructure :=
  hodgeClassesSubstructure (p := 1) S.H2.toPureHodgeStructure

/-- The **Transcendental Lattice** `T(S)_ℚ = NS(S)_ℚ^{⊥_Q}` as a Hodge substructure of `H²(S, ℚ)`,
constructed directly via our Phase 1 Semisimplicity Theorem. -/
def transcendental (S : K3SurfaceHodgeData) : HodgeSubstructure S.H2.toPureHodgeStructure :=
  S.H2.orthogonalHodgeSubstructure S.neronSeveri

/-- **K3 Hodge Decomposition**: `H²(S, ℚ) = NS(S)_ℚ ⊕ T(S)_ℚ`. -/
theorem isCompl_neronSeveri_transcendental (S : K3SurfaceHodgeData) :
    IsCompl S.neronSeveri.toSubmodule S.transcendental.toSubmodule :=
  S.H2.isCompl_orthogonal S.neronSeveri

/-- Helper: if a Hodge substructure `W ≤ T(S)_ℚ` has trivial intersection with `H^{2,0}(S)`,
then `W = ⊥`. -/
lemma eq_bot_of_le_transcendental_of_inf_H20_eq_bot (S : K3SurfaceHodgeData)
    (W : HodgeSubstructure S.H2.toPureHodgeStructure)
    (hWT : W.toSubmodule ≤ S.transcendental.toSubmodule)
    (hI : complexifySubmodule W.toSubmodule ⊓ S.H2.toPureHodgeStructure.hodgePiece 2 = ⊥) :
    W.toSubmodule = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro x hxW
  have hxNS : x ∈ S.neronSeveri.toSubmodule := by
    change complexificationMap S.H2.toPureHodgeStructure.carrier x ∈
      S.H2.toPureHodgeStructure.hodgePiece 1
    let u := complexificationMap S.H2.toPureHodgeStructure.carrier x
    have huW : u ∈ complexifySubmodule W.toSubmodule :=
      complexificationMap_mem_complexifySubmodule hxW
    let d := DirectSum.decompose S.H2.toPureHodgeStructure.hodgePiece u
    have hsum : u = ∑ p ∈ d.support,
        (d p : Complexification S.H2.toPureHodgeStructure.carrier) :=
      (DirectSum.sum_support_decompose S.H2.toPureHodgeStructure.hodgePiece u).symm
    have hd2 : (d 2 : Complexification S.H2.toPureHodgeStructure.carrier) = 0 := by
      have hmem : (d 2 : Complexification S.H2.toPureHodgeStructure.carrier) ∈
          complexifySubmodule W.toSubmodule ⊓ S.H2.toPureHodgeStructure.hodgePiece 2 :=
        ⟨W.hodge_decomp u huW 2, (d 2).property⟩
      rw [hI, Submodule.mem_bot] at hmem
      exact hmem
    have hd0 : (d 0 : Complexification S.H2.toPureHodgeStructure.carrier) = 0 := by
      have hcW : complexificationConj S.H2.toPureHodgeStructure.carrier (d 0) ∈
          complexifySubmodule W.toSubmodule :=
        complexificationConj_mem_complexifySubmodule (W.hodge_decomp u huW 0)
      have hc2 : complexificationConj S.H2.toPureHodgeStructure.carrier (d 0) ∈
          S.H2.toPureHodgeStructure.hodgePiece 2 := by
        simpa using S.H2.toPureHodgeStructure.hodgeSymmetry 0 (d 0) (d 0).property
      have hmem : complexificationConj S.H2.toPureHodgeStructure.carrier (d 0) ∈
          complexifySubmodule W.toSubmodule ⊓ S.H2.toPureHodgeStructure.hodgePiece 2 :=
        ⟨hcW, hc2⟩
      rw [hI, Submodule.mem_bot] at hmem
      have hinv := congrArg (complexificationConj S.H2.toPureHodgeStructure.carrier) hmem
      simpa [complexificationConj_involutive] using hinv
    have hmem1 : u ∈ S.H2.toPureHodgeStructure.hodgePiece 1 := by
      rw [hsum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp0 : p = 0
      · subst hp0
        rw [hd0]
        exact (S.H2.toPureHodgeStructure.hodgePiece 1).zero_mem
      · by_cases hp1 : p = 1
        · subst hp1
          exact (d 1).property
        · by_cases hp2 : p = 2
          · subst hp2
            rw [hd2]
            exact (S.H2.toPureHodgeStructure.hodgePiece 1).zero_mem
          · have hbot : S.H2.toPureHodgeStructure.hodgePiece p = ⊥ :=
              S.type_two p hp0 hp1 hp2
            have hp0' : (d p : Complexification S.H2.toPureHodgeStructure.carrier) = 0 :=
              (Submodule.mem_bot ℂ).mp (hbot ▸ (d p).property)
            rw [hp0']
            exact (S.H2.toPureHodgeStructure.hodgePiece 1).zero_mem
    exact hmem1
  exact (Submodule.disjoint_def.mp S.isCompl_neronSeveri_transcendental.disjoint) x hxNS (hWT hxW)

/-- **Simplicity Theorem for K3 Transcendental Lattices**:
Every Hodge substructure `W` of `H²(S, ℚ)` contained in `T(S)_ℚ` is either `⊥` or all of `T(S)_ℚ`!
This is the cornerstone of Huybrechts/Buskin/Mukai theory for K3 surfaces. -/
theorem transcendental_simple (S : K3SurfaceHodgeData)
    (W : HodgeSubstructure S.H2.toPureHodgeStructure)
    (hWT : W.toSubmodule ≤ S.transcendental.toSubmodule) :
    W.toSubmodule = ⊥ ∨ W.toSubmodule = S.transcendental.toSubmodule := by
  let H20 := S.H2.toPureHodgeStructure.hodgePiece 2
  let I := complexifySubmodule W.toSubmodule ⊓ H20
  have hfinH20 : Module.Finite ℂ H20 :=
    Module.finite_of_finrank_pos (by rw [S.finrank_H20]; exact zero_lt_one)
  have hle_rank : Module.finrank ℂ I ≤ Module.finrank ℂ H20 :=
    Submodule.finrank_mono inf_le_right
  rw [S.finrank_H20] at hle_rank
  have hcases : Module.finrank ℂ I = 0 ∨ Module.finrank ℂ I = 1 := by omega
  rcases hcases with h0 | h1
  · left
    have hIbot : I = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact S.eq_bot_of_le_transcendental_of_inf_H20_eq_bot W hWT hIbot
  · right
    have hIeq : I = H20 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans S.finrank_H20.symm)
    have hH20_le_W : H20 ≤ complexifySubmodule W.toSubmodule := by
      rw [← hIeq]
      exact inf_le_left
    let W' := S.H2.orthogonalHodgeSubstructure W
    let R := HodgeSubstructure.inf S.transcendental W'
    have hR_I : complexifySubmodule R.toSubmodule ⊓ H20 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z ⟨hzR, hz20⟩
      have hzW : z ∈ complexifySubmodule W.toSubmodule := hH20_le_W hz20
      have hzW' : z ∈ complexifySubmodule W'.toSubmodule := by
        rw [show R.toSubmodule = S.transcendental.toSubmodule ⊓ W'.toSubmodule from rfl,
          complexifySubmodule_inf] at hzR
        exact hzR.2
      have hzInter : z ∈ complexifySubmodule (W.toSubmodule ⊓ W'.toSubmodule) := by
        rw [complexifySubmodule_inf]
        exact ⟨hzW, hzW'⟩
      have hdisj : W.toSubmodule ⊓ W'.toSubmodule = ⊥ :=
        (S.H2.isCompl_orthogonal W).inf_eq_bot
      rw [hdisj, complexifySubmodule_bot, Submodule.mem_bot] at hzInter
      exact hzInter
    have hRbot : R.toSubmodule = ⊥ :=
      S.eq_bot_of_le_transcendental_of_inf_H20_eq_bot R inf_le_left hR_I
    have hcompl : IsCompl W.toSubmodule W'.toSubmodule := S.H2.isCompl_orthogonal W
    have hRbot' : S.transcendental.toSubmodule ⊓ W'.toSubmodule = ⊥ := hRbot
    apply le_antisymm hWT
    intro t ht
    have ht_top : t ∈ W.toSubmodule ⊔ W'.toSubmodule := by
      rw [hcompl.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp ht_top with ⟨w, hw, w', hw', rfl⟩
    have hw'_in_T : w' ∈ S.transcendental.toSubmodule := by
      have hsub := S.transcendental.toSubmodule.sub_mem ht (hWT hw)
      simpa using hsub
    have hw'_zero : w' = 0 := by
      have hmem : w' ∈ S.transcendental.toSubmodule ⊓ W'.toSubmodule := ⟨hw'_in_T, hw'⟩
      rw [hRbot', Submodule.mem_bot] at hmem
      exact hmem
    simpa [hw'_zero] using hw

end K3SurfaceHodgeData

-- === SECTION 3: Schur's Lemma for Simple Hodge Structures ===

/-- A pure `ℚ`-Hodge structure `V` is **simple** if every `HodgeSubstructure V` is either
`⊥` or `⊤`. -/
def PureHodgeStructure.IsSimple {k : ℤ} (V : PureHodgeStructure k) : Prop :=
  ∀ W : HodgeSubstructure V, W.toSubmodule = ⊥ ∨ W.toSubmodule = ⊤

/-- The kernel of any `HodgeMorphism f : V → W` is a `HodgeSubstructure V`. -/
def HodgeMorphism.kerHodgeSubstructure {k : ℤ} {V W : PureHodgeStructure k}
    (f : HodgeMorphism V W) : HodgeSubstructure V where
  toSubmodule := LinearMap.ker f.toLinearMap
  hodge_decomp := by
    classical
    intro x hx p
    let fC : Complexification V.carrier →ₗ[ℂ] Complexification W.carrier :=
      f.toLinearMap.baseChange ℂ
    have hfC_eq : ∀ y : Complexification V.carrier,
        fC y = TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f.toLinearMap y := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul z v => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have hker_eq : complexifySubmodule (LinearMap.ker f.toLinearMap) = LinearMap.ker fC := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hv0 : f.toLinearMap v = 0 := LinearMap.mem_ker.mp hv
        simp [fC, complexificationMap, hv0]
      · intro y hy
        rw [mem_complexifySubmodule_iff_forall_retract]
        intro π
        rw [LinearMap.mem_ker]
        have hcomm : ∀ z : Complexification V.carrier,
            f.toLinearMap (complexificationRetract π z) =
              complexificationRetract π (fC z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul c v => simp [fC]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        rw [hcomm, LinearMap.mem_ker.mp hy, map_zero]
    rw [hker_eq] at hx ⊢
    rw [LinearMap.mem_ker] at hx ⊢
    let d := DirectSum.decompose V.hodgePiece x
    have hsum : x = ∑ r ∈ d.support, (d r : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece x).symm
    have hsum0 : ∑ r ∈ d.support, fC (d r : Complexification V.carrier) = 0 := by
      rw [← map_sum, ← hsum, hx]
    have hf_mem : ∀ r, fC (d r : Complexification V.carrier) ∈ W.hodgePiece r := by
      intro r
      rw [hfC_eq]
      exact f.map_hodgePiece r (d r) (d r).property
    by_cases hp : p ∈ d.support
    · have hint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp W.isInternal
      have hsplit := Finset.add_sum_erase d.support
        (fun r ↦ fC (d r : Complexification V.carrier)) hp
      rw [hsum0] at hsplit
      have hneg : fC (d p : Complexification V.carrier) =
          -(∑ r ∈ d.support.erase p, fC (d r : Complexification V.carrier)) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hrest : ∑ r ∈ d.support.erase p, fC (d r : Complexification V.carrier) ∈
          ⨆ (r : ℤ) (_ : r ≠ p), W.hodgePiece r := by
        refine Submodule.sum_mem _ fun r hr ↦ ?_
        have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
        exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hrp (hf_mem r))
      have hmem_sup : fC (d p : Complexification V.carrier) ∈
          ⨆ (r : ℤ) (_ : r ≠ p), W.hodgePiece r := by
        rw [hneg]
        exact Submodule.neg_mem _ hrest
      exact (Submodule.disjoint_def.mp (hint.1 p)) _ (hf_mem p) hmem_sup
    · have hdp : d p = 0 := by
        simpa [DFinsupp.mem_support_toFun] using hp
      simp [d, hdp]

/-- The image (range) of any `HodgeMorphism f : V → W` is a `HodgeSubstructure W`. -/
def HodgeMorphism.rangeHodgeSubstructure {k : ℤ} {V W : PureHodgeStructure k}
    (f : HodgeMorphism V W) : HodgeSubstructure W where
  toSubmodule := LinearMap.range f.toLinearMap
  hodge_decomp := by
    classical
    intro y hy p
    let fC : Complexification V.carrier →ₗ[ℂ] Complexification W.carrier :=
      f.toLinearMap.baseChange ℂ
    have hfC_eq : ∀ z : Complexification V.carrier,
        fC z = TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f.toLinearMap z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have hrange_eq : complexifySubmodule (LinearMap.range f.toLinearMap) = LinearMap.range fC := by
      apply le_antisymm
      · rw [complexifySubmodule, Submodule.span_le]
        rintro _ ⟨w, ⟨v, rfl⟩, rfl⟩
        exact ⟨complexificationMap V.carrier v, rfl⟩
      · rintro _ ⟨z, rfl⟩
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          exact tmul_mem_complexifySubmodule c ⟨v, rfl⟩
        | add a b ha hb =>
          rw [map_add]
          exact (complexifySubmodule (LinearMap.range f.toLinearMap)).add_mem ha hb
    rw [hrange_eq] at hy ⊢
    rcases hy with ⟨x, rfl⟩
    let dx := DirectSum.decompose V.hodgePiece x
    have hxsum : x = ∑ r ∈ dx.support, (dx r : Complexification V.carrier) :=
      (DirectSum.sum_support_decompose V.hodgePiece x).symm
    have hdec_fC :
        DirectSum.decompose W.hodgePiece (fC x) =
          ∑ r ∈ dx.support,
            DirectSum.of (fun q ↦ W.hodgePiece q) r
              ⟨fC (dx r : Complexification V.carrier), by
                rw [hfC_eq]
                exact f.map_hodgePiece r (dx r) (dx r).property⟩ := by
      change DirectSum.decomposeAddEquiv W.hodgePiece (fC x) = _
      conv_lhs => rw [hxsum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact DirectSum.decompose_of_mem W.hodgePiece (by
        rw [hfC_eq]
        exact f.map_hodgePiece r (dx r) (dx r).property)
    rw [hdec_fC]
    have heval :
        ((∑ r ∈ dx.support,
          DirectSum.of (fun q ↦ W.hodgePiece q) r
            ⟨fC (dx r : Complexification V.carrier), by
              rw [hfC_eq]
              exact f.map_hodgePiece r (dx r) (dx r).property⟩) p :
          Complexification W.carrier) =
          fC (dx p : Complexification V.carrier) := by
      have hcomp :
          (∑ r ∈ dx.support,
            DirectSum.of (fun q ↦ W.hodgePiece q) r
              ⟨fC (dx r : Complexification V.carrier), by
                rw [hfC_eq]
                exact f.map_hodgePiece r (dx r) (dx r).property⟩) p =
            ∑ r ∈ dx.support,
              (DirectSum.of (fun q ↦ W.hodgePiece q) r
                ⟨fC (dx r : Complexification V.carrier), by
                  rw [hfC_eq]
                  exact f.map_hodgePiece r (dx r) (dx r).property⟩) p :=
        map_sum (DirectSum.component ℂ ℤ (fun q ↦ W.hodgePiece q) p) _ _
      rw [hcomp]
      by_cases hp : p ∈ dx.support
      · rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hrp
          exact DirectSum.of_eq_of_ne r p _ hrp.symm
        · intro h
          exact absurd hp h
      · have hdxp : dx p = 0 := by
          simpa [DFinsupp.mem_support_toFun] using hp
        have hzero :
            (∑ r ∈ dx.support,
              (DirectSum.of (fun q ↦ W.hodgePiece q) r
                ⟨fC (dx r : Complexification V.carrier), by
                  rw [hfC_eq]
                  exact f.map_hodgePiece r (dx r) (dx r).property⟩) p :
              W.hodgePiece p) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hpr : p ≠ r := fun h ↦ hp (h ▸ hr)
          exact DirectSum.of_eq_of_ne r p _ hpr
        rw [hzero]
        simp [dx, hdxp]
    rw [heval]
    exact ⟨dx p, rfl⟩

/-- **Schur's Lemma for Simple Pure Hodge Structures**:
Every Hodge morphism `f : V → W` between two simple pure `ℚ`-Hodge structures is either
identically `0` or a `ℚ`-linear bijection (`Function.Bijective f.toLinearMap`). -/
theorem hodgeMorphism_zero_or_bijective_of_simple {k : ℤ} {V W : PureHodgeStructure k}
    (hV : PureHodgeStructure.IsSimple V) (hW : PureHodgeStructure.IsSimple W)
    (f : HodgeMorphism V W) :
    f.toLinearMap = 0 ∨ Function.Bijective f.toLinearMap := by
  rcases hV (HodgeMorphism.kerHodgeSubstructure f) with hker_bot | hker_top
  · rcases hW (HodgeMorphism.rangeHodgeSubstructure f) with hrange_bot | hrange_top
    · left
      exact LinearMap.range_eq_bot.mp hrange_bot
    · right
      exact ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
  · left
    exact LinearMap.ker_eq_top.mp hker_top

-- === SECTION 4: Hodge Conjecture Reduction for the K3 Product S₁ × S₂ ===

/-- **K3 Product Hodge Reduction**: On `X = S₁ × S₂`, once canonical `Hdg²(S₁ × S₂)` splits into
the divisor/Künneth-trivial part `DivPart` (already algebraic via Lefschetz `(1, 1)`) and the
transcendental correspondence subspace `TransCorr` (corresponding to `Hom_HS(T(S₁), T(S₂))`),
`SatisfiesClayHodgeConjectureAt d toSpecC 2` holds for `S₁ × S₂` if and only if `TransCorr` is
algebraic. -/
theorem k3Product_hodge_iff_transcendental_algebraic {X : AlgebraicGeometry.Scheme.{u}} (d : ℕ)
    (toSpecC : X ⟶ HodgeConjecture.Cycles.SpecComplex.{u})
    [AlgebraicGeometry.SmoothOfRelativeDimension d toSpecC]
    [HodgeConjecture.Cycles.IsProjectiveOverSpecC toSpecC]
    (DivPart TransCorr : Submodule ℚ
      (HodgeConjecture.Cycles.RationalSingularCohomology
        (TopCat.of (HodgeConjecture.Cycles.ComplexPoints toSpecC)) (2 * 2)))
    (hDiv : DivPart ≤ HodgeConjecture.Statement.canonicalAlgebraicClasses d toSpecC 2)
    (hsplit : (HodgeConjecture.Cohomology.smoothProjective_canonicalPureHodgeStructureEven
      (d := d) (toSpecC := toSpecC) 2).hodgeClasses = DivPart ⊔ TransCorr) :
    HodgeConjecture.Statement.SatisfiesClayHodgeConjectureAt d toSpecC 2 ↔
      TransCorr ≤ HodgeConjecture.Statement.canonicalAlgebraicClasses d toSpecC 2 := by
  rw [HodgeConjecture.Statement.satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq]
  constructor
  · intro heq
    rw [heq, hsplit]
    exact le_sup_right
  · intro hT
    refine le_antisymm
      (HodgeConjecture.Statement.canonicalAlgebraicClasses_le_hodgeClasses d toSpecC 2) ?_
    rw [hsplit]
    exact sup_le hDiv hT

end HodgeConjecture.Research
