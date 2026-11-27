/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.LocalCohomologyThomClass

/-!
# Phase 24, Module 24B-2: Finite-Union Poincaré Duality & Zariski-Complement `ext₀` Surjectivity

This module (Part 2 of the 3-module Phase 24B split) establishes compactly supported Poincaré
duality on arbitrary finite chart-convex unions and surjectivity of extension-by-zero on the
complement of any codimension-`c` Zariski-closed subset of a smooth complex projective variety:

1. **Real `C^∞` Wedge Product & Compact–Ordinary Poincaré Pairing**:
   - `realCInfCastDeg`, `realCInfWedge`, `realCInfExtDeriv_wedge`,
     `realCompactDeRhamPoincarePairingEq`, `realCompactDeRhamPoincarePairing`,
     `compactDeRhamPoincarePairing`.
   - Open-inclusion naturality via `compactManifoldIntegral_extendByZero` and compact-manifold
     identification with `deRhamPoincarePairing` via
     `compactManifoldIntegral_eq_manifoldIntegral_of_compact`.
2. **Topological Preliminaries (`SigmaCompactSpace`), Chart-Convex Preimages & Base Cases**:
   - `secondCountableTopology_of_isChartConvexGoodCover`,
     `sigmaCompactSpace_of_isChartConvexGoodCover`, `isChartConvexOpen_preimage`,
     `contractibleOfChartConvexOpen`, `isGoodCover_of_isChartConvexGoodCover`, and base cases
     `r = 0, 1` via `chartConvex_compactDeRham_props`.
3. **Mayer–Vietoris Induction & Finite-Union Poincaré Duality**:
   - Dual-exactness ladder aligning `deRhamMayerVietorisSES` with the `ℂ`-dual of
     `compactDeRhamMVSES` via `five_lemma_bijective`, yielding
     `chartConvexGoodCover_deRhamPoincareDuality` and
     `finiteChartConvexUnion_deRhamPoincareDuality`.
4. **Compact-to-Finite-Union Cover & Zariski-Complement `ext₀` Surjectivity**:
   - `exists_finiteChartConvexUnion_of_isCompact_subset` and
     `compactExtendByZero_deRham_surjective_compl_zariskiClosed`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace Opposite Convexity
open scoped Manifold ContDiff BigOperators Matrix Simplicial TensorProduct

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: Gerçel C^∞ Kama Çarpımı ve Kompakt–Olağan Poincaré Çiftlenmesi ===

section RealWedgeAndCompactPoincarePairing

/-- Degree cast `RealCInfForm (Fin d → ℂ) M a ≃ₗ[ℂ] RealCInfForm (Fin d → ℂ) M b` on a complex
`d`-manifold `M` (transferred from `CInfDifferentialForm.castDeg` via `cinfFormEquivReal`). -/
def realCInfCastDeg {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] :
    letI := isManifold_real_infty d M
    RealCInfForm (Fin d → ℂ) M a ≃ₗ[ℂ] RealCInfForm (Fin d → ℂ) M b :=
  letI := isManifold_real_infty d M
  (cinfFormEquivReal d M a).symm.trans
    ((CInfDifferentialForm.castDeg h).trans (cinfFormEquivReal d M b))

@[simp]
lemma realCInfCastDeg_inChart {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M a)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ) :
    letI := isManifold_real_infty d M
    (realCInfCastDeg h α).inChart e he w = altDomCast h (α.inChart e he w) := rfl

lemma realCInfCastDeg_rfl {d a : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M a) :
    letI := isManifold_real_infty d M
    realCInfCastDeg rfl α = α := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  rw [realCInfCastDeg_inChart, altDomCast_rfl]

lemma realCInfCastDeg_trans {d a b c : ℕ} (h₁ : a = b) (h₂ : b = c) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M a) :
    letI := isManifold_real_infty d M
    realCInfCastDeg h₂ (realCInfCastDeg h₁ α) = realCInfCastDeg (h₁.trans h₂) α := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w; ext v
  rfl

lemma realCInfExtDeriv_castDeg {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M a) :
    letI := isManifold_real_infty d M
    realCInfExtDeriv (Fin d → ℂ) M b (realCInfCastDeg h α) =
      realCInfCastDeg (congrArg (· + 1) h) (realCInfExtDeriv (Fin d → ℂ) M a α) := by
  let _ := isManifold_real_infty d M
  subst h
  rw [realCInfCastDeg_rfl, realCInfCastDeg_rfl]

/-- Wedge product `RealCInfForm (Fin d → ℂ) M p → RealCInfForm (Fin d → ℂ) M q →
RealCInfForm (Fin d → ℂ) M (p + q)` on any complex `d`-manifold `M`. -/
def realCInfWedge (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (p q : ℕ)
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    RealCInfForm (Fin d → ℂ) M (p + q) :=
  letI := isManifold_real_infty d M
  cinfFormEquivReal d M (p + q)
    (cinfWedge d M p q ((cinfFormEquivReal d M p).symm α) ((cinfFormEquivReal d M q).symm β))

@[simp]
lemma realCInfWedge_inChart {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ) :
    letI := isManifold_real_infty d M
    (realCInfWedge d M p q α β).inChart e he w = altWedge (α.inChart e he w) (β.inChart e he w) :=
  rfl

lemma realCInfWedge_add_left {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α₁ α₂ : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q (α₁ + α₂) β =
      realCInfWedge d M p q α₁ β + realCInfWedge d M p q α₂ β := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_add_left (α₁.inChart e he w) (α₂.inChart e he w) (β.inChart e he w)

lemma realCInfWedge_add_right {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β₁ β₂ : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q α (β₁ + β₂) =
      realCInfWedge d M p q α β₁ + realCInfWedge d M p q α β₂ := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_add_right (α.inChart e he w) (β₁.inChart e he w) (β₂.inChart e he w)

lemma realCInfWedge_smul_left {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (c : ℂ) (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q (c • α) β = c • realCInfWedge d M p q α β := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_smul_left c (α.inChart e he w) (β.inChart e he w)

lemma realCInfWedge_smul_right {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (c : ℂ) (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q α (c • β) = c • realCInfWedge d M p q α β := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_smul_right c (α.inChart e he w) (β.inChart e he w)

lemma realCInfWedge_zero_left {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q 0 β = 0 := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_zero_left_form (β.inChart e he w)

lemma realCInfWedge_zero_right {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p) :
    letI := isManifold_real_infty d M
    realCInfWedge d M p q α 0 = 0 := by
  let _ := isManifold_real_infty d M
  apply RealCInfForm.ext; intro e he w
  exact altWedge_zero_right_form (α.inChart e he w)

/-- **Graded Leibniz Rule for `realCInfWedge`**:
`d(α ∧ β) = castDeg (dα ∧ β) + (-1)^p • (α ∧ dβ)`. -/
theorem realCInfExtDeriv_wedge {d p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M q) :
    letI := isManifold_real_infty d M
    realCInfExtDeriv (Fin d → ℂ) M (p + q) (realCInfWedge d M p q α β) =
      realCInfCastDeg (Nat.succ_add p q)
        (realCInfWedge d M (p + 1) q (realCInfExtDeriv (Fin d → ℂ) M p α) β) +
      ((-1 : ℂ) ^ p) • realCInfWedge d M p (q + 1) α (realCInfExtDeriv (Fin d → ℂ) M q β) := by
  let _ := isManifold_real_infty d M
  let α' : CInfDifferentialForm d M p := (cinfFormEquivReal d M p).symm α
  let β' : CInfDifferentialForm d M q := (cinfFormEquivReal d M q).symm β
  have h1 := cinfExtDeriv_wedge α' β'
  have h2 := congrArg (cinfFormEquivReal d M (p + q + 1)) h1
  rw [cinfFormEquivReal_extDeriv, map_add, map_smul] at h2
  refine h2.trans ?_
  apply congrArg₂ (· + ·)
  · apply RealCInfForm.ext; intro e he w; ext v
    change altDomCast (Nat.succ_add p q)
      (altWedge ((cinfExtDeriv d M p α').inChart e he w) (β'.inChart e he w)) v = _
    have hα : cinfFormEquivReal d M (p + 1) (cinfExtDeriv d M p α') =
        realCInfExtDeriv (Fin d → ℂ) M p α := by
      rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply]
    have hpt := congrArg (fun f ↦ f.inChart e he w) hα
    exact congrArg (fun x ↦ altDomCast (Nat.succ_add p q) (altWedge x (β.inChart e he w)) v) hpt
  · apply congrArg (((-1 : ℂ) ^ p) • ·)
    apply RealCInfForm.ext; intro e he w; ext v
    change altWedge (α'.inChart e he w) ((cinfExtDeriv d M q β').inChart e he w) v = _
    have hβ : cinfFormEquivReal d M (q + 1) (cinfExtDeriv d M q β') =
        realCInfExtDeriv (Fin d → ℂ) M q β := by
      rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply]
    have hpt := congrArg (fun f ↦ f.inChart e he w) hβ
    exact congrArg (fun x ↦ altWedge (α.inChart e he w) x v) hpt

/-- Degree cast on compactly supported forms `CompactCInfForm (Fin d → ℂ) M`. -/
def compactCInfCastDeg {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] :
    letI := isManifold_real_infty d M
    CompactCInfForm (Fin d → ℂ) M a ≃ₗ[ℂ] CompactCInfForm (Fin d → ℂ) M b :=
  letI := isManifold_real_infty d M
  let fwd : CompactCInfForm (Fin d → ℂ) M a →ₗ[ℂ] CompactCInfForm (Fin d → ℂ) M b :=
    { toFun := fun α ↦ ⟨realCInfCastDeg h α.val, by
        obtain ⟨K, hK, hαK⟩ := α.prop
        refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
        rw [realCInfCastDeg_inChart, hαK x hx e he hxe, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (realCInfCastDeg h) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (realCInfCastDeg h) _ _) }
  let bwd : CompactCInfForm (Fin d → ℂ) M b →ₗ[ℂ] CompactCInfForm (Fin d → ℂ) M a :=
    { toFun := fun β ↦ ⟨realCInfCastDeg h.symm β.val, by
        obtain ⟨K, hK, hβK⟩ := β.prop
        refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
        rw [realCInfCastDeg_inChart, hβK x hx e he hxe, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (realCInfCastDeg h.symm) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (realCInfCastDeg h.symm) _ _) }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun β ↦ Subtype.ext (by
      change realCInfCastDeg h (realCInfCastDeg h.symm β.val) = β.val
      rw [realCInfCastDeg_trans, realCInfCastDeg_rfl]))
    (LinearMap.ext fun α ↦ Subtype.ext (by
      change realCInfCastDeg h.symm (realCInfCastDeg h α.val) = α.val
      rw [realCInfCastDeg_trans, realCInfCastDeg_rfl]))

lemma compactCInfCastDeg_sub {d k₁ k₂ : ℕ} (h : k₁ = k₂)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (a b : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M k₁) :
    letI := isManifold_real_infty d M
    compactCInfCastDeg h (a - b) = compactCInfCastDeg h a - compactCInfCastDeg h b := by
  let _ := isManifold_real_infty d M
  exact (compactCInfCastDeg h).toLinearMap.map_sub a b

/-- Wedge of an ordinary `p`-form with a compactly supported `q`-form is compactly supported. -/
def compactCInfWedgeRight (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (p q : ℕ) :
    letI := isManifold_real_infty d M
    RealCInfForm (Fin d → ℂ) M p →ₗ[ℂ]
      CompactCInfForm (Fin d → ℂ) M q →ₗ[ℂ] CompactCInfForm (Fin d → ℂ) M (p + q) :=
  letI := isManifold_real_infty d M
  { toFun := fun α ↦
      { toFun := fun β ↦ ⟨realCInfWedge d M p q α β.val, by
          obtain ⟨K, hK, hβK⟩ := β.prop
          refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
          rw [realCInfWedge_inChart, hβK x hx e he hxe, altWedge_zero_right_form]⟩
        map_add' := fun β₁ β₂ ↦ Subtype.ext (realCInfWedge_add_right α β₁.val β₂.val)
        map_smul' := fun c β ↦ Subtype.ext (realCInfWedge_smul_right c α β.val) }
    map_add' := fun α₁ α₂ ↦ LinearMap.ext fun β ↦
      Subtype.ext (realCInfWedge_add_left α₁ α₂ β.val)
    map_smul' := fun c α ↦ LinearMap.ext fun β ↦
      Subtype.ext (realCInfWedge_smul_left c α β.val) }

/-- **Projection Formula (Form Level, `U ↪ M`)**:
`j_*(j^* α ∧ β) = α ∧ j_* β` for any open `U : Opens M`, `α : Ω^p(M)`, `β : Ω^q_c(U)`. -/
lemma compactCInfExtendByZeroForm_wedge {d p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (U : Opens M)
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M p)
    (β : letI := isManifold_real_infty d U; CompactCInfForm (Fin d → ℂ) U q) :
    letI := isManifold_real_infty d M
    compactCInfExtendByZeroForm (Fin d → ℂ) U (p + q)
      (compactCInfWedgeRight d U p q
        (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) p α) β) =
      compactCInfWedgeRight d M p q α (compactCInfExtendByZeroForm (Fin d → ℂ) U q β) := by
  let _ := isManifold_real_infty d M
  apply Subtype.ext; apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · by_cases hu : e.symm w ∈ U
    · rw [compactCInfExtendByZeroForm_inChart_of_mem U _ he hw hu]
      change (altWedge
          ((realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) p α).inChart
            ((chartAt (Fin d → ℂ) (e.symm w)).subtypeRestr ⟨⟨e.symm w, hu⟩⟩)
            (chart_mem_atlas _ (⟨e.symm w, hu⟩ : U))
            (((chartAt (Fin d → ℂ) (e.symm w)).subtypeRestr ⟨⟨e.symm w, hu⟩⟩) ⟨e.symm w, hu⟩))
          (β.val.inChart
            ((chartAt (Fin d → ℂ) (e.symm w)).subtypeRestr ⟨⟨e.symm w, hu⟩⟩)
            (chart_mem_atlas _ (⟨e.symm w, hu⟩ : U))
            (((chartAt (Fin d → ℂ) (e.symm w)).subtypeRestr ⟨⟨e.symm w, hu⟩⟩)
              ⟨e.symm w, hu⟩))).compContinuousLinearMap
          (fderiv ℝ (chartAt (Fin d → ℂ) (e.symm w) ∘ e.symm) w) =
        altWedge (α.inChart e he w)
          ((compactCInfExtendByZeroForm (Fin d → ℂ) U q β).val.inChart e he w)
      rw [altWedge_compContinuousLinearMap,
        compactCInfExtendByZeroForm_inChart_of_mem U β he hw hu]
      congr 1
      let x : U := ⟨e.symm w, hu⟩
      let eM := chartAt (Fin d → ℂ) x.val
      let heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ x.val
      let eU := eM.subtypeRestr ⟨x⟩
      let heU : eU ∈ atlas (Fin d → ℂ) U := chart_mem_atlas _ x
      have hx_src : x ∈ eU.source := mem_chart_source _ x
      have hx_tgt : eU x ∈ eU.target := eU.map_source hx_src
      have hsym_x : eU.symm (eU x) = x := eU.left_inv hx_src
      have hpb := realCInfPullbackForm_inChart_of_mem
        (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) α heU heM hx_tgt
        (by change (eU.symm (eU x)).val ∈ eM.source; rw [hsym_x]; exact mem_chart_source _ x.val)
      have hev_id : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U).toFun ∘ eU.symm)
          =ᶠ[𝓝 (eU x)] _root_.id := by
        filter_upwards [eU.open_target.mem_nhds hx_tgt] with z hz; exact eU.right_inv hz
      rw [hev_id.fderiv_eq, fderiv_id, hsym_x] at hpb
      have hU_eq :
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) p α).inChart
            eU heU (eU x) = α.inChart eM heM (eM x.val) := by
        ext v; exact congrArg (fun f ↦ f v) hpb
      rw [hU_eq]
      exact α.pullback_compat e he eM heM w ⟨hw, mem_chart_source _ x.val⟩
    · rw [compactCInfExtendByZeroForm_inChart_of_notMem U _ he hu]
      change 0 = altWedge (α.inChart e he w)
        ((compactCInfExtendByZeroForm (Fin d → ℂ) U q β).val.inChart e he w)
      rw [compactCInfExtendByZeroForm_inChart_of_notMem U β he hu, altWedge_zero_right_form]
  · rw [(compactCInfExtendByZeroForm (Fin d → ℂ) U (p + q) _).val.zero_outside e he w hw,
      (compactCInfWedgeRight d M p q α _).val.zero_outside e he w hw]

/-- `compactCInfExtendByZeroForm` commutes with `compactCInfCastDeg`. -/
lemma compactCInfExtendByZeroForm_castDeg {d a b : ℕ} (h : a = b) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (U : Opens M)
    (β : letI := isManifold_real_infty d U; CompactCInfForm (Fin d → ℂ) U a) :
    letI := isManifold_real_infty d M
    compactCInfExtendByZeroForm (Fin d → ℂ) U b (compactCInfCastDeg h β) =
      compactCInfCastDeg h (compactCInfExtendByZeroForm (Fin d → ℂ) U a β) := by
  let _ := isManifold_real_infty d M
  subst h
  apply Subtype.ext; apply RealCInfForm.ext; intro e he w
  have h1 : compactCInfCastDeg rfl β = β := Subtype.ext (realCInfCastDeg_rfl β.val)
  have h2 : compactCInfCastDeg rfl (compactCInfExtendByZeroForm (Fin d → ℂ) U a β) =
      compactCInfExtendByZeroForm (Fin d → ℂ) U a β := Subtype.ext (realCInfCastDeg_rfl _)
  rw [h1, h2]

/-- **Stokes Vanishing for `compactManifoldIntegral` of Wedge with Exact Left Factor**:
for `k + 1 + m = 2 * d`, `∫_M dη ∧ β + (-1)^k ∫_M η ∧ dβ = 0`. -/
lemma compactManifoldIntegral_wedge_leibniz {d k m : ℕ} (h : k + 1 + m = 2 * d) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M]
    (η : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M k)
    (β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M m) :
    letI := isManifold_real_infty d M
    compactManifoldIntegral d M
        (compactCInfCastDeg h
          (compactCInfWedgeRight d M (k + 1) m (realCInfExtDeriv (Fin d → ℂ) M k η) β)) +
      ((-1 : ℂ) ^ k) * compactManifoldIntegral d M
        (compactCInfCastDeg (by omega : k + (m + 1) = 2 * d)
          (compactCInfWedgeRight d M k (m + 1) η (compactCInfExtDeriv (Fin d → ℂ) M m β))) = 0 := by
  let _ := isManifold_real_infty d M
  have hd : 1 ≤ d := by omega
  let ζ : CompactCInfForm (Fin d → ℂ) M (2 * d - 1) :=
    compactCInfCastDeg (by omega : k + m = 2 * d - 1) (compactCInfWedgeRight d M k m η β)
  have hstokes := compactManifoldIntegral_extDeriv_eq_zero hd ζ
  have hEq :
      (⟨cinfFormEquivReal d M (2 * d)
        (CInfDifferentialForm.castDeg (by omega : 2 * d - 1 + 1 = 2 * d)
          ((cinfFormEquivReal d M (2 * d - 1 + 1)).symm
            (compactCInfExtDeriv (Fin d → ℂ) M (2 * d - 1) ζ).val)), by
          obtain ⟨K, hK, hζ⟩ := (compactCInfExtDeriv (Fin d → ℂ) M (2 * d - 1) ζ).prop
          refine ⟨K, hK, fun x hx e he hxe ↦ ?_⟩
          change altDomCast (by omega : 2 * d - 1 + 1 = 2 * d)
            ((compactCInfExtDeriv (Fin d → ℂ) M (2 * d - 1) ζ).val.inChart e he (e x)) = 0
          rw [hζ x hx e he hxe, map_zero]⟩ : CompactCInfForm (Fin d → ℂ) M (2 * d)) =
        compactCInfCastDeg h
          (compactCInfWedgeRight d M (k + 1) m (realCInfExtDeriv (Fin d → ℂ) M k η) β) +
        ((-1 : ℂ) ^ k) • compactCInfCastDeg (by omega : k + (m + 1) = 2 * d)
          (compactCInfWedgeRight d M k (m + 1) η (compactCInfExtDeriv (Fin d → ℂ) M m β)) := by
    apply Subtype.ext
    have hstep :
        realCInfCastDeg (by omega : 2 * d - 1 + 1 = 2 * d)
          (realCInfExtDeriv (Fin d → ℂ) M (2 * d - 1)
            (realCInfCastDeg (by omega : k + m = 2 * d - 1) (realCInfWedge d M k m η β.val))) =
        realCInfCastDeg h
          (realCInfWedge d M (k + 1) m (realCInfExtDeriv (Fin d → ℂ) M k η) β.val) +
        ((-1 : ℂ) ^ k) • realCInfCastDeg (by omega : k + (m + 1) = 2 * d)
          (realCInfWedge d M k (m + 1) η (realCInfExtDeriv (Fin d → ℂ) M m β.val)) := by
      rw [realCInfExtDeriv_castDeg, realCInfCastDeg_trans, realCInfExtDeriv_wedge,
        map_add, map_smul, realCInfCastDeg_trans]
    exact hstep
  rw [hEq, map_add, map_smul, smul_eq_mul] at hstokes
  exact hstokes

/-- **Compact–Ordinary Poincaré Pairing (Degree-Sum Form `j + m = 2 * d`)**:
`H^j_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^m_{c,dR}(M, ℂ) →ₗ[ℂ] ℂ` on any Hausdorff complex `d`-manifold `M`. -/
def realCompactDeRhamPoincarePairingEq (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] {j m : ℕ} (h : j + m = 2 * d) :
    letI := isManifold_real_infty d M
    RealCInfDeRhamCohomology (Fin d → ℂ) M j →ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin d → ℂ) M m →ₗ[ℂ] ℂ :=
  letI := isManifold_real_infty d M
  let onClosed : RealCInfClosedForms (Fin d → ℂ) M j →ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin d → ℂ) M m →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦
        Submodule.liftQ ((compactCInfDeRhamComplex (Fin d → ℂ) M).B m)
          { toFun := fun β ↦
              compactManifoldIntegral d M
                (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val β.val))
            map_add' := fun β₁ β₂ ↦ by
              let β₁' : CompactCInfForm (Fin d → ℂ) M m := β₁.val
              let β₂' : CompactCInfForm (Fin d → ℂ) M m := β₂.val
              change compactManifoldIntegral d M
                (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val (β₁' + β₂'))) =
                compactManifoldIntegral d M
                  (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val β₁')) +
                compactManifoldIntegral d M
                  (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val β₂'))
              rw [LinearMap.map_add, LinearEquiv.map_add, LinearMap.map_add]
            map_smul' := fun c β ↦ by
              let β' : CompactCInfForm (Fin d → ℂ) M m := β.val
              change compactManifoldIntegral d M
                (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val (c • β'))) =
                c • compactManifoldIntegral d M
                  (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val β'))
              rw [LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.map_smul] }
          (by
            intro β hβ
            rw [LinearMap.mem_ker]
            cases m with
            | zero =>
              rw [SimpleCochainComplex.B, Submodule.mem_bot] at hβ
              subst hβ
              change compactManifoldIntegral d M
                (compactCInfCastDeg h (compactCInfWedgeRight d M j 0 α.val 0)) = 0
              rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
            | succ m' =>
              rcases hβ with ⟨γ, hγ⟩
              let β' : CompactCInfForm (Fin d → ℂ) M (m' + 1) := β.val
              let γ' : CompactCInfForm (Fin d → ℂ) M m' := γ
              change compactManifoldIntegral d M
                (compactCInfCastDeg h (compactCInfWedgeRight d M j (m' + 1) α.val β')) = 0
              have hβeq : β' = compactCInfExtDeriv (Fin d → ℂ) M m' γ' := hγ.symm
              rw [hβeq]
              have hleib := compactManifoldIntegral_wedge_leibniz (by omega : j + 1 + m' = 2 * d)
                α.val γ'
              have hdα : realCInfExtDeriv (Fin d → ℂ) M j α.val = 0 := α.prop
              rw [hdα, LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero,
                LinearMap.map_zero, zero_add] at hleib
              have hsign : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
              exact (mul_eq_zero.mp hleib).resolve_left hsign)
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun y ↦ by
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        let β' : CompactCInfForm (Fin d → ℂ) M m := β.val
        change compactManifoldIntegral d M
          (compactCInfCastDeg h (compactCInfWedgeRight d M j m (α₁.val + α₂.val) β')) =
          compactManifoldIntegral d M
            (compactCInfCastDeg h (compactCInfWedgeRight d M j m α₁.val β')) +
          compactManifoldIntegral d M
            (compactCInfCastDeg h (compactCInfWedgeRight d M j m α₂.val β'))
        rw [LinearMap.map_add, LinearMap.add_apply, LinearEquiv.map_add, LinearMap.map_add]
      map_smul' := fun c α ↦ LinearMap.ext fun y ↦ by
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        let β' : CompactCInfForm (Fin d → ℂ) M m := β.val
        change compactManifoldIntegral d M
          (compactCInfCastDeg h (compactCInfWedgeRight d M j m (c • α.val) β')) =
          c • compactManifoldIntegral d M
            (compactCInfCastDeg h (compactCInfWedgeRight d M j m α.val β'))
        rw [LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul, LinearMap.map_smul] }
  Submodule.liftQ (RealCInfExactForms (Fin d → ℂ) M j) onClosed (by
    intro α hα
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let β' : CompactCInfForm (Fin d → ℂ) M m := β.val
    cases j with
    | zero =>
      rw [RealCInfExactForms, Submodule.mem_bot] at hα
      subst hα
      change compactManifoldIntegral d M
        (compactCInfCastDeg h (compactCInfWedgeRight d M 0 m 0 β')) = 0
      rw [LinearMap.map_zero, LinearMap.zero_apply, LinearEquiv.map_zero, LinearMap.map_zero]
    | succ j' =>
      rcases hα with ⟨η, hη⟩
      change compactManifoldIntegral d M
        (compactCInfCastDeg h (compactCInfWedgeRight d M (j' + 1) m α.val β')) = 0
      have hαeq : α.val = realCInfExtDeriv (Fin d → ℂ) M j' η := hη.symm
      rw [hαeq]
      have hleib := compactManifoldIntegral_wedge_leibniz h η β'
      have hdβ : compactCInfExtDeriv (Fin d → ℂ) M m β' = 0 := β.prop
      rw [hdβ, LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero, mul_zero,
        add_zero] at hleib
      exact hleib)

@[simp]
lemma realCompactDeRhamPoincarePairingEq_mkClass {d j m : ℕ} (h : j + m = 2 * d) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M]
    (α : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M j)
    (hα : letI := isManifold_real_infty d M; realCInfExtDeriv (Fin d → ℂ) M j α = 0)
    (β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M m)
    (hβ : letI := isManifold_real_infty d M; compactCInfExtDeriv (Fin d → ℂ) M m β = 0) :
    letI := isManifold_real_infty d M
    realCompactDeRhamPoincarePairingEq d M h (realCInfDeRhamClass α hα)
        (compactCInfDeRhamClass β hβ) =
      compactManifoldIntegral d M (compactCInfCastDeg h (compactCInfWedgeRight d M j m α β)) :=
  rfl

/-- **Compact–Ordinary Poincaré Pairing on `RealCInfDeRhamCohomology`** (`k ≤ 2 * d`). -/
def realCompactDeRhamPoincarePairing (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] {k : ℕ} (hk : k ≤ 2 * d) :
    letI := isManifold_real_infty d M
    RealCInfDeRhamCohomology (Fin d → ℂ) M k →ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin d → ℂ) M (2 * d - k) →ₗ[ℂ] ℂ :=
  realCompactDeRhamPoincarePairingEq d M (Nat.add_sub_of_le hk)

/-- **Compact–Ordinary Poincaré Pairing on `CInfDeRhamCohomology`**:
`H^k_{dR,C^∞}(M, ℂ) →ₗ[ℂ] H^{2d-k}_{c,dR}(M, ℂ) →ₗ[ℂ] ℂ` for every `k ≤ 2 * d`. -/
def compactDeRhamPoincarePairing (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] {k : ℕ} (hk : k ≤ 2 * d) :
    letI := isManifold_real_infty d M
    CInfDeRhamCohomology d M k →ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin d → ℂ) M (2 * d - k) →ₗ[ℂ] ℂ :=
  letI := isManifold_real_infty d M
  (realCompactDeRhamPoincarePairing d M hk).comp (cinfDeRhamEquivReal d M k).toLinearMap

/-- **Open-Inclusion Naturality (`U ↪ M`)**:
`⟨α, j_* β⟩_M = ⟨j^* α, β⟩_U` via `compactManifoldIntegral_extendByZero`. -/
theorem realCompactDeRhamPoincarePairingEq_extendByZero {d j m : ℕ} (h : j + m = 2 * d)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M] (U : Opens M)
    (α : letI := isManifold_real_infty d M; RealCInfDeRhamCohomology (Fin d → ℂ) M j)
    (β : letI := isManifold_real_infty d U; CompactCInfDeRhamCohomology (Fin d → ℂ) U m) :
    letI := isManifold_real_infty d M
    realCompactDeRhamPoincarePairingEq d M h α (compactCInfExtendByZero (Fin d → ℂ) U m β) =
      realCompactDeRhamPoincarePairingEq d U h
        (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) j α) β := by
  let _ := isManifold_real_infty d M
  obtain ⟨⟨α₀, hα₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  obtain ⟨⟨β₀, hβ₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  change compactManifoldIntegral d M
      (compactCInfCastDeg h
        (compactCInfWedgeRight d M j m α₀ (compactCInfExtendByZeroForm (Fin d → ℂ) U m β₀))) =
    compactManifoldIntegral d U
      (compactCInfCastDeg h
        (compactCInfWedgeRight d U j m
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) j α₀) β₀))
  rw [← compactCInfExtendByZeroForm_wedge U α₀ β₀, ← compactCInfExtendByZeroForm_castDeg h U,
    compactManifoldIntegral_extendByZero U]

/-- **Projection Formula (Form Level, `U ≤ V`)**:
`j_{U → V*}(j_{U → V}^* α ∧ β) = α ∧ j_{U → V*} β` for `U ≤ V`, `α : Ω^j(V)`, `β : Ω^m_c(U)`. -/
lemma compactCInfExtendByZeroLeForm_wedge {d j m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    {U V : Opens M} (hUV : U ≤ V)
    (α₀ : letI := isManifold_real_infty d V; RealCInfForm (Fin d → ℂ) V j)
    (β₀' : letI := isManifold_real_infty d U; CompactCInfForm (Fin d → ℂ) U m) :
    letI := isManifold_real_infty d M
    compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV (j + m)
      (compactCInfWedgeRight d U j m
        (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α₀) β₀') =
      compactCInfWedgeRight d V j m α₀
        (compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV m β₀') := by
  let _ := isManifold_real_infty d M
  let ω₀ : CompactCInfForm (Fin d → ℂ) U (j + m) :=
    compactCInfWedgeRight d U j m
      (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α₀) β₀'
  apply Subtype.ext; apply RealCInfForm.ext; intro eV heV w
  by_cases hw : w ∈ eV.target
  · let eM := chartAt (Fin d → ℂ) (eV.symm w).val
    have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    have hy_src : (eV.symm w).val ∈ eM.source := mem_chart_source _ _
    have hpb_lhs := realCInfPullbackForm_inChart_of_mem
      (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V)
      (compactCInfExtendByZeroForm (Fin d → ℂ) U (j + m) ω₀).val heV heM hw hy_src
    have hpb_rhs := realCInfPullbackForm_inChart_of_mem
      (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V)
      (compactCInfExtendByZeroForm (Fin d → ℂ) U m β₀').val heV heM hw hy_src
    change (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V) (j + m)
      (compactCInfExtendByZeroForm (Fin d → ℂ) U (j + m) ω₀).val).inChart eV heV w =
      altWedge (α₀.inChart eV heV w)
        ((realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V) m
          (compactCInfExtendByZeroForm (Fin d → ℂ) U m β₀').val).inChart eV heV w)
    rw [hpb_lhs, hpb_rhs]
    change ((compactCInfExtendByZeroForm (Fin d → ℂ) U (j + m) ω₀).val.inChart eM heM
          (eM (eV.symm w).val)).compContinuousLinearMap
        (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w) =
      altWedge (α₀.inChart eV heV w)
        (((compactCInfExtendByZeroForm (Fin d → ℂ) U m β₀').val.inChart eM heM
            (eM (eV.symm w).val)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w))
    by_cases hu : (eV.symm w).val ∈ U
    · have hM_tgt : eM (eV.symm w).val ∈ eM.target := eM.map_source hy_src
      have hM_sym : eM.symm (eM (eV.symm w).val) = (eV.symm w).val := eM.left_inv hy_src
      have hM_hu : eM.symm (eM (eV.symm w).val) ∈ U := by rwa [hM_sym]
      rw [compactCInfExtendByZeroForm_inChart_of_mem U ω₀ heM hM_tgt hM_hu,
        compactCInfExtendByZeroForm_inChart_of_mem U β₀' heM hM_tgt hM_hu]
      have hcomp : ∀ (ξ : (Fin d → ℂ) [⋀^Fin (j + m)]→L[ℝ] ℂ)
          (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
          (ξ.compContinuousLinearMap A).compContinuousLinearMap B =
            ξ.compContinuousLinearMap (A.comp B) := fun _ _ _ ↦ by ext _; rfl
      have hcomp_m : ∀ (ξ : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ)
          (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
          (ξ.compContinuousLinearMap A).compContinuousLinearMap B =
            ξ.compContinuousLinearMap (A.comp B) := fun _ _ _ ↦ by ext _; rfl
      change ((altWedge
          ((realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α₀).inChart
            ((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
              ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩)
            (chart_mem_atlas _ (⟨eM.symm (eM (eV.symm w).val), hM_hu⟩ : U))
            (((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
              ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩) ⟨eM.symm (eM (eV.symm w).val), hM_hu⟩))
          (β₀'.val.inChart
            ((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
              ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩)
            (chart_mem_atlas _ (⟨eM.symm (eM (eV.symm w).val), hM_hu⟩ : U))
            (((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
              ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩)
              ⟨eM.symm (eM (eV.symm w).val), hM_hu⟩))).compContinuousLinearMap
          (fderiv ℝ (chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val)) ∘ eM.symm)
            (eM (eV.symm w).val))).compContinuousLinearMap
          (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w) =
        altWedge (α₀.inChart eV heV w)
          (((β₀'.val.inChart
              ((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
                ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩)
              (chart_mem_atlas _ (⟨eM.symm (eM (eV.symm w).val), hM_hu⟩ : U))
              (((chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val))).subtypeRestr
                ⟨⟨eM.symm (eM (eV.symm w).val), hM_hu⟩⟩)
                ⟨eM.symm (eM (eV.symm w).val), hM_hu⟩)).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) (eM.symm (eM (eV.symm w).val)) ∘ eM.symm)
              (eM (eV.symm w).val))).compContinuousLinearMap
            (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w))
      rw [hcomp, altWedge_compContinuousLinearMap, hcomp_m]
      congr 1
      let xU : U := ⟨eM.symm (eM (eV.symm w).val), hM_hu⟩
      let xV : V := eV.symm w
      let eMx := chartAt (Fin d → ℂ) xU.val
      let heMx : eMx ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ xU.val
      let eU := eMx.subtypeRestr ⟨xU⟩
      let heU : eU ∈ atlas (Fin d → ℂ) U := chart_mem_atlas _ xU
      have hxU_val : xU.val = xV.val := hM_sym
      have hinc_mem : (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun
          (eU.symm (eU xU)) ∈ eV.source := by
        rw [eU.left_inv (mem_chart_source _ xU)]
        change (⟨xU.val, hUV xU.prop⟩ : V) ∈ eV.source
        have hxv_eq : (⟨xU.val, hUV xU.prop⟩ : V) = xV := Subtype.ext hxU_val
        rw [hxv_eq]; exact eV.map_target hw
      have hpb_α := realCInfPullbackForm_inChart_of_mem
        (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) α₀ heU heV
        (eU.map_source (mem_chart_source _ xU)) hinc_mem
      rw [hpb_α]
      have hpt_inc : eV ((RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun
          (eU.symm (eU xU))) = w := by
        rw [eU.left_inv (mem_chart_source _ xU)]
        have hxv_eq : (⟨xU.val, hUV xU.prop⟩ : V) = xV := Subtype.ext hxU_val
        change eV (⟨xU.val, hUV xU.prop⟩ : V) = w
        rw [hxv_eq, eV.right_inv hw]
      rw [hpt_inc]
      have hcomp_p : ∀ (ξ : (Fin d → ℂ) [⋀^Fin j]→L[ℝ] ℂ)
          (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
          (ξ.compContinuousLinearMap A).compContinuousLinearMap B =
            ξ.compContinuousLinearMap (A.comp B) := fun _ _ _ ↦ by ext _; rfl
      rw [hcomp_p, ← ContinuousLinearMap.comp_assoc]
      have hderiv_id :
          ((fderiv ℝ (eV ∘ (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun ∘ eU.symm)
            (eU xU)).comp
            (fderiv ℝ (eMx ∘ eM.symm) (eM xV.val))).comp
            (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w)
          = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
        have hxU_src : xU ∈ eU.source := mem_chart_source _ xU
        have hxU_tgt : eU xU ∈ eU.target := eU.map_source hxU_src
        have hopen1 : IsOpen (eU.target ∩ eU.symm ⁻¹'
            ((RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun ⁻¹' eV.source)) :=
          eU.isOpen_inter_preimage_symm (eV.open_source.preimage (continuous_inclusion hUV))
        have hd1 : DifferentiableAt ℝ
            (eV ∘ (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun ∘ eU.symm) (eU xU) :=
          (((RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).contDiffOn_inCharts heU heV)
            |>.contDiffAt (hopen1.mem_nhds ⟨hxU_tgt, hinc_mem⟩)).differentiableAt (by simp)
        have htr_src : eM xV.val ∈ (eM.symm.trans eMx).source :=
          ⟨hM_tgt, by change eM.symm (eM xV.val) ∈ eMx.source; rw [hM_sym, ← hxU_val]
                      exact mem_chart_source _ xU.val⟩
        have hd2 : DifferentiableAt ℝ (eMx ∘ eM.symm) (eM xV.val) :=
          ((realChartTransition_contDiffOn heM heMx).contDiffAt
            ((eM.symm.trans eMx).open_source.mem_nhds htr_src)).differentiableAt (by simp)
        have hopen3 : IsOpen (eV.target ∩ eV.symm ⁻¹'
            ((RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ⁻¹' eM.source)) :=
          eV.isOpen_inter_preimage_symm (eM.open_source.preimage continuous_subtypeVal)
        have hd3 : DifferentiableAt ℝ
            (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w :=
          (((RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).contDiffOn_inCharts heV heM)
            |>.contDiffAt (hopen3.mem_nhds ⟨hw, hy_src⟩)).differentiableAt (by simp)
        have hpt2 : (eMx ∘ eM.symm) (eM xV.val) = eU xU := by
          change eMx (eM.symm (eM xV.val)) = eMx xU.val; rw [hM_sym, ← hxU_val]
        have hpt3 : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w =
            eM xV.val := rfl
        have hd12 : DifferentiableAt ℝ
            ((eV ∘ (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun ∘ eU.symm) ∘
              (eMx ∘ eM.symm)) (eM xV.val) := (hpt2.symm ▸ hd1).comp (eM xV.val) hd2
        have hev_all :
            (((eV ∘ (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV).toFun ∘ eU.symm) ∘
              (eMx ∘ eM.symm)) ∘
              (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm))
            =ᶠ[𝓝 w] _root_.id := by
          have hopen_w : IsOpen (eV.target ∩ eV.symm ⁻¹'
              (Subtype.val ⁻¹' ((U : Set M) ∩ eM.source ∩ eMx.source))) :=
            eV.isOpen_inter_preimage_symm
              (((U.isOpen.inter eM.open_source).inter eMx.open_source).preimage
                continuous_subtypeVal)
          have hw_mem : w ∈ eV.target ∩ eV.symm ⁻¹'
              (Subtype.val ⁻¹' ((U : Set M) ∩ eM.source ∩ eMx.source)) :=
            ⟨hw, ⟨hu, hy_src⟩, by rw [← hxU_val]; exact mem_chart_source _ xU.val⟩
          filter_upwards [hopen_w.mem_nhds hw_mem] with z hz
          have hz1 : eM.symm (eM (eV.symm z).val) = (eV.symm z).val := eM.left_inv hz.2.1.2
          have hzU : (⟨(eV.symm z).val, hz.2.1.1⟩ : U) ∈ eU.source := by
            rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hz.2.2
          have hz_tgt : eMx (eV.symm z).val ∈ eU.target := eU.map_source hzU
          have hz2 : (eU.symm (eMx (eV.symm z).val)).val = (eV.symm z).val := by
            have hsym := eMx.subtypeRestr_symm_apply ⟨xU⟩ hz_tgt
            change (eU.symm (eMx (eV.symm z).val)).val = eMx.symm (eMx (eV.symm z).val) at hsym
            rw [hsym, eMx.left_inv hz.2.2]
          change eV ⟨(eU.symm (eMx (eM.symm (eM (eV.symm z).val)))).val, _⟩ = z
          have hsub_eq : (⟨(eU.symm (eMx (eM.symm (eM (eV.symm z).val)))).val,
              hUV (eU.symm (eMx (eM.symm (eM (eV.symm z).val)))).prop⟩ : V) = eV.symm z := by
            apply Subtype.ext; rw [hz1, hz2]
          rw [hsub_eq, eV.right_inv hz.1]
        rw [← hpt2, ← fderiv_comp (eM xV.val) (hpt2.symm ▸ hd1) hd2, ← hpt3,
          ← fderiv_comp w (hpt3.symm ▸ hd12) hd3, hev_all.fderiv_eq, fderiv_id]
      rw [hderiv_id]; ext _; rfl
    · have hM_sym : eM.symm (eM (eV.symm w).val) = (eV.symm w).val := eM.left_inv hy_src
      have hM_notU : eM.symm (eM (eV.symm w).val) ∉ U := by rwa [hM_sym]
      rw [compactCInfExtendByZeroForm_inChart_of_notMem U ω₀ heM hM_notU,
        compactCInfExtendByZeroForm_inChart_of_notMem U β₀' heM hM_notU]
      have h0_l : (0 : (Fin d → ℂ) [⋀^Fin (j + m)]→L[ℝ] ℂ).compContinuousLinearMap
          (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w) =
          0 := by ext _; rfl
      have h0_r : (0 : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ).compContinuousLinearMap
          (fderiv ℝ (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) V).toFun ∘ eV.symm) w) =
          0 := by ext _; rfl
      rw [h0_l, h0_r, altWedge_zero_right_form]
  · rw [(compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV (j + m) ω₀).val.zero_outside eV heV w hw,
      (compactCInfWedgeRight d V j m α₀ _).val.zero_outside eV heV w hw]

/-- Integral-level open-inclusion naturality for `U ≤ V`:
`∫_V castDeg (α ∧ j_{U → V*} β) = ∫_U castDeg (j_{U → V}^* α ∧ β)`. -/
lemma compactManifoldIntegral_wedge_extendByZeroLe {d j m : ℕ} (h : j + m = 2 * d)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M] {U V : Opens M} (hUV : U ≤ V)
    (α₀ : letI := isManifold_real_infty d V; RealCInfForm (Fin d → ℂ) V j)
    (β₀ : letI := isManifold_real_infty d U; CompactCInfForm (Fin d → ℂ) U m) :
    letI := isManifold_real_infty d M
    compactManifoldIntegral d V
        (compactCInfCastDeg h
          (compactCInfWedgeRight d V j m α₀
            (compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV m β₀))) =
      compactManifoldIntegral d U
        (compactCInfCastDeg h
          (compactCInfWedgeRight d U j m
            (realCInfPullbackForm
              (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α₀) β₀)) := by
  let _ := isManifold_real_infty d M
  let ω₀ : CompactCInfForm (Fin d → ℂ) U (j + m) :=
    compactCInfWedgeRight d U j m
      (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α₀) β₀
  have hcast_le :
      compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV (2 * d) (compactCInfCastDeg h ω₀) =
        compactCInfCastDeg h
          (compactCInfWedgeRight d V j m α₀
            (compactCInfExtendByZeroLeForm (Fin d → ℂ) hUV m β₀)) := by
    apply compactCInfExtendByZeroForm_injective V (2 * d)
    rw [compactCInfExtendByZeroForm_comp hUV, compactCInfExtendByZeroForm_castDeg h U,
      compactCInfExtendByZeroForm_castDeg h V, ← compactCInfExtendByZeroLeForm_wedge hUV α₀ β₀,
      compactCInfExtendByZeroForm_comp hUV]
  rw [← hcast_le, ← compactManifoldIntegral_extendByZero V,
    compactCInfExtendByZeroForm_comp hUV, compactManifoldIntegral_extendByZero U]

/-- **Open-Inclusion Naturality (`U ≤ V`)**:
`⟨α, j_{U → V*} β⟩_V = ⟨j_{U → V}^* α, β⟩_U`. -/
theorem realCompactDeRhamPoincarePairingEq_extendByZeroLe {d j m : ℕ} (h : j + m = 2 * d)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M] {U V : Opens M} (hUV : U ≤ V)
    (α : letI := isManifold_real_infty d V; RealCInfDeRhamCohomology (Fin d → ℂ) V j)
    (β : letI := isManifold_real_infty d U; CompactCInfDeRhamCohomology (Fin d → ℂ) U m) :
    letI := isManifold_real_infty d M
    realCompactDeRhamPoincarePairingEq d V h α (compactCInfExtendByZeroLe (Fin d → ℂ) hUV m β) =
      realCompactDeRhamPoincarePairingEq d U h
        (realCInfDeRhamPullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hUV) j α) β := by
  let _ := isManifold_real_infty d M
  obtain ⟨⟨α₀, hα₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  obtain ⟨⟨β₀, hβ₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  let β₀' : CompactCInfForm (Fin d → ℂ) U m := β₀
  exact compactManifoldIntegral_wedge_extendByZeroLe h hUV α₀ β₀'

/-- **Open-Inclusion Naturality for `compactDeRhamPoincarePairing`**:
`⟨α, j_* β⟩_M = ⟨j^* α, β⟩_U` in `CInfDeRhamCohomology`. -/
theorem compactDeRhamPoincarePairing_extendByZero {d k : ℕ} (hk : k ≤ 2 * d) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (U : Opens M)
    (α : CInfDeRhamCohomology d M k)
    (β : letI := isManifold_real_infty d U; CompactCInfDeRhamCohomology (Fin d → ℂ) U (2 * d - k)) :
    letI := isManifold_real_infty d M
    compactDeRhamPoincarePairing d M hk α
        (compactCInfExtendByZero (Fin d → ℂ) U (2 * d - k) β) =
      realCompactDeRhamPoincarePairing d U hk
        (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U) k
          (cinfDeRhamEquivReal d M k α)) β :=
  realCompactDeRhamPoincarePairingEq_extendByZero (Nat.add_sub_of_le hk) U
    (cinfDeRhamEquivReal d M k α) β

/-- **Compact-Manifold Compatibility**: on a compact Hausdorff complex `d`-manifold `M`,
`compactDeRhamPoincarePairing` agrees identically with `deRhamPoincarePairing`! -/
theorem compactDeRhamPoincarePairing_eq_deRhamPoincarePairing_of_compact {d k : ℕ} (hk : k ≤ 2 * d)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [CompactSpace M] [T2Space M]
    (x : CInfDeRhamCohomology d M k)
    (y : letI := isManifold_real_infty d M; CompactCInfDeRhamCohomology (Fin d → ℂ) M (2 * d - k)) :
    letI := isManifold_real_infty d M
    compactDeRhamPoincarePairing d M hk x y =
      deRhamPoincarePairing d M hk x
        ((cinfDeRhamEquivReal d M (2 * d - k)).symm
          (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - k) y)) := by
  let _ := isManifold_real_infty d M
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hα' : cinfExtDeriv d M k α = 0 := hα
  have hβ' : cinfExtDeriv d M (2 * d - k) ((cinfFormEquivReal d M (2 * d - k)).symm β.val) = 0 := by
    apply (cinfFormEquivReal d M (2 * d - k + 1)).injective
    rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply, map_zero]
    exact congrArg Subtype.val (show compactCInfExtDeriv (Fin d → ℂ) M (2 * d - k) β = 0 from hβ)
  change compactManifoldIntegral d M
      (compactCInfCastDeg (Nat.add_sub_of_le hk)
        (compactCInfWedgeRight d M k (2 * d - k) (cinfFormEquivReal d M k α) β)) =
    deRhamPoincarePairing d M hk (cinfDeRhamClass α hα')
      (cinfDeRhamClass ((cinfFormEquivReal d M (2 * d - k)).symm β.val) hβ')
  rw [deRhamPoincarePairing_cinfDeRhamClass hk,
    compactManifoldIntegral_eq_manifoldIntegral_of_compact]
  congr 1

/-- **Full Poincaré Duality on Every Smooth Projective Variety**:
`compactDeRhamPoincarePairing d (ComplexPoints toSpecC) hk` is **BIJECTIVE** for every
`k ≤ 2 * d`! -/
theorem compactDeRhamPoincarePairing_bijective_of_smoothProjective
    {X : Scheme.{u}} {d k : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (hk : k ≤ 2 * d) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    Function.Bijective (compactDeRhamPoincarePairing d (ComplexPoints toSpecC) hk) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  let eComp : CompactCInfDeRhamCohomology (Fin d → ℂ) M (2 * d - k) ≃ₗ[ℂ]
      CInfDeRhamCohomology d M (2 * d - k) :=
    (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - k)).trans
      (cinfDeRhamEquivReal d M (2 * d - k)).symm
  have hfac : compactDeRhamPoincarePairing d M hk =
      (LinearEquiv.dualMap eComp).toLinearMap.comp (deRhamPoincarePairing d M hk) := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact compactDeRhamPoincarePairing_eq_deRhamPoincarePairing_of_compact hk x y
  rw [hfac]
  refine (LinearEquiv.dualMap eComp).bijective.comp ?_
  have hinj : Function.Injective (deRhamPoincarePairing d M hk) :=
    cinfDeRhamPoincarePairing_nondegenerate hk
      (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC))
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC)
    (2 * d - k)
  let e_k := smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k
  let e_nk := smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * d - k)
  have : FiniteDimensional ℂ (CInfDeRhamCohomology d M k) :=
    e_k.symm.finiteDimensional
  have : FiniteDimensional ℂ (CInfDeRhamCohomology d M (2 * d - k)) :=
    e_nk.symm.finiteDimensional
  have hfr_complex : ∀ m : ℕ,
      Module.finrank ℂ (Complexification (RationalSingularCohomology (TopCat.of M) m)) =
        Module.finrank ℚ (RationalSingularCohomology (TopCat.of M) m) := fun m ↦ by
    have := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) m
    let b := Module.Basis.ofVectorSpace ℚ (RationalSingularCohomology (TopCat.of M) m)
    rw [Module.finrank_eq_card_basis (b.baseChange ℂ), Module.finrank_eq_card_basis b]
  have hfr : Module.finrank ℂ (CInfDeRhamCohomology d M k) =
      Module.finrank ℂ (Module.Dual ℂ (CInfDeRhamCohomology d M (2 * d - k))) := by
    rw [Subspace.dual_finrank_eq, e_k.finrank_eq, e_nk.finrank_eq,
      hfr_complex k, hfr_complex (2 * d - k)]
    exact smoothProjective_betti_symmetry (d := d) (toSpecC := toSpecC) hk
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

end RealWedgeAndCompactPoincarePairing

-- === BÖLÜM 2: Sigma-Kompaktlık, Grafik-Dışbükey Ön-Görüntü & r = 0, 1 Taban Durumları ===

section SigmaCompactAndBaseCases

/-- Helper: membership in a nonempty finite infimum of `Opens`. -/
private lemma mem_finset_inf_opens_loc {M ι : Type*} [TopologicalSpace M]
    {s : Finset ι} (hs : s.Nonempty) (U : ι → Opens M) (z : M) :
    z ∈ (s.inf U : Opens M) ↔ ∀ i ∈ s, z ∈ U i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons]
    constructor
    · intro hz i hi
      rcases Finset.mem_cons.mp hi with rfl | hit
      · exact hz.1
      · exact (ih.mp hz.2) i hit
    · intro hz
      exact ⟨hz a (Finset.mem_cons_self a t),
        ih.mpr fun i hit ↦ hz i (Finset.mem_cons_of_mem hit)⟩

/-- Helper: membership in a finite supremum of `Opens`. -/
private lemma mem_finset_sup_opens_loc {M ι : Type*} [TopologicalSpace M]
    (s : Finset ι) (U : ι → Opens M) (z : M) :
    z ∈ (s.sup U : Opens M) ↔ ∃ i ∈ s, z ∈ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    simp only [Opens.mem_sup, Finset.mem_insert, exists_eq_or_imp, ih]

/-- Every chart-convex open set `W ⊆ M` is second countable (embeds into `Fin d → ℂ`). -/
lemma secondCountableTopology_of_isChartConvexOpen {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {W : Opens M} (hW : IsChartConvexOpen d M W) :
    SecondCountableTopology W := by
  obtain ⟨c, _, hW_sub, _⟩ := hW
  have : SecondCountableTopology c.source := c.toHomeomorphSourceTarget.secondCountableTopology
  exact (Topology.IsEmbedding.inclusion hW_sub).secondCountableTopology

/-- Any manifold covered by a finite chart-convex good cover is `SecondCountableTopology`. -/
theorem secondCountableTopology_of_isChartConvexGoodCover {d r : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    {U : Fin r → Opens N} (hgood : IsChartConvexGoodCover d r U) :
    SecondCountableTopology N := by
  have hUi : ∀ i : Fin r, SecondCountableTopology (U i) := fun i ↦ by
    by_cases hne : ((U i : Opens N) : Set N).Nonempty
    · have hcc : IsChartConvexOpen d N (U i) := by
        have h1 : ({i} : Finset (Fin r)).inf U = U i := by simp
        rw [← h1]
        exact hgood.2 {i} (Finset.singleton_nonempty i) (by simpa [h1] using hne)
      exact secondCountableTopology_of_isChartConvexOpen hcc
    · have : IsEmpty (U i) := ⟨fun p ↦ hne ⟨p.val, p.prop⟩⟩
      infer_instance
  choose B hB_count hB_basis using fun i : Fin r ↦
    @TopologicalSpace.exists_countable_basis (U i) _ (hUi i)
  let BN : Set (Set N) := ⋃ i : Fin r, (fun s : Set (U i) ↦ (Subtype.val : U i → N) '' s) '' B i
  have hBN_count : BN.Countable := Set.countable_iUnion fun i ↦ (hB_count i).image _
  have hBN_basis : TopologicalSpace.IsTopologicalBasis BN := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro t ht
      rcases Set.mem_iUnion.mp ht with ⟨i, s, hs, rfl⟩
      exact (U i).isOpen.isOpenMap_subtypeVal s ((hB_basis i).2.isOpen hs)
    · intro x V hxV hV
      have hx_cov : x ∈ Finset.univ.sup U := by rw [hgood.1]; trivial
      obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_loc Finset.univ U x).mp hx_cov
      have hpre_open : IsOpen ((Subtype.val : U i → N) ⁻¹' V) :=
        hV.preimage continuous_subtypeVal
      obtain ⟨s, hsB, hxs, hsV⟩ := (hB_basis i).2.exists_subset_of_mem_open (show (⟨x, hi⟩ : U i) ∈
        (Subtype.val : U i → N) ⁻¹' V from hxV) hpre_open
      refine ⟨(Subtype.val : U i → N) '' s, Set.mem_iUnion.mpr ⟨i, ⟨s, hsB, rfl⟩⟩,
        ⟨⟨x, hi⟩, hxs, rfl⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hsV hp
  exact ⟨⟨BN, hBN_count, hBN_basis.eq_generateFrom⟩⟩

/-- Any manifold covered by a finite chart-convex good cover is `SigmaCompactSpace`. -/
theorem sigmaCompactSpace_of_isChartConvexGoodCover {d r : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    {U : Fin r → Opens N} (hgood : IsChartConvexGoodCover d r U) :
    SigmaCompactSpace N := by
  have : SecondCountableTopology N := secondCountableTopology_of_isChartConvexGoodCover hgood
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (Fin d → ℂ) N
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- Every open subset of a manifold with a finite chart-convex good cover is `SigmaCompactSpace`. -/
theorem sigmaCompactSpace_opens_of_isChartConvexGoodCover {d r : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    {U : Fin r → Opens N} (hgood : IsChartConvexGoodCover d r U) (O : Opens N) :
    SigmaCompactSpace O := by
  have : SecondCountableTopology N := secondCountableTopology_of_isChartConvexGoodCover hgood
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (Fin d → ℂ) O
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- Helper: chart-convexity transfers directly to an open subset `W ≤ V` viewed as an open set
inside the open submanifold `V : Opens M`. -/
theorem isChartConvexOpen_preimage {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] {V W : Opens M} (hWV : W ≤ V)
    (hW : IsChartConvexOpen d M W)
    (hW_ne : ((⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ : Opens V) :
      Set V).Nonempty) :
    IsChartConvexOpen d V
      ⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ := by
  let _ := isManifold_real_infty d M
  obtain ⟨c, hc, hW_src, hconv⟩ := hW
  obtain ⟨z₀, _⟩ := hW_ne
  let cV : OpenPartialHomeomorph V (Fin d → ℂ) := c.subtypeRestr ⟨z₀⟩
  have hcV : IsSmoothChart d cV := by
    intro eV heV
    constructor
    · intro u hu
      let p : V := cV.symm u
      let eV_p := chartAt (Fin d → ℂ) p
      have heV_p : eV_p ∈ atlas (Fin d → ℂ) V := chart_mem_atlas _ p
      let eM := chartAt (Fin d → ℂ) p.val
      have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p.val
      have hopenN : IsOpen (cV.target ∩ cV.symm ⁻¹' (eV.source ∩ eV_p.source)) :=
        cV.isOpen_inter_preimage_symm (eV.open_source.inter eV_p.open_source)
      have huN : u ∈ cV.target ∩ cV.symm ⁻¹' (eV.source ∩ eV_p.source) :=
        ⟨hu.1, hu.2, mem_chart_source _ p⟩
      have hu_val : (cV.symm u).val = c.symm u := c.subtypeRestr_symm_apply ⟨z₀⟩ hu.1
      have hu_c : u ∈ (c.symm.trans eM).source :=
        ⟨hu.1.1, by
          change c.symm u ∈ eM.source
          rw [← hu_val]; exact mem_chart_source _ p.val⟩
      have htr1 : ContDiffAt ℝ ∞ (c.symm.trans eM) u :=
        (hc eM heM).1.contDiffAt ((c.symm.trans eM).open_source.mem_nhds hu_c)
      have htr2 : ContDiffAt ℝ ∞ (eV_p.symm.trans eV) (eV_p p) :=
        (realChartTransition_contDiffOn heV_p heV).contDiffAt
          ((eV_p.symm.trans eV).open_source.mem_nhds ⟨eV_p.map_source (mem_chart_source _ p), by
            change eV_p.symm (eV_p p) ∈ eV.source
            rw [eV_p.left_inv (mem_chart_source _ p)]; exact hu.2⟩)
      have hev : (cV.symm.trans eV) =ᶠ[𝓝 u] ((eV_p.symm.trans eV) ∘ (c.symm.trans eM)) := by
        filter_upwards [hopenN.mem_nhds huN] with v hv
        have hval : (cV.symm v).val = c.symm v := c.subtypeRestr_symm_apply ⟨z₀⟩ hv.1
        have h1 : (c.symm.trans eM) v = eV_p (cV.symm v) := by
          change eM (c.symm v) = eM (cV.symm v).val; rw [hval]
        change eV (cV.symm v) = eV (eV_p.symm ((c.symm.trans eM) v))
        rw [h1, eV_p.left_inv hv.2.2]
      have hmid : (c.symm.trans eM) u = eV_p p := by
        change eM (c.symm u) = eM p.val; rw [← hu_val]
      exact (((hmid ▸ htr2).comp u htr1).congr_of_eventuallyEq hev).contDiffWithinAt
    · intro u hu
      let p : V := eV.symm u
      let eV_p := chartAt (Fin d → ℂ) p
      have heV_p : eV_p ∈ atlas (Fin d → ℂ) V := chart_mem_atlas _ p
      let eM := chartAt (Fin d → ℂ) p.val
      have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p.val
      have hopenN : IsOpen (eV.target ∩ eV.symm ⁻¹' (cV.source ∩ eV_p.source)) :=
        eV.isOpen_inter_preimage_symm (cV.open_source.inter eV_p.open_source)
      have huN : u ∈ eV.target ∩ eV.symm ⁻¹' (cV.source ∩ eV_p.source) :=
        ⟨hu.1, hu.2, mem_chart_source _ p⟩
      have htr1 : ContDiffAt ℝ ∞ (eV.symm.trans eV_p) u :=
        (realChartTransition_contDiffOn heV heV_p).contDiffAt
          ((eV.symm.trans eV_p).open_source.mem_nhds
            ⟨hu.1, show eV.symm u ∈ eV_p.source from mem_chart_source _ p⟩)
      have htr2 : ContDiffAt ℝ ∞ (eM.symm.trans c) (eM p.val) :=
        (hc eM heM).2.contDiffAt
          ((eM.symm.trans c).open_source.mem_nhds ⟨eM.map_source (mem_chart_source _ p.val), by
            change eM.symm (eM p.val) ∈ c.source
            rw [eM.left_inv (mem_chart_source _ p.val)]
            have hsrc : p ∈ cV.source := hu.2
            rw [c.subtypeRestr_source ⟨z₀⟩] at hsrc
            exact hsrc⟩)
      have hev : (eV.symm.trans cV) =ᶠ[𝓝 u] ((eM.symm.trans c) ∘ (eV.symm.trans eV_p)) := by
        filter_upwards [hopenN.mem_nhds huN] with v hv
        have hv2 : (eV.symm v).val ∈ eM.source := by
          have h : eV.symm v ∈ (eM.subtypeRestr ⟨p⟩).source := hv.2.2
          rw [eM.subtypeRestr_source ⟨p⟩] at h
          exact h
        change c (eV.symm v).val = c (eM.symm (eM (eV.symm v).val))
        rw [eM.left_inv hv2]
      have hmid : (eV.symm.trans eV_p) u = eM p.val := rfl
      exact (((hmid ▸ htr2).comp u htr1).congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨cV, hcV, fun p hp ↦ ?_, ?_⟩
  · rw [c.subtypeRestr_source ⟨z₀⟩]; exact hW_src hp
  · have hEq : cV.target ∩ cV.symm ⁻¹'
        ((⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩ : Opens V) :
          Set V) = c.target ∩ c.symm ⁻¹' (W : Set M) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Opens.coe_mk]
      constructor
      · rintro ⟨hwV, hwW⟩
        have hval : (cV.symm w).val = c.symm w := c.subtypeRestr_symm_apply ⟨z₀⟩ hwV
        rw [hval] at hwW
        exact ⟨hwV.1, hwW⟩
      · rintro ⟨hwt, hwW⟩
        have hwV : w ∈ cV.target :=
          ⟨hwt, by rw [Set.mem_preimage, V.openPartialHomeomorphSubtypeCoe_target]; exact hWV hwW⟩
        have hval : (cV.symm w).val = c.symm w := c.subtypeRestr_symm_apply ⟨z₀⟩ hwV
        exact ⟨hwV, by rw [hval]; exact hwW⟩
    rw [hEq]
    exact hconv

/-- A finite union `W = Finset.univ.sup U` of chart-convex opens (with chart-convex nonempty finite
intersections) inherits an `IsChartConvexGoodCover`! -/
theorem isChartConvexGoodCover_finset_sup {d r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (U : Fin r → Opens M)
    (hcc : ∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
      IsChartConvexOpen d M (s.inf U)) :
    let W : Opens M := Finset.univ.sup U
    let UW : Fin r → Opens W := fun i ↦
      ⟨Subtype.val ⁻¹' (U i : Set M), (U i).isOpen.preimage continuous_subtypeVal⟩
    IsChartConvexGoodCover d r UW := by
  intro W UW
  constructor
  · apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_loc Finset.univ U x).mp hx
    exact (Finset.le_sup (f := UW) (Finset.mem_univ i)) hi
  · intro s hs hne
    have hinf_eq : s.inf UW =
        ⟨Subtype.val ⁻¹' ((s.inf U : Opens M) : Set M),
          (s.inf U).isOpen.preimage continuous_subtypeVal⟩ := by
      apply Opens.ext; ext ⟨x, hx⟩
      change ⟨x, hx⟩ ∈ s.inf UW ↔ x ∈ s.inf U
      rw [mem_finset_inf_opens_loc hs UW ⟨x, hx⟩, mem_finset_inf_opens_loc hs U x]
      rfl
    rw [hinf_eq] at hne ⊢
    have ⟨i₀, hi₀⟩ := hs
    have hW_le : s.inf U ≤ W :=
      (Finset.inf_le (f := U) hi₀).trans (Finset.le_sup (f := U) (Finset.mem_univ i₀))
    have hW_ne : ((s.inf U : Opens M) : Set M).Nonempty := by
      obtain ⟨p, hp⟩ := hne; exact ⟨p.val, hp⟩
    exact isChartConvexOpen_preimage hW_le (hcc s hs hW_ne) hne

/-- Conjugate a smooth contraction `M₂ ≃ PUnit` across a `C^∞` diffeomorphism `M₁ ≃ M₂`. -/
def contractibleOfRealDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold (𝓘(ℝ, E)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold (𝓘(ℝ, E)) ∞ M₂]
    (fwd : RealSmoothMap E E M₁ M₂) (bwd : RealSmoothMap E E M₂ M₁)
    (hl : ∀ x, bwd.toFun (fwd.toFun x) = x)
    (e : RealSmoothHomotopyEquiv E (Fin 0 → ℝ) M₂ PUnit.{u + 1}) :
    RealSmoothHomotopyEquiv E (Fin 0 → ℝ) M₁ PUnit.{u + 1} where
  toFun := RealSmoothMap.const PUnit.unit
  invFun := bwd.comp e.invFun
  left_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ E ℝ M₁
        letI := isManifold_real_prod ℝ E ℝ M₁
        letI := realProdChartedSpace ℝ E ℝ M₂
        letI := isManifold_real_prod ℝ E ℝ M₂
        let idProdFwd : RealSmoothMap (ℝ × E) (ℝ × E) (ℝ × M₁) (ℝ × M₂) :=
          RealSmoothMap.ofLocalChart
            (fun p : ℝ × M₁ ↦ (p.1, fwd.toFun p.2))
            (continuous_fst.prodMk (fwd.continuous.comp continuous_snd))
            fun p ↦ by
              let e₁ := chartAt E p.2
              let e₂ := chartAt E (fwd.toFun p.2)
              let eP₁ := (OpenPartialHomeomorph.refl ℝ).prod e₁
              let eP₂ := (OpenPartialHomeomorph.refl ℝ).prod e₂
              refine ⟨eP₁, prodChart_refl_mem_atlas (chart_mem_atlas E p.2),
                eP₂, prodChart_refl_mem_atlas (chart_mem_atlas E (fwd.toFun p.2)),
                ⟨Set.mem_univ p.1, mem_chart_source E p.2⟩,
                ⟨Set.mem_univ p.1, mem_chart_source E (fwd.toFun p.2)⟩, ?_⟩
              have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (fwd.toFun ⁻¹' e₂.source)) :=
                e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage fwd.continuous)
              have hmem : e₁ p.2 ∈ e₁.target ∩ e₁.symm ⁻¹' (fwd.toFun ⁻¹' e₂.source) :=
                ⟨e₁.map_source (mem_chart_source E p.2), by
                  change fwd.toFun (e₁.symm (e₁ p.2)) ∈ e₂.source
                  rw [e₁.left_inv (mem_chart_source E p.2)]
                  exact mem_chart_source E (fwd.toFun p.2)⟩
              let φ : E → E := e₂ ∘ fwd.toFun ∘ e₁.symm
              have hfwd_cd : ContDiffAt ℝ ∞ φ (e₁ p.2) :=
                (fwd.contDiffOn_inCharts (chart_mem_atlas E p.2)
                  (chart_mem_atlas E (fwd.toFun p.2))).contDiffAt (hopen.mem_nhds hmem)
              have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ φ q.2) (p.1, e₁ p.2) :=
                ContDiffAt.comp (g := φ) (f := Prod.snd) (p.1, e₁ p.2) hfwd_cd contDiffAt_snd
              change ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ (q.1, φ q.2)) (p.1, e₁ p.2)
              exact contDiffAt_fst.prodMk h2
        bwd.comp (e.left_inv.homotopy.comp idProdFwd)
      map_zero := fun x ↦ by
        let := realProdChartedSpace ℝ E ℝ M₁
        let := isManifold_real_prod ℝ E ℝ M₁
        let := realProdChartedSpace ℝ E ℝ M₂
        let := isManifold_real_prod ℝ E ℝ M₂
        change bwd.toFun (e.left_inv.homotopy.toFun (0, fwd.toFun x)) =
          bwd.toFun (e.invFun.toFun PUnit.unit)
        rw [e.left_inv.map_zero (fwd.toFun x)]
        rfl
      map_one := fun x ↦ by
        let := realProdChartedSpace ℝ E ℝ M₁
        let := isManifold_real_prod ℝ E ℝ M₁
        let := realProdChartedSpace ℝ E ℝ M₂
        let := isManifold_real_prod ℝ E ℝ M₂
        change bwd.toFun (e.left_inv.homotopy.toFun (1, fwd.toFun x)) = x
        rw [e.left_inv.map_one (fwd.toFun x)]
        exact hl x }
  right_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        letI := isManifold_real_prod ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        RealSmoothMap.const PUnit.unit
      map_zero := fun _ ↦ rfl
      map_one := fun _ ↦ rfl }

/-- Every nonempty chart-convex open set `W ⊆ M` is smoothly contractible to `PUnit.{u + 1}`. -/
def contractibleOfChartConvexOpen {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (W : Opens M) (hW : IsChartConvexOpen d M W) {z₀ : M} (hz₀ : z₀ ∈ W) :
    letI := isManifold_real_infty d M
    RealSmoothHomotopyEquiv (Fin d → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1} := by
  let _ := isManifold_real_infty d M
  let c : OpenPartialHomeomorph M (Fin d → ℂ) := Classical.choose hW
  have hc : IsSmoothChart d c := (Classical.choose_spec hW).1
  have hW_sub : (W : Set M) ⊆ c.source := (Classical.choose_spec hW).2.1
  have hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)) := (Classical.choose_spec hW).2.2
  let Ω_E : Opens (Fin d → ℂ) :=
    ⟨c.target ∩ c.symm ⁻¹' (W : Set M), c.isOpen_inter_preimage_symm W.isOpen⟩
  let Ω : Opens (ULift.{u} (Fin d → ℂ)) :=
    ⟨ULift.down ⁻¹' (Ω_E : Set (Fin d → ℂ)), Ω_E.isOpen.preimage continuous_uliftDown⟩
  have hmaps_fwd : ∀ x : W, ULift.up (c x.val) ∈ Ω := fun x ↦
    ⟨c.map_source (hW_sub x.prop), by
      change c.symm (c x.val) ∈ W; rw [c.left_inv (hW_sub x.prop)]; exact x.prop⟩
  let fwd : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W Ω :=
    RealSmoothMap.ofLocalChart
      (fun x ↦ ⟨ULift.up (c x.val), hmaps_fwd x⟩)
      (Continuous.subtype_mk
        (continuous_uliftUp.comp
          (c.continuousOn_toFun.comp_continuous continuous_subtypeVal (fun x ↦ hW_sub x.prop)))
        hmaps_fwd)
      fun x ↦ by
        let y : Ω := ⟨ULift.up (c x.val), hmaps_fwd x⟩
        let eM := chartAt (Fin d → ℂ) x.val
        let e₁ := chartAt (Fin d → ℂ) x
        let e₂ := chartAt (Fin d → ℂ) y
        refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ y,
          mem_chart_source _ x, mem_chart_source _ y, ?_⟩
        have hmem : e₁ x ∈ (eM.symm.trans c).source :=
          ⟨eM.map_source (mem_chart_source _ x.val), by
            change eM.symm (eM x.val) ∈ c.source
            rw [eM.left_inv (mem_chart_source _ x.val)]; exact hW_sub x.prop⟩
        have hev : (e₂ ∘ (fun z : W ↦ (⟨ULift.up (c z.val), hmaps_fwd z⟩ : Ω)) ∘ e₁.symm)
            =ᶠ[𝓝 (e₁ x)] (eM.symm.trans c) := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))] with u hu
          have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu
          change c (e₁.symm u).val = c (eM.symm u); rw [hval]
        exact ((hc eM (chart_mem_atlas _ x.val)).2.contDiffAt
          ((eM.symm.trans c).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
  let bwd : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) Ω W :=
    RealSmoothMap.ofLocalChart
      (fun y ↦ ⟨c.symm y.val.down, y.prop.2⟩)
      (Continuous.subtype_mk
        (c.continuousOn_invFun.comp_continuous
          (continuous_uliftDown.comp continuous_subtypeVal) fun y ↦ y.prop.1)
        fun y ↦ y.prop.2)
      fun y ↦ by
        let x : W := ⟨c.symm y.val.down, y.prop.2⟩
        let e₁ := chartAt (Fin d → ℂ) y
        let eM := chartAt (Fin d → ℂ) x.val
        let e₂ := chartAt (Fin d → ℂ) x
        refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ x,
          mem_chart_source _ y, mem_chart_source _ x, ?_⟩
        have hmem : y.val.down ∈ (c.symm.trans eM).source :=
          ⟨y.prop.1, mem_chart_source _ x.val⟩
        have hev : (e₂ ∘ (fun z : Ω ↦ (⟨c.symm z.val.down, z.prop.2⟩ : W)) ∘ e₁.symm)
            =ᶠ[𝓝 (e₁ y)] (c.symm.trans eM) := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with u hu
          have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
          change eM (c.symm (e₁.symm u).val.down) = eM (c.symm u); rw [hsym]
        exact ((hc eM (chart_mem_atlas _ x.val)).1.contDiffAt
          ((c.symm.trans eM).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
  have hstar : IsStarShaped ⟨ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))),
      Ω.isOpen.preimage continuous_uliftUp⟩ (c z₀) :=
    isStarShaped_of_convex (U := Ω_E) hconv ⟨c.map_source (hW_sub hz₀), by
      change c.symm (c z₀) ∈ W; rw [c.left_inv (hW_sub hz₀)]; exact hz₀⟩
  exact contractibleOfRealDiffeo fwd bwd (fun x ↦ Subtype.ext (c.left_inv (hW_sub x.prop)))
    (uliftStarShapedHomotopyEquiv.{u} Ω (c z₀) hstar)

/-- Every `IsChartConvexGoodCover` is automatically a smooth `IsGoodCover`! -/
theorem isGoodCover_of_isChartConvexGoodCover {d r : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (Fin d → ℂ) N] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N]
    {U : Fin r → Opens N} (hgood : IsChartConvexGoodCover d r U) :
    letI := isManifold_real_infty d N
    IsGoodCover (Fin d → ℂ) r U := by
  let _ := isManifold_real_infty d N
  refine ⟨hgood.1, fun s hs ⟨z₀, hz₀⟩ ↦ ?_⟩
  exact ⟨contractibleOfChartConvexOpen (s.inf U) (hgood.2 s hs ⟨z₀, hz₀⟩) hz₀⟩

/-- On any empty complex `d`-manifold, `CompactCInfDeRhamCohomology` is `Subsingleton`. -/
lemma compactCInfDeRham_subsingleton_of_isEmpty {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [IsEmpty M] (k : ℕ) :
    Subsingleton (CompactCInfDeRhamCohomology E M k) := by
  have : Subsingleton (RealCInfForm E M k) := realCInfForm_subsingleton_of_isEmpty k
  have : Subsingleton ((compactCInfDeRhamComplex E M).obj k) :=
    (inferInstance : Subsingleton (CompactCInfForm E M k))
  infer_instance

/-- **Base Case `r = 0` (Empty Manifold)**: Poincaré duality holds trivially when `IsEmpty M`. -/
theorem realCompactDeRhamPoincarePairingEq_bijective_of_isEmpty {d j m : ℕ} (h : j + m = 2 * d)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M] [IsEmpty M] :
    letI := isManifold_real_infty d M
    Function.Bijective (realCompactDeRhamPoincarePairingEq d M h) := by
  let _ := isManifold_real_infty d M
  have : Subsingleton (RealCInfDeRhamCohomology (Fin d → ℂ) M j) :=
    realCInfDeRham_subsingleton_of_isEmpty j
  have : Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) M m) :=
    compactCInfDeRham_subsingleton_of_isEmpty m
  have : Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) M m →ₗ[ℂ] ℂ) :=
    ⟨fun f g ↦ LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun φ ↦ ⟨0, Subsingleton.elim _ φ⟩⟩

/-- **Base Case `r = 1` (Nonempty Chart-Convex Open `W ⊆ M`)**:
`realCompactDeRhamPoincarePairingEq d W h` is **BIJECTIVE** for ALL `j + m = 2 * d`! -/
theorem realCompactDeRhamPoincarePairingEq_bijective_of_chartConvex {d j m : ℕ}
    (h : j + m = 2 * d) {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] [T2Space M]
    (W : Opens M) (hW : IsChartConvexOpen d M W) {z₀ : M} (hz₀ : z₀ ∈ W) :
    letI := isManifold_real_infty d M
    Function.Bijective (realCompactDeRhamPoincarePairingEq d W h) := by
  let _ := isManifold_real_infty d M
  obtain ⟨hW_van, hW_tr⟩ := chartConvex_compactDeRham_props W hW hz₀
  let eC : RealSmoothHomotopyEquiv (Fin d → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1} :=
    contractibleOfChartConvexOpen W hW hz₀
  cases j with
  | zero =>
    have hm : m = 2 * d := by omega
    subst hm
    let eH0 : ℂ ≃ₗ[ℂ] RealCInfDeRhamCohomology (Fin d → ℂ) W 0 :=
      realCInfDeRhamCohomology_punit_zero.{u}.symm.trans (eC.deRhamEquiv 0)
    let eTr : CompactCInfDeRhamCohomology (Fin d → ℂ) W (2 * d) ≃ₗ[ℂ] ℂ :=
      LinearEquiv.ofBijective (compactDeRhamTraceTop d W) hW_tr
    have hone : ∀ y : CompactCInfDeRhamCohomology (Fin d → ℂ) W (2 * d),
        realCompactDeRhamPoincarePairingEq d W h (eH0 1) y = compactDeRhamTraceTop d W y := by
      intro y
      obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let β' : CompactCInfForm (Fin d → ℂ) W (2 * d) := β
      change compactManifoldIntegral d W
        (compactCInfCastDeg h
          (compactCInfWedgeRight d W 0 (2 * d)
            (realCInfPullbackForm eC.toFun 0 ((1 : ℂ) • punitOneForm.{u})) β')) =
        compactManifoldIntegral d W β'
      congr 1
      apply Subtype.ext; apply RealCInfForm.ext; intro eW heW w
      change altDomCast h
          (altWedge ((realCInfPullbackForm eC.toFun 0 ((1 : ℂ) • punitOneForm.{u})).inChart
            eW heW w) (β'.val.inChart eW heW w)) =
        β'.val.inChart eW heW w
      by_cases hw : w ∈ eW.target
      · rw [realCInfPullbackForm_inChart_of_mem eC.toFun ((1 : ℂ) • punitOneForm.{u}) heW
          (Set.mem_singleton _) hw trivial, altWedge_zero_deg_left]
        have h0 : punitRealChart.{u} (eC.toFun.toFun (eW.symm w)) = 0 := Subsingleton.elim _ _
        have hval : (((1 : ℂ) • punitOneForm.{u}).inChart punitRealChart.{u} (Set.mem_singleton _)
            0).compContinuousLinearMap
            (fderiv ℝ (punitRealChart.{u} ∘ eC.toFun.toFun ∘ eW.symm) w) Fin.elim0 = 1 := by
          change (1 : ℂ) * (1 : ℂ) = 1; ring
        change altDomCast h (_ • altDomCast (Nat.zero_add (2 * d)).symm (β'.val.inChart eW heW w)) =
          β'.val.inChart eW heW w
        rw [h0, hval, one_smul]
        ext v; rfl
      · rw [β'.val.zero_outside eW heW w hw, altWedge_zero_right_form, map_zero]
    have hcomp : ∀ (c : ℂ) (y : CompactCInfDeRhamCohomology (Fin d → ℂ) W (2 * d)),
        realCompactDeRhamPoincarePairingEq d W h (eH0 c) y = c * compactDeRhamTraceTop d W y := by
      intro c y
      have hc : eH0 c = c • eH0 1 := by
        rw [← LinearEquiv.map_smul eH0 c (1 : ℂ), smul_eq_mul, mul_one]
      rw [hc, LinearMap.map_smul, LinearMap.smul_apply, hone, smul_eq_mul]
    constructor
    · intro x₁ x₂ hEq
      apply eH0.symm.injective
      have h1 := LinearMap.congr_fun hEq (eTr.symm 1)
      have hx₁ : x₁ = eH0 (eH0.symm x₁) := (eH0.apply_symm_apply x₁).symm
      have hx₂ : x₂ = eH0 (eH0.symm x₂) := (eH0.apply_symm_apply x₂).symm
      rw [hx₁, hx₂, hcomp, hcomp] at h1
      have htr1 : compactDeRhamTraceTop d W (eTr.symm 1) = 1 := eTr.apply_symm_apply 1
      simpa [htr1] using h1
    · intro φ
      let c : ℂ := φ (eTr.symm 1)
      refine ⟨eH0 c, LinearMap.ext fun y ↦ ?_⟩
      rw [hcomp]
      have hy : y = (compactDeRhamTraceTop d W y) • eTr.symm 1 := by
        apply eTr.injective
        rw [LinearEquiv.map_smul, eTr.apply_symm_apply, smul_eq_mul, mul_one]; rfl
      conv_rhs => rw [hy, LinearMap.map_smul, smul_eq_mul]
      ring
  | succ j' =>
    have := realCInfDeRhamCohomology_punit_succ.{u} j'
    have : Subsingleton (RealCInfDeRhamCohomology (Fin d → ℂ) W (j' + 1)) :=
      (eC.deRhamEquiv (j' + 1)).symm.injective.subsingleton
    have : Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) W m) :=
      hW_van m (by omega)
    have : Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) W m →ₗ[ℂ] ℂ) :=
      ⟨fun f g ↦ LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun φ ↦ ⟨0, Subsingleton.elim _ φ⟩⟩

end SigmaCompactAndBaseCases

-- === BÖLÜM 3: Mayer–Vietoris Tümevarımı ve Sonlu-Birleşim Poincaré İkiliği ===

section MayerVietorisPoincareDuality

/-- Above real dimension `2 * d`, every `RealCInfForm (Fin d → ℂ) M k` vanishes identically. -/
lemma realCInfForm_subsingleton_of_gt {d k : ℕ} (hk : 2 * d < k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] :
    letI := isManifold_real_infty d M
    Subsingleton (RealCInfForm (Fin d → ℂ) M k) := by
  let _ := isManifold_real_infty d M
  refine ⟨fun α β ↦ RealCInfForm.ext fun e he w ↦ ?_⟩
  rw [alt_eq_zero_of_gt_two_mul hk (α.inChart e he w),
    alt_eq_zero_of_gt_two_mul hk (β.inChart e he w)]

/-- Above real dimension `2 * d`, `CompactCInfDeRhamCohomology (Fin d → ℂ) M k` vanishes. -/
lemma compactCInfDeRham_subsingleton_of_gt {d k : ℕ} (hk : 2 * d < k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] :
    letI := isManifold_real_infty d M
    Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) M k) := by
  let _ := isManifold_real_infty d M
  have : Subsingleton (RealCInfForm (Fin d → ℂ) M k) := realCInfForm_subsingleton_of_gt hk
  have : Subsingleton ((compactCInfDeRhamComplex (Fin d → ℂ) M).obj k) :=
    (inferInstance : Subsingleton (CompactCInfForm (Fin d → ℂ) M k))
  infer_instance

/-- Over any field `K`, taking `LinearMap.dualMap` preserves exactness (`Exact f g → Exact g* f*`).
-/
private lemma exact_dualMap {K : Type*} [Field K] {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} (hfg : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  intro φ
  constructor
  · intro hφ0
    have hker : LinearMap.ker g ≤ LinearMap.ker φ := by
      intro y hy
      obtain ⟨x, rfl⟩ := (hfg y).mp hy
      exact LinearMap.congr_fun hφ0 x
    let gRange : LinearMap.range g →ₗ[K] K :=
      (Submodule.liftQ (LinearMap.ker g) φ hker).comp
        (LinearMap.quotKerEquivRange g).symm.toLinearMap
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range g)
    let ψ : Z →ₗ[K] K := gRange.comp (Submodule.projectionOnto (LinearMap.range g) Q hQ)
    refine ⟨ψ, LinearMap.ext fun y ↦ ?_⟩
    change gRange (Submodule.projectionOnto (LinearMap.range g) Q hQ (g y)) = φ y
    rw [Submodule.projectionOnto_apply_left hQ ⟨g y, ⟨y, rfl⟩⟩]
    dsimp only [gRange, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hsym : (LinearMap.quotKerEquivRange g).symm ⟨g y, ⟨y, rfl⟩⟩ = Submodule.Quotient.mk y := by
      apply (LinearMap.quotKerEquivRange g).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hsym]; rfl
  · rintro ⟨ψ, rfl⟩
    apply LinearMap.ext; intro x
    change ψ (g (f x)) = 0
    rw [(hfg (f x)).mpr ⟨x, rfl⟩, LinearMap.map_zero]

/-- If `f` is surjective, then `f.dualMap` is injective. -/
private lemma injective_dualMap_of_surjective {K : Type*} [Field K] {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {f : X →ₗ[K] Y} (hf : Function.Surjective f) :
    Function.Injective f.dualMap := by
  intro φ₁ φ₂ hEq
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := hf y
  exact LinearMap.congr_fun hEq x

/-- Over any field `K`, if `f.dualMap` is injective then `f` is surjective. -/
private lemma surjective_of_injective_dualMap {K : Type*} [Field K] {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {f : X →ₗ[K] Y} (hinj : Function.Injective f.dualMap) :
    Function.Surjective f := by
  by_contra hnsurj
  have hne : LinearMap.range f ≠ ⊤ := fun htop ↦ hnsurj fun y ↦ by
    have : y ∈ LinearMap.range f := by rw [htop]; trivial
    exact this
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply hne
    have := hQ.sup_eq_top
    rwa [hbot, sup_bot_eq] at this
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  let bQ := Module.Basis.ofVectorSpace K Q
  have hcoord : ∃ i, bQ.repr ⟨q₀, hq₀_mem⟩ i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : bQ.repr ⟨q₀, hq₀_mem⟩ = 0 := Finsupp.ext hall
    have hsub : (⟨q₀, hq₀_mem⟩ : Q) = 0 :=
      bQ.repr.injective (h0.trans (LinearEquiv.map_zero bQ.repr).symm)
    exact hq₀_ne (congrArg Subtype.val hsub)
  obtain ⟨i, hi⟩ := hcoord
  let φ : Y →ₗ[K] K :=
    (bQ.coord i).comp (Submodule.projectionOnto Q (LinearMap.range f) hQ.symm)
  have hφ_dual : f.dualMap φ = 0 := by
    apply LinearMap.ext; intro x
    change bQ.coord i (Submodule.projectionOnto Q (LinearMap.range f) hQ.symm (f x)) = 0
    have hproj : Submodule.projectionOnto Q (LinearMap.range f) hQ.symm (f x) = 0 :=
      Submodule.projectionOnto_apply_right hQ.symm ⟨f x, ⟨x, rfl⟩⟩
    rw [hproj, LinearMap.map_zero]
  have hφ0 : φ = 0 := hinj (hφ_dual.trans (LinearMap.map_zero f.dualMap).symm)
  have hval : φ q₀ = bQ.repr ⟨q₀, hq₀_mem⟩ i := by
    change bQ.coord i (Submodule.projectionOnto Q (LinearMap.range f) hQ.symm q₀) = _
    rw [Submodule.projectionOnto_apply_left hQ.symm ⟨q₀, hq₀_mem⟩]; rfl
  have h0 : φ q₀ = 0 := LinearMap.congr_fun hφ0 q₀
  exact hi (hval.symm.trans h0)

/-- Scaling the right map of an exact pair by a nonzero scalar preserves exactness. -/
private lemma exact_smul_right {K : Type*} [Field K] {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} (hfg : Function.Exact f g) {c : K} (hc : c ≠ 0) :
    Function.Exact f (c • g) := fun y ↦ by
  rw [LinearMap.smul_apply, smul_eq_zero, or_iff_right hc]
  exact hfg y

/-- Scaling the left map of an exact pair by a nonzero scalar preserves exactness. -/
private lemma exact_smul_left {K : Type*} [Field K] {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} (hfg : Function.Exact f g) {c : K} (hc : c ≠ 0) :
    Function.Exact (c • f) g := fun z ↦ by
  rw [hfg z]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨x, rfl⟩
    exact ⟨c • x, by rw [LinearMap.map_smul, LinearMap.smul_apply]⟩

/-- Signed product Poincaré pairing `(P_A, -P_B)` on the middle term of the Mayer–Vietoris ladder:
`((Ω^*(A) × Ω^*(B)).H j) →ₗ[ℂ] Dual ℂ ((Ω^*_c(A) × Ω^*_c(B)).H m)`. -/
private def prodRealCompactPairing {d j m : ℕ} (h : j + m = 2 * d) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N]
    [T2Space N] (A B : Opens N) :
    letI := isManifold_real_infty d N
    ((realCInfDeRhamComplex (Fin d → ℂ) A).prod (realCInfDeRhamComplex (Fin d → ℂ) B)).H j →ₗ[ℂ]
      ((compactCInfDeRhamComplex (Fin d → ℂ) A).prod
        (compactCInfDeRhamComplex (Fin d → ℂ) B)).H m →ₗ[ℂ] ℂ :=
  letI := isManifold_real_infty d N
  let eOrd := SimpleCochainComplex.prodCohomEquiv
    (realCInfDeRhamComplex (Fin d → ℂ) A) (realCInfDeRhamComplex (Fin d → ℂ) B) j
  let eComp := SimpleCochainComplex.prodCohomEquiv
    (compactCInfDeRhamComplex (Fin d → ℂ) A) (compactCInfDeRhamComplex (Fin d → ℂ) B) m
  { toFun := fun x ↦
      { toFun := fun y ↦
          realCompactDeRhamPoincarePairingEq d A h (eOrd x).1 (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd x).2 (eComp y).2
        map_add' := fun y₁ y₂ ↦ by
          rw [LinearEquiv.map_add, Prod.fst_add, Prod.snd_add,
            LinearMap.map_add, LinearMap.map_add]
          ring
        map_smul' := fun c y ↦ by
          rw [LinearEquiv.map_smul, Prod.smul_fst, Prod.smul_snd,
            LinearMap.map_smul, LinearMap.map_smul, RingHom.id_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      let a₁ : RealCInfDeRhamCohomology (Fin d → ℂ) A j := (eOrd x₁).1
      let a₂ : RealCInfDeRhamCohomology (Fin d → ℂ) A j := (eOrd x₂).1
      let b₁ : RealCInfDeRhamCohomology (Fin d → ℂ) B j := (eOrd x₁).2
      let b₂ : RealCInfDeRhamCohomology (Fin d → ℂ) B j := (eOrd x₂).2
      have h1 : (eOrd (x₁ + x₂)).1 = a₁ + a₂ := congrArg Prod.fst (LinearEquiv.map_add eOrd x₁ x₂)
      have h2 : (eOrd (x₁ + x₂)).2 = b₁ + b₂ := congrArg Prod.snd (LinearEquiv.map_add eOrd x₁ x₂)
      change realCompactDeRhamPoincarePairingEq d A h (eOrd (x₁ + x₂)).1 (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd (x₁ + x₂)).2 (eComp y).2 =
        (realCompactDeRhamPoincarePairingEq d A h a₁ (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h b₁ (eComp y).2) +
        (realCompactDeRhamPoincarePairingEq d A h a₂ (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h b₂ (eComp y).2)
      rw [h1, h2, LinearMap.map_add, LinearMap.map_add, LinearMap.add_apply, LinearMap.add_apply]
      ring
    map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
      let a : RealCInfDeRhamCohomology (Fin d → ℂ) A j := (eOrd x).1
      let b : RealCInfDeRhamCohomology (Fin d → ℂ) B j := (eOrd x).2
      have h1 : (eOrd (c • x)).1 = c • a := congrArg Prod.fst (LinearEquiv.map_smul eOrd c x)
      have h2 : (eOrd (c • x)).2 = c • b := congrArg Prod.snd (LinearEquiv.map_smul eOrd c x)
      change realCompactDeRhamPoincarePairingEq d A h (eOrd (c • x)).1 (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd (c • x)).2 (eComp y).2 =
        c * (realCompactDeRhamPoincarePairingEq d A h a (eComp y).1 -
          realCompactDeRhamPoincarePairingEq d B h b (eComp y).2)
      rw [h1, h2, LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring }

/-- `prodRealCompactPairing` is bijective whenever the pairings on `A` and `B` are bijective. -/
private lemma prodRealCompactPairing_bijective {d j m : ℕ} (h : j + m = 2 * d) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N]
    [T2Space N] (A B : Opens N)
    (hA : letI := isManifold_real_infty d N
      Function.Bijective (realCompactDeRhamPoincarePairingEq d A h))
    (hB : letI := isManifold_real_infty d N
      Function.Bijective (realCompactDeRhamPoincarePairingEq d B h)) :
    letI := isManifold_real_infty d N
    Function.Bijective (prodRealCompactPairing h A B) := by
  let _ := isManifold_real_infty d N
  let eOrd := SimpleCochainComplex.prodCohomEquiv
    (realCInfDeRhamComplex (Fin d → ℂ) A) (realCInfDeRhamComplex (Fin d → ℂ) B) j
  let eComp := SimpleCochainComplex.prodCohomEquiv
    (compactCInfDeRhamComplex (Fin d → ℂ) A) (compactCInfDeRhamComplex (Fin d → ℂ) B) m
  constructor
  · intro x₁ x₂ hEq
    apply eOrd.injective
    apply Prod.ext
    · apply hA.1
      apply LinearMap.ext; intro yA
      have h1 := LinearMap.congr_fun hEq (eComp.symm (yA, 0))
      change realCompactDeRhamPoincarePairingEq d A h (eOrd x₁).1
            (eComp (eComp.symm (yA, 0))).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd x₁).2
            (eComp (eComp.symm (yA, 0))).2 =
        realCompactDeRhamPoincarePairingEq d A h (eOrd x₂).1
            (eComp (eComp.symm (yA, 0))).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd x₂).2
            (eComp (eComp.symm (yA, 0))).2 at h1
      rw [eComp.apply_symm_apply] at h1
      simpa only [LinearMap.map_zero, sub_zero] using h1
    · apply hB.1
      apply LinearMap.ext; intro yB
      have h1 := LinearMap.congr_fun hEq (eComp.symm (0, yB))
      change realCompactDeRhamPoincarePairingEq d A h (eOrd x₁).1
            (eComp (eComp.symm (0, yB))).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd x₁).2
            (eComp (eComp.symm (0, yB))).2 =
        realCompactDeRhamPoincarePairingEq d A h (eOrd x₂).1
            (eComp (eComp.symm (0, yB))).1 -
          realCompactDeRhamPoincarePairingEq d B h (eOrd x₂).2
            (eComp (eComp.symm (0, yB))).2 at h1
      rw [eComp.apply_symm_apply] at h1
      simp only [LinearMap.map_zero, zero_sub, neg_inj] at h1
      exact h1
  · intro φ
    let φA : CompactCInfDeRhamCohomology (Fin d → ℂ) A m →ₗ[ℂ] ℂ :=
      φ.comp (eComp.symm.toLinearMap.comp (LinearMap.inl ℂ _ _))
    let φB : CompactCInfDeRhamCohomology (Fin d → ℂ) B m →ₗ[ℂ] ℂ :=
      -(φ.comp (eComp.symm.toLinearMap.comp (LinearMap.inr ℂ _ _)))
    obtain ⟨xA, hxA⟩ := hA.2 φA
    obtain ⟨xB, hxB⟩ := hB.2 φB
    refine ⟨eOrd.symm (xA, xB), LinearMap.ext fun y ↦ ?_⟩
    change realCompactDeRhamPoincarePairingEq d A h (eOrd (eOrd.symm (xA, xB))).1 (eComp y).1 -
        realCompactDeRhamPoincarePairingEq d B h (eOrd (eOrd.symm (xA, xB))).2 (eComp y).2 = φ y
    rw [eOrd.apply_symm_apply, hxA, hxB]
    have hsplit : y = eComp.symm ((eComp y).1, 0) + eComp.symm (0, (eComp y).2) := by
      apply eComp.injective
      rw [LinearEquiv.map_add, eComp.apply_symm_apply, eComp.apply_symm_apply]
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    conv_rhs => rw [hsplit, LinearMap.map_add]
    change φ (eComp.symm ((eComp y).1, 0)) - -(φ (eComp.symm (0, (eComp y).2))) = _
    rw [sub_neg_eq_add]

/-- **Mayer–Vietoris Inductive Step for Compact–Ordinary Poincaré Duality**:
on any Hausdorff σ-compact complex `d`-manifold `N` covered by `A ⊔ B = ⊤`, if
`realCompactDeRhamPoincarePairingEq` is bijective on `A`, `B`, and `A ⊓ B` in all degree pairs
`j + m = 2 * d`, then it is bijective on `N` in all degree pairs `j + m = 2 * d`! -/
theorem mayerVietoris_compactDeRhamPoincareDuality {d : ℕ} {N : Type u}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N]
    [T2Space N] [SigmaCompactSpace N] {A B : Opens N} (hAB : A ⊔ B = ⊤)
    (hA : letI := isManifold_real_infty d N
      ∀ {j m : ℕ} (h : j + m = 2 * d),
        Function.Bijective (realCompactDeRhamPoincarePairingEq d A h))
    (hB : letI := isManifold_real_infty d N
      ∀ {j m : ℕ} (h : j + m = 2 * d),
        Function.Bijective (realCompactDeRhamPoincarePairingEq d B h))
    (hAB_int : letI := isManifold_real_infty d N
      ∀ {j m : ℕ} (h : j + m = 2 * d),
        Function.Bijective (realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h)) :
    letI := isManifold_real_infty d N
    ∀ {j m : ℕ} (h : j + m = 2 * d),
      Function.Bijective (realCompactDeRhamPoincarePairingEq d N h) := by
  let _ := isManifold_real_infty d N
  let S := deRhamMayerVietorisSES (E := Fin d → ℂ) hAB
  let T := compactDeRhamMVSES (E := Fin d → ℂ) hAB
  -- Square 1: `(T.p.cohom m)* ∘ P_N = P_AB ∘ S.i.cohom j`
  have hc_ip : ∀ {j m : ℕ} (h : j + m = 2 * d)
      (x : (realCInfDeRhamComplex (Fin d → ℂ) N).H j),
      (T.p.cohom m).dualMap (realCompactDeRhamPoincarePairingEq d N h x) =
        prodRealCompactPairing h A B (S.i.cohom j x) := by
    intro j m h x
    apply LinearMap.ext; intro y
    obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨⟨μ, ν⟩, hμν⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hξ' : realCInfExtDeriv (Fin d → ℂ) N j ξ = 0 := hξ
    have hμ : compactCInfExtDeriv (Fin d → ℂ) A m μ = 0 := congrArg Prod.fst hμν
    have hν : compactCInfExtDeriv (Fin d → ℂ) B m ν = 0 := congrArg Prod.snd hμν
    let ξ' : RealCInfForm (Fin d → ℂ) N j := ξ
    let μ' : CompactCInfForm (Fin d → ℂ) A m := μ
    let ν' : CompactCInfForm (Fin d → ℂ) B m := ν
    have hdiff : compactCInfExtDeriv (Fin d → ℂ) N m
        (compactCInfExtendByZeroForm (Fin d → ℂ) A m μ' -
          compactCInfExtendByZeroForm (Fin d → ℂ) B m ν') = 0 := by
      rw [LinearMap.map_sub, compactCInfExtDeriv_extendByZeroForm,
        compactCInfExtDeriv_extendByZeroForm, hμ, hν, LinearMap.map_zero,
        LinearMap.map_zero, sub_self]
    have hcls :
        compactCInfDeRhamClass (compactCInfExtendByZeroForm (Fin d → ℂ) A m μ' -
          compactCInfExtendByZeroForm (Fin d → ℂ) B m ν') hdiff =
        compactCInfExtendByZero (Fin d → ℂ) A m (compactCInfDeRhamClass μ' hμ) -
          compactCInfExtendByZero (Fin d → ℂ) B m (compactCInfDeRhamClass ν' hν) := rfl
    change realCompactDeRhamPoincarePairingEq d N h (realCInfDeRhamClass ξ' hξ')
        (compactCInfDeRhamClass (compactCInfExtendByZeroForm (Fin d → ℂ) A m μ' -
          compactCInfExtendByZeroForm (Fin d → ℂ) B m ν') hdiff) =
      realCompactDeRhamPoincarePairingEq d A h
          (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) A) j
            (realCInfDeRhamClass ξ' hξ'))
          (compactCInfDeRhamClass μ' hμ) -
        realCompactDeRhamPoincarePairingEq d B h
          (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) B) j
            (realCInfDeRhamClass ξ' hξ'))
          (compactCInfDeRhamClass ν' hν)
    rw [hcls, LinearMap.map_sub, realCompactDeRhamPoincarePairingEq_extendByZero h A,
      realCompactDeRhamPoincarePairingEq_extendByZero h B]
  -- Square 2: `(T.i.cohom m)* ∘ P_AB = P_{A⊓B} ∘ S.p.cohom j`
  have hc_pi : ∀ {j m : ℕ} (h : j + m = 2 * d)
      (x : ((realCInfDeRhamComplex (Fin d → ℂ) A).prod
        (realCInfDeRhamComplex (Fin d → ℂ) B)).H j),
      (T.i.cohom m).dualMap (prodRealCompactPairing h A B x) =
        realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h (S.p.cohom j x) := by
    intro j m h x
    apply LinearMap.ext; intro y
    obtain ⟨⟨⟨α, β⟩, hαβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨ω₀, hω₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hα : realCInfExtDeriv (Fin d → ℂ) A j α = 0 := congrArg Prod.fst hαβ
    have hβ : realCInfExtDeriv (Fin d → ℂ) B j β = 0 := congrArg Prod.snd hαβ
    have hω₀' : compactCInfExtDeriv (Fin d → ℂ) (A ⊓ B : Opens N) m ω₀ = 0 := hω₀
    let α' : RealCInfForm (Fin d → ℂ) A j := α
    let β' : RealCInfForm (Fin d → ℂ) B j := β
    let ω' : CompactCInfForm (Fin d → ℂ) (A ⊓ B : Opens N) m := ω₀
    change realCompactDeRhamPoincarePairingEq d A h (realCInfDeRhamClass α' hα)
          (compactCInfExtendByZeroLe (Fin d → ℂ) (inf_le_left : A ⊓ B ≤ A) m
            (compactCInfDeRhamClass ω' hω₀')) -
        realCompactDeRhamPoincarePairingEq d B h (realCInfDeRhamClass β' hβ)
          (compactCInfExtendByZeroLe (Fin d → ℂ) (inf_le_right : A ⊓ B ≤ B) m
            (compactCInfDeRhamClass ω' hω₀')) =
      realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h
        (realCInfDeRhamPullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
            (inf_le_left : A ⊓ B ≤ A)) j (realCInfDeRhamClass α' hα) -
          realCInfDeRhamPullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
            (inf_le_right : A ⊓ B ≤ B)) j (realCInfDeRhamClass β' hβ))
        (compactCInfDeRhamClass ω' hω₀')
    rw [realCompactDeRhamPoincarePairingEq_extendByZeroLe h (inf_le_left : A ⊓ B ≤ A),
      realCompactDeRhamPoincarePairingEq_extendByZeroLe h (inf_le_right : A ⊓ B ≤ B),
      LinearMap.map_sub, LinearMap.sub_apply]
  -- Square 3 (Connecting Homomorphism): `((-1)^(j'+1) • (T.δ q)*) ∘ P_{A⊓B} = P_N ∘ S.δ j'`
  have hc_δ : ∀ {j' q : ℕ} (h1 : j' + (q + 1) = 2 * d) (h2 : (j' + 1) + q = 2 * d)
      (x : (realCInfDeRhamComplex (Fin d → ℂ) (A ⊓ B : Opens N)).H j'),
      ((((-1 : ℂ) ^ (j' + 1)) • (T.δ q).dualMap)
          (realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h1 x)) =
        realCompactDeRhamPoincarePairingEq d N h2 (S.δ j' x) := by
    intro j' q h1 h2 x
    apply LinearMap.ext; intro y
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨η, hη⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hγ' : (realCInfDeRhamComplex (Fin d → ℂ) (A ⊓ B : Opens N)).d j' γ = 0 := hγ
    have hη' : (compactCInfDeRhamComplex (Fin d → ℂ) N).d q η = 0 := hη
    obtain ⟨⟨α, β⟩, hαβ⟩ := S.p_surj j' γ
    obtain ⟨a, ha_i, ha_d⟩ := S.exists_snakeLift γ hγ' (α, β) hαβ
    obtain ⟨⟨μ, ν⟩, hμν⟩ := T.p_surj q η
    obtain ⟨ω₀, hω_i, hω_d⟩ := T.exists_snakeLift η hη' (μ, ν) hμν
    let α' : RealCInfForm (Fin d → ℂ) A j' := α
    let β' : RealCInfForm (Fin d → ℂ) B j' := β
    let γ' : RealCInfForm (Fin d → ℂ) (A ⊓ B : Opens N) j' := γ
    let a' : RealCInfForm (Fin d → ℂ) N (j' + 1) := a
    let μ' : CompactCInfForm (Fin d → ℂ) A q := μ
    let ν' : CompactCInfForm (Fin d → ℂ) B q := ν
    let η' : CompactCInfForm (Fin d → ℂ) N q := η
    let ω' : CompactCInfForm (Fin d → ℂ) (A ⊓ B : Opens N) (q + 1) := ω₀
    have hSδ : S.δ j' (Submodule.Quotient.mk ⟨γ, hγ⟩) =
        realCInfDeRhamClass a' ha_d :=
      S.δ_mk hγ' hαβ ha_i ha_d
    have hTδ : T.δ q (Submodule.Quotient.mk ⟨η, hη⟩) =
        compactCInfDeRhamClass ω' hω_d :=
      T.δ_mk hη' hμν hω_i hω_d
    have haA : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) A) (j' + 1) a' =
        realCInfExtDeriv (Fin d → ℂ) A j' α' := congrArg Prod.fst ha_i
    have haB : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) B) (j' + 1) a' =
        realCInfExtDeriv (Fin d → ℂ) B j' β' := congrArg Prod.snd ha_i
    have hαβ_eq :
        realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
            (inf_le_left : A ⊓ B ≤ A)) j' α' -
          realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
            (inf_le_right : A ⊓ B ≤ B)) j' β' = γ' := hαβ
    have hμν_eq :
        compactCInfExtendByZeroForm (Fin d → ℂ) A q μ' -
          compactCInfExtendByZeroForm (Fin d → ℂ) B q ν' = η' := hμν
    have hωA : compactCInfExtendByZeroLeForm (Fin d → ℂ) (inf_le_left : A ⊓ B ≤ A) (q + 1) ω' =
        compactCInfExtDeriv (Fin d → ℂ) A q μ' := congrArg Prod.fst hω_i
    have hωB : compactCInfExtendByZeroLeForm (Fin d → ℂ) (inf_le_right : A ⊓ B ≤ B) (q + 1) ω' =
        compactCInfExtDeriv (Fin d → ℂ) B q ν' := congrArg Prod.snd hω_i
    have hRHS_eq : realCompactDeRhamPoincarePairingEq d N h2
          (S.δ j' (Submodule.Quotient.mk ⟨γ, hγ⟩)) (Submodule.Quotient.mk ⟨η, hη⟩) =
        compactManifoldIntegral d A (compactCInfCastDeg h2
          (compactCInfWedgeRight d A (j' + 1) q (realCInfExtDeriv (Fin d → ℂ) A j' α') μ')) -
        compactManifoldIntegral d B (compactCInfCastDeg h2
          (compactCInfWedgeRight d B (j' + 1) q (realCInfExtDeriv (Fin d → ℂ) B j' β') ν')) := by
      rw [hSδ]
      change compactManifoldIntegral d N
        (compactCInfCastDeg h2 (compactCInfWedgeRight d N (j' + 1) q a' η')) = _
      rw [← hμν_eq, LinearMap.map_sub, compactCInfCastDeg_sub h2, LinearMap.map_sub,
        ← compactCInfExtendByZeroForm_wedge A a' μ', ← compactCInfExtendByZeroForm_wedge B a' ν',
        ← compactCInfExtendByZeroForm_castDeg h2 A, ← compactCInfExtendByZeroForm_castDeg h2 B,
        compactManifoldIntegral_extendByZero A, compactManifoldIntegral_extendByZero B, haA, haB]
    have hstokesA :
        compactManifoldIntegral d A (compactCInfCastDeg h2
          (compactCInfWedgeRight d A (j' + 1) q (realCInfExtDeriv (Fin d → ℂ) A j' α') μ')) =
        ((-1 : ℂ) ^ (j' + 1)) * compactManifoldIntegral d A (compactCInfCastDeg h1
          (compactCInfWedgeRight d A j' (q + 1) α' (compactCInfExtDeriv (Fin d → ℂ) A q μ'))) := by
      have hL := compactManifoldIntegral_wedge_leibniz h2 α' μ'
      rw [pow_succ]; linear_combination hL
    have hstokesB :
        compactManifoldIntegral d B (compactCInfCastDeg h2
          (compactCInfWedgeRight d B (j' + 1) q (realCInfExtDeriv (Fin d → ℂ) B j' β') ν')) =
        ((-1 : ℂ) ^ (j' + 1)) * compactManifoldIntegral d B (compactCInfCastDeg h1
          (compactCInfWedgeRight d B j' (q + 1) β' (compactCInfExtDeriv (Fin d → ℂ) B q ν'))) := by
      have hL := compactManifoldIntegral_wedge_leibniz h2 β' ν'
      rw [pow_succ]; linear_combination hL
    have hLHS_eq :
        ((((-1 : ℂ) ^ (j' + 1)) • (T.δ q).dualMap)
          (realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h1
            (Submodule.Quotient.mk ⟨γ, hγ⟩))) (Submodule.Quotient.mk ⟨η, hη⟩) =
        ((-1 : ℂ) ^ (j' + 1)) * compactManifoldIntegral d (A ⊓ B : Opens N)
          (compactCInfCastDeg h1
            (compactCInfWedgeRight d (A ⊓ B : Opens N) j' (q + 1) γ' ω')) := by
      change (((-1 : ℂ) ^ (j' + 1)) • (T.δ q).dualMap
          (realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h1
            (Submodule.Quotient.mk ⟨γ, hγ⟩))) (Submodule.Quotient.mk ⟨η, hη⟩) = _
      rw [LinearMap.smul_apply, smul_eq_mul]
      change ((-1 : ℂ) ^ (j' + 1)) * realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h1
          (Submodule.Quotient.mk ⟨γ, hγ⟩) (T.δ q (Submodule.Quotient.mk ⟨η, hη⟩)) = _
      rw [hTδ]; rfl
    refine hLHS_eq.trans (Eq.trans ?_ hRHS_eq.symm)
    rw [hstokesA, hstokesB, ← hωA, ← hωB,
      compactManifoldIntegral_wedge_extendByZeroLe h1 (inf_le_left : A ⊓ B ≤ A) α' ω',
      compactManifoldIntegral_wedge_extendByZeroLe h1 (inf_le_right : A ⊓ B ≤ B) β' ω',
      ← mul_sub, ← LinearMap.map_sub, ← compactCInfCastDeg_sub h1, ← LinearMap.sub_apply,
      ← LinearMap.map_sub, hαβ_eq]
  -- Now prove bijectivity for every `j + m = 2 * d`:
  intro j m h
  cases j with
  | zero =>
    have hm : m = 2 * d := by omega
    subst hm
    have hAB0 : Function.Bijective (prodRealCompactPairing h A B) :=
      prodRealCompactPairing_bijective h A B (hA h) (hB h)
    have hT_surj : Function.Surjective (T.p.cohom (2 * d)) := by
      intro z
      have : Subsingleton (CompactCInfDeRhamCohomology (Fin d → ℂ) (A ⊓ B : Opens N) (2 * d + 1)) :=
        compactCInfDeRham_subsingleton_of_gt (by omega : 2 * d < 2 * d + 1)
      exact (T.exact_p_δ (2 * d) z).mp (Subsingleton.elim _ 0)
    have hTp_inj : Function.Injective (T.p.cohom (2 * d)).dualMap :=
      injective_dualMap_of_surjective hT_surj
    have hex_bot : Function.Exact (T.p.cohom (2 * d)).dualMap (T.i.cohom (2 * d)).dualMap :=
      exact_dualMap (T.exact_i_p (2 * d))
    constructor
    · intro x₁ x₂ hEq
      apply S.i_cohom_zero_injective
      apply hAB0.1
      rw [← hc_ip h x₁, ← hc_ip h x₂, hEq]
    · intro φ
      obtain ⟨y, hy⟩ := hAB0.2 ((T.p.cohom (2 * d)).dualMap φ)
      have hpy : S.p.cohom 0 y = 0 := (hAB_int h).1 (by
        rw [← hc_pi h y, hy, (hex_bot _).mpr ⟨φ, rfl⟩]
        exact (LinearMap.map_zero (realCompactDeRhamPoincarePairingEq d (A ⊓ B : Opens N) h)).symm)
      obtain ⟨x, hx⟩ := (S.exact_i_p 0 y).mp hpy
      refine ⟨x, hTp_inj ?_⟩
      rw [hc_ip h x, hx, hy]
  | succ j' =>
    have h1 : j' + (m + 1) = 2 * d := by omega
    have hsign : ((-1 : ℂ) ^ (j' + 1)) ≠ 0 := pow_ne_zero (j' + 1) (by norm_num)
    exact five_lemma_bijective
      (S.exact_p_δ j') (S.exact_δ_i j') (S.exact_i_p (j' + 1))
      (exact_smul_right (exact_dualMap (T.exact_δ_i m)) hsign)
      (exact_smul_left (exact_dualMap (T.exact_p_δ m)) hsign)
      (exact_dualMap (T.exact_i_p m))
      (hc_pi h1) (hc_δ h1 h) (hc_ip h) (hc_pi h)
      (prodRealCompactPairing_bijective h1 A B (hA h1) (hB h1)).2
      (hAB_int h1)
      (prodRealCompactPairing_bijective h A B (hA h) (hB h))
      (hAB_int h).1

/-- **Chart-Convex Good-Cover Poincaré Duality (Full Induction on Cover Size `r`)**:
on ANY Hausdorff complex `d`-manifold `N` equipped with a finite chart-convex good cover
`IsChartConvexGoodCover d r U`, `realCompactDeRhamPoincarePairingEq d N h` is **BIJECTIVE**
for ALL `j + m = 2 * d`! -/
theorem chartConvexGoodCover_deRhamPoincareDuality (d : ℕ) :
    ∀ (r : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
      [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω N] [T2Space N]
      (U : Fin r → Opens N), IsChartConvexGoodCover d r U →
      letI := isManifold_real_infty d N
      ∀ {j m : ℕ} (h : j + m = 2 * d),
        Function.Bijective (realCompactDeRhamPoincarePairingEq d N h) := by
  intro r
  induction r with
  | zero =>
    intro N _ _ _ _ U hgood
    let _ := isManifold_real_infty d N
    have : IsEmpty N := ⟨fun x ↦ by
      have htop : x ∈ (⊤ : Opens N) := trivial
      rw [← hgood.1] at htop
      have hbot : (Finset.univ : Finset (Fin 0)).sup U = ⊥ := by simp
      rw [hbot] at htop; exact htop⟩
    intro j m h
    exact realCompactDeRhamPoincarePairingEq_bijective_of_isEmpty h
  | succ r' ih =>
    intro N _ _ _ _ U hgood
    let _ := isManifold_real_infty d N
    have : SigmaCompactSpace N := sigmaCompactSpace_of_isChartConvexGoodCover hgood
    let A : Opens N := U 0
    let B : Opens N := Finset.univ.sup (fun i : Fin r' ↦ U i.succ)
    have hAB : A ⊔ B = ⊤ := by
      rw [← hgood.1]
      apply Opens.ext; ext x
      simp only [Opens.coe_sup, Set.mem_union]
      constructor
      · rintro (hxA | hxB)
        · exact (Finset.le_sup (f := U) (Finset.mem_univ (0 : Fin (r' + 1)))) hxA
        · obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_loc Finset.univ (fun i : Fin r' ↦ U i.succ)
            x).mp hxB
          exact (Finset.le_sup (f := U) (Finset.mem_univ i.succ)) hi
      · intro hx
        obtain ⟨j, _, hj⟩ := (mem_finset_sup_opens_loc Finset.univ U x).mp hx
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · exact Or.inl hj
        · exact Or.inr ((Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i)) hj)
    have hA_pd : ∀ {j m : ℕ} (h : j + m = 2 * d),
        Function.Bijective (realCompactDeRhamPoincarePairingEq d A h) := by
      intro j m h
      by_cases hne : (A : Set N).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hA_cc : IsChartConvexOpen d N A := by
          have h1 : ({0} : Finset (Fin (r' + 1))).inf U = A := by simp [A]
          rw [← h1]
          exact hgood.2 {0} (Finset.singleton_nonempty 0) (by simpa [h1] using ⟨z₀, hz₀⟩)
        exact realCompactDeRhamPoincarePairingEq_bijective_of_chartConvex h A hA_cc hz₀
      · have : IsEmpty A := ⟨fun p ↦ hne ⟨p.val, p.prop⟩⟩
        exact realCompactDeRhamPoincarePairingEq_bijective_of_isEmpty h
    let U_B : Fin r' → Opens B := fun i ↦
      ⟨Subtype.val ⁻¹' (U i.succ : Set N), (U i.succ).isOpen.preimage continuous_subtypeVal⟩
    have hgood_B : IsChartConvexGoodCover d r' U_B := by
      constructor
      · apply Opens.ext; ext ⟨x, hx⟩
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_loc Finset.univ (fun i : Fin r' ↦ U i.succ)
          x).mp hx
        exact (Finset.le_sup (f := U_B) (Finset.mem_univ i)) hi
      · intro s hs hne
        let s' : Finset (Fin (r' + 1)) := s.image Fin.succ
        have hs'_ne : s'.Nonempty := hs.image Fin.succ
        have hinf_eq : s.inf U_B =
            ⟨Subtype.val ⁻¹' ((s'.inf U : Opens N) : Set N),
              (s'.inf U).isOpen.preimage continuous_subtypeVal⟩ := by
          apply Opens.ext; ext ⟨x, hx⟩
          change ⟨x, hx⟩ ∈ s.inf U_B ↔ x ∈ s'.inf U
          rw [mem_finset_inf_opens_loc hs U_B ⟨x, hx⟩, mem_finset_inf_opens_loc hs'_ne U x]
          constructor
          · intro h j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            exact h i hi
          · intro h i hi
            exact h i.succ (Finset.mem_image_of_mem Fin.succ hi)
        rw [hinf_eq] at hne ⊢
        have ⟨i₀, hi₀⟩ := hs
        have hW_le : s'.inf U ≤ B :=
          (Finset.inf_le (f := U) (Finset.mem_image_of_mem Fin.succ hi₀)).trans
            (Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i₀))
        have hW_ne : ((s'.inf U : Opens N) : Set N).Nonempty := by
          obtain ⟨p, hp⟩ := hne; exact ⟨p.val, hp⟩
        exact isChartConvexOpen_preimage hW_le (hgood.2 s' hs'_ne hW_ne) hne
    let U_AB : Fin r' → Opens (A ⊓ B : Opens N) := fun i ↦
      ⟨Subtype.val ⁻¹' (U i.succ : Set N), (U i.succ).isOpen.preimage continuous_subtypeVal⟩
    have hgood_AB : IsChartConvexGoodCover d r' U_AB := by
      constructor
      · apply Opens.ext; ext ⟨x, hx⟩
        simp only [Opens.coe_top, Set.mem_univ, iff_true]
        obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_loc Finset.univ (fun i : Fin r' ↦ U i.succ)
          x).mp hx.2
        exact (Finset.le_sup (f := U_AB) (Finset.mem_univ i)) hi
      · intro s hs hne
        let s' : Finset (Fin (r' + 1)) := insert 0 (s.image Fin.succ)
        have hs'_ne : s'.Nonempty := Finset.insert_nonempty 0 _
        have hinf_eq : s.inf U_AB =
            ⟨Subtype.val ⁻¹' ((s'.inf U : Opens N) : Set N),
              (s'.inf U).isOpen.preimage continuous_subtypeVal⟩ := by
          apply Opens.ext; ext ⟨x, hx⟩
          change ⟨x, hx⟩ ∈ s.inf U_AB ↔ x ∈ s'.inf U
          rw [mem_finset_inf_opens_loc hs U_AB ⟨x, hx⟩, mem_finset_inf_opens_loc hs'_ne U x]
          constructor
          · intro h j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact hx.1
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
              exact h i hi
          · intro h i hi
            exact h i.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ hi))
        rw [hinf_eq] at hne ⊢
        have ⟨i₀, hi₀⟩ := hs
        have hW_le : s'.inf U ≤ A ⊓ B := le_inf
          (Finset.inf_le (f := U) (Finset.mem_insert_self 0 _))
          ((Finset.inf_le (f := U)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ hi₀))).trans
            (Finset.le_sup (f := fun i : Fin r' ↦ U i.succ) (Finset.mem_univ i₀)))
        have hW_ne : ((s'.inf U : Opens N) : Set N).Nonempty := by
          obtain ⟨p, hp⟩ := hne; exact ⟨p.val, hp⟩
        exact isChartConvexOpen_preimage hW_le (hgood.2 s' hs'_ne hW_ne) hne
    intro j m h
    exact mayerVietoris_compactDeRhamPoincareDuality hAB hA_pd
      (ih B U_B hgood_B) (ih (A ⊓ B : Opens N) U_AB hgood_AB) h

/-- **FINITE CHART-CONVEX UNION POINCARÉ DUALITY (`finiteChartConvexUnion_deRhamPoincareDuality`)**:
on ANY finite union `W = Finset.univ.sup U` of open sets in a Hausdorff complex `d`-manifold `M`
whose nonempty finite intersections are all chart-convex, the compact–ordinary Poincaré pairing
`compactDeRhamPoincarePairing d W hk : H^k_{dR,C^∞}(W, ℂ) →ₗ[ℂ] (H^{2d-k}_{c,dR}(W, ℂ))^*`
is **BIJECTIVE** for EVERY `k ≤ 2 * d`! -/
theorem finiteChartConvexUnion_deRhamPoincareDuality {d r k : ℕ} (hk : k ≤ 2 * d) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (U : Fin r → Opens M)
    (hcc : ∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
      IsChartConvexOpen d M (s.inf U)) :
    letI := isManifold_real_infty d M
    Function.Bijective (compactDeRhamPoincarePairing d (Finset.univ.sup U : Opens M) hk) := by
  let _ := isManifold_real_infty d M
  let W : Opens M := Finset.univ.sup U
  let UW : Fin r → Opens W := fun i ↦
    ⟨Subtype.val ⁻¹' (U i : Set M), (U i).isOpen.preimage continuous_subtypeVal⟩
  have hgood : IsChartConvexGoodCover d r UW := isChartConvexGoodCover_finset_sup U hcc
  have hreal := chartConvexGoodCover_deRhamPoincareDuality d r W UW hgood (Nat.add_sub_of_le hk)
  exact hreal.comp (cinfDeRhamEquivReal d W k).bijective

end MayerVietorisPoincareDuality

-- === BÖLÜM 4: Kompakt-Sonlu Birleşim Örtüsü ve Zariski-Tümleyen `ext₀` Örtenliği ===

section CompactCoverAndZariskiComplementSurjectivity

/-- **Compact-to-Finite-Chart-Convex-Union Cover Theorem**:
on EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d`, for ANY open subset
`U : Opens (ComplexPoints toSpecC)` and ANY compact subset `K ⊆ U`, there exists a finite family
`B : Fin r → Opens (ComplexPoints toSpecC)` whose union `W = Finset.univ.sup B` satisfies
`K ⊆ W ≤ U` and every nonempty finite intersection `s.inf B` is chart-convex! -/
theorem exists_finiteChartConvexUnion_of_isCompact_subset
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC]
    (U : Opens (ComplexPoints toSpecC)) {K : Set (ComplexPoints toSpecC)}
    (hK : IsCompact K) (hKU : K ⊆ (U : Set (ComplexPoints toSpecC))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∃ (r : ℕ) (B : Fin r → Opens (ComplexPoints toSpecC)),
      K ⊆ ((Finset.univ.sup B : Opens (ComplexPoints toSpecC)) : Set (ComplexPoints toSpecC)) ∧
      Finset.univ.sup B ≤ U ∧
      ∀ (s : Finset (Fin r)), s.Nonempty →
        ((s.inf B : Opens (ComplexPoints toSpecC)) : Set (ComplexPoints toSpecC)).Nonempty →
        IsChartConvexOpen d (ComplexPoints toSpecC) (s.inf B) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  by_cases hKne : K.Nonempty
  · let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
    let Φ := smoothProjectiveEuclideanEmbed e
    have hΦ_closed : IsClosedEmbedding Φ := isClosedEmbedding_smoothProjectiveEuclideanEmbed e
    have hΦ_cont : Continuous Φ := hΦ_closed.continuous
    obtain ⟨VU, hVU_open, hVU_pre⟩ := hΦ_closed.isInducing.isOpen_iff.mp U.isOpen
    have hloc := fun x ↦ exists_local_convex_ball_chart (d := d) e x
    let ρ : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose
    let η : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose_spec.choose
    have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ (hloc x).choose_spec.choose_spec.1
    have hη_pos : ∀ x, 0 < η x := fun x ↦ (hloc x).choose_spec.choose_spec.2.1
    have hρ_sub : ∀ x, Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) ⊆
        (chartAt (Fin d → ℂ) x).target :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.1
    have hpre_sub : ∀ x, Φ ⁻¹' Metric.ball (Φ x) (3 * η x) ⊆
        (chartAt (Fin d → ℂ) x).symm '' Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.1
    have hconv_loc : ∀ x p, p ∈ Metric.ball (Φ x) (3 * η x) →
        ConvexOn ℝ (Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x))
          (fun u ↦ ‖Φ ((chartAt (Fin d → ℂ) x).symm u) - p‖ ^ 2) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.2
    -- Shrink each `η x` for `x ∈ K` so `Metric.ball (Φ x) (3 * η' x) ⊆ VU` (hence preimage `⊆ U`):
    have hδ_ex : ∀ x : K, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (Φ x.val) δ ⊆ VU := fun x ↦ by
      have hx_VU : Φ x.val ∈ VU := by
        have hxU : x.val ∈ (U : Set (ComplexPoints toSpecC)) := hKU x.prop
        rwa [← hVU_pre] at hxU
      exact Metric.isOpen_iff.mp hVU_open (Φ x.val) hx_VU
    choose δ hδ_pos hδ_sub using hδ_ex
    let η' : K → ℝ := fun x ↦ min (η x.val) (δ x / 3)
    have hη'_pos : ∀ x : K, 0 < η' x := fun x ↦ lt_min (hη_pos x.val) (by linarith [hδ_pos x])
    have hη'_le_η : ∀ x : K, η' x ≤ η x.val := fun x ↦ min_le_left _ _
    have hη'_ball_U : ∀ x : K, Φ ⁻¹' Metric.ball (Φ x.val) (3 * η' x) ⊆ (U : Set _) := fun x ↦ by
      have h3 : 3 * η' x ≤ δ x := by linarith [min_le_right (η x.val) (δ x / 3)]
      calc
        Φ ⁻¹' Metric.ball (Φ x.val) (3 * η' x) ⊆ Φ ⁻¹' Metric.ball (Φ x.val) (δ x) :=
          Set.preimage_mono (Metric.ball_subset_ball h3)
        _ ⊆ Φ ⁻¹' VU := Set.preimage_mono (hδ_sub x)
        _ = (U : Set _) := hVU_pre
    obtain ⟨T, hT_cov⟩ := hK.elim_finite_subcover
      (fun x : K ↦ Φ ⁻¹' Metric.ball (Φ x.val) (η' x))
      (fun x ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hη'_pos ⟨z, hz⟩)⟩)
    have hT_ne : T.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨x, hxT, _⟩ := Set.mem_iUnion₂.mp (hT_cov hx₀)
      exact ⟨x, hxT⟩
    let r₀ : ℝ := (T.inf' hT_ne η') / 2
    have hr₀_pos : 0 < r₀ := by
      apply half_pos
      rw [Finset.lt_inf'_iff]
      exact fun x _ ↦ hη'_pos x
    have hr₀_le : ∀ x ∈ T, r₀ ≤ η' x / 2 := fun x hx ↦
      div_le_div_of_nonneg_right (Finset.inf'_le η' hx) (by norm_num)
    obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover
      (fun y : K ↦ Φ ⁻¹' Metric.ball (Φ y.val) r₀)
      (fun y ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hr₀_pos⟩)
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let B : Fin S.card → Opens (ComplexPoints toSpecC) :=
      fun i ↦ ⟨Φ ⁻¹' Metric.ball (Φ (eS i).val.val) r₀, Metric.isOpen_ball.preimage hΦ_cont⟩
    refine ⟨S.card, B, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hyS, hyz⟩ := Set.mem_iUnion₂.mp (hS_cov hz)
      have hmem : z ∈ B (eS.symm ⟨y, hyS⟩) := by simpa [B] using hyz
      exact (Finset.le_sup (f := B) (Finset.mem_univ (eS.symm ⟨y, hyS⟩))) hmem
    · refine Finset.sup_le fun i _ z hz ↦ ?_
      have hy_K : (eS i).val.val ∈ K := (eS i).val.prop
      obtain ⟨x, hxT, hxy⟩ := Set.mem_iUnion₂.mp (hT_cov hy_K)
      have hdist_xy : dist (Φ (eS i).val.val) (Φ x.val) < η' x := Metric.mem_ball.mp hxy
      have hdist_zy : dist (Φ z) (Φ (eS i).val.val) < r₀ := Metric.mem_ball.mp hz
      have hzx : Φ z ∈ Metric.ball (Φ x.val) (3 * η' x) := by
        rw [Metric.mem_ball]
        have htri := dist_triangle (Φ z) (Φ (eS i).val.val) (Φ x.val)
        linarith [hr₀_le x hxT, hη'_pos x]
      exact hη'_ball_U x hzx
    · intro s hs ⟨z₀, hz₀⟩
      have ⟨i₀, hi₀⟩ := hs
      have hy₀_K : (eS i₀).val.val ∈ K := (eS i₀).val.prop
      obtain ⟨x, hxT, hxy₀⟩ := Set.mem_iUnion₂.mp (hT_cov hy₀_K)
      have hdist_y₀x : dist (Φ (eS i₀).val.val) (Φ x.val) < η' x := Metric.mem_ball.mp hxy₀
      have hz₀_y₀ : dist (Φ z₀) (Φ (eS i₀).val.val) < r₀ :=
        Metric.mem_ball.mp ((mem_finset_inf_opens_loc hs B z₀).mp hz₀ i₀ hi₀)
      have hcenter : ∀ i ∈ s, Φ (eS i).val.val ∈ Metric.ball (Φ x.val) (3 * η x.val) :=
        fun i hi ↦ by
          have hz₀_i : dist (Φ z₀) (Φ (eS i).val.val) < r₀ :=
            Metric.mem_ball.mp ((mem_finset_inf_opens_loc hs B z₀).mp hz₀ i hi)
          rw [Metric.mem_ball]
          have h1 := dist_triangle (Φ (eS i).val.val) (Φ z₀) (Φ x.val)
          have h2 := dist_triangle (Φ z₀) (Φ (eS i₀).val.val) (Φ x.val)
          rw [dist_comm (Φ (eS i).val.val) (Φ z₀)] at h1
          linarith [hr₀_le x hxT, hη'_le_η x, hη'_pos x]
      let c := chartAt (Fin d → ℂ) x.val
      let Ball : Set (Fin d → ℂ) := Metric.ball (c x.val) (ρ x.val)
      have hW_ball : ((s.inf B : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.symm '' Ball := by
        intro z hz
        have hz_y₀ : dist (Φ z) (Φ (eS i₀).val.val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens_loc hs B z).mp hz i₀ hi₀)
        have hzx : Φ z ∈ Metric.ball (Φ x.val) (3 * η x.val) := by
          rw [Metric.mem_ball]
          have h1 := dist_triangle (Φ z) (Φ (eS i₀).val.val) (Φ x.val)
          linarith [hr₀_le x hxT, hη'_le_η x, hη'_pos x]
        exact hpre_sub x.val hzx
      have hW_src : ((s.inf B : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.source := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := hW_ball hz
        exact c.map_target (hρ_sub x.val hu)
      have hΩ_eq :
          c.target ∩ c.symm ⁻¹' ((s.inf B : Opens (ComplexPoints toSpecC)) : Set _) =
            Ball ∩ ⋂ i ∈ s, {u | u ∈ Ball ∧ ‖Φ (c.symm u) - Φ (eS i).val.val‖ ^ 2 < r₀ ^ 2} := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu_t, hu_W⟩
          obtain ⟨u', hu'B, hu'_eq⟩ := hW_ball hu_W
          have huB : u ∈ Ball := by
            have heq : u' = u := by
              have := congrArg c hu'_eq
              rwa [c.right_inv (hρ_sub x.val hu'B), c.right_inv hu_t] at this
            rwa [← heq]
          refine ⟨huB, fun i hi ↦ ⟨huB, ?_⟩⟩
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val.val‖ < r₀ := by
            have hmem := (mem_finset_inf_opens_loc hs B _).mp hu_W i hi
            simpa [B, dist_eq_norm] using Metric.mem_ball.mp hmem
          exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
        · rintro ⟨huB, hall⟩
          refine ⟨hρ_sub x.val huB, (mem_finset_inf_opens_loc hs B (c.symm u)).mpr fun i hi ↦ ?_⟩
          have hsq : ‖Φ (c.symm u) - Φ (eS i).val.val‖ ^ 2 < r₀ ^ 2 := (hall i hi).2
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val.val‖ < r₀ := by
            nlinarith [norm_nonneg (Φ (c.symm u) - Φ (eS i).val.val)]
          simpa [B, Metric.mem_ball, dist_eq_norm] using hlt
      have hΩ_conv :
          Convex ℝ (c.target ∩ c.symm ⁻¹' ((s.inf B : Opens (ComplexPoints toSpecC)) : Set _)) := by
        rw [hΩ_eq]
        refine (convex_ball (c x.val) (ρ x.val)).inter
          (convex_iInter fun i ↦ convex_iInter fun hi ↦ ?_)
        exact convex_sublevel_norm_sq (hconv_loc x.val (Φ (eS i).val.val) (hcenter i hi)) r₀
      have hc_smooth : IsSmoothChart d c := by
        let _ := isManifold_real_infty d (ComplexPoints toSpecC)
        intro e' he'
        exact ⟨realChartTransition_contDiffOn (chart_mem_atlas _ x.val) he',
          realChartTransition_contDiffOn he' (chart_mem_atlas _ x.val)⟩
      exact ⟨c, hc_smooth, hW_src, hΩ_conv⟩
  · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
    · intro z hz; exact (hKne ⟨z, hz⟩).elim
    · exact bot_le
    · intro s hs; obtain ⟨i, _⟩ := hs; exact Fin.elim0 i

/-- Canonical `ℚ`-linear projection `ℂ ⊗_ℚ V →ₗ[ℚ] V` induced by a `ℚ`-linear functional
`f : ℂ →ₗ[ℚ] ℚ`. -/
private def complexTensorProj (V : Type*) [AddCommGroup V] [Module ℚ V] (f : ℂ →ₗ[ℚ] ℚ) :
    Complexification V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (LinearMap.rTensor V f)

private lemma complexTensorProj_baseChange {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (g : V →ₗ[ℚ] W) (f : ℂ →ₗ[ℚ] ℚ) (z : Complexification V) :
    g (complexTensorProj V f z) = complexTensorProj W f (g.baseChange ℂ z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, ha, hb]
  | tmul c v =>
    change g (f c • v) = f c • g v
    rw [LinearMap.map_smul]

private lemma eq_zero_of_forall_complexTensorProj_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    {z : Complexification V} (hz : ∀ f : ℂ →ₗ[ℚ] ℚ, complexTensorProj V f z = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hrep : ∀ x : Complexification V,
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ),
        ∀ t : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ), s ⊆ t →
          x = ∑ i ∈ t, b i ⊗ₜ[ℚ] complexTensorProj V (b.coord i) x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨s₁, hs₁⟩ := hx₁
      obtain ⟨s₂, hs₂⟩ := hx₂
      refine ⟨s₁ ∪ s₂, fun t ht ↦ ?_⟩
      conv_lhs =>
        rw [hs₁ t (Finset.subset_union_left.trans ht), hs₂ t (Finset.subset_union_right.trans ht),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TensorProduct.tmul_add, LinearMap.map_add]
    | tmul c v =>
      refine ⟨(b.repr c).support, fun t ht ↦ ?_⟩
      have hcsum : c = ∑ i ∈ t, (b.repr c i) • b i := by
        conv_lhs => rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_subset ht fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      conv_lhs => rw [hcsum]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (b.repr c i • b i) ⊗ₜ[ℚ] v = b i ⊗ₜ[ℚ] ((b.repr c i) • v)
      rw [TensorProduct.smul_tmul]
  obtain ⟨s, hs⟩ := hrep z
  rw [hs s Subset.rfl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hz (b.coord i), TensorProduct.tmul_zero]

/-- Canonical identification `F.RelativeCohomology K ∅ k ≃ₗ[K] (F.cochainComplex K).H k`. -/
private def relativeCohomologyEmptyEquiv {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] (k : ℕ) :
    F.RelativeCohomology K ∅ k ≃ₗ[K] (F.cochainComplex K).H k :=
  let fwd : SimpleCochainHom (F.relativeCochainComplex K ∅) (F.cochainComplex K) :=
    { f := fun m ↦ (F.RelativeCochains K ∅ m).subtype
      comm := fun _ _ ↦ rfl }
  let bwd : SimpleCochainHom (F.cochainComplex K) (F.relativeCochainComplex K ∅) :=
    { f := fun m ↦
        { toFun := fun φ ↦ ⟨φ, fun σ hσ ↦ by
            have hmem : (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ.val)
                (StdSimplex.single 0) ∈ F.simplexRange σ := ⟨StdSimplex.single 0, rfl⟩
            exact (hσ hmem).elim⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap (fwd.cohom k) (bwd.cohom k)
    (LinearMap.ext fun x ↦ by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- **Zariski-Complement Compact-Support Extension-by-Zero Surjectivity**:
for EVERY smooth complex projective variety `X / Spec ℂ` of dimension `d`, EVERY Zariski-closed
subset `Y ⊆ X` of codimension `≥ c` (`∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y`), its complement open
`U = X(ℂ) \ Y(ℂ)`, and EVERY `k ≤ 2 * d` with `k < 2 * c`, the covariant extension-by-zero map
`compactCInfExtendByZero (Fin d → ℂ) U (2 * d - k)` from `H^{2d-k}_{c,dR}(U, ℂ)` to
`H^{2d-k}_{c,dR}(X(ℂ), ℂ)` is **SURJECTIVE**! -/
theorem compactExtendByZero_deRham_surjective_compl_zariskiClosed
    {X : Scheme.{u}} {d c k : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY_closed : IsClosed Y)
    (hY_codim : ∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y)
    (U : Opens (ComplexPoints toSpecC))
    (hU : (U : Set (ComplexPoints toSpecC)) = {x | x.toSchemePoint ∉ Y})
    (hk : k ≤ 2 * d) (hkc : k < 2 * c) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    Function.Surjective (compactCInfExtendByZero (Fin d → ℂ) U (2 * d - k)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  apply surjective_of_injective_dualMap
  -- Use Poincaré duality on the compact smooth projective variety `M` (`P_M` is bijective):
  have hPM_bij : Function.Bijective (compactDeRhamPoincarePairing d M hk) :=
    compactDeRhamPoincarePairing_bijective_of_smoothProjective (d := d) (toSpecC := toSpecC) hk
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  obtain ⟨x, rfl⟩ := hPM_bij.2 φ
  suffices hx0 : x = 0 by rw [hx0, LinearMap.map_zero]
  -- Step 1: For EVERY finite chart-convex union `W ≤ U`, `x|_W = 0` in `H^k_{dR}(W)`.
  have hres_W_zero : ∀ (r : ℕ) (B : Fin r → Opens M),
      Finset.univ.sup B ≤ U →
      (∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf B : Opens M) : Set M).Nonempty →
        IsChartConvexOpen d M (s.inf B)) →
      realCInfDeRhamPullback
        (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) (Finset.univ.sup B : Opens M)) k
        (cinfDeRhamEquivReal d M k x) = 0 := by
    intro r B hWU hcc
    let W : Opens M := Finset.univ.sup B
    have hPW_bij : Function.Bijective (realCompactDeRhamPoincarePairing d W hk) :=
      chartConvexGoodCover_deRhamPoincareDuality d r W _
        (isChartConvexGoodCover_finset_sup B hcc) (Nat.add_sub_of_le hk)
    apply hPW_bij.1
    rw [LinearMap.map_zero]
    apply LinearMap.ext; intro z
    change realCompactDeRhamPoincarePairingEq d W (Nat.add_sub_of_le hk)
      (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W) k
        (cinfDeRhamEquivReal d M k x)) z = 0
    rw [← realCompactDeRhamPoincarePairingEq_extendByZero (Nat.add_sub_of_le hk) W,
      ← compactCInfExtendByZero_comp (Fin d → ℂ) hWU (2 * d - k)]
    change compactDeRhamPoincarePairing d M hk x
      (compactCInfExtendByZero (Fin d → ℂ) U (2 * d - k)
        (compactCInfExtendByZeroLe (Fin d → ℂ) hWU (2 * d - k) z)) = 0
    exact LinearMap.congr_fun hφ (compactCInfExtendByZeroLe (Fin d → ℂ) hWU (2 * d - k) z)
  -- Step 2: Transport `x` to `xC ∈ ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` via `smoothProjective_deRhamIso`.
  let xC : Complexification (RationalSingularCohomology (TopCat.of M) k) :=
    smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k x
  have hxC_cmp : realSingularToSmoothSingular (Fin d → ℂ) M k xC =
      realCInfDeRhamToSmoothSingular (Fin d → ℂ) M k (cinfDeRhamEquivReal d M k x) := by
    rw [realSingularToSmoothSingular_eq_complex d M k]
    dsimp only [xC, smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover]
    have hbij := singularToSmoothSingular_bijective_of_goodCover k
      (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
    change singularToSmoothSingular d M k
      ((LinearEquiv.ofBijective (singularToSmoothSingular d M k) hbij).symm
        (cinfDeRhamToSmoothSingular d M k x)) = cinfDeRhamToSmoothSingular d M k x
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d M k) hbij).apply_symm_apply
      (cinfDeRhamToSmoothSingular d M k x)
  -- For EVERY finite chart-convex union `W ≤ U`, `i_W^* xC = 0` in `ℂ ⊗_ℚ H^k_{sing}(W, ℚ)`.
  have hxC_W_zero : ∀ (r : ℕ) (B : Fin r → Opens M),
      Finset.univ.sup B ≤ U →
      (∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf B : Opens M) : Set M).Nonempty →
        IsChartConvexOpen d M (s.inf B)) →
      LinearMap.baseChange ℂ
        (singularCohomologyPullback
          (TopCat.ofHom ⟨(Subtype.val : ↥(Finset.univ.sup B) → M),
            continuous_subtypeVal⟩) k) xC = 0 := by
    intro r B hWU hcc
    let W : Opens M := Finset.univ.sup B
    have hgoodW : IsGoodCover (Fin d → ℂ) r (fun i : Fin r ↦
        (⟨Subtype.val ⁻¹' (B i : Set M), (B i).isOpen.preimage continuous_subtypeVal⟩ : Opens W)) :=
      isGoodCover_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
    have hbijW := realSingularToSmoothSingular_bijective_of_goodCover hgoodW k
    apply hbijW.1
    rw [LinearMap.map_zero]
    let iW := RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W
    have h1 := realSingularToSmoothSingular_pullback iW xC
    have h2 := realCInfDeRhamToSmoothSingular_pullback iW (cinfDeRhamEquivReal d M k x)
    change realSingularToSmoothSingular (Fin d → ℂ) W k
      (LinearMap.baseChange ℂ
        (singularCohomologyPullback (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩) k) xC) = 0
    rw [h1, hxC_cmp, ← h2, hres_W_zero r B hWU hcc, LinearMap.map_zero]
  -- Step 3: Prove `xC = 0` by checking every `ℚ`-projection `α = complexTensorProj f xC`.
  suffices hxC0 : xC = 0 by
    exact (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) k).injective
      (hxC0.trans (LinearEquiv.map_zero _).symm)
  refine eq_zero_of_forall_complexTensorProj_eq_zero fun f ↦ ?_
  let α : RationalSingularCohomology (TopCat.of M) k := complexTensorProj _ f xC
  have hα_W_zero : ∀ (r : ℕ) (B : Fin r → Opens M),
      Finset.univ.sup B ≤ U →
      (∀ (s : Finset (Fin r)), s.Nonempty → ((s.inf B : Opens M) : Set M).Nonempty →
        IsChartConvexOpen d M (s.inf B)) →
      singularCohomologyPullback
        (TopCat.ofHom ⟨(Subtype.val : ↥(Finset.univ.sup B) → M),
          continuous_subtypeVal⟩) k α = 0 := by
    intro r B hWU hcc
    dsimp only [α]
    rw [complexTensorProj_baseChange, hxC_W_zero r B hWU hcc, LinearMap.map_zero]
  -- Step 4: Show `α` restricts to `0` on `U` via compact support + finite chart-convex cover.
  let F := contSimplexFamily M
  let α_F : (F.cochainComplex ℚ).H k := (contCohomEquivRationalSingular M k).symm α
  let S := F.relativePairSES ℚ (U : Set M)
  have hSp_zero : S.p.cohom k α_F = 0 := by
    apply (F.subsetOpensCohomEquiv ℚ U k).injective
    rw [LinearEquiv.map_zero]
    let α_U : ((F.restrictOpens U).cochainComplex ℚ).H k :=
      F.subsetOpensCohomEquiv ℚ U k (S.p.cohom k α_F)
    let α_U_rel : (F.restrictOpens U).RelativeCohomology ℚ ∅ k :=
      (relativeCohomologyEmptyEquiv (F.restrictOpens U) ℚ k).symm α_U
    apply (relativeCohomologyEmptyEquiv (F.restrictOpens U) ℚ k).symm.injective
    rw [LinearEquiv.map_zero]
    apply ((F.restrictOpens U).relativeCohomologyEquivDual ℚ ∅ k).injective
    rw [LinearEquiv.map_zero]
    apply LinearMap.ext; intro hc_hom
    obtain ⟨CU, hCU_comp, hCU_push⟩ :=
      (F.restrictOpens U).relativeHomology_mem_range_openPushforward_of_compact ℚ ∅ k hc_hom
    let C : Set M := (Subtype.val : U → M) '' CU
    have hC_comp : IsCompact C := hCU_comp.image continuous_subtypeVal
    have hCU_sub : C ⊆ (U : Set M) := by rintro _ ⟨p, _, rfl⟩; exact p.prop
    obtain ⟨r, B, hCW, hWU, hcc⟩ :=
      exists_finiteChartConvexUnion_of_isCompact_subset (d := d) (toSpecC := toSpecC) U
        hC_comp hCU_sub
    let W : Opens M := Finset.univ.sup B
    let WU : Opens U := ⟨Subtype.val ⁻¹' (W : Set M), W.isOpen.preimage continuous_subtypeVal⟩
    have hCU_WU : CU ⊆ (WU : Set U) := fun p hp ↦ hCW ⟨p, hp, rfl⟩
    obtain ⟨c', hc'⟩ := hCU_push WU hCU_WU
    rw [← hc', ← (F.restrictOpens U).relativeCohomologyEquivDual_openPullback ℚ WU ∅ k]
    have hpb_zero : (F.restrictOpens U).openPullbackRelative ℚ WU ∅ k α_U_rel = 0 := by
      let eW_fun : WU → W := fun p ↦ ⟨p.val.val, p.prop⟩
      have heW_cont : Continuous eW_fun :=
        Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
      let fMap : SimplexFamilyMap ((F.restrictOpens U).restrictOpens WU) (contSimplexFamily W) :=
        { toFun := eW_fun
          continuous := heW_cont
          map_mem := fun _ ↦ trivial }
      have hmaps : Set.MapsTo fMap.toFun (Subtype.val ⁻¹' (∅ : Set U)) (∅ : Set W) :=
        fun _ h ↦ h
      have hW_class :
          (fMap.pullbackRelativeHom ℚ hmaps).cohom k
            ((relativeCohomologyEmptyEquiv (contSimplexFamily W) ℚ k).symm
              ((contCohomEquivRationalSingular W k).symm
                (singularCohomologyPullback
                  (TopCat.ofHom ⟨(Subtype.val : W → M), continuous_subtypeVal⟩) k α))) =
          (F.restrictOpens U).openPullbackRelative ℚ WU ∅ k α_U_rel := by
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ α_F
        have hα_eq : α = contCohomEquivRationalSingular M k (Submodule.Quotient.mk z) := by
          rw [hz]; exact ((contCohomEquivRationalSingular M k).apply_symm_apply α).symm
        have hpb_W :
            (contCohomEquivRationalSingular W k).symm
              (singularCohomologyPullback
                (TopCat.ofHom ⟨(Subtype.val : W → M), continuous_subtypeVal⟩) k α) =
            ((SimplexFamilyMap.ofContinuous (Subtype.val : W → M)
                continuous_subtypeVal).pullbackCochainHom ℚ).cohom k (Submodule.Quotient.mk z) := by
          apply (contCohomEquivRationalSingular W k).injective
          rw [LinearEquiv.apply_symm_apply, hα_eq]
          change singularCohomologyPullback
              (TopCat.ofHom ⟨(Subtype.val : W → M), continuous_subtypeVal⟩) k
              (singularCohomologyEquivRational (TopCat.of M) k
                ((singularCohomologyGroupEquivFamily M k).symm (Submodule.Quotient.mk z))) =
            singularCohomologyEquivRational (TopCat.of W) k
              ((singularCohomologyGroupEquivFamily W k).symm
                (((SimplexFamilyMap.ofContinuous (Subtype.val : W → M)
                  continuous_subtypeVal).pullbackCochainHom ℚ).cohom k (Submodule.Quotient.mk z)))
          rw [← singularCohomologyEquivRational_pullback]
          congr 1
        rw [hpb_W]
        dsimp only [α_U_rel, α_U]
        rw [← hz]
        rfl
      rw [← hW_class, hα_W_zero r B hWU hcc, LinearEquiv.map_zero, LinearEquiv.map_zero,
        LinearMap.map_zero]
    rw [hpb_zero, LinearEquiv.map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  -- Step 5: Exactness of `relativePairSES` + Zariski-closed relative vanishing ⇒ `α = 0`!
  obtain ⟨β_rel, hβ_rel⟩ := (S.exact_i_p k α_F).mp hSp_zero
  have hsub : Subsingleton (F.RelativeCohomology ℚ (U : Set M) k) := by
    rw [hU]
    exact zariskiClosed_relativeCohomology_subsingleton (d := d) (c := c) (toSpecC := toSpecC)
      Y hY_closed hY_codim hkc
  have hβ0 : β_rel = 0 := @Subsingleton.elim _ hsub β_rel 0
  have hαF0 : α_F = 0 := by rw [← hβ_rel, hβ0, LinearMap.map_zero]
  exact (contCohomEquivRationalSingular M k).symm.injective
    (hαF0.trans (LinearEquiv.map_zero _).symm)

/-- Corollary: every class in `CInfDeRhamCohomology d (ComplexPoints toSpecC) (2 * d - k)` lifts
to a compactly supported de Rham class on the complement `U = X(ℂ) \ Y(ℂ)` of any codimension-`≥ c`
Zariski-closed subset `Y ⊆ X` whenever `k ≤ 2 * d` and `k < 2 * c`! -/
theorem exists_compactDeRhamClass_of_cinfDeRham_compl_zariskiClosed
    {X : Scheme.{u}} {d c k : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (Y : Set X) (hY_closed : IsClosed Y)
    (hY_codim : ∀ y ∈ Y, (c : ℕ∞) ≤ Order.coheight y)
    (U : Opens (ComplexPoints toSpecC))
    (hU : (U : Set (ComplexPoints toSpecC)) = {x | x.toSchemePoint ∉ Y})
    (hk : k ≤ 2 * d) (hkc : k < 2 * c)
    (β : CInfDeRhamCohomology d (ComplexPoints toSpecC) (2 * d - k)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∃ γ : CompactCInfDeRhamCohomology (Fin d → ℂ) U (2 * d - k),
      compactCInfDeRhamEquivOfCompact (Fin d → ℂ) (ComplexPoints toSpecC) (2 * d - k)
        (compactCInfExtendByZero (Fin d → ℂ) U (2 * d - k) γ) =
      cinfDeRhamEquivReal d (ComplexPoints toSpecC) (2 * d - k) β := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let target : CompactCInfDeRhamCohomology (Fin d → ℂ) (ComplexPoints toSpecC) (2 * d - k) :=
    (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) (ComplexPoints toSpecC) (2 * d - k)).symm
      (cinfDeRhamEquivReal d (ComplexPoints toSpecC) (2 * d - k) β)
  obtain ⟨γ, hγ⟩ := compactExtendByZero_deRham_surjective_compl_zariskiClosed
    (d := d) (c := c) (toSpecC := toSpecC) Y hY_closed hY_codim U hU hk hkc target
  exact ⟨γ, by rw [hγ, LinearEquiv.apply_symm_apply]⟩

end CompactCoverAndZariskiComplementSurjectivity

end HodgeConjecture.Cohomology
