/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ProjectiveComplexManifold
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Sub-phase 3B: Global Smooth Differential Forms, `d = ∂ + ∂̄`, & Closed Fubini–Study `(1, 1)`-Form

This module implements **Sub-phase 3B** of the Zero-Interface-Trap Roadmap (Item 3 — Canonical
Hodge Decomposition):

1. **Global Smooth Complex-Valued Differential `k`-Forms (`SmoothDifferentialForm N M k`)**:
   - Defined on any complex manifold `M` (`IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M`) as an atlas-coherent
     family of `ContDiffOn ℝ ω` maps into `ContinuousAlternatingMap ℝ (Fin N → ℂ) ℂ (Fin k)`
     supported on `e.target` and satisfying exact Jacobian pullback compatibility on all chart
     overlaps.
   - Equipped with `ℂ`-vector space structure (`AddCommGroup`, `Module ℂ`).
2. **Global Exterior Derivative `globalExtDeriv` & `d² = 0`**:
   - Built directly from Mathlib's `extDeriv`, proving chart-overlap invariance via Mathlib's
     `extDeriv_pullback` and global nilpotency **`globalExtDeriv_sq`** (`d (d α) = 0`) via
     Mathlib's `extDeriv_extDeriv_apply`.
3. **Complex Structure `J`, `(1, 0) ⊕ (0, 1)` Splitting & `(1, 1)`-Forms**:
   - Constructs pointwise and global `(1, 0)` / `(0, 1)` projections on 1-forms preserved by ALL
     holomorphic chart transitions (since holomorphic Jacobians commute with `i • ·`), proving
     `isCompl_oneZeroForms_zeroOneForms`, `globalExtDeriv_zero_eq_del_add_dbar`
     (`d f = ∂ f + ∂̄ f`), and `globalDbar0_eq_zero_of_holomorphic` (Cauchy–Riemann equations).
   - Defines `OneOneForms N M : Submodule ℂ (SmoothDifferentialForm N M 2)`.
4. **Global Closed Fubini–Study Kähler `(1, 1)`-Form on `ℙ^N_ℂ(ℂ)` (`fubiniStudyGlobalForm N`)**:
   - Constructs the global-on-chart smooth Kähler potential 1-form
     `fubiniStudyPotentialOneForm z v = (i / 4) * (⟨v, z⟩ - ⟨z, v⟩) / (1 + ⟨z, z⟩)`,
     defines `fubiniStudyAltForm := extDeriv fubiniStudyPotentialOneForm`, proves
     `fubiniStudyAltForm_apply : fubiniStudyAltForm z ![u, v] = fubiniStudyKahlerForm z u v`,
     proves exact holomorphic transition pullback invariance
     (`fubiniStudyAltForm_pullback_transition`) from Phase 16's `fubiniStudyHomogForm_smul` +
     `fubiniStudyHomogForm_add_radial`, and assembles **`fubiniStudyGlobalForm N`** with proved
     **`globalExtDeriv_fubiniStudyGlobalForm` (`d ω_FS = 0`)**, `(1, 1)`-bidegree, and strict
     Kähler positivity!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Cohomology

open HodgeConjecture.Cycles CategoryTheory AlgebraicGeometry Topology Set Filter Function
open ContinuousAlternatingMap
open scoped Manifold ContDiff

universe u

-- === SECTION 1: Real Smoothness and ℂ-Linear Derivative of Holomorphic Transition Maps ===

/-- Any holomorphic chart transition on an `IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M` is `ContDiffOn ℂ ω`
on its open source. -/
lemma chartTransition_contDiffOn_complex {M : Type*} {N : ℕ}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M (Fin N → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin N → ℂ) M) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M) :
    ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
  have hmem := (HasGroupoid.compatible (G := contDiffGroupoid ω (𝓘(ℂ, Fin N → ℂ))) he₁ he₂).1
  simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
    Set.inter_univ, Function.id_comp, Function.comp_id] using hmem

/-- Any holomorphic chart transition on a complex manifold is `ContDiffOn ℝ ω` on its source. -/
lemma chartTransition_contDiffOn_real {M : Type*} {N : ℕ}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M (Fin N → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin N → ℂ) M) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M) :
    ContDiffOn ℝ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source :=
  (chartTransition_contDiffOn_complex he₁ he₂).restrict_scalars ℝ

/-- The real Fréchet derivative of a holomorphic chart transition commutes with `Complex.I • ·`
(Cauchy–Riemann `ℂ`-linearity of holomorphic Jacobians). -/
lemma chartTransition_fderiv_real_I_smul {M : Type*} {N : ℕ}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M (Fin N → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin N → ℂ) M) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M)
    {w : Fin N → ℂ} (hw : w ∈ (e₁.symm.trans e₂).source) (v : Fin N → ℂ) :
    fderiv ℝ (e₁.symm.trans e₂) w (Complex.I • v) =
      Complex.I • fderiv ℝ (e₁.symm.trans e₂) w v := by
  have hdiffC : DifferentiableAt ℂ (e₁.symm.trans e₂) w :=
    ((chartTransition_contDiffOn_complex he₁ he₂).contDiffAt
      ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
  have hhasR : HasFDerivAt (e₁.symm.trans e₂)
      ((fderiv ℂ (e₁.symm.trans e₂) w).restrictScalars ℝ) w :=
    hdiffC.hasFDerivAt.restrictScalars ℝ
  rw [hhasR.fderiv]
  exact (fderiv ℂ (e₁.symm.trans e₂) w).map_smul Complex.I v

-- === SECTION 2: Global Smooth Differential k-Forms on Complex Manifolds ===

/-- **Global Smooth Complex-Valued Differential `k`-Form** on a complex manifold
`M` (`IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M`), given by a `ContDiffOn ℝ ω` alternating `k`-form on
each chart target (extended by `0` outside `e.target`) satisfying exact Jacobian pullback
coherence across all chart overlaps. -/
@[ext]
structure SmoothDifferentialForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) where
  /-- Local coordinate representation of the `k`-form on chart `e`. -/
  inChart :
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) → e ∈ atlas (Fin N → ℂ) M →
      (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ
  /-- Canonical zero extension outside `e.target` (making chart equality extensional). -/
  zero_outside : ∀ e he w, w ∉ e.target → inChart e he w = 0
  /-- Real-analytic (`C^ω`) smoothness of every chart representation on `e.target`. -/
  contDiffOn : ∀ e he, ContDiffOn ℝ ω (inChart e he) e.target
  /-- Exact Jacobian pullback coherence on every chart overlap `(e₁.symm ≫ₕ e₂).source`. -/
  pullback_compat :
    ∀ e₁ he₁ e₂ he₂ w, w ∈ (e₁.symm.trans e₂).source →
      (inChart e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
          (fderiv ℝ (e₁.symm.trans e₂) w) =
        inChart e₁ he₁ w

namespace SmoothDifferentialForm

variable {N : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]

/-- Zero global differential `k`-form. -/
instance instZero (k : ℕ) : Zero (SmoothDifferentialForm N M k) where
  zero :=
    { inChart := fun _ _ _ ↦ 0
      zero_outside := fun _ _ _ _ ↦ rfl
      contDiffOn := fun _ _ ↦ contDiffOn_const
      pullback_compat := fun _ _ _ _ _ _ ↦ by
        ext v
        simp }

/-- Sum of two global differential `k`-forms. -/
instance instAdd (k : ℕ) : Add (SmoothDifferentialForm N M k) where
  add α β :=
    { inChart := fun e he w ↦ α.inChart e he w + β.inChart e he w
      zero_outside := fun e he w hw ↦ by
        rw [α.zero_outside e he w hw, β.zero_outside e he w hw, add_zero]
      contDiffOn := fun e he ↦ (α.contDiffOn e he).add (β.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        have hα := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        have hβ := congrArg (fun f ↦ f v) (β.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply] at hα hβ ⊢
        rw [hα, hβ] }

/-- Negation of a global differential `k`-form. -/
instance instNeg (k : ℕ) : Neg (SmoothDifferentialForm N M k) where
  neg α :=
    { inChart := fun e he w ↦ -α.inChart e he w
      zero_outside := fun e he w hw ↦ by
        rw [α.zero_outside e he w hw, neg_zero]
      contDiffOn := fun e he ↦ (α.contDiffOn e he).neg
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        have hα := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.neg_apply] at hα ⊢
        rw [hα] }

/-- Difference of two global differential `k`-forms. -/
instance instSub (k : ℕ) : Sub (SmoothDifferentialForm N M k) where
  sub α β :=
    { inChart := fun e he w ↦ α.inChart e he w - β.inChart e he w
      zero_outside := fun e he w hw ↦ by
        rw [α.zero_outside e he w hw, β.zero_outside e he w hw, sub_zero]
      contDiffOn := fun e he ↦ (α.contDiffOn e he).sub (β.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        have hα := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        have hβ := congrArg (fun f ↦ f v) (β.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply] at hα hβ ⊢
        rw [hα, hβ] }

/-- Complex scalar multiplication on global differential `k`-forms. -/
instance instSMulComplex (k : ℕ) : SMul ℂ (SmoothDifferentialForm N M k) where
  smul c α :=
    { inChart := fun e he w ↦ c • α.inChart e he w
      zero_outside := fun e he w hw ↦ by
        rw [α.zero_outside e he w hw, smul_zero]
      contDiffOn := fun e he ↦
        (c • ContinuousLinearMap.id ℝ ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)).contDiff.comp_contDiffOn
          (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        have hα := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply] at hα ⊢
        rw [hα] }

/-- `AddCommGroup` structure on `SmoothDifferentialForm N M k`. -/
instance instAddCommGroup (k : ℕ) : AddCommGroup (SmoothDifferentialForm N M k) where
  add_assoc α β γ := by ext e he w v; exact add_assoc (α.inChart e he w v) _ _
  zero_add α := by ext e he w v; exact zero_add (α.inChart e he w v)
  add_zero α := by ext e he w v; exact add_zero (α.inChart e he w v)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel α := by ext e he w v; exact neg_add_cancel (α.inChart e he w v)
  add_comm α β := by ext e he w v; exact add_comm (α.inChart e he w v) (β.inChart e he w v)
  sub_eq_add_neg α β := by
    ext e he w v; exact sub_eq_add_neg (α.inChart e he w v) (β.inChart e he w v)

/-- `ℂ`-module structure on `SmoothDifferentialForm N M k`. -/
instance instModuleComplex (k : ℕ) : Module ℂ (SmoothDifferentialForm N M k) where
  one_smul α := by ext e he w v; exact one_smul ℂ (α.inChart e he w v)
  mul_smul a b α := by ext e he w v; exact mul_smul a b (α.inChart e he w v)
  smul_zero c := by ext e he w v; exact smul_zero c
  smul_add c α β := by ext e he w v; exact smul_add c (α.inChart e he w v) (β.inChart e he w v)
  add_smul a b α := by ext e he w v; exact add_smul a b (α.inChart e he w v)
  zero_smul α := by ext e he w v; exact zero_smul ℂ (α.inChart e he w v)

@[simp]
lemma inChart_zero (k : ℕ) (e : OpenPartialHomeomorph M (Fin N → ℂ))
    (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (0 : SmoothDifferentialForm N M k).inChart e he w = 0 :=
  rfl

@[simp]
lemma inChart_add {k : ℕ} (α β : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (α + β).inChart e he w = α.inChart e he w + β.inChart e he w :=
  rfl

@[simp]
lemma inChart_smul {k : ℕ} (c : ℂ) (α : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (c • α).inChart e he w = c • α.inChart e he w :=
  rfl

end SmoothDifferentialForm

-- === SECTION 3: Global Exterior Derivative d (extDeriv_pullback) and d² = 0 (extDeriv_extDeriv) ===

/-- Helper: `extDeriv` is `ℂ`-linear in scalar multiplication on the codomain `ℂ` (for any
differentiable form over `ℝ`). -/
lemma extDeriv_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : ℂ) {η : E → E [⋀^Fin k]→L[ℝ] ℂ} {x : E} (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ c • η y) x = c • extDeriv η x := by
  ext v
  have hdiff : DifferentiableAt ℝ (fun y ↦ c • η y) x := hη.const_smul c
  rw [extDeriv_apply hdiff, ContinuousAlternatingMap.smul_apply,
    extDeriv_apply hη, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ (c • η y) (i.removeNth v)) = fun y ↦ c • (η y (i.removeNth v)) := rfl
  rw [hcomp]
  have hdi : DifferentiableAt ℝ (fun y ↦ η y (i.removeNth v)) x :=
    (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).differentiableAt.comp x hη
  have hsm : fderiv ℝ (fun y ↦ c • η y (i.removeNth v)) x =
      c • fderiv ℝ (fun y ↦ η y (i.removeNth v)) x :=
    (hdi.hasFDerivAt.const_smul c).fderiv
  rw [hsm, _root_.smul_apply]
  simp only [zsmul_eq_mul, smul_eq_mul]
  ring

/-- Helper: on an open set `s`, `extDeriv η` is `ContDiffOn ℝ ω` when `η` is `ContDiffOn ℝ ω`. -/
lemma contDiffOn_extDeriv_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {η : E → E [⋀^Fin k]→L[ℝ] ℂ} {s : Set E} (hs : IsOpen s)
    (hη : ContDiffOn ℝ ω η s) :
    ContDiffOn ℝ ω (extDeriv η) s := by
  have hfderiv : ContDiffOn ℝ ω (fderivWithin ℝ η s) s :=
    hη.fderivWithin hs.uniqueDiffOn (by simp)
  have hclm : ContDiffOn ℝ ω (fun x ↦ alternatizeUncurryFinCLM ℝ E ℂ (fderivWithin ℝ η s x)) s :=
    (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn hfderiv
  refine hclm.congr fun x hx ↦ ?_
  change extDeriv η x = alternatizeUncurryFin (fderivWithin ℝ η s x)
  rw [extDeriv, fderivWithin_of_isOpen hs hx]

open Classical in
/-- **Global Exterior Derivative `d : Ω^k(M) →ₗ[ℂ] Ω^{k+1}(M)`** on any complex manifold `M`,
constructed directly from Mathlib's `extDeriv` and proved chart-overlap coherent via Mathlib's
`extDeriv_pullback`! -/
def globalExtDeriv (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℂ] SmoothDifferentialForm N M (k + 1) where
  toFun α :=
    { inChart := fun e he w ↦ if w ∈ e.target then extDeriv (α.inChart e he) w else 0
      zero_outside := fun e he w hw ↦ by simp [hw]
      contDiffOn := fun e he ↦
        (contDiffOn_extDeriv_of_open e.open_target (α.contDiffOn e he)).congr fun w hw ↦ by
          simp [hw]
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        let φ : (Fin N → ℂ) → (Fin N → ℂ) := e₁.symm.trans e₂
        have hw1 : w ∈ e₁.target := hw.1
        have hφ_target : φ w ∈ e₂.target :=
          e₂.map_source (show e₁.symm w ∈ e₂.source from hw.2)
        have hφ_target' : (e₁.symm.trans e₂) w ∈ e₂.target := hφ_target
        simp only [hw1, hφ_target', ↓reduceIte]
        have hopen : IsOpen (e₁.symm.trans e₂).source := (e₁.symm.trans e₂).open_source
        have hev : α.inChart e₁ he₁ =ᶠ[𝓝 w]
            fun x ↦ (α.inChart e₂ he₂ (φ x)).compContinuousLinearMap (fderiv ℝ φ x) := by
          filter_upwards [hopen.mem_nhds hw] with x hx
          exact (α.pullback_compat e₁ he₁ e₂ he₂ x hx).symm
        have hη₂ : DifferentiableAt ℝ (α.inChart e₂ he₂) (φ w) :=
          ((α.contDiffOn e₂ he₂).contDiffAt
            (e₂.open_target.mem_nhds hφ_target)).differentiableAt (by simp)
        have hφ_cd : ContDiffAt ℝ ω φ w :=
          (chartTransition_contDiffOn_real he₁ he₂).contDiffAt (hopen.mem_nhds hw)
        exact (hev.extDeriv_eq.trans (extDeriv_pullback hη₂ hφ_cd (by simp))).symm }
  map_add' α β := by
    ext e he w v
    change (if w ∈ e.target then
        extDeriv (fun y ↦ α.inChart e he y + β.inChart e he y) w else 0) v =
      ((if w ∈ e.target then extDeriv (α.inChart e he) w else 0) +
       (if w ∈ e.target then extDeriv (β.inChart e he) w else 0)) v
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
        ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      rw [extDeriv_fun_add hα hβ]
    · simp [hw]
  map_smul' c α := by
    ext e he w v
    simp only [RingHom.id_apply]
    change (if w ∈ e.target then extDeriv (fun y ↦ c • α.inChart e he y) w else 0) v =
      (c • (if w ∈ e.target then extDeriv (α.inChart e he) w else 0)) v
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      rw [extDeriv_smul_complex c hα]
    · simp [hw]

lemma globalExtDeriv_inChart_of_mem {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {k : ℕ} (α : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    {w : Fin N → ℂ} (hw : w ∈ e.target) :
    (globalExtDeriv N M k α).inChart e he w = extDeriv (α.inChart e he) w := by
  classical
  change (if w ∈ e.target then extDeriv (α.inChart e he) w else 0) = extDeriv (α.inChart e he) w
  simp [hw]

/-- **Global Nilpotency of Exterior Derivative (`d² = 0` on Any Complex Manifold `M`)**:
For every `α : SmoothDifferentialForm N M k`,
`globalExtDeriv N M (k + 1) (globalExtDeriv N M k α) = 0`,
derived directly from Mathlib's `extDeriv_extDeriv_apply`! -/
theorem globalExtDeriv_sq {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {k : ℕ} (α : SmoothDifferentialForm N M k) :
    globalExtDeriv N M (k + 1) (globalExtDeriv N M k α) = 0 := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [globalExtDeriv_inChart_of_mem _ e he hw]
    have hev : (globalExtDeriv N M k α).inChart e he =ᶠ[𝓝 w] extDeriv (α.inChart e he) := by
      filter_upwards [e.open_target.mem_nhds hw] with x hx
      exact globalExtDeriv_inChart_of_mem α e he hx
    rw [hev.extDeriv_eq,
      extDeriv_extDeriv_apply ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw))
        (by simp)]
    simp
  · rw [(globalExtDeriv N M (k + 1) (globalExtDeriv N M k α)).zero_outside e he w hw]
    simp

-- === SECTION 4: Complex Structure J, (1,0) ⊕ (0,1) Decomposition, d = ∂ + ∂̄, and (1,1)-Forms ===

/-- Pointwise multiplication by `Complex.I` as a continuous `ℝ`-linear map on `Fin N → ℂ`. -/
def complexStructCLM (N : ℕ) : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin N → ℂ)).restrictScalars ℝ

@[simp]
lemma complexStructCLM_apply (N : ℕ) (v : Fin N → ℂ) :
    complexStructCLM N v = Complex.I • v :=
  rfl

/-- Pointwise `(1, 0)`-projection on complex-valued 1-forms on `Fin N → ℂ`:
`π_{1,0}(η)(v) = ½ (η(v) - i · η(i · v))`. -/
def pointwiseProj10 (N : ℕ) :
    ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
  ((1 / 2 : ℂ) • ContinuousLinearMap.id ℝ ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) -
    ((Complex.I / 2 : ℂ) • ContinuousAlternatingMap.compContinuousLinearMapCLM (complexStructCLM N))

/-- Pointwise `(0, 1)`-projection on complex-valued 1-forms on `Fin N → ℂ`:
`π_{0,1}(η)(v) = ½ (η(v) + i · η(i · v))`. -/
def pointwiseProj01 (N : ℕ) :
    ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
  ((1 / 2 : ℂ) • ContinuousLinearMap.id ℝ ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) +
    ((Complex.I / 2 : ℂ) • ContinuousAlternatingMap.compContinuousLinearMapCLM (complexStructCLM N))

lemma pointwiseProj10_apply {N : ℕ} (η : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → Fin N → ℂ) :
    pointwiseProj10 N η v = (1 / 2 : ℂ) * η v - (Complex.I / 2 : ℂ) * η (fun j ↦ Complex.I • v j) :=
  rfl

lemma pointwiseProj01_apply {N : ℕ} (η : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → Fin N → ℂ) :
    pointwiseProj01 N η v = (1 / 2 : ℂ) * η v + (Complex.I / 2 : ℂ) * η (fun j ↦ Complex.I • v j) :=
  rfl

lemma pointwiseProj10_I_smul {N : ℕ} (η : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → Fin N → ℂ) :
    pointwiseProj10 N η (fun j ↦ Complex.I • v j) = Complex.I * pointwiseProj10 N η v := by
  rw [pointwiseProj10_apply, pointwiseProj10_apply]
  have hneg : (fun j : Fin 1 ↦ Complex.I • (Complex.I • v j)) = fun j ↦ (-1 : ℝ) • v j := by
    ext j k
    change Complex.I * (Complex.I * v j k) = (-1 : ℝ) • v j k
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, one_smul]
  rw [hneg, map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, neg_smul, one_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * η (fun j ↦ Complex.I • v j) * hI2

lemma pointwiseProj01_I_smul {N : ℕ} (η : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → Fin N → ℂ) :
    pointwiseProj01 N η (fun j ↦ Complex.I • v j) = -Complex.I * pointwiseProj01 N η v := by
  rw [pointwiseProj01_apply, pointwiseProj01_apply]
  have hneg : (fun j : Fin 1 ↦ Complex.I • (Complex.I • v j)) = fun j ↦ (-1 : ℝ) • v j := by
    ext j k
    change Complex.I * (Complex.I * v j k) = (-1 : ℝ) • v j k
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, one_smul]
  rw [hneg, map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, neg_smul, one_smul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * η (fun j ↦ Complex.I • v j) * hI2

lemma pointwiseProj10_add_proj01 {N : ℕ} (η : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    pointwiseProj10 N η + pointwiseProj01 N η = η := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, pointwiseProj10_apply, pointwiseProj01_apply]
  ring

/-- Global `(1, 0)`-projection `π_{1,0} : Ω¹(M) →ₗ[ℂ] Ω¹(M)`, well-defined globally because
holomorphic chart Jacobians commute with `Complex.I • ·`! -/
def globalProj10 (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    SmoothDifferentialForm N M 1 →ₗ[ℂ] SmoothDifferentialForm N M 1 where
  toFun α :=
    { inChart := fun e he w ↦ pointwiseProj10 N (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, _root_.map_zero]
      contDiffOn := fun e he ↦ (pointwiseProj10 N).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        simp only [compContinuousLinearMap_apply, pointwiseProj10_apply]
        have h1 := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        have h2 := congrArg (fun f ↦ f (fun j ↦ Complex.I • v j))
          (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply] at h1 h2
        have hcomm :
            (fun j ↦ Complex.I • (fderiv ℝ (e₁.symm.trans e₂) w ∘ v) j) =
              fderiv ℝ (e₁.symm.trans e₂) w ∘ fun j ↦ Complex.I • v j :=
          funext fun j ↦ (chartTransition_fderiv_real_I_smul he₁ he₂ hw (v j)).symm
        rw [hcomm, h1, h2] }
  map_add' _ _ := by
    ext e he w v
    simp only [SmoothDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply,
      pointwiseProj10_apply]
    ring
  map_smul' c _ := by
    ext e he w v
    simp only [RingHom.id_apply, SmoothDifferentialForm.inChart_smul,
      ContinuousAlternatingMap.smul_apply, pointwiseProj10_apply, smul_eq_mul]
    ring

/-- Global `(0, 1)`-projection `π_{0,1} : Ω¹(M) →ₗ[ℂ] Ω¹(M)`, well-defined globally because
holomorphic chart Jacobians commute with `Complex.I • ·`! -/
def globalProj01 (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    SmoothDifferentialForm N M 1 →ₗ[ℂ] SmoothDifferentialForm N M 1 where
  toFun α :=
    { inChart := fun e he w ↦ pointwiseProj01 N (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, _root_.map_zero]
      contDiffOn := fun e he ↦ (pointwiseProj01 N).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        simp only [compContinuousLinearMap_apply, pointwiseProj01_apply]
        have h1 := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        have h2 := congrArg (fun f ↦ f (fun j ↦ Complex.I • v j))
          (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [compContinuousLinearMap_apply] at h1 h2
        have hcomm :
            (fun j ↦ Complex.I • (fderiv ℝ (e₁.symm.trans e₂) w ∘ v) j) =
              fderiv ℝ (e₁.symm.trans e₂) w ∘ fun j ↦ Complex.I • v j :=
          funext fun j ↦ (chartTransition_fderiv_real_I_smul he₁ he₂ hw (v j)).symm
        rw [hcomm, h1, h2] }
  map_add' _ _ := by
    ext e he w v
    simp only [SmoothDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply,
      pointwiseProj01_apply]
    ring
  map_smul' c _ := by
    ext e he w v
    simp only [RingHom.id_apply, SmoothDifferentialForm.inChart_smul,
      ContinuousAlternatingMap.smul_apply, pointwiseProj01_apply, smul_eq_mul]
    ring

/-- The submodule `Ω^{1,0}(M) ≤ Ω¹(M)` of global `(1, 0)`-forms (`ℂ`-linear on tangent vectors). -/
def OneZeroForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    Submodule ℂ (SmoothDifferentialForm N M 1) where
  carrier := { α | ∀ e he w v, α.inChart e he w (fun j ↦ Complex.I • v j) =
    Complex.I * α.inChart e he w v }
  zero_mem' _ _ _ _ := by simp
  add_mem' hα hβ e he w v := by
    simp only [SmoothDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply,
      hα e he w v, hβ e he w v]
    ring
  smul_mem' c α hα e he w v := by
    simp only [SmoothDifferentialForm.inChart_smul, ContinuousAlternatingMap.smul_apply,
      hα e he w v, smul_eq_mul]
    ring

/-- The submodule `Ω^{0,1}(M) ≤ Ω¹(M)` of global `(0, 1)`-forms (`ℂ`-antilinear). -/
def ZeroOneForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    Submodule ℂ (SmoothDifferentialForm N M 1) where
  carrier := { α | ∀ e he w v, α.inChart e he w (fun j ↦ Complex.I • v j) =
    -Complex.I * α.inChart e he w v }
  zero_mem' _ _ _ _ := by simp
  add_mem' hα hβ e he w v := by
    simp only [SmoothDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply,
      hα e he w v, hβ e he w v]
    ring
  smul_mem' c α hα e he w v := by
    simp only [SmoothDifferentialForm.inChart_smul, ContinuousAlternatingMap.smul_apply,
      hα e he w v, smul_eq_mul]
    ring

/-- **Global Bidegree Splitting `Ω¹(M) = Ω^{1,0}(M) ⊕ Ω^{0,1}(M)`** on any complex manifold `M`. -/
theorem isCompl_oneZeroForms_zeroOneForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    IsCompl (OneZeroForms N M) (ZeroOneForms N M) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro α ⟨h10, h01⟩
    ext e he w v
    have h1 := h10 e he w v
    have h2 := h01 e he w v
    have hsum : (2 * Complex.I) * α.inChart e he w v = 0 := by
      linear_combination h2 - h1
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (mul_eq_zero.mp hsum).resolve_left h2I
  · rw [codisjoint_iff, eq_top_iff]
    intro α _
    rw [Submodule.mem_sup]
    refine ⟨globalProj10 N M α, ?_, globalProj01 N M α, ?_, ?_⟩
    · intro e he w v
      exact pointwiseProj10_I_smul (α.inChart e he w) v
    · intro e he w v
      exact pointwiseProj01_I_smul (α.inChart e he w) v
    · ext e he w v
      exact congrArg (fun f ↦ f v) (pointwiseProj10_add_proj01 (α.inChart e he w))

/-- Global Dolbeault `∂`-operator on 0-forms: `∂ = π_{1,0} ∘ d : Ω⁰(M) →ₗ[ℂ] Ω¹(M)`. -/
def globalDel0 (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    SmoothDifferentialForm N M 0 →ₗ[ℂ] SmoothDifferentialForm N M 1 :=
  (globalProj10 N M).comp (globalExtDeriv N M 0)

/-- Global Dolbeault `∂̄`-operator on 0-forms: `∂̄ = π_{0,1} ∘ d : Ω⁰(M) →ₗ[ℂ] Ω¹(M)`. -/
def globalDbar0 (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    SmoothDifferentialForm N M 0 →ₗ[ℂ] SmoothDifferentialForm N M 1 :=
  (globalProj01 N M).comp (globalExtDeriv N M 0)

/-- **Global `d = ∂ + ∂̄` Decomposition on Smooth 0-Forms** on any complex manifold `M`. -/
theorem globalExtDeriv_zero_eq_del_add_dbar {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (f : SmoothDifferentialForm N M 0) :
    globalExtDeriv N M 0 f = globalDel0 N M f + globalDbar0 N M f := by
  ext e he w v
  exact (congrArg (fun g ↦ g v)
    (pointwiseProj10_add_proj01 ((globalExtDeriv N M 0 f).inChart e he w))).symm

/-- **Cauchy–Riemann Annihilation**: if a global `0`-form `f` is locally complex-differentiable
(`DifferentiableAt ℂ`) in every chart, then `∂̄ f = 0` identically! -/
theorem globalDbar0_eq_zero_of_holomorphic {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (f : SmoothDifferentialForm N M 0)
    (hhol : ∀ e he w, w ∈ e.target →
      DifferentiableAt ℂ (fun x ↦ f.inChart e he x Fin.elim0) w) :
    globalDbar0 N M f = 0 := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · change pointwiseProj01 N ((globalExtDeriv N M 0 f).inChart e he w) v = 0
    rw [globalExtDeriv_inChart_of_mem f e he hw, pointwiseProj01_apply]
    have hfun : f.inChart e he = fun x ↦ constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0)
        (f.inChart e he x Fin.elim0) := by
      ext x u
      have hu : u = Fin.elim0 := Subsingleton.elim u Fin.elim0
      subst hu
      rfl
    rw [hfun, extDeriv_constOfIsEmpty]
    change (1 / 2 : ℂ) * fderiv ℝ (fun x ↦ f.inChart e he x Fin.elim0) w (v 0) +
      (Complex.I / 2 : ℂ) *
        fderiv ℝ (fun x ↦ f.inChart e he x Fin.elim0) w (Complex.I • v 0) = 0
    have hC := hhol e he w hw
    have hhasR : HasFDerivAt (fun x ↦ f.inChart e he x Fin.elim0)
        ((fderiv ℂ (fun x ↦ f.inChart e he x Fin.elim0) w).restrictScalars ℝ) w :=
      hC.hasFDerivAt.restrictScalars ℝ
    rw [hhasR.fderiv]
    change (1 / 2 : ℂ) * (fderiv ℂ _ w (v 0)) +
      (Complex.I / 2 : ℂ) * (fderiv ℂ _ w (Complex.I • v 0)) = 0
    rw [map_smul, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (1 / 2 : ℂ) *
      (fderiv ℂ (fun x ↦ f.inChart e he x Fin.elim0) w (v 0)) * hI2
  · change pointwiseProj01 N ((globalExtDeriv N M 0 f).inChart e he w) v = 0
    rw [(globalExtDeriv N M 0 f).zero_outside e he w hw, _root_.map_zero]
    rfl

/-- The submodule `Ω^{1,1}(M) ≤ Ω²(M)` of global `(1, 1)`-forms (`J`-invariant 2-forms:
`ω(i u, i v) = ω(u, v)` in every holomorphic chart). -/
def OneOneForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    Submodule ℂ (SmoothDifferentialForm N M 2) where
  carrier := { α | ∀ e he w (u v : Fin N → ℂ),
    α.inChart e he w ![Complex.I • u, Complex.I • v] = α.inChart e he w ![u, v] }
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hα hβ e he w u v := by
    simp only [SmoothDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply,
      hα e he w u v, hβ e he w u v]
  smul_mem' c α hα e he w u v := by
    simp only [SmoothDifferentialForm.inChart_smul, ContinuousAlternatingMap.smul_apply,
      hα e he w u v]

-- === SECTION 5: Global Closed Fubini–Study Kähler (1,1)-Form on ℙ^N_ℂ(ℂ) ===

/-- Constant coordinate 1-form `dz_k : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ` (`v ↦ v 0 k`). -/
def coordOneForm {N : ℕ} (k : Fin N) : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℂ) ℂ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ)

/-- Constant conjugate coordinate 1-form `d\bar{z}_k : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ`
(`v ↦ star (v 0 k)`). -/
def conjCoordOneForm {N : ℕ} (k : Fin N) : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℂ) ℂ (0 : Fin 1)
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ))

@[simp]
lemma coordOneForm_apply {N : ℕ} (k : Fin N) (v : Fin 1 → Fin N → ℂ) :
    coordOneForm k v = v 0 k :=
  rfl

@[simp]
lemma conjCoordOneForm_apply {N : ℕ} (k : Fin N) (v : Fin 1 → Fin N → ℂ) :
    conjCoordOneForm k v = star (v 0 k) :=
  rfl

/-- **Affine Kähler Potential 1-Form for Fubini–Study on `ℂ^N`**:
`η_FS(z)(v) = (i / 4) * (⟨v, z⟩ - ⟨z, v⟩) / (1 + ⟨z, z⟩)`.
Its exterior derivative `extDeriv η_FS` equals `fubiniStudyKahlerForm` identically! -/
def fubiniStudyPotentialOneForm {N : ℕ} (z : Fin N → ℂ) : (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ k : Fin N,
    (((Complex.I / 4 : ℂ) * z k / (1 + stdHermitianInner z z)) • conjCoordOneForm k -
     ((Complex.I / 4 : ℂ) * star (z k) / (1 + stdHermitianInner z z)) • coordOneForm k)

lemma fubiniStudyPotentialOneForm_apply {N : ℕ} (z : Fin N → ℂ) (v : Fin 1 → Fin N → ℂ) :
    fubiniStudyPotentialOneForm z v =
      (Complex.I / 4 : ℂ) *
        (stdHermitianInner (v 0) z - stdHermitianInner z (v 0)) /
        (1 + stdHermitianInner z z) := by
  dsimp [fubiniStudyPotentialOneForm, stdHermitianInner]
  rw [ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    conjCoordOneForm_apply, coordOneForm_apply, Complex.star_def, smul_eq_mul,
    Finset.sum_sub_distrib, mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

lemma one_add_stdHermitianInner_ne_zero {N : ℕ} (z : Fin N → ℂ) :
    1 + stdHermitianInner z z ≠ 0 := by
  intro h0
  have hre : (1 + stdHermitianInner z z).re = 0 := by rw [h0]; rfl
  rw [Complex.add_re, Complex.one_re, stdHermitianInner_self_re] at hre
  have hnn : 0 ≤ ∑ k : Fin N, Complex.normSq (z k) :=
    Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k)
  linarith

lemma contDiff_stdHermitianInner_self {N : ℕ} :
    ContDiff ℝ ω (fun z : Fin N → ℂ ↦ stdHermitianInner z z) := by
  dsimp [stdHermitianInner]
  refine ContDiff.sum fun k _ ↦ ?_
  have hproj : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ z k) :=
    contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) k
  have hconj : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ star (z k)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hproj
  exact hconj.mul hproj

/-- The affine Fubini–Study Kähler potential 1-form `η_FS` is real-analytic (`ContDiff ℝ ω`) on
all of `ℂ^N`! -/
theorem contDiff_fubiniStudyPotentialOneForm {N : ℕ} :
    ContDiff ℝ ω (fubiniStudyPotentialOneForm (N := N)) := by
  unfold fubiniStudyPotentialOneForm
  refine ContDiff.sum fun k _ ↦ ?_
  have hden : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ 1 + stdHermitianInner z z) :=
    contDiff_const.add contDiff_stdHermitianInner_self
  have hinv : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ (1 + stdHermitianInner z z)⁻¹) :=
    ((contDiffOn_inv (𝕜 := ℂ)).restrict_scalars ℝ).comp_contDiff hden
      one_add_stdHermitianInner_ne_zero
  have hproj : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ z k) :=
    contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) k
  have hconj : ContDiff ℝ ω (fun z : Fin N → ℂ ↦ star (z k)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hproj
  have h1 : ContDiff ℝ ω (fun z : Fin N → ℂ ↦
      (Complex.I / 4 : ℂ) * z k / (1 + stdHermitianInner z z)) := by
    simpa only [div_eq_mul_inv] using (contDiff_const.mul hproj).mul hinv
  have h2 : ContDiff ℝ ω (fun z : Fin N → ℂ ↦
      (Complex.I / 4 : ℂ) * star (z k) / (1 + stdHermitianInner z z)) := by
    simpa only [div_eq_mul_inv] using (contDiff_const.mul hconj).mul hinv
  let smulConj : ℂ →L[ℝ] ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ c • conjCoordOneForm k
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun r c ↦ by
          change ((r : ℝ) • c) • conjCoordOneForm k = r • (c • conjCoordOneForm k)
          rw [smul_assoc] }
  let smulCoord : ℂ →L[ℝ] ((Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ c • coordOneForm k
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun r c ↦ by
          change ((r : ℝ) • c) • coordOneForm k = r • (c • coordOneForm k)
          rw [smul_assoc] }
  exact (smulConj.contDiff.comp h1).sub (smulCoord.contDiff.comp h2)

/-- **Fubini–Study Affine 2-Form `ω_FS := extDeriv η_FS` on `ℂ^N`**:
Defined directly as the Mathlib exterior derivative of `fubiniStudyPotentialOneForm`, making
`ContDiff ℝ ω` and `extDeriv ω_FS = 0` immediate consequences of Mathlib's `extDeriv_extDeriv`! -/
def fubiniStudyAltForm {N : ℕ} (z : Fin N → ℂ) : (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  extDeriv fubiniStudyPotentialOneForm z

theorem contDiff_fubiniStudyAltForm {N : ℕ} :
    ContDiff ℝ ω (fubiniStudyAltForm (N := N)) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_extDeriv_of_open isOpen_univ
    contDiff_fubiniStudyPotentialOneForm.contDiffOn

/-- **Exact Closedness on Every Affine Chart (`d ω_FS = 0`)**: immediate from `d(d η_FS) = 0`! -/
theorem extDeriv_fubiniStudyAltForm {N : ℕ} :
    extDeriv (fubiniStudyAltForm (N := N)) = 0 :=
  extDeriv_extDeriv contDiff_fubiniStudyPotentialOneForm (by simp)

/-- Helper: exact Fréchet derivative of `z ↦ η_FS(z)(![v])` along tangent direction `u`. -/
lemma fderiv_fubiniStudyPotentialOneForm_apply {N : ℕ} (z u v : Fin N → ℂ) :
    fderiv ℝ (fun y : Fin N → ℂ ↦ fubiniStudyPotentialOneForm y ![v]) z u =
      (Complex.I / 4 : ℂ) *
        (((1 + stdHermitianInner z z) * (stdHermitianInner v u - stdHermitianInner u v) -
          (stdHermitianInner v z - stdHermitianInner z v) *
            (stdHermitianInner u z + stdHermitianInner z u)) /
          (1 + stdHermitianInner z z) ^ 2) := by
  have hfun : (fun y : Fin N → ℂ ↦ fubiniStudyPotentialOneForm y ![v]) =
      fun y ↦ (Complex.I / 4 : ℂ) *
        ((stdHermitianInner v y - stdHermitianInner y v) * (1 + stdHermitianInner y y)⁻¹) := by
    ext y
    rw [fubiniStudyPotentialOneForm_apply, Matrix.cons_val_zero, div_eq_mul_inv, mul_assoc]
  rw [hfun]
  let p_k : Fin N → ((Fin N → ℂ) →L[ℝ] ℂ) := fun k ↦
    (ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ
  let q_k : Fin N → ((Fin N → ℂ) →L[ℝ] ℂ) := fun k ↦
    Complex.conjCLE.toContinuousLinearMap.comp (p_k k)
  let L_vy : (Fin N → ℂ) →L[ℝ] ℂ := ∑ k : Fin N, star (v k) • p_k k
  let L_yv : (Fin N → ℂ) →L[ℝ] ℂ := ∑ k : Fin N, v k • q_k k
  have hL_vy : ∀ w, L_vy w = stdHermitianInner v w := by
    intro w
    dsimp [L_vy, p_k, stdHermitianInner]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  have hL_yv : ∀ w, L_yv w = stdHermitianInner w v := by
    intro w
    dsimp [L_yv, q_k, p_k, stdHermitianInner]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm (v k) (star (w k))
  have hnum : HasFDerivAt (fun y : Fin N → ℂ ↦ stdHermitianInner v y - stdHermitianInner y v)
      (L_vy - L_yv) z := by
    have hEq :
        (fun y ↦ stdHermitianInner v y - stdHermitianInner y v) = fun y ↦ (L_vy - L_yv) y := by
      ext y
      simp [hL_vy, hL_yv]
    rw [hEq]
    exact (L_vy - L_yv).hasFDerivAt
  let L_den : (Fin N → ℂ) →L[ℝ] ℂ := ∑ k : Fin N, (z k • q_k k + star (z k) • p_k k)
  have hL_den : ∀ w, L_den w = stdHermitianInner w z + stdHermitianInner z w := by
    intro w
    dsimp [L_den, q_k, p_k, stdHermitianInner]
    rw [_root_.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change z k * star (w k) + star (z k) * w k = star (w k) * z k + star (z k) * w k
    ring
  have hden : HasFDerivAt (fun y : Fin N → ℂ ↦ 1 + stdHermitianInner y y) L_den z := by
    have hsum : HasFDerivAt (fun y : Fin N → ℂ ↦ stdHermitianInner y y) L_den z := by
      have hterm : ∀ k : Fin N,
          HasFDerivAt (fun y : Fin N → ℂ ↦ star (y k) * y k)
            (z k • q_k k + star (z k) • p_k k) z := by
        intro k
        have h1 : HasFDerivAt (fun y : Fin N → ℂ ↦ star (y k)) (q_k k) z := (q_k k).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin N → ℂ ↦ y k) (p_k k) z := (p_k k).hasFDerivAt
        have hmul := h1.mul h2
        convert hmul using 1
        ext w
        change z k * star (w k) + star (z k) * w k = star (z k) * w k + z k * star (w k)
        ring
      exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have h1 := (hasFDerivAt_const (1 : ℂ) z).fun_add hsum
    simpa [zero_add] using h1
  have hinv_den : HasFDerivAt (fun y : Fin N → ℂ ↦ (1 + stdHermitianInner y y)⁻¹)
      (-((1 + stdHermitianInner z z) ^ 2)⁻¹ • L_den) z := by
    have hinvR : HasFDerivAt (fun c : ℂ ↦ c⁻¹)
        (((-((1 + stdHermitianInner z z) ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        (1 + stdHermitianInner z z) := by
      have h0 := (hasFDerivAt_inv (one_add_stdHermitianInner_ne_zero z)).restrictScalars ℝ
      convert h0 using 1
      ext c
      simp only [ContinuousLinearMap.coe_restrictScalars', _root_.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hcomp := hinvR.comp z hden
    have hL :
        ((-((1 + stdHermitianInner z z) ^ 2)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
            L_den =
          -((1 + stdHermitianInner z z) ^ 2)⁻¹ • L_den := by
      ext w
      simp
    rwa [hL] at hcomp
  have hprod := hnum.fun_mul hinv_den
  have hscaled := hprod.const_mul (Complex.I / 4 : ℂ)
  rw [hscaled.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul,
    hL_vy, hL_yv, hL_den]
  have hne : 1 + stdHermitianInner z z ≠ 0 := one_add_stdHermitianInner_ne_zero z
  field_simp [hne]
  ring

/-- **Exact Identification `extDeriv η_FS = ω_FS`**:
Evaluating `fubiniStudyAltForm = extDeriv fubiniStudyPotentialOneForm` on `![u, v]` recovers
`fubiniStudyKahlerForm z u v` identically! -/
theorem fubiniStudyAltForm_apply {N : ℕ} (z u v : Fin N → ℂ) :
    fubiniStudyAltForm z ![u, v] = fubiniStudyKahlerForm z u v := by
  dsimp only [fubiniStudyAltForm]
  rw [extDeriv_apply (contDiff_fubiniStudyPotentialOneForm.differentiable (by simp) z),
    Fin.sum_univ_two]
  have hrem0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    ext i
    fin_cases i
    rfl
  have hrem1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    ext i
    fin_cases i
    rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrem0, hrem1]
  rw [fderiv_fubiniStudyPotentialOneForm_apply z u v,
    fderiv_fubiniStudyPotentialOneForm_apply z v u]
  dsimp [fubiniStudyKahlerForm, fubiniStudyForm]
  ring

/-- **Exact Holomorphic Chart-Transition Pullback Invariance of the Fubini–Study Kähler Form**:
For EVERY pair of projective charts `i, j : Fin (N + 1)` and EVERY `w ∈ (e_i⁻¹ ≫ₕ e_j).source`,
pulling back `fubiniStudyAltForm` along the holomorphic transition `φ = e_i⁻¹ ≫ₕ e_j` recovers
`fubiniStudyAltForm w` identically! -/
theorem fubiniStudyAltForm_pullback_transition {N : ℕ} (i j : Fin (N + 1))
    {w : Fin N → ℂ}
    (hw : w ∈ ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).source) :
    (fubiniStudyAltForm
        (((projSpaceOpenChart.{u} N i).symm.trans
          (projSpaceOpenChart.{u} N j)) w)).compContinuousLinearMap
        (fderiv ℝ ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)) w) =
      fubiniStudyAltForm w := by
  let φ : (Fin N → ℂ) → (Fin N → ℂ) :=
    (projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)
  let Z : (Fin N → ℂ) → (Fin (N + 1) → ℂ) := fun x ↦ Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) x
  let dZ : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun u ↦ Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) u
      map_add' := fun u v ↦ by
        ext m
        refine Fin.succAboveCases i ?_ ?_ m
        · simp
        · intro r; simp
      map_smul' := fun c u ↦ by
        ext m
        refine Fin.succAboveCases i ?_ ?_ m
        · simp
        · intro r; simp }
  let L_j : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun u ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (0 : ℂ) u
      map_add' := fun u v ↦ by
        ext m
        refine Fin.succAboveCases j ?_ ?_ m
        · simp
        · intro r; simp
      map_smul' := fun c u ↦ by
        ext m
        refine Fin.succAboveCases j ?_ ?_ m
        · simp
        · intro r; simp }
  have hopen :
      IsOpen ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).source :=
    ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).open_source
  have hcw : Z w j ≠ 0 := (projSpaceOpenChart_transition_eq i j hw).1
  -- On the open overlap, `Fin.insertNth j 1 (φ x) = (Z x j)⁻¹ • Z x`!
  have hlift_eq : ∀ x ∈ ((projSpaceOpenChart.{u} N i).symm.trans
      (projSpaceOpenChart.{u} N j)).source,
      Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (φ x) = (Z x j)⁻¹ • Z x := by
    intro x hx
    have htr := projSpaceOpenChart_transition_eq i j hx
    ext m
    refine Fin.succAboveCases j ?_ ?_ m
    · rw [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ htr.1]
    · intro k
      dsimp only [φ]
      rw [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul, htr.2]
      ring
  have hZ_hasFDeriv : HasFDerivAt Z dZ w := by
    have hEq : Z = fun x ↦ Z 0 + dZ x := by
      ext x m
      refine Fin.succAboveCases i ?_ ?_ m <;> simp [Z, dZ]
    rw [hEq]
    simpa using (hasFDerivAt_const (Z 0) w).add dZ.hasFDerivAt
  have hc_hasFDeriv :
      HasFDerivAt (fun x ↦ Z x j) ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ) w := by
    have h1 := ((ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt (x := Z w)).comp w hZ_hasFDeriv
    exact h1
  have hφ_diffC : DifferentiableAt ℂ φ w :=
    ((projSpaceOpenChart_transition_contDiffOn.{u} i j).contDiffAt
      (hopen.mem_nhds hw)).differentiableAt (by simp)
  have hLHS_hasFDeriv : HasFDerivAt (fun x ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (φ x))
      (L_j.comp (fderiv ℂ φ w)) w := by
    have hEq : (fun x ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (φ x)) =
        fun x ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) 0 + L_j (φ x) := by
      ext x m
      refine Fin.succAboveCases j ?_ ?_ m <;> simp [L_j]
    rw [hEq]
    have hconst := hasFDerivAt_const (𝕜 := ℂ) (Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) 0) w
    have hlin := L_j.hasFDerivAt.comp w hφ_diffC.hasFDerivAt
    simpa [zero_add] using hconst.fun_add hlin
  have hRHS_hasFDeriv : HasFDerivAt (fun x ↦ (Z x j)⁻¹ • Z x)
      ((-(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ)).smulRight (Z w) +
        (Z w j)⁻¹ • dZ) w := by
    have hinv : HasFDerivAt (fun x ↦ (Z x j)⁻¹)
        (-(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ)) w := by
      have h1 := (hasFDerivAt_inv hcw).comp w hc_hasFDeriv
      have hL :
          (ContinuousLinearMap.toSpanSingleton ℂ (-(Z w j ^ 2)⁻¹)).comp
              ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ) =
            -(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ) := by
        ext u
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, inv_pow]
        ring
      rwa [hL] at h1
    have hsm := hinv.fun_smul hZ_hasFDeriv
    have hsmEq :
        (Z w j)⁻¹ • dZ +
            (-(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ)).smulRight (Z w) =
          (-(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ)).smulRight (Z w) +
            (Z w j)⁻¹ • dZ :=
      add_comm _ _
    rwa [hsmEq] at hsm
  have hev_lift : (fun x ↦ (Z x j)⁻¹ • Z x) =ᶠ[𝓝 w]
      fun x ↦ Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (φ x) := by
    filter_upwards [hopen.mem_nhds hw] with x hx
    exact (hlift_eq x hx).symm
  have hfderiv_eq : L_j.comp (fderiv ℂ φ w) =
      (-(Z w j)⁻¹ ^ 2 • ((ContinuousLinearMap.proj (R := ℂ) j).comp dZ)).smulRight (Z w) +
        (Z w j)⁻¹ • dZ :=
    (hLHS_hasFDeriv.congr_of_eventuallyEq hev_lift).unique hRHS_hasFDeriv
  have hfderivR_eq : fderiv ℝ φ w = (fderiv ℂ φ w).restrictScalars ℝ :=
    (hφ_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hg_inv : ∀ u v : Fin N → ℂ,
      fubiniStudyForm (φ w) (fderiv ℝ φ w u) (fderiv ℝ φ w v) = fubiniStudyForm w u v := by
    intro u v
    rw [← fubiniStudyForm_eq_homog j (φ w), ← fubiniStudyForm_eq_homog i w]
    have hpt : Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (φ w) = (Z w j)⁻¹ • Z w :=
      hlift_eq w hw
    have hdu : Fin.insertNth (α := fun _ ↦ ℂ) j (0 : ℂ) (fderiv ℝ φ w u) =
        (Z w j)⁻¹ • (Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) u) +
          (-(Z w j)⁻¹ * dZ u j) • ((Z w j)⁻¹ • Z w) := by
      have h1 := congrArg (fun m ↦ m u) hfderiv_eq
      change L_j (fderiv ℂ φ w u) = _ at h1
      rw [hfderivR_eq]
      change L_j (fderiv ℂ φ w u) = _
      rw [h1]
      ext m
      have hdZm : dZ u m = Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) u m := rfl
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdZm]
      ring
    have hdv : Fin.insertNth (α := fun _ ↦ ℂ) j (0 : ℂ) (fderiv ℝ φ w v) =
        (Z w j)⁻¹ • (Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) v) +
          (-(Z w j)⁻¹ * dZ v j) • ((Z w j)⁻¹ • Z w) := by
      have h1 := congrArg (fun m ↦ m v) hfderiv_eq
      change L_j (fderiv ℂ φ w v) = _ at h1
      rw [hfderivR_eq]
      change L_j (fderiv ℂ φ w v) = _
      rw [h1]
      ext m
      have hdZm : dZ v m = Fin.insertNth (α := fun _ ↦ ℂ) i (0 : ℂ) v m := rfl
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdZm]
      ring
    rw [hpt, hdu, hdv, fubiniStudyHomogForm_add_radial,
      fubiniStudyHomogForm_smul (inv_ne_zero hcw)]
  ext v
  have hv_eq : v = ![v 0, v 1] := by
    ext k
    fin_cases k <;> rfl
  rw [hv_eq]
  have hcomp_v : (fderiv ℝ φ w ∘ ![v 0, v 1]) = ![fderiv ℝ φ w (v 0), fderiv ℝ φ w (v 1)] := by
    ext k
    fin_cases k <;> rfl
  change (fubiniStudyAltForm (φ w)) (fderiv ℝ φ w ∘ ![v 0, v 1]) = fubiniStudyAltForm w ![v 0, v 1]
  rw [hcomp_v, fubiniStudyAltForm_apply, fubiniStudyAltForm_apply,
    fubiniStudyKahlerForm, fubiniStudyKahlerForm, hg_inv, hg_inv]

/-- **Sub-phase 3B Main Geometric Construction (`fubiniStudyGlobalForm N`)**:
The genuine **global smooth closed `(1, 1)` Fubini–Study Kähler form `ω_FS`** on the complex
analytic manifold `ℙ^N_ℂ(ℂ) = ComplexPoints (projSpaceToSpecC.{u} N)`! -/
def fubiniStudyGlobalForm (N : ℕ) :
    SmoothDifferentialForm N (ComplexPoints (projSpaceToSpecC.{u} N)) 2 where
  inChart _ _ z := fubiniStudyAltForm z
  zero_outside e he w hw := by
    rcases he with ⟨i, rfl⟩
    exact (hw (Set.mem_univ w)).elim
  contDiffOn _ _ := contDiff_fubiniStudyAltForm.contDiffOn
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    rcases he₁ with ⟨i, rfl⟩
    rcases he₂ with ⟨j, rfl⟩
    exact fubiniStudyAltForm_pullback_transition.{u} i j hw

/-- **Fubini–Study Global Closedness (`d ω_FS = 0`)**:
The global Fubini–Study Kähler form on `ℙ^N_ℂ(ℂ)` is closed (`globalExtDeriv N _ 2 ω_FS = 0`)! -/
theorem globalExtDeriv_fubiniStudyGlobalForm (N : ℕ) :
    globalExtDeriv N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (fubiniStudyGlobalForm.{u} N) = 0 := by
  ext e he w v
  rcases he with ⟨i, rfl⟩
  rw [globalExtDeriv_inChart_of_mem (fubiniStudyGlobalForm.{u} N) (projSpaceOpenChart.{u} N i)
    ⟨i, rfl⟩ (Set.mem_univ w)]
  change extDeriv (fubiniStudyAltForm (N := N)) w v = 0
  rw [extDeriv_fubiniStudyAltForm]
  rfl

/-- **Fubini–Study Global `(1, 1)`-Bidegree**:
`fubiniStudyGlobalForm N` belongs to `OneOneForms N (ComplexPoints (projSpaceToSpecC.{u} N))`. -/
theorem fubiniStudyGlobalForm_mem_oneOneForms (N : ℕ) :
    fubiniStudyGlobalForm.{u} N ∈ OneOneForms N (ComplexPoints (projSpaceToSpecC.{u} N)) := by
  intro e he w u v
  change fubiniStudyAltForm w ![Complex.I • u, Complex.I • v] = fubiniStudyAltForm w ![u, v]
  rw [fubiniStudyAltForm_apply, fubiniStudyAltForm_apply]
  exact (fubiniStudyKahlerForm_properties w u v).2.1

/-- **Fubini–Study Strict Global Kähler Positivity**:
In every chart `e` of `ℙ^N_ℂ(ℂ)`, at every point `w`, for every nonzero tangent vector `u ≠ 0`:
`0 < (ω_FS(w)(u, i • u)).re`! -/
theorem fubiniStudyGlobalForm_kahlerPos (N : ℕ)
    (e : OpenPartialHomeomorph (ComplexPoints (projSpaceToSpecC.{u} N)) (Fin N → ℂ))
    (he : e ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)))
    (w : Fin N → ℂ) {u : Fin N → ℂ} (hu : u ≠ 0) :
    0 < ((fubiniStudyGlobalForm.{u} N).inChart e he w ![u, Complex.I • u]).re := by
  change 0 < (fubiniStudyAltForm w ![u, Complex.I • u]).re
  rw [fubiniStudyAltForm_apply]
  exact (fubiniStudyKahlerForm_properties w u u).2.2 hu

end HodgeConjecture.Cohomology
