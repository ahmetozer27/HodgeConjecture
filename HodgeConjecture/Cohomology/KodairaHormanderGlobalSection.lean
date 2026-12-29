/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.TwistedBochnerKodairaNakano
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Phase 26B (Module 26B-2): Elliptic `∂̄`-Solver and Fixed `ε`-Weighted Hörmander Global Sections

Building on `TwistedBochnerKodairaNakano`, this module proves:
1. `L²` existence and elliptic regularity for the twisted `∂̄`-Laplacian
   (`exists_smooth_dbar_sol_of_pos_curv`),
2. The fixed smooth `ε`-weighted Hörmander global holomorphic section theorem
   (`exists_nonzero_holomorphic_section_twist`).
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles Topology Set Filter Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace SchwartzMap

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 3: L² Existence and Elliptic Regularity for the Twisted ∂̄-Laplacian ===

section TwistedDbarEllipticRegularity

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

/-- Pre-Hilbert wrapper around `LineBundleCInfForm E k` carrying the twisted geometric `L²_E`
inner product `⟪x, y⟫_ℂ = lbL2Inner g E k y.form x.form` (matching Mathlib's convention). -/
structure LbL2PreForm (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) where
  form : LineBundleCInfForm E k

namespace LbL2PreForm

variable {g : KahlerManifoldMetric d M} {E : HermHolLineBundle d M} {k : ℕ}

@[ext]
lemma ext {x y : LbL2PreForm g E k} (h : x.form = y.form) : x = y := by
  cases x; cases y; congr

instance : Zero (LbL2PreForm g E k) := ⟨⟨0⟩⟩
instance : Add (LbL2PreForm g E k) := ⟨fun x y ↦ ⟨x.form + y.form⟩⟩
instance : Neg (LbL2PreForm g E k) := ⟨fun x ↦ ⟨-x.form⟩⟩
instance : Sub (LbL2PreForm g E k) := ⟨fun x y ↦ ⟨x.form - y.form⟩⟩
instance : SMul ℂ (LbL2PreForm g E k) := ⟨fun c x ↦ ⟨c • x.form⟩⟩

@[simp] lemma form_zero : (0 : LbL2PreForm g E k).form = 0 := rfl
@[simp] lemma form_add (x y : LbL2PreForm g E k) : (x + y).form = x.form + y.form := rfl
@[simp] lemma form_neg (x : LbL2PreForm g E k) : (-x).form = -x.form := rfl
@[simp] lemma form_sub (x y : LbL2PreForm g E k) : (x - y).form = x.form - y.form := rfl
@[simp] lemma form_smul (c : ℂ) (x : LbL2PreForm g E k) : (c • x).form = c • x.form := rfl

instance : AddCommGroup (LbL2PreForm g E k) where
  add_assoc a b c := ext (add_assoc a.form b.form c.form)
  zero_add a := ext (zero_add a.form)
  add_zero a := ext (add_zero a.form)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.form)
  add_comm a b := ext (add_comm a.form b.form)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.form b.form)

instance : Module ℂ (LbL2PreForm g E k) where
  one_smul a := ext (one_smul ℂ a.form)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.form)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.form b.form)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.form)
  zero_smul a := ext (zero_smul ℂ a.form)

@[instance_reducible]
def innerCore [CompactSpace M] [T2Space M] : InnerProductSpace.Core ℂ (LbL2PreForm g E k) where
  inner x y := lbL2Inner g E k y.form x.form
  conj_inner_symm x y := by
    change star (lbL2Inner g E k x.form y.form) = lbL2Inner g E k y.form x.form
    exact lbL2Inner_conj_symm g E y.form x.form
  re_inner_nonneg x := lbL2Inner_self_nonneg g E x.form
  definite x hx := ext ((lbL2Inner_self_eq_zero_iff g E x.form).mp hx)
  add_left x y z := lbL2Inner_add_right g E z.form x.form y.form
  smul_left x y r := by
    change lbL2Inner g E k y.form (r • x.form) = star r * lbL2Inner g E k y.form x.form
    exact lbL2Inner_smul_right g E r y.form x.form

instance [CompactSpace M] [T2Space M] : NormedAddCommGroup (LbL2PreForm g E k) :=
  (innerCore (g := g) (E := E) (k := k)).toNormedAddCommGroup

instance [CompactSpace M] [T2Space M] : InnerProductSpace ℂ (LbL2PreForm g E k) :=
  InnerProductSpace.ofCore (innerCore (g := g) (E := E) (k := k)).toCore

lemma inner_def [CompactSpace M] [T2Space M] (x y : LbL2PreForm g E k) :
    ⟪x, y⟫_ℂ = lbL2Inner g E k y.form x.form := rfl

lemma norm_sq_eq [CompactSpace M] [T2Space M] (x : LbL2PreForm g E k) :
    ‖x‖ ^ 2 = (lbL2Inner g E k x.form x.form).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]; rfl

end LbL2PreForm

/-- Hilbert-space completion `L²(M, Λ^k ⊗ E)` of smooth `E`-valued `k`-forms. -/
abbrev LbL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :=
  UniformSpace.Completion (LbL2PreForm g E k)

/-- Canonical dense embedding of smooth `E`-valued `k`-forms into `LbL2 g E k`. -/
def lbSmoothToL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    LineBundleCInfForm E k →ₗ[ℂ] LbL2 g E k where
  toFun α := (⟨α⟩ : LbL2PreForm g E k)
  map_add' α β := UniformSpace.Completion.coe_add (⟨α⟩ : LbL2PreForm g E k) ⟨β⟩
  map_smul' c α := UniformSpace.Completion.coe_smul c (⟨α⟩ : LbL2PreForm g E k)

lemma lbSmoothToL2_denseRange [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    DenseRange (lbSmoothToL2 g E k) := by
  intro u
  have hmem := UniformSpace.Completion.denseRange_coe (α := LbL2PreForm g E k) u
  have hsub : Set.range ((↑) : LbL2PreForm g E k → LbL2 g E k) ⊆
      Set.range (lbSmoothToL2 g E k) := by
    rintro _ ⟨x, rfl⟩; exact ⟨x.form, rfl⟩
  exact closure_mono hsub hmem

lemma inner_lbSmoothToL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ)
    (α β : LineBundleCInfForm E k) :
    ⟪lbSmoothToL2 g E k α, lbSmoothToL2 g E k β⟫_ℂ = lbL2Inner g E k β α :=
  UniformSpace.Completion.inner_coe (⟨α⟩ : LbL2PreForm g E k) ⟨β⟩

lemma norm_lbSmoothToL2_sq [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ)
    (α : LineBundleCInfForm E k) :
    ‖lbSmoothToL2 g E k α‖ ^ 2 = (lbL2Inner g E k α α).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_lbSmoothToL2]; rfl

lemma lbSmoothToL2_injective [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ) :
    Function.Injective (lbSmoothToL2 g E k) := by
  intro α β h
  have h0 : lbSmoothToL2 g E k (α - β) = 0 := by rw [map_sub, h, sub_self]
  have hn : ‖lbSmoothToL2 g E k (α - β)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_lbSmoothToL2_sq] at hn
  by_contra hne
  exact (lbL2Inner_self_pos g E (sub_ne_zero.mpr hne)).ne' hn

/-- Exact quadratic-form formula for the twisted `∂̄`-Laplacian on `(k + 1)`-forms. -/
lemma lbL2Inner_laplacianDbar_eq_dbar_add_dbarStar [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ)
    (α β : LineBundleCInfForm E (k + 1)) :
    lbL2Inner g E (k + 1) (lbLaplacianDbar g E (k + 1) α) β =
      lbL2Inner g E (k + 2) (lbDbar E (k + 1) α) (lbDbar E (k + 1) β) +
      lbL2Inner g E k (lbDbarStar g E k α) (lbDbarStar g E k β) := by
  have h1 : lbL2Inner g E (k + 1) (lbDbarStar g E (k + 1) (lbDbar E (k + 1) α)) β =
      lbL2Inner g E (k + 2) (lbDbar E (k + 1) α) (lbDbar E (k + 1) β) := by
    rw [← lbL2Inner_conj_symm, ← lbL2Inner_dbar_left, lbL2Inner_conj_symm]
  have h2 : lbL2Inner g E (k + 1) (lbDbar E k (lbDbarStar g E k α)) β =
      lbL2Inner g E k (lbDbarStar g E k α) (lbDbarStar g E k β) :=
    lbL2Inner_dbar_left g E _ _
  dsimp only [lbLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
  rw [lbL2Inner_add_left, h1, h2, add_comm]

/-- Self-adjointness of `lbLaplacianDbar` with respect to `lbL2Inner`. -/
lemma lbL2Inner_laplacianDbar_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (k : ℕ)
    (α β : LineBundleCInfForm E k) :
    lbL2Inner g E k (lbLaplacianDbar g E k α) β =
      lbL2Inner g E k α (lbLaplacianDbar g E k β) := by
  cases k with
  | zero =>
    dsimp only [lbLaplacianDbar, LinearMap.comp_apply]
    rw [← lbL2Inner_conj_symm, ← lbL2Inner_dbar_left, lbL2Inner_conj_symm, lbL2Inner_dbar_left]
  | succ k' =>
    rw [lbL2Inner_laplacianDbar_eq_dbar_add_dbarStar, ← lbL2Inner_conj_symm g E α,
      lbL2Inner_laplacianDbar_eq_dbar_add_dbarStar, star_add, lbL2Inner_conj_symm,
      lbL2Inner_conj_symm]

/-- Pre-Hilbert space of smooth `E`-valued `(d, 1)`-forms carrying the coercive Kodaira–Hörmander
energy inner product `⟪α, β⟫ = ⟨∂̄_E β, ∂̄_E α⟩_E + ⟨∂̄*_E β, ∂̄*_E α⟩_E`. -/
structure LbDbarEnergyPreForm [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re) where
  form : LineBundleCInfForm E (d + 1)
  mem_bideg : form ∈ LineBundleBidegreeForms E (d + 1) d

namespace LbDbarEnergyPreForm

variable [CompactSpace M] [T2Space M]
  {hd : 1 ≤ d} {g : KahlerManifoldMetric d M} {E : HermHolLineBundle d M}
  {c : ℝ} {hc : 0 < c}
  {hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
    c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
      (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re}

@[ext]
lemma ext {x y : LbDbarEnergyPreForm hd g E hc hcurv} (h : x.form = y.form) : x = y := by
  cases x; cases y; congr

instance : Zero (LbDbarEnergyPreForm hd g E hc hcurv) := ⟨⟨0, Submodule.zero_mem _⟩⟩
instance : Add (LbDbarEnergyPreForm hd g E hc hcurv) :=
  ⟨fun x y ↦ ⟨x.form + y.form, Submodule.add_mem _ x.mem_bideg y.mem_bideg⟩⟩
instance : Neg (LbDbarEnergyPreForm hd g E hc hcurv) :=
  ⟨fun x ↦ ⟨-x.form, Submodule.neg_mem _ x.mem_bideg⟩⟩
instance : Sub (LbDbarEnergyPreForm hd g E hc hcurv) :=
  ⟨fun x y ↦ ⟨x.form - y.form, Submodule.sub_mem _ x.mem_bideg y.mem_bideg⟩⟩
instance : SMul ℂ (LbDbarEnergyPreForm hd g E hc hcurv) :=
  ⟨fun a x ↦ ⟨a • x.form, Submodule.smul_mem _ a x.mem_bideg⟩⟩

@[simp] lemma form_zero : (0 : LbDbarEnergyPreForm hd g E hc hcurv).form = 0 := rfl
@[simp] lemma form_add (x y : LbDbarEnergyPreForm hd g E hc hcurv) :
    (x + y).form = x.form + y.form := rfl
@[simp] lemma form_neg (x : LbDbarEnergyPreForm hd g E hc hcurv) : (-x).form = -x.form := rfl
@[simp] lemma form_sub (x y : LbDbarEnergyPreForm hd g E hc hcurv) :
    (x - y).form = x.form - y.form := rfl
@[simp] lemma form_smul (a : ℂ) (x : LbDbarEnergyPreForm hd g E hc hcurv) :
    (a • x).form = a • x.form := rfl

instance : AddCommGroup (LbDbarEnergyPreForm hd g E hc hcurv) where
  add_assoc a b c := ext (add_assoc a.form b.form c.form)
  zero_add a := ext (zero_add a.form)
  add_zero a := ext (add_zero a.form)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.form)
  add_comm a b := ext (add_comm a.form b.form)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.form b.form)

instance : Module ℂ (LbDbarEnergyPreForm hd g E hc hcurv) where
  one_smul a := ext (one_smul ℂ a.form)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.form)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.form y.form)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.form)
  zero_smul a := ext (zero_smul ℂ a.form)

@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (LbDbarEnergyPreForm hd g E hc hcurv) where
  inner x y :=
    lbL2Inner g E (d + 2) (lbDbar E (d + 1) y.form) (lbDbar E (d + 1) x.form) +
    lbL2Inner g E d (lbDbarStar g E d y.form) (lbDbarStar g E d x.form)
  conj_inner_symm x y := by
    change star (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form) (lbDbar E (d + 1) y.form) +
        lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d y.form)) = _
    rw [star_add, lbL2Inner_conj_symm, lbL2Inner_conj_symm]
  re_inner_nonneg x := by
    change 0 ≤ (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form) (lbDbar E (d + 1) x.form) +
      lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d x.form)).re
    rw [Complex.add_re]
    exact add_nonneg (lbL2Inner_self_nonneg g E _) (lbL2Inner_self_nonneg g E _)
  definite x hx := by
    apply ext
    by_contra hne
    have hpos := lbL2Inner_self_pos g E hne
    have hbkn := bochner_kodaira_nakano_ineq hd g E hcurv x.mem_bideg
    have hre : (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form) (lbDbar E (d + 1) x.form)).re +
        (lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d x.form)).re = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re hx
    nlinarith
  add_left x y z := by
    simp only [form_add, map_add, lbL2Inner_add_right]
    ring
  smul_left x y r := by
    simp only [form_smul, map_smul, lbL2Inner_smul_right, Complex.star_def]
    ring

instance : NormedAddCommGroup (LbDbarEnergyPreForm hd g E hc hcurv) :=
  (innerCore (hd := hd) (g := g) (E := E) (hc := hc) (hcurv := hcurv)).toNormedAddCommGroup

instance : InnerProductSpace ℂ (LbDbarEnergyPreForm hd g E hc hcurv) :=
  InnerProductSpace.ofCore
    (innerCore (hd := hd) (g := g) (E := E) (hc := hc) (hcurv := hcurv)).toCore

lemma inner_def (x y : LbDbarEnergyPreForm hd g E hc hcurv) :
    ⟪x, y⟫_ℂ =
      lbL2Inner g E (d + 2) (lbDbar E (d + 1) y.form) (lbDbar E (d + 1) x.form) +
      lbL2Inner g E d (lbDbarStar g E d y.form) (lbDbarStar g E d x.form) := rfl

lemma norm_sq_eq (x : LbDbarEnergyPreForm hd g E hc hcurv) :
    ‖x‖ ^ 2 =
      (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form) (lbDbar E (d + 1) x.form)).re +
      (lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d x.form)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  exact Complex.add_re _ _

end LbDbarEnergyPreForm

/-- Coercive Hilbert completion `H¹_{∂̄}(M, Λ^{d,1} ⊗ E)` under the Bochner–Kodaira–Nakano
energy norm (`2 c ‖u‖²_E ≤ ‖u‖²_{Q_E}`). -/
abbrev LbDbarEnergy [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re) :=
  UniformSpace.Completion (LbDbarEnergyPreForm hd g E hc hcurv)

/-- Dense linear embedding of smooth `(d, 1)`-forms into `LbDbarEnergy`. -/
def lbBidegToEnergy [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re) :
    LineBundleBidegreeForms E (d + 1) d →ₗ[ℂ] LbDbarEnergy hd g E hc hcurv where
  toFun α := (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv)
  map_add' α β := UniformSpace.Completion.coe_add
    (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv) ⟨β.val, β.property⟩
  map_smul' a α := UniformSpace.Completion.coe_smul a
    (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv)

lemma lbBidegToEnergy_denseRange [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re) :
    DenseRange (lbBidegToEnergy hd g E hc hcurv) := by
  intro u
  have hmem := UniformSpace.Completion.denseRange_coe
    (α := LbDbarEnergyPreForm hd g E hc hcurv) u
  have hsub : Set.range ((↑) : LbDbarEnergyPreForm hd g E hc hcurv →
      LbDbarEnergy hd g E hc hcurv) ⊆ Set.range (lbBidegToEnergy hd g E hc hcurv) := by
    rintro _ ⟨x, rfl⟩; exact ⟨⟨x.form, x.mem_bideg⟩, rfl⟩
  exact closure_mono hsub hmem

lemma inner_lbBidegToEnergy [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (α β : LineBundleBidegreeForms E (d + 1) d) :
    ⟪lbBidegToEnergy hd g E hc hcurv α, lbBidegToEnergy hd g E hc hcurv β⟫_ℂ =
      lbL2Inner g E (d + 2) (lbDbar E (d + 1) β.val) (lbDbar E (d + 1) α.val) +
      lbL2Inner g E d (lbDbarStar g E d β.val) (lbDbarStar g E d α.val) :=
  UniformSpace.Completion.inner_coe
    (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv) ⟨β.val, β.property⟩

/-- Bounded canonical embedding `LbDbarEnergy →L[ℂ] LbL2 g E (d + 1)` with norm `≤ 1 / √(2c)`
from the Bochner–Kodaira–Nakano inequality. -/
def lbEnergyToL2 [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re) :
    LbDbarEnergy hd g E hc hcurv →L[ℂ] LbL2 g E (d + 1) :=
  let pre : LbDbarEnergyPreForm hd g E hc hcurv →L[ℂ] LbL2 g E (d + 1) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ lbSmoothToL2 g E (d + 1) x.form
        map_add' := fun x y ↦ map_add (lbSmoothToL2 g E (d + 1)) x.form y.form
        map_smul' := fun a x ↦ map_smul (lbSmoothToL2 g E (d + 1)) a x.form }
      (Real.sqrt (1 / (2 * c))) fun x ↦ by
        have hbkn := bochner_kodaira_nakano_ineq hd g E hcurv x.mem_bideg
        have hsq : ‖lbSmoothToL2 g E (d + 1) x.form‖ ^ 2 ≤
            (Real.sqrt (1 / (2 * c)) * ‖x‖) ^ 2 := by
          rw [norm_lbSmoothToL2_sq, mul_pow, Real.sq_sqrt (by positivity),
            LbDbarEnergyPreForm.norm_sq_eq, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        change ‖lbSmoothToL2 g E (d + 1) x.form‖ ≤ Real.sqrt (1 / (2 * c)) * ‖x‖
        nlinarith [norm_nonneg (lbSmoothToL2 g E (d + 1) x.form),
          mul_nonneg (Real.sqrt_nonneg (1 / (2 * c))) (norm_nonneg x)]
  pre.fromCompletion

lemma lbEnergyToL2_lbBidegToEnergy [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (α : LineBundleBidegreeForms E (d + 1) d) :
    lbEnergyToL2 hd g E hc hcurv (lbBidegToEnergy hd g E hc hcurv α) =
      lbSmoothToL2 g E (d + 1) α.val :=
  ContinuousLinearMap.fromCompletion_apply_coe _
    (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv)

lemma norm_lbEnergyToL2_le [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (w : LbDbarEnergy hd g E hc hcurv) :
    ‖lbEnergyToL2 hd g E hc hcurv w‖ ≤ Real.sqrt (1 / (2 * c)) * ‖w‖ := by
  refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv) w
    (isClosed_le (lbEnergyToL2 hd g E hc hcurv).continuous.norm
      (continuous_const.mul continuous_norm)) fun α ↦ ?_
  rw [lbEnergyToL2_lbBidegToEnergy]
  have hbkn := bochner_kodaira_nakano_ineq hd g E hcurv α.property
  have hnorm_E : ‖lbBidegToEnergy hd g E hc hcurv α‖ ^ 2 =
      (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α.val) (lbDbar E (d + 1) α.val)).re +
      (lbL2Inner g E d (lbDbarStar g E d α.val) (lbDbarStar g E d α.val)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_lbBidegToEnergy]
    exact Complex.add_re _ _
  have hsq : ‖lbSmoothToL2 g E (d + 1) α.val‖ ^ 2 ≤
      (Real.sqrt (1 / (2 * c)) * ‖lbBidegToEnergy hd g E hc hcurv α‖) ^ 2 := by
    rw [norm_lbSmoothToL2_sq, mul_pow, Real.sq_sqrt (by positivity), hnorm_E, one_div,
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [norm_nonneg (lbSmoothToL2 g E (d + 1) α.val),
    mul_nonneg (Real.sqrt_nonneg (1 / (2 * c))) (norm_nonneg (lbBidegToEnergy hd g E hc hcurv α))]

/-- **Riesz Weak Solution of `Δ''_E w = f`** in `LbDbarEnergy hd g E hc hcurv`! -/
def lbWeakDbarLaplacianSol [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (f : LineBundleCInfForm E (d + 1)) : LbDbarEnergy hd g E hc hcurv :=
  (InnerProductSpace.toDual ℂ (LbDbarEnergy hd g E hc hcurv)).symm
    ((InnerProductSpace.toDual ℂ (LbL2 g E (d + 1)) (lbSmoothToL2 g E (d + 1) f)).comp
      (lbEnergyToL2 hd g E hc hcurv))

lemma inner_lbWeakDbarLaplacianSol [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (f : LineBundleCInfForm E (d + 1)) (v : LbDbarEnergy hd g E hc hcurv) :
    ⟪lbWeakDbarLaplacianSol hd g E hc hcurv f, v⟫_ℂ =
      ⟪lbSmoothToL2 g E (d + 1) f, lbEnergyToL2 hd g E hc hcurv v⟫_ℂ :=
  InnerProductSpace.toDual_symm_apply

/-- **Global Weak Equation against ALL Smooth `E`-Valued `(d + 1)`-Forms** (arbitrary bidegree!):
`⟪ι_E w, Δ''_E ψ⟫_{L²_E} = ⟪f, ψ⟫_{L²_E}` whenever `f ∈ LineBundleBidegreeForms E (d + 1) d`! -/
theorem lbWeakDbarLaplacianSol_weak_all [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    {f : LineBundleCInfForm E (d + 1)} (hf : f ∈ LineBundleBidegreeForms E (d + 1) d)
    (ψ : LineBundleCInfForm E (d + 1)) :
    ⟪lbEnergyToL2 hd g E hc hcurv (lbWeakDbarLaplacianSol hd g E hc hcurv f),
        lbSmoothToL2 g E (d + 1) (lbLaplacianDbar g E (d + 1) ψ)⟫_ℂ =
      ⟪lbSmoothToL2 g E (d + 1) f, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := by
  -- Step 1: On `(d, 1)`-test forms `φ`, `⟪ι_E v, Δ''_E φ⟫ = ⟪v, φ⟫_{Q_E}` by density:
  have hbi : ∀ (φ : LineBundleCInfForm E (d + 1)) (hφ : φ ∈ LineBundleBidegreeForms E (d + 1) d)
      (v : LbDbarEnergy hd g E hc hcurv),
      ⟪lbEnergyToL2 hd g E hc hcurv v,
          lbSmoothToL2 g E (d + 1) (lbLaplacianDbar g E (d + 1) φ)⟫_ℂ =
        ⟪v, lbBidegToEnergy hd g E hc hcurv ⟨φ, hφ⟩⟫_ℂ := fun φ hφ v ↦ by
    refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv) v
      (isClosed_eq ((lbEnergyToL2 hd g E hc hcurv).continuous.inner continuous_const)
        (continuous_id.inner continuous_const)) fun α ↦ ?_
    rw [lbEnergyToL2_lbBidegToEnergy, inner_lbSmoothToL2, inner_lbBidegToEnergy,
      lbL2Inner_laplacianDbar_eq_dbar_add_dbarStar]
  -- Step 2: On orthogonal bidegree `r ≠ d` (`r ≤ d + 1`), both sides vanish!
  have horth : ∀ (r : ℕ), r ≤ d + 1 → r ≠ d →
      ∀ (φ : LineBundleCInfForm E (d + 1)), φ ∈ LineBundleBidegreeForms E (d + 1) r →
      ⟪lbEnergyToL2 hd g E hc hcurv (lbWeakDbarLaplacianSol hd g E hc hcurv f),
          lbSmoothToL2 g E (d + 1) (lbLaplacianDbar g E (d + 1) φ)⟫_ℂ = 0 ∧
      ⟪lbSmoothToL2 g E (d + 1) f, lbSmoothToL2 g E (d + 1) φ⟫_ℂ = 0 := fun r hr hne φ hφ ↦ by
    refine ⟨?_, ?_⟩
    · refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv)
        (lbWeakDbarLaplacianSol hd g E hc hcurv f)
        (isClosed_eq ((lbEnergyToL2 hd g E hc hcurv).continuous.inner continuous_const)
          continuous_const) fun α ↦ ?_
      rw [lbEnergyToL2_lbBidegToEnergy, inner_lbSmoothToL2]
      exact lbL2Inner_bidegree_eq_zero g E hr (by omega) hne
        (lbLaplacianDbar_mem_bidegreeForms hr g hφ) α.property
    · rw [inner_lbSmoothToL2]
      exact lbL2Inner_bidegree_eq_zero g E hr (by omega) hne hφ hf
  -- Step 3: Decompose `ψ = ∑ r ∈ range (d + 2), π_r ψ`:
  have hsum := sum_lbBidegreeProj ψ
  conv_lhs => rw [← hsum, map_sum, map_sum, inner_sum]
  conv_rhs => rw [← hsum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hmem_r : lbBidegreeProj E (d + 1) r ψ ∈ LineBundleBidegreeForms E (d + 1) r :=
    mem_lbBidegreeForms_iff.mpr (lbBidegreeProj_idem _)
  by_cases hrd : r = d
  · subst hrd
    rw [hbi _ hmem_r, inner_lbWeakDbarLaplacianSol, lbEnergyToL2_lbBidegToEnergy]
  · obtain ⟨h1, h2⟩ := horth r hr_le hrd _ hmem_r
    rw [h1, h2]

/-- Energy norm bound `‖w‖_{Q_E} ≤ (1 / √(2c)) ‖f‖_{L²_E}` for the Riesz weak solution! -/
lemma lbWeakDbarLaplacianSol_norm_le [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (f : LineBundleCInfForm E (d + 1)) :
    ‖lbWeakDbarLaplacianSol hd g E hc hcurv f‖ ≤
      Real.sqrt (1 / (2 * c)) * ‖lbSmoothToL2 g E (d + 1) f‖ := by
  let w := lbWeakDbarLaplacianSol hd g E hc hcurv f
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (1 / (2 * c)) * ‖lbSmoothToL2 g E (d + 1) f‖) * ‖w‖ := by
    calc ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
      _ = (⟪lbSmoothToL2 g E (d + 1) f, lbEnergyToL2 hd g E hc hcurv w⟫_ℂ).re := by
          rw [inner_lbWeakDbarLaplacianSol]
      _ ≤ ‖⟪lbSmoothToL2 g E (d + 1) f, lbEnergyToL2 hd g E hc hcurv w⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖lbSmoothToL2 g E (d + 1) f‖ * ‖lbEnergyToL2 hd g E hc hcurv w‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖lbSmoothToL2 g E (d + 1) f‖ * (Real.sqrt (1 / (2 * c)) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_lbEnergyToL2_le hd g E hc hcurv w) (norm_nonneg _)
      _ = (Real.sqrt (1 / (2 * c)) * ‖lbSmoothToL2 g E (d + 1) f‖) * ‖w‖ := by ring
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    nlinarith

open Classical in
/-- Localize a smooth `E`-valued `k`-form to an ordinary global `C^∞` `k`-form via a smooth
cutoff `ρ : M → ℝ` supported inside `E.cover i`. -/
def lbMulCutoff (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    LineBundleCInfForm E k →ₗ[ℂ] CInfDifferentialForm d M k where
  toFun α :=
    { inChart := fun e he w ↦
        if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • α.inChart i e he w
        else 0
      zero_outside := fun e he w hw ↦ by simp [hw]
      contDiffOn := fun e he w hw ↦ by
        by_cases hi : e.symm w ∈ E.cover i
        · have hV : IsOpen (e.target ∩ e.symm ⁻¹' (E.cover i : Set M)) :=
            e.isOpen_inter_preimage_symm (E.cover i).isOpen
          have hcd_ρ : ContDiffAt ℝ ∞ (fun y ↦ (ρ (e.symm y) : ℂ)) w :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp w
              ((hρ e he).contDiffAt (e.open_target.mem_nhds hw))
          have hcd_α : ContDiffAt ℝ ∞ (α.inChart i e he) w :=
            (α.contDiffOn i e he).contDiffAt (hV.mem_nhds ⟨hw, hi⟩)
          have hev : (fun y ↦ if y ∈ e.target ∧ e.symm y ∈ E.cover i then
                (ρ (e.symm y) : ℂ) • α.inChart i e he y else 0) =ᶠ[𝓝 w]
              fun y ↦ (ρ (e.symm y) : ℂ) • α.inChart i e he y := by
            filter_upwards [hV.mem_nhds ⟨hw, hi⟩] with y hy
            have hy2 : e.symm y ∈ E.cover i := hy.2
            simp only [hy.1, hy2, and_self, ↓reduceIte]
          exact ((hcd_ρ.smul hcd_α).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hnot : e.symm w ∉ tsupport ρ := fun h ↦ hi (hρ_sub h)
          have hU : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport ρ)ᶜ) :=
            e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
          have hev : (fun y ↦ if y ∈ e.target ∧ e.symm y ∈ E.cover i then
                (ρ (e.symm y) : ℂ) • α.inChart i e he y else 0) =ᶠ[𝓝 w] 0 := by
            filter_upwards [hU.mem_nhds ⟨hw, hnot⟩] with y hy
            by_cases hyi : e.symm y ∈ E.cover i
            · simp only [hy.1, hyi, and_self, ↓reduceIte,
                image_eq_zero_of_notMem_tsupport hy.2, Complex.ofReal_zero, zero_smul]; rfl
            · simp [hyi]
          exact ((contDiffAt_const (c := (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
            hev).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have h1 : w ∈ e₁.target := hw.1
        have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        by_cases hi : e₁.symm w ∈ E.cover i
        · simp only [h1, h2, hi, and_self, ↓reduceIte, hpt]
          have hsm : ∀ (z : ℂ) (γ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
              (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
              (z • γ).compContinuousLinearMap L = z • (γ.compContinuousLinearMap L) :=
            fun _ _ _ ↦ by ext _; rfl
          rw [hsm, α.pullback_compat i e₁ he₁ e₂ he₂ w hw hi]
        · have hi2 : e₂.symm ((e₁.symm.trans e₂) w) ∉ E.cover i := by rwa [hpt]
          simp only [hi, hi2, and_false, ↓reduceIte]
          ext _; rfl }
  map_add' α β := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases h : w ∈ e.target ∧ e.symm w ∈ E.cover i <;> simp [h, smul_add]
  map_smul' a α := by
    apply CInfDifferentialForm.ext; intro e he w
    by_cases h : w ∈ e.target ∧ e.symm w ∈ E.cover i
    · change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • (a • α.inChart i e he w) else 0) =
        a • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0)
      simp only [h.1, h.2, and_self, ↓reduceIte]
      exact smul_comm (ρ (e.symm w) : ℂ) a (α.inChart i e he w)
    · change (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • (a • α.inChart i e he w) else 0) =
        a • (if w ∈ e.target ∧ e.symm w ∈ E.cover i then
          (ρ (e.symm w) : ℂ) • α.inChart i e he w else 0)
      simp [h]

lemma lbMulCutoff_inChart_of_mem (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) (α : LineBundleCInfForm E k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ E.cover i) :
    (lbMulCutoff E i k ρ hρ hρ_sub α).inChart e he w =
      (ρ (e.symm w) : ℂ) • α.inChart i e he w := by
  dsimp only [lbMulCutoff, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, hi, and_self, ↓reduceIte]

lemma lbMulCutoff_vanish_outside (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) (α : LineBundleCInfForm E k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hnot : e.symm w ∉ tsupport ρ) :
    (lbMulCutoff E i k ρ hρ hρ_sub α).inChart e he w = 0 := by
  dsimp only [lbMulCutoff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : w ∈ e.target ∧ e.symm w ∈ E.cover i
  · simp only [h.1, h.2, and_self, ↓reduceIte, image_eq_zero_of_notMem_tsupport hnot,
      Complex.ofReal_zero, zero_smul]
  · simp [h]

/-- `L²` boundedness of `lbMulCutoff`: `‖ρ · α_i‖²_{L²(g)} ≤ C ‖α‖²_{L²(E)}` for compact `M`. -/
lemma cinfFormL2Inner_lbMulCutoff_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    ∃ C ≥ 0, ∀ α : LineBundleCInfForm E k,
      (cinfFormL2Inner g k (lbMulCutoff E i k ρ hρ hρ_sub α)
        (lbMulCutoff E i k ρ hρ hρ_sub α)).re ≤ C * (lbL2Inner g E k α α).re := by
  classical
  by_cases hk : k ≤ 2 * d
  · -- Define continuous `F(x) = ρ(x)^2 * exp(E.weight i x)` on compact `M` (`0` outside `cover i`):
    have hF_cont : Continuous (fun x : M ↦
        if x ∈ E.cover i then (ρ x) ^ 2 * Real.exp (E.weight i x) else 0) := by
      rw [continuous_iff_continuousAt]; intro x
      let e := chartAt (Fin d → ℂ) x
      have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
      have hx : x ∈ e.source := mem_chart_source _ _
      by_cases hi : x ∈ E.cover i
      · have hV : IsOpen (e.target ∩ e.symm ⁻¹' (E.cover i : Set M)) :=
          e.isOpen_inter_preimage_symm (E.cover i).isOpen
        have hcont_chart : ContinuousAt
            (fun w ↦ (ρ (e.symm w)) ^ 2 * Real.exp (E.weight i (e.symm w))) (e x) :=
          (((hρ e he).continuousOn.continuousAt
            (e.open_target.mem_nhds (e.map_source hx))).pow 2).mul
            (Real.continuous_exp.continuousAt.comp
              ((E.weight_smooth i e he).continuousOn.continuousAt
                (hV.mem_nhds ⟨e.map_source hx, by
                  change e.symm (e x) ∈ E.cover i; rwa [e.left_inv hx]⟩)))
        have hev : (fun y : M ↦ if y ∈ E.cover i then (ρ y) ^ 2 * Real.exp (E.weight i y) else 0)
            =ᶠ[𝓝 x] (fun w ↦ (ρ (e.symm w)) ^ 2 * Real.exp (E.weight i (e.symm w))) ∘ e := by
          filter_upwards [(e.open_source.inter (E.cover i).isOpen).mem_nhds ⟨hx, hi⟩] with y hy
          have hyi : y ∈ E.cover i := hy.2
          simp only [hyi, ↓reduceIte, Function.comp_apply, e.left_inv hy.1]
        exact (hcont_chart.comp (e.continuousAt hx)).congr hev.symm
      · have hnot : x ∉ tsupport ρ := fun h ↦ hi (hρ_sub h)
        have hev0 : (fun y : M ↦ if y ∈ E.cover i then (ρ y) ^ 2 * Real.exp (E.weight i y) else 0)
            =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          by_cases hyi : y ∈ E.cover i
          · simp [hyi, image_eq_zero_of_notMem_tsupport hy]
          · simp [hyi]
        exact continuousAt_const.congr hev0.symm
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    set C : ℝ := max B 0
    have hC_nn : 0 ≤ C := le_max_right _ _
    have hC_ge : ∀ x ∈ E.cover i, (ρ x) ^ 2 * Real.exp (E.weight i x) ≤ C := fun x hx ↦ by
      have h1 := hB x (Set.mem_univ x)
      simp only [hx, ↓reduceIte, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    refine ⟨C, hC_nn, fun α ↦ ?_⟩
    rw [cinfFormL2Inner_of_le hk, lbL2Inner_of_le g E hk]
    let β := lbMulCutoff E i k ρ hρ hρ_sub α
    let Ω_E := lbInnerTopForm g E hk α α
    let Ω_β : CInfDifferentialForm d M (2 * d) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
        (cinfWedge d M k (2 * d - k) β (cinfHodgeStar g k (cinfConjForm d M k β)))
    have hdiff : 0 ≤ (manifoldIntegral d M ((C : ℂ) • Ω_E - Ω_β)).re := by
      refine manifoldIntegral_re_nonneg_of_nonneg _ fun e he w hw ↦ ?_
      change 0 ≤ ((C : ℂ) * Ω_E.inChart e he w (stdRealBasis d) -
        Ω_β.inChart e he w (stdRealBasis d)).re
      have hvol_eq : volForm (g.kahlerForm.inChart e he w) (stdRealBasis d) =
          (volVal (g.kahlerForm.inChart e he w) : ℂ) :=
        Complex.ext rfl (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
          (g.pos e he hw)).1
      have hvol_pos := (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
        (g.pos e he hw)).2
      by_cases hi : e.symm w ∈ E.cover i
      · have hΩE : (Ω_E.inChart e he w (stdRealBasis d)).re =
            Real.exp (-E.weight i (e.symm w)) *
              (altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
                (conjAltForm (α.inChart i e he w))).re *
              volVal (g.kahlerForm.inChart e he w) := by
          rw [lbInnerTopForm_inChart_of_mem g E hk α α i he hw hi,
            altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol_eq, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, mul_assoc]
        have hΩβ : (Ω_β.inChart e he w (stdRealBasis d)).re =
            (ρ (e.symm w)) ^ 2 *
              (altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
                (conjAltForm (α.inChart i e he w))).re *
              volVal (g.kahlerForm.inChart e he w) := by
          dsimp only [Ω_β, β]
          rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
            lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub α he hw hi, conjAltForm_smul_complex,
            map_smul, altWedge_smul_left, altWedge_smul_right, altDomCast_smul_complex,
            altDomCast_smul_complex,
            altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.star_def,
            Complex.conj_ofReal, hvol_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_mul, sub_zero]
          ring
        rw [Complex.sub_re, Complex.re_ofReal_mul, hΩE, hΩβ]
        have hA_nn := (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w)
          (g.pos e he hw) (α.inChart i e he w)).2.1
        have hbound : (ρ (e.symm w)) ^ 2 ≤ C * Real.exp (-E.weight i (e.symm w)) := by
          have h1 := mul_le_mul_of_nonneg_right (hC_ge (e.symm w) hi)
            (Real.exp_pos (-E.weight i (e.symm w))).le
          rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
        have hfac : C * (Real.exp (-E.weight i (e.symm w)) *
              (altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
                (conjAltForm (α.inChart i e he w))).re * volVal (g.kahlerForm.inChart e he w)) -
            (ρ (e.symm w)) ^ 2 *
              (altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
                (conjAltForm (α.inChart i e he w))).re * volVal (g.kahlerForm.inChart e he w) =
            (C * Real.exp (-E.weight i (e.symm w)) - (ρ (e.symm w)) ^ 2) *
              ((altInner (g.kahlerForm.inChart e he w) k (α.inChart i e he w)
                (conjAltForm (α.inChart i e he w))).re * volVal (g.kahlerForm.inChart e he w)) := by
          ring
        rw [hfac]
        exact mul_nonneg (sub_nonneg.mpr hbound) (mul_nonneg hA_nn hvol_pos.le)
      · have hnot : e.symm w ∉ tsupport ρ := fun h ↦ hi (hρ_sub h)
        have hβ0 : β.inChart e he w = 0 := lbMulCutoff_vanish_outside E i k ρ hρ hρ_sub α he hnot
        have hΩβ0 : Ω_β.inChart e he w (stdRealBasis d) = 0 := by
          dsimp only [Ω_β]
          rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, hβ0, altWedge_zero_left_form,
            map_zero]; rfl
        rw [hΩβ0, sub_zero, Complex.re_ofReal_mul]
        obtain ⟨j, hj⟩ := E.covers (e.symm w)
        have hΩE_nn : 0 ≤ (Ω_E.inChart e he w (stdRealBasis d)).re := by
          rw [lbInnerTopForm_inChart_of_mem g E hk α α j he hw hj,
            altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol_eq, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
            (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).2.1
            hvol_pos.le)
        exact mul_nonneg hC_nn hΩE_nn
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff
    linarith
  · exact ⟨0, le_rfl, fun α ↦ by simp [cinfFormL2Inner, lbL2Inner, hk]⟩

/-- Bounded localization operator `LbL2 g E k →L[ℂ] ManifoldL2 g k` multiplying by a smooth
cutoff `ρ` supported in `E.cover i`. -/
def lbL2ToManifoldL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    LbL2 g E k →L[ℂ] ManifoldL2 g k :=
  let hC := cinfFormL2Inner_lbMulCutoff_le g E i k ρ hρ hρ_sub
  let C := Classical.choose hC
  let hC_nn : 0 ≤ C := (Classical.choose_spec hC).1
  let hC_le := (Classical.choose_spec hC).2
  let pre : LbL2PreForm g E k →L[ℂ] ManifoldL2 g k :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub x.form)
        map_add' := fun x y ↦ by
          change smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub (x.form + y.form)) = _
          rw [map_add, map_add]
        map_smul' := fun c x ↦ by
          change smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub (c • x.form)) = _
          rw [map_smul, map_smul]; rfl }
      (Real.sqrt C) fun x ↦ by
        have hsq : ‖smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub x.form)‖ ^ 2 ≤
            (Real.sqrt C * ‖x‖) ^ 2 := by
          rw [norm_smoothToL2_sq, mul_pow, Real.sq_sqrt hC_nn, LbL2PreForm.norm_sq_eq]
          exact hC_le x.form
        change ‖smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub x.form)‖ ≤ Real.sqrt C * ‖x‖
        nlinarith [norm_nonneg (smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub x.form)),
          mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)]
  pre.fromCompletion

lemma lbL2ToManifoldL2_lbSmoothToL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) (α : LineBundleCInfForm E k) :
    lbL2ToManifoldL2 g E i k ρ hρ hρ_sub (lbSmoothToL2 g E k α) =
      smoothToL2 g k (lbMulCutoff E i k ρ hρ hρ_sub α) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ (⟨α⟩ : LbL2PreForm g E k)

open Classical in
/-- Smooth real-valued function on `M` viewed as a global `C^∞` `0`-form. -/
def cinfZeroForm_26b (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    CInfDifferentialForm d M 0 where
  inChart := fun e _ w ↦
    if w ∈ e.target then
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (ρ (e.symm w) : ℂ)
    else 0
  zero_outside := fun _ _ _ hw ↦ by simp [hw]
  contDiffOn := fun e he ↦ by
    let constCLM : ℂ →L[ℝ] ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c
          map_add' := fun _ _ ↦ by ext _; simp
          map_smul' := fun r c ↦ by ext _; simp [Complex.real_smul] }
        1 fun c ↦ by
          rw [one_mul]
          exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg c) fun _ ↦ by simp
    have h1 : ContDiffOn ℝ ∞ (fun w ↦ constCLM (ρ (e.symm w) : ℂ)) e.target :=
      (constCLM.comp Complex.ofRealCLM).contDiff.comp_contDiffOn (hρ e he)
    exact h1.congr fun _ hw ↦ by simp [hw, constCLM]
  pullback_compat := fun e₁ _ e₂ _ w hw ↦ by
    have h1 : w ∈ e₁.target := hw.1
    have h2 : e₂ (e₁.symm w) ∈ e₂.target := e₂.map_source hw.2
    have hpt : e₂.symm (e₂ (e₁.symm w)) = e₁.symm w := e₂.left_inv hw.2
    ext _; simp [h1, h2, hpt]

/-- Local Leibniz rule for `localDbar` acting on `(f y : ℂ) • β y` with real-valued `f`. -/
lemma localDbar_smul_real_fun {n k : ℕ} {f : (Fin n → ℂ) → ℝ}
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f w) (hβ : DifferentiableAt ℝ β w) :
    localDbar (fun y ↦ (f y : ℂ) • β y) w =
      altDomCast (by omega : 1 + k = k + 1)
        (altWedge
          (localDbar (fun y ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (f y : ℂ)) w)
          (β w)) +
      (f w : ℂ) • localDbar β w := by
  let fC : (Fin n → ℂ) → ℂ := fun y ↦ (f y : ℂ)
  have hfC : DifferentiableAt ℝ fC w := Complex.ofRealCLM.differentiableAt.comp w hf
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ fC y • β y) w :=
    differentiableAt_altForm_of_apply fun v ↦
      hfC.mul ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hβ)
  let c : Fin n → ℂ := fun j ↦
    (1 / 2 : ℂ) * (fderiv ℝ fC w (stdRealBasis n ⟨2 * j.val, by omega⟩) +
      Complex.I * fderiv ℝ fC w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩))
  have hdzb : ∀ j : Fin n, localDzBar (fun y ↦ fC y • β y) w j =
      c j • β w + fC w • localDzBar β w j := fun j ↦ by
    ext v
    have hev : ∀ (γ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)),
        DifferentiableAt ℝ γ w →
        localDzBar γ w j v =
          (1 / 2 : ℂ) * (fderiv ℝ (fun y ↦ γ y v) w (stdRealBasis n ⟨2 * j.val, by omega⟩) +
            Complex.I * fderiv ℝ (fun y ↦ γ y v) w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) :=
      fun γ hγ ↦ by
        dsimp only [localDzBar]
        have h1 : ∀ u, fderiv ℝ γ w u v = fderiv ℝ (fun y ↦ γ y v) w u := fun u ↦ by
          have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).hasFDerivAt.comp w
            hγ.hasFDerivAt).fderiv
          exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
        change (1 / 2 : ℂ) * (fderiv ℝ γ w _ v + Complex.I * fderiv ℝ γ w _ v) = _
        rw [h1, h1]
    rw [hev _ hprod_diff, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, hev _ hβ]
    have hβv : DifferentiableAt ℝ (fun y ↦ β y v) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ v).differentiableAt.comp w hβ
    have hmul := hfC.hasFDerivAt.fun_mul hβv.hasFDerivAt
    have hfun : (fun y ↦ (fC y • β y) v) = fun y ↦ fC y * β y v := rfl
    rw [hfun, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, c]
    ring
  have hf0_diff : DifferentiableAt ℝ
      (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w :=
    differentiableAt_altForm_of_apply fun _ ↦ hfC
  have hdbar0 : localDbar (fun y ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w =
      ∑ j : Fin n, c j • dzBarForm n j := by
    rw [localDbar_eq_sum_dzBar hf0_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdzb0 : localDzBar (fun y ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w j ![] = c j := by
      dsimp only [localDzBar, c]
      have h1 : ∀ u, fderiv ℝ (fun y ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w u ![] =
          fderiv ℝ fC w u := fun u ↦ by
        have hc := ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
          (![] : Fin 0 → Fin n → ℂ)).hasFDerivAt.comp w hf0_diff.hasFDerivAt).fderiv
        exact (congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L u) hc).symm
      change (1 / 2 : ℂ) *
        ((fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w
          (stdRealBasis n ⟨2 * j.val, by omega⟩)) ![] +
        Complex.I *
          (fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (fC y)) w
            (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)) ![]) = _
      rw [h1, h1]
    ext v
    have hv : v = ![v 0] := by ext r; fin_cases r; rfl
    rw [hv, altWedge_one_left, Fin.sum_univ_one]
    have hrem : (0 : Fin 1).removeNth ![v 0] = ![] := by ext r; exact r.elim0
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, hrem, hdzb0,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [localDbar_eq_sum_dzBar hprod_diff, localDbar_eq_sum_dzBar hβ, hdbar0, Finset.smul_sum]
  have hwedge_sum : ∀ (s : Finset (Fin n)) (g : Fin n → (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
      (γ : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
      altWedge (∑ j ∈ s, g j) γ = ∑ j ∈ s, altWedge (g j) γ := by
    intro s g γ; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]
  rw [hwedge_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdzb j, altWedge_add_right, altWedge_smul_right, altWedge_smul_right, altWedge_smul_left,
    map_add, altDomCast_smul_complex, altDomCast_smul_complex]

/-- Elementary `L²` triangle-squared bounds `‖α ± β‖² ≤ 2‖α‖² + 2‖β‖²`. -/
lemma cinfFormL2Inner_add_le_26b [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (m : ℕ) (α β : CInfDifferentialForm d M m) :
    (cinfFormL2Inner g m (α + β) (α + β)).re ≤
      2 * (cinfFormL2Inner g m α α).re + 2 * (cinfFormL2Inner g m β β).re := by
  let a : L2PreForm g m := ⟨α⟩
  let b : L2PreForm g m := ⟨β⟩
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h4 := h2.trans h3
  rwa [L2PreForm.norm_sq_eq, L2PreForm.norm_sq_eq, L2PreForm.norm_sq_eq] at h4

lemma cinfFormL2Inner_sub_le_26b [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (m : ℕ) (α β : CInfDifferentialForm d M m) :
    (cinfFormL2Inner g m (α - β) (α - β)).re ≤
      2 * (cinfFormL2Inner g m α α).re + 2 * (cinfFormL2Inner g m β β).re := by
  rw [sub_eq_add_neg]
  refine (cinfFormL2Inner_add_le_26b g m α (-β)).trans_eq ?_
  have hneg : cinfFormL2Inner g m (-β) (-β) = cinfFormL2Inner g m β β := by
    rw [show -β = (-1 : ℂ) • β by simp, cinfFormL2Inner_smul_left, cinfFormL2Inner_smul_right]
    simp
  rw [hneg]

/-- `L²` isometry of the `C^∞` Hodge star on compact Kähler manifolds. -/
lemma cinfFormL2Inner_hodgeStar_self_26b [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) {k : ℕ} (hk : k ≤ 2 * d)
    (α : CInfDifferentialForm d M k) :
    (cinfFormL2Inner g (2 * d - k) (cinfHodgeStar g k α) (cinfHodgeStar g k α)).re =
      (cinfFormL2Inner g k α α).re := by
  have hk' : 2 * d - k ≤ 2 * d := Nat.sub_le _ _
  have hstar_eq : cinfFormL2Inner g (2 * d - k) (cinfHodgeStar g k α) (cinfHodgeStar g k α) =
      star (cinfFormL2Inner g k α α) := by
    rw [cinfFormL2Inner_of_le hk', cinfFormL2Inner_of_le hk, ← manifoldIntegral_conj]
    congr 1; apply CInfDifferentialForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk' g _ e he hw, cinfConjForm_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
        CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart]
      have hconj_st : conjAltForm (altHodgeStar hk (g.kahlerForm.inChart e he w)
            (α.inChart e he w)) =
          altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w)) :=
        (altHodgeStar_conj hk _ (g.real e he w) (α.inChart e he w)).symm
      rw [hconj_st]
      have hss := altHodgeStar_hodgeStar hk (g.kahlerForm.inChart e he w) (g.real e he w)
        (g.oneOne e he w) (g.pos e he hw) (conjAltForm (α.inChart e he w))
      have hss' : altHodgeStar hk' (g.kahlerForm.inChart e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w))) =
          ((-1 : ℂ) ^ k) • altDomCast (by omega : k = 2 * d - (2 * d - k))
            (conjAltForm (α.inChart e he w)) := by
        have hinv := congrArg (altDomCast (by omega : k = 2 * d - (2 * d - k))) hss
        rw [altDomCast_smul_complex] at hinv
        refine Eq.trans ?_ hinv; ext u; rfl
      have hcast_comm : ∀ {a b b' : ℕ} (hb : b = b') (hab : a + b' = 2 * d)
          (x : (Fin d → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (y : (Fin d → ℂ) [⋀^Fin b]→L[ℝ] ℂ),
          altDomCast hab (altWedge x (altDomCast hb y)) =
            ((-1 : ℂ) ^ (a * b)) • altDomCast (by omega : b + a = 2 * d) (altWedge y x) := by
        intro a b b' hb hab x y
        subst hb; rw [altDomCast_rfl]
        have hcomm := altWedge_comm x y
        ext u
        have hcu := congrArg (fun f ↦ f (u ∘ finCongr (by omega : a + b = 2 * d))) hcomm
        rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply] at hcu
        have hsign : ((-1 : ℂ) ^ (a * b)) * ((-1 : ℂ) ^ (a * b)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hinv := congrArg (((-1 : ℂ) ^ (a * b)) • ·) hcu
        simp only [smul_smul, hsign, one_smul] at hinv
        rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply, altDomCast_apply]
        exact hinv.symm.trans (by congr 1)
      rw [hss', altWedge_smul_right, altDomCast_smul_complex, hcast_comm, smul_smul, ← pow_add]
      have heven : Even (k + (2 * d - k) * k) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m + (2 * d - (m + m)) * m, by ring⟩
        · have hodd : Odd (2 * d - (2 * m + 1)) := ⟨d - m - 1, by omega⟩
          rcases hodd with ⟨r, hr⟩; rw [hr]
          exact ⟨m + 1 + 2 * r * m + r + m, by ring⟩
      rw [heven.neg_one_pow, one_smul]
      ext v
      rw [conjAltForm_apply, altDomCast_apply, altDomCast_apply, ← conjAltForm_apply,
        conjAltForm_altWedge, ← altHodgeStar_conj hk _ (g.real e he w), conjAltForm_involutive]
    · rw [(CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
        (cinfConjForm d M (2 * d) _).zero_outside e he w hw]
  rw [hstar_eq, Complex.star_def, Complex.conj_re]

/-- Global `L²` boundedness of wedging by a fixed smooth `1`-form `γ` on compact Kähler `M`. -/
lemma cinfFormL2Inner_wedge_one_le_26b [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (k : ℕ) (γ : CInfDifferentialForm d M 1) :
    ∃ C ≥ 0, ∀ α : CInfDifferentialForm d M k,
      (cinfFormL2Inner g (k + 1)
        (CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge d M 1 k γ α))
        (CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge d M 1 k γ α))).re ≤
      C * (cinfFormL2Inner g k α α).re := by
  classical
  by_cases hk1 : k + 1 ≤ 2 * d
  · have hk : k ≤ 2 * d := by omega
    let castCLM : ((Fin d → ℂ) [⋀^Fin (1 + k)]→L[ℝ] ℂ) →L[ℝ]
        ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := altDomCast (by omega : 1 + k = k + 1)
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun r a ↦ by
            change altDomCast _ ((r : ℂ) • a) = (r : ℂ) • altDomCast _ a
            exact altDomCast_smul_complex _ _ _ }
        1 fun a ↦ by
          rw [one_mul]
          refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg a) fun u ↦ ?_
          change ‖altDomCast (by omega : 1 + k = k + 1) a u‖ ≤ _
          rw [altDomCast_apply]
          refine (a.le_opNorm _).trans_eq ?_
          congr 1; exact Fintype.prod_equiv (finCongr (by omega : 1 + k = k + 1)) _ _ fun _ ↦ rfl
    have hcov_pt : ∀ p : M, ∃ (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) M) (x₀ : EucSpace (2 * d)) (r C_p : ℝ),
        0 < r ∧ 0 ≤ C_p ∧ Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target ∧
        p ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ r) ∧
        ∀ x ∈ Metric.closedBall x₀ r, ∀ v : AltFiber d k,
          let wv : AltFiber d (k + 1) :=
            altCoordEquiv d (k + 1) (altDomCast (by omega : 1 + k = k + 1)
              (altWedge (γ.inChart e he (eucRealCoordEquiv d x)) ((altCoordEquiv d k).symm v)))
          (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re ≤
            C_p * (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re := fun p ↦ by
      let e := chartAt (Fin d → ℂ) p
      have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
      let x₀ : EucSpace (2 * d) := (eucRealCoordEquiv d).symm (e p)
      have hx₀ : x₀ ∈ (eucRealCoordEquiv d) ⁻¹' e.target := by
        change eucRealCoordEquiv d ((eucRealCoordEquiv d).symm (e p)) ∈ e.target
        rw [(eucRealCoordEquiv d).apply_symm_apply]; exact e.map_source (mem_chart_source _ _)
      have hU_open : IsOpen ((eucRealCoordEquiv d) ⁻¹' e.target) :=
        e.open_target.preimage (eucRealCoordEquiv d).continuous
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
      let r : ℝ := r₁ / 2
      have hr_def : r = r₁ / 2 := rfl
      have hr : 0 < r := by positivity
      have hcb : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun x hx ↦
        hr₁_sub (by rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith [hr_def])
      obtain ⟨m_A, hmA_pos, _, _, hAk⟩ := exists_metricOp_bounds_on_closedBall g e he k hr hcb
      obtain ⟨_, _, M_A, hMA_pos, hAk1⟩ :=
        exists_metricOp_bounds_on_closedBall g e he (k + 1) hr hcb
      have hγ_cont : ContinuousOn (fun x ↦ γ.inChart e he (eucRealCoordEquiv d x))
          (Metric.closedBall x₀ r) :=
        (γ.contDiffOn e he).continuousOn.comp (eucRealCoordEquiv d).continuous.continuousOn hcb
      obtain ⟨x_γ, _, hx_γ⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
        ⟨x₀, Metric.mem_closedBall_self hr.le⟩ hγ_cont.norm
      set M_γ : ℝ := max 1 ‖γ.inChart e he (eucRealCoordEquiv d x_γ)‖
      set L : ℝ := ‖(altCoordEquiv d (k + 1)).toContinuousLinearMap‖ * ‖castCLM‖ *
        ‖altWedgeCLM d 1 k‖ * M_γ * ‖(altCoordEquiv d k).symm.toContinuousLinearMap‖
      refine ⟨e, he, x₀, r, M_A * L ^ 2 / m_A, hr, by positivity, hcb,
        ⟨e p, ⟨x₀, Metric.mem_ball_self hr, (eucRealCoordEquiv d).apply_symm_apply _⟩,
          e.left_inv (mem_chart_source _ _)⟩, fun x hx v ↦ ?_⟩
      dsimp only
      set wv := altCoordEquiv d (k + 1) (altDomCast (by omega : 1 + k = k + 1)
        (altWedge (γ.inChart e he (eucRealCoordEquiv d x)) ((altCoordEquiv d k).symm v)))
      have hwv_le : ‖wv‖ ≤ L * ‖v‖ := by
        have h1 := (altCoordEquiv d (k + 1)).toContinuousLinearMap.le_opNorm
          (castCLM (altWedgeCLM d 1 k (γ.inChart e he (eucRealCoordEquiv d x))
            ((altCoordEquiv d k).symm v)))
        have h2 := castCLM.le_opNorm (altWedgeCLM d 1 k (γ.inChart e he (eucRealCoordEquiv d x))
          ((altCoordEquiv d k).symm v))
        have h3 := (altWedgeCLM d 1 k).le_opNorm₂ (γ.inChart e he (eucRealCoordEquiv d x))
          ((altCoordEquiv d k).symm v)
        have h4 := (altCoordEquiv d k).symm.toContinuousLinearMap.le_opNorm v
        have h5 : ‖γ.inChart e he (eucRealCoordEquiv d x)‖ ≤ M_γ :=
          (hx_γ hx).trans (le_max_right _ _)
        dsimp only [wv, L]
        calc ‖altCoordEquiv d (k + 1) (altDomCast (by omega : 1 + k = k + 1)
                (altWedge (γ.inChart e he (eucRealCoordEquiv d x))
                  ((altCoordEquiv d k).symm v)))‖
            ≤ ‖(altCoordEquiv d (k + 1)).toContinuousLinearMap‖ *
              (‖castCLM‖ * (‖altWedgeCLM d 1 k‖ * M_γ *
                (‖(altCoordEquiv d k).symm.toContinuousLinearMap‖ * ‖v‖))) := by
              refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
                (h3.trans ?_) (norm_nonneg _))) (norm_nonneg _))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)) h4 (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have hnum : (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re ≤ M_A * (L * ‖v‖) ^ 2 :=
        (hAk1 x hx wv).2.1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hwv_le 2) hMA_pos.le)
      have hden := (hAk x hx v).1
      have hdiv : M_A * L ^ 2 / m_A * (m_A * ‖v‖ ^ 2) = M_A * (L * ‖v‖) ^ 2 := by
        field_simp [hmA_pos.ne']
      calc (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re
          ≤ M_A * (L * ‖v‖) ^ 2 := hnum
        _ = M_A * L ^ 2 / m_A * (m_A * ‖v‖ ^ 2) := hdiv.symm
        _ ≤ M_A * L ^ 2 / m_A * (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    choose ePt hePt xPt rPt CPt hrPt hCPt_nn hcbPt hpIn hbdPt using hcov_pt
    let U_pt : M → Set M := fun p ↦
      (ePt p).symm '' (eucRealCoordEquiv d '' Metric.ball (xPt p) (rPt p))
    have hU_open : ∀ p : M, IsOpen (U_pt p) := fun p ↦ by
      have hsub : eucRealCoordEquiv d '' Metric.ball (xPt p) (rPt p) ⊆ (ePt p).target := by
        rintro _ ⟨x, hx, rfl⟩; exact hcbPt p (Metric.ball_subset_closedBall hx)
      have hEq : U_pt p = (ePt p).source ∩
          (ePt p) ⁻¹' (eucRealCoordEquiv d '' Metric.ball (xPt p) (rPt p)) := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨(ePt p).map_target (hsub hw), by simpa [(ePt p).right_inv (hsub hw)] using hw⟩
        · rintro ⟨hy, hwy⟩; exact ⟨ePt p y, hwy, (ePt p).left_inv hy⟩
      rw [hEq]
      exact (ePt p).continuousOn.isOpen_inter_preimage (ePt p).open_source
        ((eucRealCoordEquiv d).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U_pt hU_open
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpIn p⟩)
    set C : ℝ := ∑ p ∈ F, CPt p
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ hCPt_nn p
    refine ⟨C, hC_nn, fun α ↦ ?_⟩
    rw [cinfFormL2Inner_of_le hk1, cinfFormL2Inner_of_le hk]
    let β : CInfDifferentialForm d M (k + 1) :=
      CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge d M 1 k γ α)
    let Ω₁ : CInfDifferentialForm d M (2 * d) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
        (cinfWedge d M k (2 * d - k) α (cinfHodgeStar g k (cinfConjForm d M k α)))
    let Ω₂ : CInfDifferentialForm d M (2 * d) :=
      CInfDifferentialForm.castDeg (by omega : (k + 1) + (2 * d - (k + 1)) = 2 * d)
        (cinfWedge d M (k + 1) (2 * d - (k + 1)) β
          (cinfHodgeStar g (k + 1) (cinfConjForm d M (k + 1) β)))
    have hdiff : 0 ≤ (manifoldIntegral d M ((C : ℂ) • Ω₁ - Ω₂)).re := by
      refine manifoldIntegral_re_nonneg_of_nonneg _ fun e he w hw ↦ ?_
      have hmemF := hF_cov (Set.mem_univ (e.symm w))
      rw [Set.mem_iUnion₂] at hmemF
      obtain ⟨p, hpF, ⟨w_p, ⟨x_p, hx_p, rfl⟩, hy_eq⟩⟩ := hmemF
      have hw_p_t : eucRealCoordEquiv d x_p ∈ (ePt p).target :=
        hcbPt p (Metric.ball_subset_closedBall hx_p)
      have hmem_tr : w ∈ (e.symm.trans (ePt p)).source :=
        ⟨hw, by change e.symm w ∈ (ePt p).source; rw [← hy_eq]; exact (ePt p).map_target hw_p_t⟩
      have hpt_tr : (e.symm.trans (ePt p)) w = eucRealCoordEquiv d x_p := by
        change ePt p (e.symm w) = _; rw [← hy_eq, (ePt p).right_inv hw_p_t]
      have hpb := ((C : ℂ) • Ω₁ - Ω₂).pullback_compat e he (ePt p) (hePt p) w hmem_tr
      rw [hpt_tr] at hpb
      have hdet_nn : 0 ≤ LinearMap.det (fderiv ℝ (e.symm.trans (ePt p)) w).toLinearMap := by
        have hhol := holChartTransition_contDiffOn he (hePt p)
        have hdiffC : DifferentiableAt ℂ (e.symm.trans (ePt p)) w :=
          (hhol.contDiffAt ((e.symm.trans (ePt p)).open_source.mem_nhds hmem_tr)).differentiableAt
            (by simp)
        have hfd : fderiv ℝ (e.symm.trans (ePt p)) w =
            (fderiv ℂ (e.symm.trans (ePt p)) w).restrictScalars ℝ :=
          (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
        rw [hfd]
        change 0 ≤ LinearMap.det
          ((fderiv ℂ (e.symm.trans (ePt p)) w).toLinearMap.restrictScalars ℝ)
        rw [det_restrictScalars_complex]
        exact Complex.normSq_nonneg _
      have htop := congrArg
        (fun f : (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ ↦ f (stdRealBasis d)) hpb
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        topAlt_compCLM_stdRealBasis] at htop
      rw [← htop, Complex.re_ofReal_mul]
      refine mul_nonneg hdet_nn ?_
      -- Evaluate in chart `ePt p` at `eucRealCoordEquiv d x_p`:
      let v : AltFiber d k :=
        altCoordEquiv d k (α.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p))
      let wv : AltFiber d (k + 1) :=
        altCoordEquiv d (k + 1) (β.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p))
      have hvol_eq : volForm (g.kahlerForm.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p))
            (stdRealBasis d) =
          (volVal (g.kahlerForm.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p)) : ℂ) :=
        Complex.ext rfl (kahlerTwoForm_volume_pos _ (g.real (ePt p) (hePt p) _)
          (g.oneOne (ePt p) (hePt p) _) (g.pos (ePt p) (hePt p) hw_p_t)).1
      have hΩ₁_eq : Ω₁.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p) (stdRealBasis d) =
          ⟪v, cinfChartMetricOp g (ePt p) (hePt p) k x_p v⟫_ℂ := by
        rw [cinfChartMetricOp_inner_eq_altInner]
        dsimp only [Ω₁, v]
        rw [(altCoordEquiv d k).symm_apply_apply, CInfDifferentialForm.inChart_castDeg,
          cinfWedge_inChart, cinfHodgeStar_inChart_of_mem hk g _ (ePt p) (hePt p) hw_p_t,
          cinfConjForm_inChart, altWedge_hodgeStar hk _ (g.real (ePt p) (hePt p) _)
            (g.oneOne (ePt p) (hePt p) _) (g.pos (ePt p) (hePt p) hw_p_t),
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol_eq, mul_comm]
      have hΩ₂_eq : Ω₂.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p) (stdRealBasis d) =
          ⟪wv, cinfChartMetricOp g (ePt p) (hePt p) (k + 1) x_p wv⟫_ℂ := by
        rw [cinfChartMetricOp_inner_eq_altInner]
        dsimp only [Ω₂, wv]
        rw [(altCoordEquiv d (k + 1)).symm_apply_apply, CInfDifferentialForm.inChart_castDeg,
          cinfWedge_inChart, cinfHodgeStar_inChart_of_mem hk1 g _ (ePt p) (hePt p) hw_p_t,
          cinfConjForm_inChart, altWedge_hodgeStar hk1 _ (g.real (ePt p) (hePt p) _)
            (g.oneOne (ePt p) (hePt p) _) (g.pos (ePt p) (hePt p) hw_p_t),
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol_eq, mul_comm]
      have hle_p := hbdPt p x_p (Metric.ball_subset_closedBall hx_p) v
      have hwv_eq : wv = altCoordEquiv d (k + 1) (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (γ.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p))
            ((altCoordEquiv d k).symm v))) := by
        dsimp only [wv, β, v]; rw [(altCoordEquiv d k).symm_apply_apply]; rfl
      rw [← hwv_eq] at hle_p
      have hCp_le : CPt p ≤ C := Finset.single_le_sum (fun q _ ↦ hCPt_nn q) hpF
      have hv_nn : 0 ≤ (⟪v, cinfChartMetricOp g (ePt p) (hePt p) k x_p v⟫_ℂ).re := by
        by_cases hv0 : v = 0
        · rw [hv0]; simp
        · exact ((cinfChartMetricOp_hermitian_and_pos g (ePt p) (hePt p) hw_p_t).2 v hv0).1.le
      change 0 ≤ ((C : ℂ) *
          Ω₁.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p) (stdRealBasis d) -
        Ω₂.inChart (ePt p) (hePt p) (eucRealCoordEquiv d x_p) (stdRealBasis d)).re
      rw [Complex.sub_re, Complex.re_ofReal_mul, hΩ₁_eq, hΩ₂_eq]
      nlinarith
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff
    linarith
  · exact ⟨0, le_rfl, fun α ↦ by simp [cinfFormL2Inner, hk1]⟩

/-- Global Leibniz identity for `cinfDbar (lbMulCutoff E i k ρ α)`:
`∂̄(ρ · α_i) = ρ · (∂̄_E α)_i + ∂̄ρ ∧ (χ · α_i)` when `χ ≡ 1` near `tsupport ρ`. -/
lemma cinfDbar_lbMulCutoff (E : HermHolLineBundle d M) (i : Fin E.numOpens) (k : ℕ)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M))
    (χ : M → ℝ) (hχ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (χ ∘ e.symm) e.target)
    (hχ_sub : tsupport χ ⊆ (E.cover i : Set M))
    {V_χ : Set M} (_hVχ_open : IsOpen V_χ) (hVχ_sub : tsupport ρ ⊆ V_χ)
    (hχ_one : ∀ x ∈ V_χ, χ x = 1) (α : LineBundleCInfForm E k) :
    cinfDbar d M k (lbMulCutoff E i k ρ hρ hρ_sub α) =
      lbMulCutoff E i (k + 1) ρ hρ hρ_sub (lbDbar E k α) +
      CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1)
        (cinfWedge d M 1 k (cinfDbar d M 0 (cinfZeroForm_26b ρ hρ))
          (lbMulCutoff E i k χ hχ hχ_sub α)) := by
  classical
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfDbar_inChart_of_mem _ he hw, CInfDifferentialForm.inChart_add,
      CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, cinfDbar_inChart_of_mem _ he hw]
    by_cases hmem : e.symm w ∈ tsupport ρ
    · have hi : e.symm w ∈ E.cover i := hρ_sub hmem
      have hVi : IsOpen (e.target ∩ e.symm ⁻¹' (E.cover i : Set M)) :=
        e.isOpen_inter_preimage_symm (E.cover i).isOpen
      have hev_cut : (lbMulCutoff E i k ρ hρ hρ_sub α).inChart e he =ᶠ[𝓝 w]
          fun y ↦ (ρ (e.symm y) : ℂ) • α.inChart i e he y := by
        filter_upwards [hVi.mem_nhds ⟨hw, hi⟩] with y hy
        exact lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub α he hy.1 hy.2
      have hev_z : (cinfZeroForm_26b ρ hρ).inChart e he =ᶠ[𝓝 w]
          fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
            (ρ (e.symm y) : ℂ) := by
        filter_upwards [e.open_target.mem_nhds hw] with y hy
        change (if y ∈ e.target then _ else 0) = _; simp [hy]
      have hρ_diff : DifferentiableAt ℝ (fun y ↦ ρ (e.symm y)) w :=
        ((hρ e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hα_diff : DifferentiableAt ℝ (α.inChart i e he) w :=
        ((α.contDiffOn i e he).contDiffAt (hVi.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
      rw [localDbar_eq_of_eventuallyEq hev_cut, localDbar_smul_real_fun hρ_diff hα_diff,
        localDbar_eq_of_eventuallyEq hev_z,
        lbMulCutoff_inChart_of_mem E i (k + 1) ρ hρ hρ_sub _ he hw hi,
        lbDbar_inChart_of_mem α i he hw hi,
        lbMulCutoff_inChart_of_mem E i k χ hχ hχ_sub α he hw hi,
        hχ_one (e.symm w) (hVχ_sub hmem), Complex.ofReal_one, one_smul]
      exact add_comm _ _
    · have hU : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport ρ)ᶜ) :=
        e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
      have hev0 : (lbMulCutoff E i k ρ hρ hρ_sub α).inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds ⟨hw, hmem⟩] with y hy
        exact lbMulCutoff_vanish_outside E i k ρ hρ hρ_sub α he hy.2
      have hev_z0 : (cinfZeroForm_26b ρ hρ).inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds ⟨hw, hmem⟩] with y hy
        change (if y ∈ e.target then _ else 0) = 0
        simp only [hy.1, ↓reduceIte, image_eq_zero_of_notMem_tsupport hy.2, Complex.ofReal_zero]
        ext; rfl
      rw [localDbar_eq_of_eventuallyEq hev0, localDbar_zero, localDbar_eq_of_eventuallyEq hev_z0,
        localDbar_zero, altWedge_zero_left_form, map_zero,
        lbMulCutoff_vanish_outside E i (k + 1) ρ hρ hρ_sub _ he hmem, zero_add]
  · rw [(cinfDbar d M k _).zero_outside e he w hw,
      (_ + _ : CInfDifferentialForm d M (k + 1)).zero_outside e he w hw]

/-- Smooth global extension of `E.weight i * χ` when `tsupport χ ⊆ E.cover i`. -/
def lbWeightValCutoff (E : HermHolLineBundle d M) (i : Fin E.numOpens) (χ : M → ℝ) (x : M) : ℝ :=
  by classical exact if x ∈ E.cover i then E.weight i x * χ x else 0

lemma lbWeightValCutoff_smooth (E : HermHolLineBundle d M) (i : Fin E.numOpens)
    {χ : M → ℝ} (hχ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (χ ∘ e.symm) e.target)
    (hχ_sub : tsupport χ ⊆ (E.cover i : Set M))
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) :
    ContDiffOn ℝ ∞ (lbWeightValCutoff E i χ ∘ e.symm) e.target := by
  classical
  intro w hw
  by_cases hi : e.symm w ∈ E.cover i
  · have hVi : IsOpen (e.target ∩ e.symm ⁻¹' (E.cover i : Set M)) :=
      e.isOpen_inter_preimage_symm (E.cover i).isOpen
    have hev : (lbWeightValCutoff E i χ ∘ e.symm) =ᶠ[𝓝 w]
        fun z ↦ E.weight i (e.symm z) * χ (e.symm z) := by
      filter_upwards [hVi.mem_nhds ⟨hw, hi⟩] with z hz
      change (if e.symm z ∈ E.cover i then _ else 0) = _
      exact ite_eq_left_iff.mpr fun h ↦ (h hz.2).elim
    have hmul : ContDiffAt ℝ ∞ (fun z ↦ E.weight i (e.symm z) * χ (e.symm z)) w :=
      ((E.weight_smooth i e he).contDiffAt (hVi.mem_nhds ⟨hw, hi⟩)).mul
        ((hχ e he).contDiffAt (e.open_target.mem_nhds hw))
    exact (hmul.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hnot : e.symm w ∉ tsupport χ := fun hts ↦ hi (hχ_sub hts)
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport χ)ᶜ) :=
      e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
    have hev0 : (lbWeightValCutoff E i χ ∘ e.symm) =ᶠ[𝓝 w] 0 := by
      filter_upwards [hU.mem_nhds ⟨hw, hnot⟩] with z hz
      change (if e.symm z ∈ E.cover i then E.weight i (e.symm z) * χ (e.symm z) else 0) = 0
      by_cases hzi : e.symm z ∈ E.cover i
      · simp [hzi, image_eq_zero_of_notMem_tsupport hz.2]
      · simp [hzi]
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0).contDiffWithinAt

/-- Global twisted-to-untwisted adjoint identity for `cinfDbarStar (lbMulCutoff E i (k + 1) ρ α)`:
`∂̄*(ρ · α_i) = ρ · (∂̄*_E α)_i - ⋆((∂ρ + ρ ∂φ_cut) ∧ ⋆(χ · α_i))`. -/
lemma cinfDbarStar_lbMulCutoff (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (i : Fin E.numOpens) {k : ℕ} (hk : k + 1 ≤ 2 * d)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M))
    (χ : M → ℝ) (hχ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (χ ∘ e.symm) e.target)
    (hχ_sub : tsupport χ ⊆ (E.cover i : Set M))
    {V_χ : Set M} (hVχ_open : IsOpen V_χ) (hVχ_sub : tsupport ρ ⊆ V_χ)
    (hχ_one : ∀ x ∈ V_χ, χ x = 1) (α : LineBundleCInfForm E (k + 1)) :
    let φ_cut := lbWeightValCutoff E i χ
    have hφ_cut : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (φ_cut ∘ e.symm) e.target :=
      fun e he ↦ lbWeightValCutoff_smooth E i hχ hχ_sub e he
    let η_del : CInfDifferentialForm d M 1 :=
      cinfDel d M 0 (cinfZeroForm_26b ρ hρ) +
        cinfSmulFun ρ hρ (cinfDel d M 0 (cinfZeroForm_26b φ_cut hφ_cut))
    cinfDbarStar g k (lbMulCutoff E i (k + 1) ρ hρ hρ_sub α) =
      lbMulCutoff E i k ρ hρ hρ_sub (lbDbarStar g E k α) -
      CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (k + 1) + 1) = k)
        (cinfHodgeStar g (2 * d - (k + 1) + 1)
          (CInfDifferentialForm.castDeg
            (by omega : 1 + (2 * d - (k + 1)) = 2 * d - (k + 1) + 1)
            (cinfWedge d M 1 (2 * d - (k + 1)) η_del
              (cinfHodgeStar g (k + 1) (lbMulCutoff E i (k + 1) χ hχ hχ_sub α))))) := by
  intro φ_cut hφ_cut η_del
  classical
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · have hinChart_sub : ∀ (γ₁ γ₂ : CInfDifferentialForm d M k),
        (γ₁ - γ₂).inChart e he w = γ₁.inChart e he w - γ₂.inChart e he w := fun _ _ ↦ rfl
    rw [cinfDbarStar_inChart_of_mem hk g _ he hw, hinChart_sub,
      CInfDifferentialForm.inChart_castDeg, cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw,
      CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
      cinfHodgeStar_inChart_of_mem hk g _ e he hw]
    by_cases hmem : e.symm w ∈ tsupport ρ
    · have hi : e.symm w ∈ E.cover i := hρ_sub hmem
      have hVi : IsOpen (e.target ∩ e.symm ⁻¹' (E.cover i : Set M)) :=
        e.isOpen_inter_preimage_symm (E.cover i).isOpen
      have hW : IsOpen (e.target ∩ e.symm ⁻¹' (V_χ ∩ (E.cover i : Set M))) :=
        e.isOpen_inter_preimage_symm (hVχ_open.inter (E.cover i).isOpen)
      have hwW : w ∈ e.target ∩ e.symm ⁻¹' (V_χ ∩ (E.cover i : Set M)) := ⟨hw, hVχ_sub hmem, hi⟩
      rw [lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub _ he hw hi,
        lbDbarStar_inChart_of_mem hk g E α i he hw hi,
        lbDel_inChart_of_mem (lbHodgeStar g E (k + 1) α) i he hw hi,
        cinfDel_inChart_of_mem _ he hw,
        lbMulCutoff_inChart_of_mem E i (k + 1) χ hχ hχ_sub α he hw hi,
        hχ_one (e.symm w) (hVχ_sub hmem), Complex.ofReal_one, one_smul]
      -- Compute `localDel` of `⋆(ρ α_i)` and `e^{-φ} ⋆(α_i)` at `w`:
      let Sα : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin (2 * d - (k + 1))]→L[ℝ] ℂ) :=
        (lbHodgeStar g E (k + 1) α).inChart i e he
      have hSα_diff : DifferentiableAt ℝ Sα w :=
        (((lbHodgeStar g E (k + 1) α).contDiffOn i e he).contDiffAt
          (hVi.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
      have hρ_diff : DifferentiableAt ℝ (fun y ↦ ρ (e.symm y)) w :=
        ((hρ e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hφ_diff : DifferentiableAt ℝ (fun y ↦ E.weight i (e.symm y)) w :=
        ((E.weight_smooth i e he).contDiffAt (hVi.mem_nhds ⟨hw, hi⟩)).differentiableAt (by simp)
      have hev_star : (cinfHodgeStar g (k + 1) (lbMulCutoff E i (k + 1) ρ hρ hρ_sub α)).inChart e he
          =ᶠ[𝓝 w] fun y ↦ (ρ (e.symm y) : ℂ) • Sα y := by
        filter_upwards [hVi.mem_nhds ⟨hw, hi⟩] with y hy
        rw [cinfHodgeStar_inChart_of_mem hk g _ e he hy.1,
          lbMulCutoff_inChart_of_mem E i (k + 1) ρ hρ hρ_sub α he hy.1 hy.2, map_smul,
          ← lbHodgeStar_inChart_of_mem hk g E α i he hy.1 hy.2]
      have hL1 : localDel ((cinfHodgeStar g (k + 1)
            (lbMulCutoff E i (k + 1) ρ hρ hρ_sub α)).inChart e he) w =
          altDomCast (by omega : 1 + (2 * d - (k + 1)) = 2 * d - (k + 1) + 1)
            (altWedge (localDel (fun y ↦
              ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (ρ (e.symm y) : ℂ)) w)
              (Sα w)) +
          (ρ (e.symm w) : ℂ) • localDel Sα w := by
        rw [localDel_eq_of_eventuallyEq hev_star, localDel_smul_real_fun hρ_diff hSα_diff]
      have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (-E.weight i (e.symm y))) w :=
        Real.differentiableAt_exp.comp w hφ_diff.neg
      have hL2 : (Real.exp (E.weight i (e.symm w)) : ℂ) •
            localDel (fun y ↦ (Real.exp (-E.weight i (e.symm y)) : ℂ) • Sα y) w =
          localDel Sα w -
            altDomCast (by omega : 1 + (2 * d - (k + 1)) = 2 * d - (k + 1) + 1)
              (altWedge (localDel (fun y ↦
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (E.weight i (e.symm y) : ℂ)) w) (Sα w)) := by
        rw [localDel_smul_real_fun hexp_diff hSα_diff, smul_add, smul_smul, ← Complex.ofReal_mul,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
        have hdel_exp : (Real.exp (E.weight i (e.symm w)) : ℂ) •
            localDel (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (Real.exp (-E.weight i (e.symm y)) : ℂ)) w =
            -(localDel (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (E.weight i (e.symm y) : ℂ)) w) := by
          have hf1 : DifferentiableAt ℝ (fun y ↦
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (Real.exp (-E.weight i (e.symm y)) : ℂ)) w :=
            differentiableAt_altForm_of_apply fun _ ↦
              Complex.ofRealCLM.differentiableAt.comp w hexp_diff
          have hf2 : DifferentiableAt ℝ (fun y ↦
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (E.weight i (e.symm y) : ℂ)) w :=
            differentiableAt_altForm_of_apply fun _ ↦
              Complex.ofRealCLM.differentiableAt.comp w hφ_diff
          rw [localDel_eq_sum_dz hf1, localDel_eq_sum_dz hf2, Finset.smul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hneg_r : ∀ (a : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
              (b : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ), altWedge a (-b) = -altWedge a b := fun a b ↦ by
            rw [show -b = (-1 : ℂ) • b by simp, altWedge_smul_right, neg_one_smul]
          rw [← altDomCast_smul_complex, ← altWedge_smul_right, ← map_neg, ← hneg_r]
          congr 2; ext v
          have hchain : ∀ u, fderiv ℝ (fun y ↦
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (Real.exp (-E.weight i (e.symm y)) : ℂ)) w u v =
              -(Real.exp (-E.weight i (e.symm w)) : ℂ) *
                fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (E.weight i (e.symm y) : ℂ)) w u v := fun u ↦ by
            have hd1 := ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ v).hasFDerivAt.comp w
              hf1.hasFDerivAt).fderiv
            have hd2 := ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ v).hasFDerivAt.comp w
              hf2.hasFDerivAt).fderiv
            have he1 : (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ v) ∘
                (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (Real.exp (-E.weight i (e.symm y)) : ℂ)) =
                Complex.ofRealCLM ∘ (fun y ↦ Real.exp (-E.weight i (e.symm y))) := rfl
            have he2 : (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ v) ∘
                (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (E.weight i (e.symm y) : ℂ)) =
                Complex.ofRealCLM ∘ (E.weight i ∘ e.symm) := rfl
            rw [he1] at hd1; rw [he2] at hd2
            have hfd1 := (Complex.ofRealCLM.hasFDerivAt.comp w
              ((Real.hasDerivAt_exp (-E.weight i (e.symm w))).comp_hasFDerivAt w
                hφ_diff.hasFDerivAt.fun_neg)).fderiv
            have hfd2 := (Complex.ofRealCLM.hasFDerivAt.comp w hφ_diff.hasFDerivAt).fderiv
            have h1 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L u) (hd1.symm.trans hfd1)
            have h2 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L u) (hd2.symm.trans hfd2)
            simp only [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply]
              at h1 h2
            rw [h1, h2]
            simp only [neg_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
              Complex.ofReal_neg, Complex.ofReal_mul]
            ring
          change (Real.exp (E.weight i (e.symm w)) : ℂ) *
              ((1 / 2 : ℂ) *
                (fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (Real.exp (-E.weight i (e.symm y)) : ℂ)) w
                    (stdRealBasis d ⟨2 * j.val, by omega⟩) v -
                Complex.I *
                  fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                    (Real.exp (-E.weight i (e.symm y)) : ℂ)) w
                      (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) v)) =
            -((1 / 2 : ℂ) *
              (fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                (E.weight i (e.symm y) : ℂ)) w (stdRealBasis d ⟨2 * j.val, by omega⟩) v -
              Complex.I *
                fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                  (E.weight i (e.symm y) : ℂ)) w (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) v))
          rw [hchain, hchain]
          have he0 : (Real.exp (E.weight i (e.symm w)) : ℂ) *
              (Real.exp (-E.weight i (e.symm w)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              Complex.ofReal_one]
          linear_combination -(1 / 2 : ℂ) *
            (fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (E.weight i (e.symm y) : ℂ)) w (stdRealBasis d ⟨2 * j.val, by omega⟩) v -
            Complex.I * fderiv ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ)
              (Fin 0) (E.weight i (e.symm y) : ℂ)) w (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) v) *
            he0
        rw [← altDomCast_smul_complex, ← altWedge_smul_left, hdel_exp, altWedge_neg_left, map_neg]
        exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
      have hη_eq : η_del.inChart e he w =
          localDel (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
            (ρ (e.symm y) : ℂ)) w +
          (ρ (e.symm w) : ℂ) • localDel (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
            (Fin d → ℂ) (Fin 0) (E.weight i (e.symm y) : ℂ)) w := by
        dsimp only [η_del]
        rw [CInfDifferentialForm.inChart_add, cinfSmulFun_inChart_of_mem _ _ _ _ hw,
          cinfDel_inChart_of_mem _ he hw, cinfDel_inChart_of_mem _ he hw]
        have hev1 : (cinfZeroForm_26b ρ hρ).inChart e he =ᶠ[𝓝 w]
            fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (ρ (e.symm y) : ℂ) := by
          filter_upwards [e.open_target.mem_nhds hw] with y hy
          change (if y ∈ e.target then _ else 0) = _; simp [hy]
        have hev2 : (cinfZeroForm_26b φ_cut hφ_cut).inChart e he =ᶠ[𝓝 w]
            fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (E.weight i (e.symm y) : ℂ) := by
          filter_upwards [hW.mem_nhds hwW] with y hy
          change (if y ∈ e.target then _ else 0) = _
          have hφy : φ_cut (e.symm y) = E.weight i (e.symm y) := by
            have hyi : e.symm y ∈ E.cover i := hy.2.2
            change (if e.symm y ∈ E.cover i then E.weight i (e.symm y) * χ (e.symm y) else 0) = _
            simp [hyi, hχ_one (e.symm y) hy.2.1]
          simp only [hy.1, ↓reduceIte, hφy]
        rw [localDel_eq_of_eventuallyEq hev1, localDel_eq_of_eventuallyEq hev2]
      rw [hL1, hL2, hη_eq, ← lbHodgeStar_inChart_of_mem hk g E α i he hw hi]
      change -(altDomCast _ (altHodgeStar _ _ (_ + _))) =
        (ρ (e.symm w) : ℂ) • -(altDomCast _ (altHodgeStar _ _ (_ - _))) -
          altDomCast _ (altHodgeStar _ _ (altDomCast _ (altWedge (_ + _) (Sα w))))
      simp only [altWedge_add_left, altWedge_smul_left, map_add, map_sub, map_smul,
        altDomCast_smul_complex, smul_sub, neg_sub]
      abel
    · have hU : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport ρ)ᶜ) :=
        e.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
      have hev_star0 : (cinfHodgeStar g (k + 1)
            (lbMulCutoff E i (k + 1) ρ hρ hρ_sub α)).inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds ⟨hw, hmem⟩] with y hy
        rw [cinfHodgeStar_inChart_of_mem hk g _ e he hy.1,
          lbMulCutoff_vanish_outside E i (k + 1) ρ hρ hρ_sub α he hy.2, map_zero]
      have hev_z0 : (cinfZeroForm_26b ρ hρ).inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds ⟨hw, hmem⟩] with y hy
        change (if y ∈ e.target then _ else 0) = 0
        simp only [hy.1, ↓reduceIte, image_eq_zero_of_notMem_tsupport hy.2, Complex.ofReal_zero]
        ext; rfl
      have hη0 : η_del.inChart e he w = 0 := by
        dsimp only [η_del]
        rw [CInfDifferentialForm.inChart_add, cinfDel_inChart_of_mem _ he hw,
          localDel_eq_of_eventuallyEq hev_z0, localDel_zero, cinfSmulFun_inChart_of_mem _ _ _ _ hw,
          image_eq_zero_of_notMem_tsupport hmem, Complex.ofReal_zero, zero_smul, zero_add]
      rw [cinfDel_inChart_of_mem _ he hw, localDel_eq_of_eventuallyEq hev_star0, localDel_zero,
        map_zero, map_zero, neg_zero, lbMulCutoff_vanish_outside E i k ρ hρ hρ_sub _ he hmem,
        hη0, altWedge_zero_left_form, map_zero, map_zero, map_zero, sub_self]
  · rw [(cinfDbarStar g k _).zero_outside e he w hw,
      (_ - _ : CInfDifferentialForm d M k).zero_outside e he w hw]

/-- `H¹` Dirichlet boundedness of `lbMulCutoff` on compact Kähler `M`:
`dirichletInner (ρ · α_i) ≤ C (‖α‖²_E + ‖∂̄_E α‖²_E + ‖∂̄*_E α‖²_E)`. -/
lemma dirichletInner_lbMulCutoff_le [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (i : Fin E.numOpens)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    ∃ C ≥ 0, ∀ α : LineBundleCInfForm E (d + 1),
      (dirichletInner g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub α)
        (lbMulCutoff E i (d + 1) ρ hρ hρ_sub α)).re ≤
      C * ((lbL2Inner g E (d + 1) α α).re +
        (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re +
        (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re) := by
  have hK_cpt : IsCompact (tsupport ρ) :=
    isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
  obtain ⟨χ, hχ, hχ_sub, V_χ, hVχ_open, hVχ_sub, hχ_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) hK_cpt (E.cover i).isOpen hρ_sub
  let φ_cut := lbWeightValCutoff E i χ
  have hφ_cut : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (φ_cut ∘ e.symm) e.target :=
    fun e he ↦ lbWeightValCutoff_smooth E i hχ hχ_sub e he
  let η_del : CInfDifferentialForm d M 1 :=
    cinfDel d M 0 (cinfZeroForm_26b ρ hρ) +
      cinfSmulFun ρ hρ (cinfDel d M 0 (cinfZeroForm_26b φ_cut hφ_cut))
  obtain ⟨C0, hC0_nn, hC0⟩ := cinfFormL2Inner_lbMulCutoff_le g E i (d + 1) ρ hρ hρ_sub
  obtain ⟨C1, hC1_nn, hC1⟩ := cinfFormL2Inner_lbMulCutoff_le g E i (d + 2) ρ hρ hρ_sub
  obtain ⟨C2, hC2_nn, hC2⟩ := cinfFormL2Inner_lbMulCutoff_le g E i d ρ hρ hρ_sub
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := cinfFormL2Inner_lbMulCutoff_le g E i (d + 1) χ hχ hχ_sub
  obtain ⟨Cw1, hCw1_nn, hCw1⟩ :=
    cinfFormL2Inner_wedge_one_le_26b g (d + 1) (cinfDbar d M 0 (cinfZeroForm_26b ρ hρ))
  obtain ⟨Cw2, hCw2_nn, hCw2⟩ :=
    cinfFormL2Inner_wedge_one_le_26b g (2 * d - (d + 1)) η_del
  set C : ℝ := C0 + 4 * C1 + 4 * C2 + 4 * (Cw1 + Cw2) * Cχ
  refine ⟨C, by positivity, fun α ↦ ?_⟩
  let β := lbMulCutoff E i (d + 1) ρ hρ hρ_sub α
  -- `dirichletInner β β = ‖β‖² + 2 (‖∂̄ β‖² + ‖∂̄* β‖²)` via `Δ_d = 2 Δ''`:
  have hdir_eq : (dirichletInner g (d + 1) β β).re =
      (cinfFormL2Inner g (d + 1) β β).re +
      2 * ((cinfFormL2Inner g (d + 2) (cinfDbar d M (d + 1) β) (cinfDbar d M (d + 1) β)).re +
        (cinfFormL2Inner g d (cinfDbarStar g d β) (cinfDbarStar g d β)).re) := by
    have hlap : cinfFormL2Inner g (d + 1) (cinfLaplacianDbar g (d + 1) β) β =
        cinfFormL2Inner g (d + 2) (cinfDbar d M (d + 1) β) (cinfDbar d M (d + 1) β) +
        cinfFormL2Inner g d (cinfDbarStar g d β) (cinfDbarStar g d β) := by
      have h1 : cinfFormL2Inner g (d + 1) (cinfDbarStar g (d + 1) (cinfDbar d M (d + 1) β)) β =
          cinfFormL2Inner g (d + 2) (cinfDbar d M (d + 1) β) (cinfDbar d M (d + 1) β) := by
        rw [← cinfFormL2Inner_conj_symm, ← cinfFormL2Inner_dbar_left, cinfFormL2Inner_conj_symm]
      have h2 : cinfFormL2Inner g (d + 1) (cinfDbar d M d (cinfDbarStar g d β)) β =
          cinfFormL2Inner g d (cinfDbarStar g d β) (cinfDbarStar g d β) :=
        cinfFormL2Inner_dbar_left g _ _
      dsimp only [cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
      rw [cinfFormL2Inner_add_left, h1, h2, add_comm]
    rw [dirichletInner_eq_laplacian, cinfFormL2Inner_add_left,
      (cinfLaplacianDeRham_eq_two_dbar g β).2.1, cinfFormL2Inner_smul_left, hlap]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    ring
  have hdbar_le :
      (cinfFormL2Inner g (d + 2) (cinfDbar d M (d + 1) β) (cinfDbar d M (d + 1) β)).re ≤
        2 * C1 * (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re +
        2 * Cw1 * Cχ * (lbL2Inner g E (d + 1) α α).re := by
    rw [cinfDbar_lbMulCutoff E i (d + 1) ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one α]
    have h1 := cinfFormL2Inner_add_le_26b g (d + 2)
      (lbMulCutoff E i (d + 2) ρ hρ hρ_sub (lbDbar E (d + 1) α))
      (CInfDifferentialForm.castDeg (by omega : 1 + (d + 1) = d + 2)
        (cinfWedge d M 1 (d + 1) (cinfDbar d M 0 (cinfZeroForm_26b ρ hρ))
          (lbMulCutoff E i (d + 1) χ hχ hχ_sub α)))
    have h2 := hC1 (lbDbar E (d + 1) α)
    have h3 := (hCw1 (lbMulCutoff E i (d + 1) χ hχ hχ_sub α)).trans
      (mul_le_mul_of_nonneg_left (hCχ α) hCw1_nn)
    nlinarith
  have hdbarStar_le :
      (cinfFormL2Inner g d (cinfDbarStar g d β) (cinfDbarStar g d β)).re ≤
        2 * C2 * (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re +
        2 * Cw2 * Cχ * (lbL2Inner g E (d + 1) α α).re := by
    have hk : d + 1 ≤ 2 * d := by omega
    rw [cinfDbarStar_lbMulCutoff g E i hk ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one α]
    have h1 := cinfFormL2Inner_sub_le_26b g d
      (lbMulCutoff E i d ρ hρ hρ_sub (lbDbarStar g E d α))
      (CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (d + 1) + 1) = d)
        (cinfHodgeStar g (2 * d - (d + 1) + 1)
          (CInfDifferentialForm.castDeg
            (by omega : 1 + (2 * d - (d + 1)) = 2 * d - (d + 1) + 1)
            (cinfWedge d M 1 (2 * d - (d + 1)) η_del
              (cinfHodgeStar g (d + 1) (lbMulCutoff E i (d + 1) χ hχ hχ_sub α))))))
    have h2 := hC2 (lbDbarStar g E d α)
    have hcast_in : ∀ {a b : ℕ} (h : a = b) (γ : CInfDifferentialForm d M a),
        (cinfFormL2Inner g b (CInfDifferentialForm.castDeg h γ)
          (CInfDifferentialForm.castDeg h γ)).re = (cinfFormL2Inner g a γ γ).re := by
      rintro a b rfl γ; simp [cinfCastDeg_rfl]
    have h3 : (cinfFormL2Inner g d
          (CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (d + 1) + 1) = d)
            (cinfHodgeStar g (2 * d - (d + 1) + 1)
              (CInfDifferentialForm.castDeg
                (by omega : 1 + (2 * d - (d + 1)) = 2 * d - (d + 1) + 1)
                (cinfWedge d M 1 (2 * d - (d + 1)) η_del
                  (cinfHodgeStar g (d + 1) (lbMulCutoff E i (d + 1) χ hχ hχ_sub α))))))
          (CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (d + 1) + 1) = d)
            (cinfHodgeStar g (2 * d - (d + 1) + 1)
              (CInfDifferentialForm.castDeg
                (by omega : 1 + (2 * d - (d + 1)) = 2 * d - (d + 1) + 1)
                (cinfWedge d M 1 (2 * d - (d + 1)) η_del
                  (cinfHodgeStar g (d + 1) (lbMulCutoff E i (d + 1) χ hχ hχ_sub α))))))).re ≤
        Cw2 * Cχ * (lbL2Inner g E (d + 1) α α).re := by
      rw [hcast_in, cinfFormL2Inner_hodgeStar_self_26b g (by omega : 2 * d - (d + 1) + 1 ≤ 2 * d)]
      calc (cinfFormL2Inner g (2 * d - (d + 1) + 1) _ _).re
          ≤ Cw2 * (cinfFormL2Inner g (2 * d - (d + 1))
              (cinfHodgeStar g (d + 1) (lbMulCutoff E i (d + 1) χ hχ hχ_sub α)) _).re :=
            hCw2 _
        _ = Cw2 * (cinfFormL2Inner g (d + 1) (lbMulCutoff E i (d + 1) χ hχ hχ_sub α) _).re := by
            rw [cinfFormL2Inner_hodgeStar_self_26b g hk]
        _ ≤ Cw2 * (Cχ * (lbL2Inner g E (d + 1) α α).re) :=
            mul_le_mul_of_nonneg_left (hCχ α) hCw2_nn
        _ = Cw2 * Cχ * (lbL2Inner g E (d + 1) α α).re := by ring
    nlinarith
  have h0 : (cinfFormL2Inner g (d + 1) β β).re ≤ C0 * (lbL2Inner g E (d + 1) α α).re := hC0 α
  have hnn0 : 0 ≤ (lbL2Inner g E (d + 1) α α).re := lbL2Inner_self_nonneg g E α
  have hnn1 : 0 ≤ (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re :=
    lbL2Inner_self_nonneg g E (lbDbar E (d + 1) α)
  have hnn2 : 0 ≤ (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re :=
    lbL2Inner_self_nonneg g E (lbDbarStar g E d α)
  have hK_nn : 0 ≤ 4 * (Cw1 + Cw2) * Cχ := by positivity
  have hC_ge0 : C0 + 4 * (Cw1 + Cw2) * Cχ ≤ C := by dsimp only [C]; linarith
  have hC_ge1 : 4 * C1 ≤ C := by dsimp only [C]; linarith
  have hC_ge2 : 4 * C2 ≤ C := by dsimp only [C]; linarith
  rw [hdir_eq]
  calc (cinfFormL2Inner g (d + 1) β β).re +
        2 * ((cinfFormL2Inner g (d + 2) (cinfDbar d M (d + 1) β) (cinfDbar d M (d + 1) β)).re +
          (cinfFormL2Inner g d (cinfDbarStar g d β) (cinfDbarStar g d β)).re)
      ≤ (C0 + 4 * (Cw1 + Cw2) * Cχ) * (lbL2Inner g E (d + 1) α α).re +
          4 * C1 * (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re +
          4 * C2 * (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re := by linarith
    _ ≤ C * (lbL2Inner g E (d + 1) α α).re +
          C * (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re +
          C * (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re := by gcongr
    _ = C * ((lbL2Inner g E (d + 1) α α).re +
          (lbL2Inner g E (d + 2) (lbDbar E (d + 1) α) (lbDbar E (d + 1) α)).re +
          (lbL2Inner g E d (lbDbarStar g E d α) (lbDbarStar g E d α)).re) := by ring

/-- **Bounded Localization from Twisted Energy Space `LbDbarEnergy` to `ManifoldH1 g (d + 1)`**! -/
def lbEnergyToManifoldH1 [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (i : Fin E.numOpens)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M)) :
    LbDbarEnergy hd g E hc hcurv →L[ℂ] ManifoldH1 g (d + 1) :=
  let hC := dirichletInner_lbMulCutoff_le hd g E i ρ hρ hρ_sub
  let C := Classical.choose hC
  let hC_nn : 0 ≤ C := (Classical.choose_spec hC).1
  let hC_le := (Classical.choose_spec hC).2
  let Ctot : ℝ := Real.sqrt (C * (1 / (2 * c) + 1))
  let pre : LbDbarEnergyPreForm hd g E hc hcurv →L[ℂ] ManifoldH1 g (d + 1) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub x.form)
        map_add' := fun x y ↦ by
          change smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub (x.form + y.form)) = _
          rw [map_add, map_add]
        map_smul' := fun a x ↦ by
          change smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub (a • x.form)) = _
          rw [map_smul, map_smul]; rfl }
      Ctot fun x ↦ by
        have hbkn := bochner_kodaira_nakano_ineq hd g E hcurv x.mem_bideg
        have hL2_le : (lbL2Inner g E (d + 1) x.form x.form).re ≤ (1 / (2 * c)) * ‖x‖ ^ 2 := by
          rw [LbDbarEnergyPreForm.norm_sq_eq, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have hsq : ‖smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub x.form)‖ ^ 2 ≤
            (Ctot * ‖x‖) ^ 2 := by
          rw [norm_smoothToH1_sq, mul_pow, Real.sq_sqrt (by positivity)]
          refine (hC_le x.form).trans ?_
          have hE : (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form)
              (lbDbar E (d + 1) x.form)).re +
              (lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d x.form)).re =
              ‖x‖ ^ 2 := (LbDbarEnergyPreForm.norm_sq_eq x).symm
          have hsum_le : (lbL2Inner g E (d + 1) x.form x.form).re +
              (lbL2Inner g E (d + 2) (lbDbar E (d + 1) x.form) (lbDbar E (d + 1) x.form)).re +
              (lbL2Inner g E d (lbDbarStar g E d x.form) (lbDbarStar g E d x.form)).re ≤
              (1 / (2 * c) + 1) * ‖x‖ ^ 2 := by linarith
          calc C * _ ≤ C * ((1 / (2 * c) + 1) * ‖x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_le hC_nn
            _ = C * (1 / (2 * c) + 1) * ‖x‖ ^ 2 := by ring
        change ‖smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub x.form)‖ ≤ Ctot * ‖x‖
        nlinarith [
          norm_nonneg (smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub x.form)),
          mul_nonneg (Real.sqrt_nonneg (C * (1 / (2 * c) + 1))) (norm_nonneg x)]
  pre.fromCompletion

lemma lbEnergyToManifoldH1_lbBidegToEnergy [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (i : Fin E.numOpens)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M))
    (α : LineBundleBidegreeForms E (d + 1) d) :
    lbEnergyToManifoldH1 hd g E hc hcurv i ρ hρ hρ_sub (lbBidegToEnergy hd g E hc hcurv α) =
      smoothToH1 g (d + 1) (lbMulCutoff E i (d + 1) ρ hρ hρ_sub α.val) :=
  ContinuousLinearMap.fromCompletion_apply_coe _
    (⟨α.val, α.property⟩ : LbDbarEnergyPreForm hd g E hc hcurv)

lemma manifoldH1ToL2_lbEnergyToManifoldH1 [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (i : Fin E.numOpens)
    (ρ : M → ℝ) (hρ : ∀ e, e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M))
    (w : LbDbarEnergy hd g E hc hcurv) :
    manifoldH1ToL2 g (d + 1) (lbEnergyToManifoldH1 hd g E hc hcurv i ρ hρ hρ_sub w) =
      lbL2ToManifoldL2 g E i (d + 1) ρ hρ hρ_sub (lbEnergyToL2 hd g E hc hcurv w) := by
  refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv) w
    (isClosed_eq ((manifoldH1ToL2 g (d + 1)).comp
      (lbEnergyToManifoldH1 hd g E hc hcurv i ρ hρ hρ_sub)).continuous
      ((lbL2ToManifoldL2 g E i (d + 1) ρ hρ hρ_sub).comp
        (lbEnergyToL2 hd g E hc hcurv)).continuous) fun α ↦ ?_
  rw [lbEnergyToManifoldH1_lbBidegToEnergy, manifoldH1ToL2_smoothToH1,
    lbEnergyToL2_lbBidegToEnergy, lbL2ToManifoldL2_lbSmoothToL2]

-- === SECTION 3C: Twisted Elliptic Data, Localization, Global Regularity, and Hörmander L² ===

/-- Constant-coefficient first-order Euclidean symbol of `∂̄` in direction `a : Fin (2 * d)`. -/
def dbarEucSymbolCLM (d k : ℕ) (a : Fin (2 * d)) :
    AltFiber d k →L[ℂ] AltFiber d (k + 1) :=
  let j : Fin d := ⟨a.val / 2, by omega⟩
  let c : ℂ := if a.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ altCoordEquiv d (k + 1)
        (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (c • dzBarForm d j) ((altCoordEquiv d k).symm v)))
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, altWedge_add_right, map_add, map_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, map_smul, altWedge_smul_right, altDomCast_smul_complex] }

/-- In Euclidean chart coordinates, `(∂̄ γ)_e(x) = ∑ a, dbarEucSymbolCLM d k a (∂_a γ_e x)`. -/
lemma cinfDbar_inEucChart (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (he : e ∈ atlas (Fin d → ℂ) M) (k : ℕ) (γ : CInfDifferentialForm d M k)
    {x : EucSpace (2 * d)} (hx : eucRealCoordEquiv d x ∈ e.target) :
    cinfFormInEucChart d (k + 1) e he (cinfDbar d M k γ) x =
      ∑ a : Fin (2 * d),
        dbarEucSymbolCLM d k a (eucPartial a (cinfFormInEucChart d k e he γ) x) := by
  have hγ_diff : DifferentiableAt ℝ (γ.inChart e he) (eucRealCoordEquiv d x) :=
    ((γ.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hpart : ∀ a : Fin (2 * d),
      (altCoordEquiv d k).symm (eucPartial a (cinfFormInEucChart d k e he γ) x) =
        fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x) (stdRealBasis d a) := fun a ↦ by
    let cR := (altCoordEquiv d k).toContinuousLinearMap.restrictScalars ℝ
    have hcomp : cinfFormInEucChart d k e he γ =
        cR ∘ γ.inChart e he ∘ eucRealCoordEquiv d := rfl
    have hfd : fderiv ℝ (cinfFormInEucChart d k e he γ) x =
        cR.comp ((fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)).comp
          (eucRealCoordEquiv d).toContinuousLinearMap) := by
      rw [hcomp]
      have h1 := ((cR.hasFDerivAt.comp (eucRealCoordEquiv d x) hγ_diff.hasFDerivAt).comp x
        (eucRealCoordEquiv d).toContinuousLinearMap.hasFDerivAt).fderiv
      exact h1
    dsimp only [eucPartial]
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (altCoordEquiv d k).symm (altCoordEquiv d k
      (fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)
        (eucRealCoordEquiv d (EuclideanSpace.single a (1 : ℝ))))) = _
    rw [(altCoordEquiv d k).symm_apply_apply, eucRealCoordEquiv_single]
  -- Pair indices `2 * j` and `2 * j + 1` in `Fin (2 * d)`:
  have hpair : ∀ F : Fin (2 * d) → AltFiber d (k + 1),
      (∑ a : Fin (2 * d), F a) =
        ∑ j : Fin d, (F ⟨2 * j.val, by omega⟩ + F ⟨2 * j.val + 1, by omega⟩) := fun F ↦ by
    let eqv : Fin d × Fin 2 ≃ Fin (2 * d) :=
      { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun a ↦ (⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩)
        left_inv := fun ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun ⟨a, ha⟩ ↦ by ext; dsimp; omega }
    rw [← Fintype.sum_equiv eqv (fun p ↦ F (eqv p)) F (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    rfl
  rw [hpair]
  dsimp only [cinfFormInEucChart]
  rw [cinfDbar_inChart_of_mem γ he hx, localDbar_eq_sum_dzBar hγ_diff, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2j_div : (2 * j.val) / 2 = j.val := by omega
  have h2j1_div : (2 * j.val + 1) / 2 = j.val := by omega
  have h2j_mod : (2 * j.val) % 2 = 0 := by omega
  have h2j1_mod : (2 * j.val + 1) % 2 = 1 := by omega
  change altCoordEquiv d (k + 1) (altDomCast _ (altWedge (dzBarForm d j)
      (localDzBar (γ.inChart e he) (eucRealCoordEquiv d x) j))) =
    altCoordEquiv d (k + 1) (altDomCast _ (altWedge _ _)) +
    altCoordEquiv d (k + 1) (altDomCast _ (altWedge _ _))
  rw [hpart ⟨2 * j.val, by omega⟩, hpart ⟨2 * j.val + 1, by omega⟩]
  simp only [h2j_div, h2j1_div, h2j_mod, h2j1_mod, ↓reduceIte, one_ne_zero]
  rw [← map_add, ← map_add]
  congr 2
  rw [altWedge_smul_left, altWedge_smul_left, ← altWedge_smul_right, ← altWedge_smul_right,
    ← altWedge_add_right]
  congr 1
  ext v
  change (1 / 2 : ℂ) * (fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)
      (stdRealBasis d ⟨2 * j.val, by omega⟩) v +
    Complex.I * fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)
      (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) v) =
    (1 / 2 : ℂ) * fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)
      (stdRealBasis d ⟨2 * j.val, by omega⟩) v +
    (Complex.I / 2 : ℂ) * fderiv ℝ (γ.inChart e he) (eucRealCoordEquiv d x)
      (stdRealBasis d ⟨2 * j.val + 1, by omega⟩) v
  ring

/-- Constant rank-one `ℝ`-CLM sending `w : AltFiber d k₂` to the `ℂ`-CLM `v ↦ v.ofLp I • w`. -/
def rankOneAltCLM (d k₁ k₂ : ℕ) (I : Fin k₁ ↪o Fin (2 * d)) :
    AltFiber d k₂ →L[ℝ] (AltFiber d k₁ →L[ℂ] AltFiber d k₂) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        LinearMap.mkContinuous
          { toFun := fun v ↦ v.ofLp I • w
            map_add' := fun v₁ v₂ ↦ by simp only [PiLp.add_apply, add_smul]
            map_smul' := fun c v ↦ by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
              mul_smul] }
          ‖w‖ fun v ↦ by
            change ‖v.ofLp I • w‖ ≤ ‖w‖ * ‖v‖
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v I) (norm_nonneg w)
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change v.ofLp I • (w₁ + w₂) = v.ofLp I • w₁ + v.ofLp I • w₂
        exact smul_add _ _ _
      map_smul' := fun r w ↦ ContinuousLinearMap.ext fun v ↦ by
        change v.ofLp I • (r • w) = r • (v.ofLp I • w)
        rw [← Complex.coe_smul r, ← Complex.coe_smul r, smul_comm] }
    1 fun w ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
      change ‖v.ofLp I • w‖ ≤ ‖w‖ * ‖v‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v I) (norm_nonneg w)

open Classical in
/-- Smooth local matrix representation of any pointwise-determined 0th-order operator
`K : CInfDifferentialForm d M k₁ →ₗ[ℂ] CInfDifferentialForm d M k₂` on `Metric.ball x₀ r_V`. -/
def zeroOrderChartOp [T2Space M]
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {k₁ k₂ : ℕ} {x₀ : EucSpace (2 * d)} {r_V : ℝ} (hr_V : 0 < r_V)
    (hcb : Metric.closedBall x₀ (2 * r_V) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (K : CInfDifferentialForm d M k₁ →ₗ[ℂ] CInfDifferentialForm d M k₂) :
    EucSpace (2 * d) → (AltFiber d k₁ →L[ℂ] AltFiber d k₂) :=
  let χb : ContDiffBump x₀ := ⟨r_V, 3 * r_V / 2, hr_V, by linarith⟩
  let hsub : ∀ I : Fin k₁ ↪o Fin (2 * d),
      tsupport (fun z : EucSpace (2 * d) ↦ (χb z : ℂ) • EuclideanSpace.single I (1 : ℂ)) ⊆
        (eucRealCoordEquiv d) ⁻¹' e.target := fun I z hz ↦ by
    have hz1 : z ∈ tsupport (χb : EucSpace (2 * d) → ℝ) :=
      closure_mono (fun y hy ↦ by
        rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [h0])) hz
    have hz2 : z ∈ Metric.closedBall x₀ (3 * r_V / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hz1
    exact hcb (Metric.closedBall_subset_closedBall (by linarith) hz2)
  let bForm : (Fin k₁ ↪o Fin (2 * d)) → CInfDifferentialForm d M k₁ := fun I ↦
    cinfFormOfChartCompactSupport e he k₁
      (fun z ↦ (χb z : ℂ) • EuclideanSpace.single I (1 : ℂ))
      ((Complex.ofRealCLM.contDiff.comp χb.contDiff).smul contDiff_const)
      (χb.hasCompactSupport.mono fun z hz h0 ↦ hz (by simp [h0]))
      (hsub I)
  fun x ↦ ∑ I : Fin k₁ ↪o Fin (2 * d),
    rankOneAltCLM d k₁ k₂ I (cinfFormInEucChart d k₂ e he (K (bForm I)) x)

lemma contDiffOn_zeroOrderChartOp [T2Space M]
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {k₁ k₂ : ℕ} {x₀ : EucSpace (2 * d)} {r_V : ℝ} (hr_V : 0 < r_V)
    (hcb : Metric.closedBall x₀ (2 * r_V) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (K : CInfDifferentialForm d M k₁ →ₗ[ℂ] CInfDifferentialForm d M k₂) :
    ContDiffOn ℝ ∞ (zeroOrderChartOp e he hr_V hcb K) (Metric.ball x₀ r_V) := by
  have hV_sub : Metric.ball x₀ r_V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun x hx ↦
    hcb (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx))
  dsimp only [zeroOrderChartOp]
  refine ContDiffOn.sum fun I _ ↦ (rankOneAltCLM d k₁ k₂ I).contDiff.comp_contDiffOn ?_
  let coordR := (altCoordEquiv d k₂).toContinuousLinearMap.restrictScalars ℝ
  exact (coordR.contDiff.comp_contDiffOn ((K _).contDiffOn e he)).comp
    (eucRealCoordEquiv d).contDiff.contDiffOn fun x hx ↦ hV_sub hx

lemma zeroOrderChartOp_apply [T2Space M]
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {k₁ k₂ : ℕ} {x₀ : EucSpace (2 * d)} {r_V : ℝ} (hr_V : 0 < r_V)
    (hcb : Metric.closedBall x₀ (2 * r_V) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (K : CInfDifferentialForm d M k₁ →ₗ[ℂ] CInfDifferentialForm d M k₂)
    (hpt : ∀ (γ : CInfDifferentialForm d M k₁) (x : EucSpace (2 * d)),
      x ∈ Metric.ball x₀ r_V → γ.inChart e he (eucRealCoordEquiv d x) = 0 →
        (K γ).inChart e he (eucRealCoordEquiv d x) = 0)
    (γ : CInfDifferentialForm d M k₁) {x : EucSpace (2 * d)} (hx : x ∈ Metric.ball x₀ r_V) :
    zeroOrderChartOp e he hr_V hcb K x (cinfFormInEucChart d k₁ e he γ x) =
      cinfFormInEucChart d k₂ e he (K γ) x := by
  classical
  let χb : ContDiffBump x₀ := ⟨r_V, 3 * r_V / 2, hr_V, by linarith⟩
  let hsub : ∀ I : Fin k₁ ↪o Fin (2 * d),
      tsupport (fun z : EucSpace (2 * d) ↦ (χb z : ℂ) • EuclideanSpace.single I (1 : ℂ)) ⊆
        (eucRealCoordEquiv d) ⁻¹' e.target := fun I z hz ↦ by
    have hz1 : z ∈ tsupport (χb : EucSpace (2 * d) → ℝ) :=
      closure_mono (fun y hy ↦ by
        rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [h0])) hz
    have hz2 : z ∈ Metric.closedBall x₀ (3 * r_V / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hz1
    exact hcb (Metric.closedBall_subset_closedBall (by linarith) hz2)
  let bForm : (Fin k₁ ↪o Fin (2 * d)) → CInfDifferentialForm d M k₁ := fun I ↦
    cinfFormOfChartCompactSupport e he k₁
      (fun z ↦ (χb z : ℂ) • EuclideanSpace.single I (1 : ℂ))
      ((Complex.ofRealCLM.contDiff.comp χb.contDiff).smul contDiff_const)
      (χb.hasCompactSupport.mono fun z hz h0 ↦ hz (by simp [h0]))
      (hsub I)
  let v := cinfFormInEucChart d k₁ e he γ x
  let δ : CInfDifferentialForm d M k₁ := γ - ∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • bForm I
  have hδ0 : δ.inChart e he (eucRealCoordEquiv d x) = 0 := by
    have h1 : χb x = 1 := χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    have hb_e : ∀ I, cinfFormInEucChart d k₁ e he (bForm I) x =
        EuclideanSpace.single I (1 : ℂ) := fun I ↦ by
      have h := congrFun (cinfFormInEucChart_ofChartCompactSupport e he k₁
        (fun z ↦ (χb z : ℂ) • EuclideanSpace.single I (1 : ℂ))
        ((Complex.ofRealCLM.contDiff.comp χb.contDiff).smul contDiff_const)
        (χb.hasCompactSupport.mono fun z hz h0 ↦ hz (by simp [h0])) (hsub I)) x
      simpa [bForm, h1] using h
    have hv_eq : ∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • EuclideanSpace.single I (1 : ℂ) = v := by
      ext J
      simp [EuclideanSpace.single, Pi.single_apply]
    have hsum_e : (∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • bForm I).inChart e he
          (eucRealCoordEquiv d x) = γ.inChart e he (eucRealCoordEquiv d x) := by
      apply (altCoordEquiv d k₁).injective
      change altCoordEquiv d k₁ _ = v
      rw [CInfDifferentialForm.inChart_sum, map_sum]
      conv_lhs =>
        arg 2; ext I
        rw [CInfDifferentialForm.inChart_smul, map_smul]
        change v.ofLp I • cinfFormInEucChart d k₁ e he (bForm I) x
        rw [hb_e I]
      exact hv_eq
    change γ.inChart e he (eucRealCoordEquiv d x) -
        (∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • bForm I).inChart e he (eucRealCoordEquiv d x) = 0
    rw [hsum_e, sub_self]
  have hKδ : (K δ).inChart e he (eucRealCoordEquiv d x) = 0 := hpt δ x hx hδ0
  have hK_eq : (K γ).inChart e he (eucRealCoordEquiv d x) =
      (∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • K (bForm I)).inChart e he
        (eucRealCoordEquiv d x) := by
    have hsub : K δ = K γ - ∑ I : Fin k₁ ↪o Fin (2 * d), v.ofLp I • K (bForm I) := by
      dsimp only [δ]; rw [map_sub, map_sum]; congr 1
      exact Finset.sum_congr rfl fun I _ ↦ map_smul K _ _
    rw [hsub] at hKδ
    exact sub_eq_zero.mp hKδ
  change (∑ I : Fin k₁ ↪o Fin (2 * d),
      rankOneAltCLM d k₁ k₂ I (cinfFormInEucChart d k₂ e he (K (bForm I)) x)) v = _
  rw [sum_apply]
  dsimp only [cinfFormInEucChart]
  rw [hK_eq, CInfDifferentialForm.inChart_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [CInfDifferentialForm.inChart_smul, map_smul]
  rfl

/-- 0th-order operator `K₁(γ) = ⋆(θ ∧ ⋆γ)` from degree `d + 1` to degree `d` (`1 ≤ d`). -/
def lbTwistZeroK1 (hd : 1 ≤ d) (g : KahlerManifoldMetric d M)
    (θ : CInfDifferentialForm d M 1) :
    CInfDifferentialForm d M (d + 1) →ₗ[ℂ] CInfDifferentialForm d M d :=
  { toFun := fun γ ↦ CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (d + 1) + 1) = d)
      (cinfHodgeStar g (2 * d - (d + 1) + 1)
        (CInfDifferentialForm.castDeg (by omega : 1 + (2 * d - (d + 1)) = 2 * d - (d + 1) + 1)
          (cinfWedge d M 1 (2 * d - (d + 1)) θ (cinfHodgeStar g (d + 1) γ))))
    map_add' := fun γ₁ γ₂ ↦ by
      rw [map_add, cinfWedge_add_right, map_add, map_add, map_add]
    map_smul' := fun c γ ↦ by
      simp only [RingHom.id_apply, map_smul, cinfWedge_smul_right] }

lemma lbTwistZeroK1_pointwise (hd : 1 ≤ d) (g : KahlerManifoldMetric d M)
    (θ : CInfDifferentialForm d M 1)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {γ : CInfDifferentialForm d M (d + 1)} {w : Fin d → ℂ} (hw : w ∈ e.target)
    (hγ0 : γ.inChart e he w = 0) :
    (lbTwistZeroK1 hd g θ γ).inChart e he w = 0 := by
  dsimp only [lbTwistZeroK1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CInfDifferentialForm.inChart_castDeg, cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw,
    CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
    cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw, hγ0, map_zero,
    altWedge_zero_right_form, map_zero, map_zero, map_zero]

/-- 0th-order operator `K₂(γ) = ⋆(θ ∧ ⋆γ)` from degree `d + 2` to degree `d + 1` (zero if `d = 1`).
-/
def lbTwistZeroK2 (g : KahlerManifoldMetric d M) (θ : CInfDifferentialForm d M 1) :
    CInfDifferentialForm d M (d + 2) →ₗ[ℂ] CInfDifferentialForm d M (d + 1) :=
  if h : d + 2 ≤ 2 * d then
    { toFun := fun γ ↦
        CInfDifferentialForm.castDeg (by omega : 2 * d - (2 * d - (d + 2) + 1) = d + 1)
          (cinfHodgeStar g (2 * d - (d + 2) + 1)
            (CInfDifferentialForm.castDeg (by omega : 1 + (2 * d - (d + 2)) = 2 * d - (d + 2) + 1)
              (cinfWedge d M 1 (2 * d - (d + 2)) θ (cinfHodgeStar g (d + 2) γ))))
      map_add' := fun γ₁ γ₂ ↦ by
        rw [map_add, cinfWedge_add_right, map_add, map_add, map_add]
      map_smul' := fun c γ ↦ by
        simp only [RingHom.id_apply, map_smul, cinfWedge_smul_right] }
  else 0

lemma lbTwistZeroK2_pointwise (g : KahlerManifoldMetric d M) (θ : CInfDifferentialForm d M 1)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {γ : CInfDifferentialForm d M (d + 2)} {w : Fin d → ℂ} (hw : w ∈ e.target)
    (hγ0 : γ.inChart e he w = 0) :
    (lbTwistZeroK2 g θ γ).inChart e he w = 0 := by
  by_cases h : d + 2 ≤ 2 * d
  · dsimp only [lbTwistZeroK2]
    simp only [h, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    rw [CInfDifferentialForm.inChart_castDeg, cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw,
      CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
      cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw, hγ0, map_zero,
      altWedge_zero_right_form, map_zero, map_zero, map_zero]
  · simp [lbTwistZeroK2, h]

/-- Smoothness of `eucPartial a M` on an open set `V` for `C^∞` matrix-valued `M`. -/
lemma eucPartial_contDiffOn_open {m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Set (EucSpace m)} (hV : IsOpen V)
    {F : EucSpace m → W} (hF : ContDiffOn ℝ ∞ F V) (a : Fin m) :
    ContDiffOn ℝ ∞ (eucPartial a F) V := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F V) V := hF.fderivWithin hV.uniqueDiffOn (by simp)
  have hev : ContDiffOn ℝ ∞
      (fun x ↦ ContinuousLinearMap.apply ℝ W (EuclideanSpace.single a (1 : ℝ))
        (fderivWithin ℝ F V x)) V :=
    (ContinuousLinearMap.apply ℝ W (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd
  exact hev.congr fun x hx ↦ by
    change eucPartial a F x = fderivWithin ℝ F V x (EuclideanSpace.single a (1 : ℝ))
    rw [eucPartial, fderivWithin_of_isOpen hV hx]

/-- Product rule for `eucPartial a (fun y ↦ A y (u y)) x` where `A` is `ℂ`-CLM-valued. -/
private lemma eucPartial_clm_apply_26b {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : EucSpace m → (V →L[ℂ] W)} {u : EucSpace m → V} {x : EucSpace m}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x) (a : Fin m) :
    eucPartial a (fun y ↦ A y (u y)) x =
      (eucPartial a A x) (u x) + A x (eucPartial a u x) := by
  let ev : (V →L[ℂ] W) →L[ℝ] V →L[ℝ] W :=
    LinearMap.mkContinuous₂
      { toFun := fun T ↦ T.restrictScalars ℝ
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
      1 fun T v ↦ by simpa using T.le_opNorm v
  have hcomp : (fun y ↦ A y (u y)) = (fun p : (V →L[ℂ] W) × V ↦ ev p.1 p.2) ∘ fun y ↦ (A y, u y) :=
    rfl
  have hhas := (ev.isBoundedBilinearMap.hasFDerivAt (A x, u x)).comp x
    (hA.hasFDerivAt.prodMk hu.hasFDerivAt)
  dsimp only [eucPartial]
  rw [hcomp, hhas.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, ev, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact add_comm _ _

/-- **Twisted Chart-Local Elliptic Data `lbChartEllipticDataOn`** for `2 • lbLaplacianDbar` on
`V = Metric.ball x₀ (r / 2)` inside a trivializing chart `(i, e)`! -/
def lbChartEllipticDataOn [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {x₀ : EucSpace (2 * d)} {r : ℝ} (hr : 0 < r)
    (hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (χ : M → ℝ) (hχ : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (χ ∘ e'.symm) e'.target)
    (hχ_sub : tsupport χ ⊆ (E.cover i : Set M)) :
    ScalarEllipticData (2 * d) (AltFiber d (d + 1)) (Metric.ball x₀ (r / 2)) :=
  let V : Set (EucSpace (2 * d)) := Metric.ball x₀ (r / 2)
  let hV_sub : V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun x hx ↦
    hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
  let hcb_half : Metric.closedBall x₀ (2 * (r / 2)) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  let L0 := chartEllipticDataOn g e he (d + 1) V hV_sub
  let φ_cut := lbWeightValCutoff E i χ
  let hφ_cut : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (φ_cut ∘ e'.symm) e'.target :=
    fun e' he' ↦ lbWeightValCutoff_smooth E i hχ hχ_sub e' he'
  let θ : CInfDifferentialForm d M 1 := cinfDel d M 0 (cinfZeroForm_26b φ_cut hφ_cut)
  let M1 := zeroOrderChartOp e he (by positivity : 0 < r / 2) hcb_half (lbTwistZeroK1 hd g θ)
  let M2 := zeroOrderChartOp e he (by positivity : 0 < r / 2) hcb_half (lbTwistZeroK2 g θ)
  let hM1_cd : ContDiffOn ℝ ∞ M1 V := contDiffOn_zeroOrderChartOp e he _ hcb_half _
  let hM2_cd : ContDiffOn ℝ ∞ M2 V := contDiffOn_zeroOrderChartOp e he _ hcb_half _
  let compL (a : Fin (2 * d)) :
      (AltFiber d (d + 1) →L[ℂ] AltFiber d d) →L[ℝ]
        (AltFiber d (d + 1) →L[ℂ] AltFiber d (d + 1)) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (dbarEucSymbolCLM d d a).comp T
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun v ↦ by simp
        map_smul' := fun s T ↦ ContinuousLinearMap.ext fun v ↦ by
          change (dbarEucSymbolCLM d d a) (s • T v) = s • (dbarEucSymbolCLM d d a) (T v)
          rw [← Complex.coe_smul s, ← Complex.coe_smul s, map_smul] }
      ‖dbarEucSymbolCLM d d a‖ fun T ↦ (dbarEucSymbolCLM d d a).opNorm_comp_le T
  let compR (a : Fin (2 * d)) :
      (AltFiber d (d + 2) →L[ℂ] AltFiber d (d + 1)) →L[ℝ]
        (AltFiber d (d + 1) →L[ℂ] AltFiber d (d + 1)) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.comp (dbarEucSymbolCLM d (d + 1) a)
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun v ↦ by simp
        map_smul' := fun s T ↦ ContinuousLinearMap.ext fun v ↦ rfl }
      ‖dbarEucSymbolCLM d (d + 1) a‖ fun T ↦ by
        change ‖T.comp (dbarEucSymbolCLM d (d + 1) a)‖ ≤ ‖dbarEucSymbolCLM d (d + 1) a‖ * ‖T‖
        exact (T.opNorm_comp_le (dbarEucSymbolCLM d (d + 1) a)).trans_eq (mul_comm _ _)
  { Ginv := L0.Ginv
    Ginv_smooth := L0.Ginv_smooth
    Ginv_symm := L0.Ginv_symm
    Ginv_pos := L0.Ginv_pos
    B := fun a x ↦ L0.B a x + (2 : ℝ) • (compL a (M1 x) + compR a (M2 x))
    B_smooth := fun a ↦ (L0.B_smooth a).add
      ((contDiffOn_const (c := (2 : ℝ))).smul (((compL a).contDiff.comp_contDiffOn hM1_cd).add
        ((compR a).contDiff.comp_contDiffOn hM2_cd)))
    C := fun x ↦ L0.C x + (2 : ℝ) • ∑ a : Fin (2 * d), compL a (eucPartial a M1 x)
    C_smooth := L0.C_smooth.add ((contDiffOn_const (c := (2 : ℝ))).smul
      (ContDiffOn.sum (s := Finset.univ) fun a _ ↦
        (compL a).contDiff.comp_contDiffOn
          (eucPartial_contDiffOn_open Metric.isOpen_ball hM1_cd a))) }

/-- **Exact Twisted Principal-Plus-Lower-Order Local Identity**:
On `V = Metric.ball x₀ (r / 2)` where `ρ ≡ 1` and `χ ≡ 1` on a neighborhood of `V`,
`2 • (lbLaplacianDbar g E (d + 1) α)_{i,e}(x) = (lbChartEllipticDataOn ...).apply (ρ · α_i)_e x`!
-/
lemma lbLaplacianDbar_inEucChart_eq_apply [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {x₀ : EucSpace (2 * d)} {r : ℝ} (hr : 0 < r)
    (hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ (E.cover i : Set M))
    (hρ_one : ∀ y ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)), ρ y = 1)
    (χ : M → ℝ) (hχ : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (χ ∘ e'.symm) e'.target)
    (hχ_sub : tsupport χ ⊆ (E.cover i : Set M))
    {V_χ : Set M} (hVχ_open : IsOpen V_χ) (hVχ_sub : tsupport ρ ⊆ V_χ)
    (hχ_one : ∀ x ∈ V_χ, χ x = 1)
    (α : LineBundleCInfForm E (d + 1)) {x : EucSpace (2 * d)} (hx : x ∈ Metric.ball x₀ (r / 2)) :
    (2 : ℂ) • altCoordEquiv d (d + 1)
        ((lbLaplacianDbar g E (d + 1) α).inChart i e he (eucRealCoordEquiv d x)) =
      (lbChartEllipticDataOn hd g E i e he hr hcb χ hχ hχ_sub).apply
        (cinfFormInEucChart d (d + 1) e he (lbMulCutoff E i (d + 1) ρ hρ hρ_sub α)) x := by
  classical
  let V : Set (EucSpace (2 * d)) := Metric.ball x₀ (r / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_sub : V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun z hz ↦
    hcb (by rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall]; linarith)
  have hcb_half : Metric.closedBall x₀ (2 * (r / 2)) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  let W_V : Set (Fin d → ℂ) := eucRealCoordEquiv d '' V
  have hWV_open : IsOpen W_V := (eucRealCoordEquiv d).toHomeomorph.isOpenMap _ hV_open
  have hWV_tgt : W_V ⊆ e.target := by rintro _ ⟨z, hz, rfl⟩; exact hV_sub hz
  have hWV_ρ1 : ∀ w ∈ W_V, ρ (e.symm w) = 1 := fun w hw ↦ hρ_one _ ⟨w, hw, rfl⟩
  have hWV_tsupp : ∀ w ∈ W_V, e.symm w ∈ tsupport ρ := fun w hw ↦
    subset_closure (by rw [Function.mem_support, hWV_ρ1 w hw]; exact one_ne_zero)
  have hWV_cov : ∀ w ∈ W_V, e.symm w ∈ E.cover i := fun w hw ↦ hρ_sub (hWV_tsupp w hw)
  have hWV_Vχ : ∀ w ∈ W_V, e.symm w ∈ V_χ := fun w hw ↦ hVχ_sub (hWV_tsupp w hw)
  let w₀ := eucRealCoordEquiv d x
  have hw₀ : w₀ ∈ W_V := ⟨x, hx, rfl⟩
  have hw₀_t : w₀ ∈ e.target := hWV_tgt hw₀
  have hw₀_i : e.symm w₀ ∈ E.cover i := hWV_cov w₀ hw₀
  let φ_cut := lbWeightValCutoff E i χ
  have hφ_cut : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (φ_cut ∘ e'.symm) e'.target :=
    fun e' he' ↦ lbWeightValCutoff_smooth E i hχ hχ_sub e' he'
  let θ : CInfDifferentialForm d M 1 := cinfDel d M 0 (cinfZeroForm_26b φ_cut hφ_cut)
  let β := lbMulCutoff E i (d + 1) ρ hρ hρ_sub α
  let K1 := lbTwistZeroK1 hd g θ
  let K2 := lbTwistZeroK2 g θ
  -- On `W_V`, `∂̄ ρ = 0` and `∂ ρ = 0`:
  have hρ_ev : ∀ w ∈ W_V, (cinfZeroForm_26b ρ hρ).inChart e he =ᶠ[𝓝 w]
      fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ) := fun w hw ↦ by
    filter_upwards [hWV_open.mem_nhds hw] with z hz
    change (if z ∈ e.target then _ else 0) = _
    simp [hWV_tgt hz, hWV_ρ1 z hz]
  have hdbar_ρ : ∀ w ∈ W_V, (cinfDbar d M 0 (cinfZeroForm_26b ρ hρ)).inChart e he w = 0 :=
    fun w hw ↦ by
      rw [cinfDbar_inChart_of_mem _ he (hWV_tgt hw), localDbar_eq_of_eventuallyEq (hρ_ev w hw)]
      have hc : DifferentiableAt ℝ (fun _ : Fin d → ℂ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ)) w :=
        differentiableAt_const _
      rw [localDbar_eq_sum_dzBar hc]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : localDzBar (fun _ : Fin d → ℂ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ)) w j = 0 := by
        ext v; simp [localDzBar]
      rw [h0, altWedge_zero_right_form, map_zero]
  have hdel_ρ : ∀ w ∈ W_V, (cinfDel d M 0 (cinfZeroForm_26b ρ hρ)).inChart e he w = 0 :=
    fun w hw ↦ by
      rw [cinfDel_inChart_of_mem _ he (hWV_tgt hw), localDel_eq_of_eventuallyEq (hρ_ev w hw)]
      have hc : DifferentiableAt ℝ (fun _ : Fin d → ℂ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ)) w :=
        differentiableAt_const _
      rw [localDel_eq_sum_dz hc]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : localDz (fun _ : Fin d → ℂ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (1 : ℂ)) w j = 0 := by
        ext v; simp [localDz]
      rw [h0, altWedge_zero_right_form, map_zero]
  -- Step 1: On `W_V`, `cinfDbar (d + 1) β = (lbDbar (d + 1) α)_i`:
  have hβ_dbar_on : ∀ w ∈ W_V,
      (cinfDbar d M (d + 1) β).inChart e he w =
        (lbMulCutoff E i (d + 2) ρ hρ hρ_sub (lbDbar E (d + 1) α)).inChart e he w := fun w hw ↦ by
    rw [cinfDbar_lbMulCutoff E i (d + 1) ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one α,
      CInfDifferentialForm.inChart_add, CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
      hdbar_ρ w hw, altWedge_zero_left_form, map_zero, add_zero]
  -- Step 2: On `W_V`, `cinfDbarStar g d β = (lbDbarStar g E d α)_i - K1 β`:
  have hβ_dbarStar_on : ∀ w ∈ W_V,
      (cinfDbarStar g d β).inChart e he w =
        (lbMulCutoff E i d ρ hρ hρ_sub (lbDbarStar g E d α)).inChart e he w -
        (K1 β).inChart e he w := fun w hw ↦ by
    have hk : d + 1 ≤ 2 * d := by omega
    rw [cinfDbarStar_lbMulCutoff g E i hk ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one α]
    change _ - (CInfDifferentialForm.castDeg _ _).inChart e he w = _
    congr 1
    dsimp only [K1, lbTwistZeroK1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
      cinfHodgeStar_inChart_of_mem (by omega) g _ e he (hWV_tgt hw),
      cinfHodgeStar_inChart_of_mem (by omega) g _ e he (hWV_tgt hw),
      CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
      cinfWedge_inChart, cinfWedge_inChart,
      cinfHodgeStar_inChart_of_mem hk g _ e he (hWV_tgt hw),
      cinfHodgeStar_inChart_of_mem hk g _ e he (hWV_tgt hw),
      CInfDifferentialForm.inChart_add, hdel_ρ w hw, zero_add,
      cinfSmulFun_inChart_of_mem _ _ _ _ (hWV_tgt hw), hWV_ρ1 w hw, Complex.ofReal_one, one_smul,
      lbMulCutoff_inChart_of_mem E i (d + 1) χ hχ hχ_sub α he (hWV_tgt hw) (hWV_cov w hw),
      lbMulCutoff_inChart_of_mem E i (d + 1) ρ hρ hρ_sub α he (hWV_tgt hw) (hWV_cov w hw),
      hχ_one (e.symm w) (hWV_Vχ w hw), hWV_ρ1 w hw]
  -- Step 3: At `w₀`, `∂̄ (∂̄* β) = (∂̄_E ∂̄*_E α)_i - ∂̄(K1 β)`:
  have hterm1 : (cinfDbar d M d (cinfDbarStar g d β)).inChart e he w₀ =
      (lbDbar E d (lbDbarStar g E d α)).inChart i e he w₀ -
      (cinfDbar d M d (K1 β)).inChart e he w₀ := by
    have hev : (cinfDbarStar g d β).inChart e he =ᶠ[𝓝 w₀]
        (lbMulCutoff E i d ρ hρ hρ_sub (lbDbarStar g E d α) - K1 β).inChart e he := by
      filter_upwards [hWV_open.mem_nhds hw₀] with z hz
      exact hβ_dbarStar_on z hz
    rw [cinfDbar_inChart_of_mem _ he hw₀_t, localDbar_eq_of_eventuallyEq hev,
      ← cinfDbar_inChart_of_mem _ he hw₀_t, map_sub]
    change (cinfDbar d M d (lbMulCutoff E i d ρ hρ hρ_sub (lbDbarStar g E d α))).inChart e he w₀ -
        (cinfDbar d M d (K1 β)).inChart e he w₀ = _
    congr 1
    rw [cinfDbar_lbMulCutoff E i d ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one _,
      CInfDifferentialForm.inChart_add, CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
      hdbar_ρ w₀ hw₀, altWedge_zero_left_form, map_zero, add_zero,
      lbMulCutoff_inChart_of_mem E i (d + 1) ρ hρ hρ_sub _ he hw₀_t hw₀_i,
      hWV_ρ1 w₀ hw₀, Complex.ofReal_one, one_smul]
  -- Step 4: At `w₀`, `∂̄* (∂̄ β) = (∂̄*_E ∂̄_E α)_i - K2 (∂̄ β)`:
  have hterm2 : (cinfDbarStar g (d + 1) (cinfDbar d M (d + 1) β)).inChart e he w₀ =
      (lbDbarStar g E (d + 1) (lbDbar E (d + 1) α)).inChart i e he w₀ -
      (K2 (cinfDbar d M (d + 1) β)).inChart e he w₀ := by
    by_cases hk2 : d + 2 ≤ 2 * d
    · have hev : (cinfDbar d M (d + 1) β).inChart e he =ᶠ[𝓝 w₀]
          (lbMulCutoff E i (d + 2) ρ hρ hρ_sub (lbDbar E (d + 1) α)).inChart e he := by
        filter_upwards [hWV_open.mem_nhds hw₀] with z hz; exact hβ_dbar_on z hz
      have hev_st : (cinfHodgeStar g (d + 2) (cinfDbar d M (d + 1) β)).inChart e he =ᶠ[𝓝 w₀]
          (cinfHodgeStar g (d + 2)
            (lbMulCutoff E i (d + 2) ρ hρ hρ_sub (lbDbar E (d + 1) α))).inChart e he := by
        filter_upwards [hWV_open.mem_nhds hw₀, hev] with z hz hz_eq
        rw [cinfHodgeStar_inChart_of_mem hk2 g _ e he (hWV_tgt hz),
          cinfHodgeStar_inChart_of_mem hk2 g _ e he (hWV_tgt hz), hz_eq]
      rw [cinfDbarStar_inChart_of_mem hk2 g _ he hw₀_t, cinfDel_inChart_of_mem _ he hw₀_t,
        localDel_eq_of_eventuallyEq hev_st, ← cinfDel_inChart_of_mem _ he hw₀_t,
        ← cinfDbarStar_inChart_of_mem hk2 g _ he hw₀_t,
        cinfDbarStar_lbMulCutoff g E i hk2 ρ hρ hρ_sub χ hχ hχ_sub hVχ_open hVχ_sub hχ_one _]
      change (lbMulCutoff E i (d + 1) ρ hρ hρ_sub
          (lbDbarStar g E (d + 1) (lbDbar E (d + 1) α))).inChart e he w₀ -
          (CInfDifferentialForm.castDeg _ _).inChart e he w₀ = _
      congr 1
      · rw [lbMulCutoff_inChart_of_mem E i (d + 1) ρ hρ hρ_sub _ he hw₀_t hw₀_i,
          hWV_ρ1 w₀ hw₀, Complex.ofReal_one, one_smul]
      · dsimp only [K2, lbTwistZeroK2]
        simp only [hk2, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        rw [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
          cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw₀_t,
          cinfHodgeStar_inChart_of_mem (by omega) g _ e he hw₀_t,
          CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
          cinfWedge_inChart, cinfWedge_inChart,
          cinfHodgeStar_inChart_of_mem hk2 g _ e he hw₀_t,
          cinfHodgeStar_inChart_of_mem hk2 g _ e he hw₀_t,
          CInfDifferentialForm.inChart_add, hdel_ρ w₀ hw₀, zero_add,
          cinfSmulFun_inChart_of_mem _ _ _ _ hw₀_t, hWV_ρ1 w₀ hw₀, Complex.ofReal_one, one_smul,
          hβ_dbar_on w₀ hw₀,
          lbMulCutoff_inChart_of_mem E i (d + 2) χ hχ hχ_sub _ he hw₀_t hw₀_i,
          lbMulCutoff_inChart_of_mem E i (d + 2) ρ hρ hρ_sub _ he hw₀_t hw₀_i,
          hχ_one (e.symm w₀) (hWV_Vχ w₀ hw₀), hWV_ρ1 w₀ hw₀]
    · simp [cinfDbarStar, lbDbarStar, K2, lbTwistZeroK2, hk2]
  -- Step 5: Combine `2 Δ''_E α = Δ_d β + 2 ∂̄(K1 β) + 2 K2(∂̄ β)` at `w₀`!
  have hcomb : (2 : ℂ) • (lbLaplacianDbar g E (d + 1) α).inChart i e he w₀ =
      (cinfLaplacianDeRham g (d + 1) β).inChart e he w₀ +
      (2 : ℂ) • (cinfDbar d M d (K1 β)).inChart e he w₀ +
      (2 : ℂ) • (K2 (cinfDbar d M (d + 1) β)).inChart e he w₀ := by
    rw [(cinfLaplacianDeRham_eq_two_dbar g β).2.1, CInfDifferentialForm.inChart_smul]
    dsimp only [lbLaplacianDbar, cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [LineBundleCInfForm.inChart_add, CInfDifferentialForm.inChart_add, hterm1, hterm2,
      smul_add, smul_add, smul_sub, smul_sub]
    abel
  -- Step 6: Evaluate each term in Euclidean coordinates using `dbarEucSymbolCLM`:
  rw [← map_smul, hcomb, map_add, map_add, map_smul, map_smul]
  change cinfFormInEucChart d (d + 1) e he (cinfLaplacianDeRham g (d + 1) β) x +
      (2 : ℂ) • cinfFormInEucChart d (d + 1) e he (cinfDbar d M d (K1 β)) x +
      (2 : ℂ) • cinfFormInEucChart d (d + 1) e he (K2 (cinfDbar d M (d + 1) β)) x = _
  rw [cinfLaplacianDeRham_inEucChart_eq_apply g e he (d + 1) β (hV_sub hx)]
  let M1 := zeroOrderChartOp e he (by positivity : 0 < r / 2) hcb_half K1
  let M2 := zeroOrderChartOp e he (by positivity : 0 < r / 2) hcb_half K2
  have hM1_cd : ContDiffOn ℝ ∞ M1 V := contDiffOn_zeroOrderChartOp e he _ hcb_half K1
  have hβe_cd : ContDiffOn ℝ ∞ (cinfFormInEucChart d (d + 1) e he β) V := by
    let coordR := (altCoordEquiv d (d + 1)).toContinuousLinearMap.restrictScalars ℝ
    exact (coordR.contDiff.comp_contDiffOn (β.contDiffOn e he)).comp
      (eucRealCoordEquiv d).contDiff.contDiffOn fun z hz ↦ hV_sub hz
  have hM1_apply : ∀ z ∈ V,
      cinfFormInEucChart d d e he (K1 β) z = M1 z (cinfFormInEucChart d (d + 1) e he β z) :=
    fun z hz ↦ (zeroOrderChartOp_apply e he _ hcb_half K1
      (fun γ y hy h0 ↦ lbTwistZeroK1_pointwise hd g θ e he (hV_sub hy) h0) β hz).symm
  have hK1_dbar : cinfFormInEucChart d (d + 1) e he (cinfDbar d M d (K1 β)) x =
      (∑ a : Fin (2 * d), dbarEucSymbolCLM d d a (M1 x
        (eucPartial a (cinfFormInEucChart d (d + 1) e he β) x))) +
      (∑ a : Fin (2 * d), dbarEucSymbolCLM d d a
        ((eucPartial a M1 x) (cinfFormInEucChart d (d + 1) e he β x))) := by
    rw [cinfDbar_inEucChart e he d (K1 β) hw₀_t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hev : cinfFormInEucChart d d e he (K1 β) =ᶠ[𝓝 x]
        fun z ↦ M1 z (cinfFormInEucChart d (d + 1) e he β z) := by
      filter_upwards [hV_open.mem_nhds hx] with z hz; exact hM1_apply z hz
    have hfd : eucPartial a (cinfFormInEucChart d d e he (K1 β)) x =
        eucPartial a (fun z ↦ M1 z (cinfFormInEucChart d (d + 1) e he β z)) x := by
      dsimp only [eucPartial]; rw [hev.fderiv_eq]
    rw [hfd, eucPartial_clm_apply_26b
        ((hM1_cd.contDiffAt (hV_open.mem_nhds hx)).differentiableAt (by simp))
        ((hβe_cd.contDiffAt (hV_open.mem_nhds hx)).differentiableAt (by simp)) a,
      map_add]
    exact add_comm _ _
  have hK2_dbar : cinfFormInEucChart d (d + 1) e he (K2 (cinfDbar d M (d + 1) β)) x =
      ∑ a : Fin (2 * d), M2 x (dbarEucSymbolCLM d (d + 1) a
        (eucPartial a (cinfFormInEucChart d (d + 1) e he β) x)) := by
    rw [← zeroOrderChartOp_apply e he _ hcb_half K2
        (fun γ y hy h0 ↦ lbTwistZeroK2_pointwise g θ e he (hV_sub hy) h0)
        (cinfDbar d M (d + 1) β) hx,
      cinfDbar_inEucChart e he (d + 1) β hw₀_t, map_sum]
  rw [hK1_dbar, hK2_dbar]
  dsimp only [lbChartEllipticDataOn, chartEllipticDataOn, ScalarEllipticData.apply]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Complex.coe_smul (2 : ℝ),
    Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  norm_num
  abel

open Classical in
/-- Compactly supported smooth line-bundle test form lifted from Euclidean chart `e` into
trivialization `E.cover i`! -/
def lbFormOfChartCompactSupport [T2Space M]
    (E : HermHolLineBundle d M) (i : Fin E.numOpens)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * d) → AltFiber d k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (hφ_cov : e.symm '' (eucRealCoordEquiv d '' tsupport φ) ⊆ (E.cover i : Set M)) :
    LineBundleCInfForm E k :=
  let ψ₀ := cinfFormOfChartCompactSupport e he k φ hφ_cd hφ_supp hφ_sub
  let K_M : Set M := e.symm '' (eucRealCoordEquiv d '' tsupport φ)
  have hK_tgt : eucRealCoordEquiv d '' tsupport φ ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact hφ_sub hx
  have hK_cpt : IsCompact K_M :=
    (hφ_supp.isCompact.image (eucRealCoordEquiv d).continuous).image_of_continuousOn
      (e.continuousOn_symm.mono hK_tgt)
  { inChart := fun j e' he' w ↦
      if w ∈ e'.target ∧ e'.symm w ∈ E.cover j ∧ e'.symm w ∈ E.cover i then
        E.trans j i (e'.symm w) • ψ₀.inChart e' he' w
      else 0
    zero_outside := fun j e' _ w hw ↦
      ite_eq_right_iff.mpr fun h ↦ (hw.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2.1)).elim
    contDiffOn := fun j e' he' w hw ↦ by
      by_cases hi : e'.symm w ∈ E.cover i
      · have hW : IsOpen (e'.target ∩ e'.symm ⁻¹' ((E.cover j : Set M) ∩ (E.cover i : Set M))) :=
          e'.isOpen_inter_preimage_symm ((E.cover j).isOpen.inter (E.cover i).isOpen)
        have hwW : w ∈ e'.target ∩ e'.symm ⁻¹' ((E.cover j : Set M) ∩ (E.cover i : Set M)) :=
          ⟨hw.1, hw.2, hi⟩
        have htr : ContDiffAt ℝ ∞ (E.trans j i ∘ e'.symm) w :=
          ((E.trans_hol j i e' he').contDiffAt (hW.mem_nhds hwW)).restrict_scalars ℝ
        have hψ : ContDiffAt ℝ ∞ (ψ₀.inChart e' he') w :=
          (ψ₀.contDiffOn e' he').contDiffAt (e'.open_target.mem_nhds hw.1)
        have hev : (fun z ↦ if z ∈ e'.target ∧ e'.symm z ∈ E.cover j ∧ e'.symm z ∈ E.cover i then
              E.trans j i (e'.symm z) • ψ₀.inChart e' he' z else 0) =ᶠ[𝓝 w]
            fun z ↦ E.trans j i (e'.symm z) • ψ₀.inChart e' he' z := by
          filter_upwards [hW.mem_nhds hwW] with z hz
          exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hz.1, hz.2.1, hz.2.2⟩).elim
        exact ((htr.smul hψ).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hnotK : e'.symm w ∉ K_M := fun hK ↦ hi (hφ_cov hK)
        have hU : IsOpen (e'.target ∩ e'.symm ⁻¹' K_Mᶜ) :=
          e'.isOpen_inter_preimage_symm hK_cpt.isClosed.isOpen_compl
        have hev0 : (fun z ↦ if z ∈ e'.target ∧ e'.symm z ∈ E.cover j ∧ e'.symm z ∈ E.cover i then
              E.trans j i (e'.symm z) • ψ₀.inChart e' he' z else 0) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hU.mem_nhds ⟨hw.1, hnotK⟩] with z hz
          by_cases hcond : z ∈ e'.target ∧ e'.symm z ∈ E.cover j ∧ e'.symm z ∈ E.cover i
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
              cinfFormOfChartCompactSupport_vanish_outside e he k φ hφ_cd hφ_supp hφ_sub
                hz.1 hz.2, smul_zero]; rfl
          · exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
        exact ((contDiffAt_const (c := (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
          hev0).contDiffWithinAt
    pullback_compat := fun j e₁ he₁ e₂ he₂ w hw hj ↦ by
      have hw1 : w ∈ e₁.target := hw.1
      have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
      have hsymm : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
      by_cases hi : e₁.symm w ∈ E.cover i
      · have h1 : w ∈ e₁.target ∧ e₁.symm w ∈ E.cover j ∧ e₁.symm w ∈ E.cover i := ⟨hw1, hj, hi⟩
        have h2 : (e₁.symm.trans e₂) w ∈ e₂.target ∧
            e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover j ∧
            e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i := by
          rw [hsymm]; exact ⟨hw2, hj, hi⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          hsymm]
        have hpb := ψ₀.pullback_compat e₁ he₁ e₂ he₂ w hw
        ext v
        change (E.trans j i (e₁.symm w) • ψ₀.inChart e₂ he₂ ((e₁.symm.trans e₂) w))
            (fderiv ℝ (e₁.symm.trans e₂) w ∘ v) =
          E.trans j i (e₁.symm w) * ψ₀.inChart e₁ he₁ w v
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hpb]; rfl
      · have h1 : ¬ (w ∈ e₁.target ∧ e₁.symm w ∈ E.cover j ∧ e₁.symm w ∈ E.cover i) :=
          fun h ↦ hi h.2.2
        have h2 : ¬ ((e₁.symm.trans e₂) w ∈ e₂.target ∧
            e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover j ∧
            e₂.symm ((e₁.symm.trans e₂) w) ∈ E.cover i) := by
          rw [hsymm]; exact fun h ↦ hi h.2.2
        rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
        ext v; rfl
    bundle_compat := fun j₁ j₂ e' he' w hw h1 h2 ↦ by
      by_cases hi : e'.symm w ∈ E.cover i
      · have hc1 : w ∈ e'.target ∧ e'.symm w ∈ E.cover j₁ ∧ e'.symm w ∈ E.cover i := ⟨hw, h1, hi⟩
        have hc2 : w ∈ e'.target ∧ e'.symm w ∈ E.cover j₂ ∧ e'.symm w ∈ E.cover i := ⟨hw, h2, hi⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim,
          smul_smul, E.trans_cocycle j₁ j₂ i h1 h2 hi]
      · have hc1 : ¬ (w ∈ e'.target ∧ e'.symm w ∈ E.cover j₁ ∧ e'.symm w ∈ E.cover i) :=
          fun h ↦ hi h.2.2
        have hc2 : ¬ (w ∈ e'.target ∧ e'.symm w ∈ E.cover j₂ ∧ e'.symm w ∈ E.cover i) :=
          fun h ↦ hi h.2.2
        rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim,
          smul_zero] }

lemma lbFormOfChartCompactSupport_inChart_self [T2Space M]
    (E : HermHolLineBundle d M) (i : Fin E.numOpens)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * d) → AltFiber d k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (hφ_cov : e.symm '' (eucRealCoordEquiv d '' tsupport φ) ⊆ (E.cover i : Set M))
    {x : EucSpace (2 * d)} (hx : eucRealCoordEquiv d x ∈ e.target)
    (hi : e.symm (eucRealCoordEquiv d x) ∈ E.cover i) :
    altCoordEquiv d k
      ((lbFormOfChartCompactSupport E i e he k φ hφ_cd hφ_supp hφ_sub hφ_cov).inChart
        i e he (eucRealCoordEquiv d x)) = φ x := by
  classical
  dsimp only [lbFormOfChartCompactSupport]
  have hcond : eucRealCoordEquiv d x ∈ e.target ∧
      e.symm (eucRealCoordEquiv d x) ∈ E.cover i ∧
      e.symm (eucRealCoordEquiv d x) ∈ E.cover i := ⟨hx, hi, hi⟩
  rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, E.trans_self i hi, one_smul]
  exact congrFun (cinfFormInEucChart_ofChartCompactSupport e he k φ hφ_cd hφ_supp hφ_sub) x

lemma lbFormOfChartCompactSupport_vanish_outside [T2Space M]
    (E : HermHolLineBundle d M) (i : Fin E.numOpens)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * d) → AltFiber d k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (hφ_cov : e.symm '' (eucRealCoordEquiv d '' tsupport φ) ⊆ (E.cover i : Set M))
    {j : Fin E.numOpens} {e' : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he' : e' ∈ atlas (Fin d → ℂ) M) {w : Fin d → ℂ} (hw : w ∈ e'.target)
    (hnot : e'.symm w ∉ e.symm '' (eucRealCoordEquiv d '' tsupport φ)) :
    (lbFormOfChartCompactSupport E i e he k φ hφ_cd hφ_supp hφ_sub hφ_cov).inChart j e' he' w =
      0 := by
  classical
  dsimp only [lbFormOfChartCompactSupport]
  by_cases hcond : w ∈ e'.target ∧ e'.symm w ∈ E.cover j ∧ e'.symm w ∈ E.cover i
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
      cinfFormOfChartCompactSupport_vanish_outside e he k φ hφ_cd hφ_supp hφ_sub hw hnot,
      smul_zero]
  · exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim

open Classical in
/-- Express `lbL2Inner g E k ψ α` as a Euclidean integral in chart `(i, e)` whenever `ψ` vanishes
outside a compact `K ⊆ e.source ∩ E.cover i`! -/
lemma lbL2Inner_eq_eucIntegral_of_support_subset [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) (i : Fin E.numOpens) {k : ℕ}
    (hk : k ≤ 2 * d) {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    (ψ α : LineBundleCInfForm E k) (K : Set M) (hK_cpt : IsCompact K)
    (hK_src : K ⊆ e.source) (hK_cov : K ⊆ (E.cover i : Set M))
    (hψ_supp : ∀ j e' he' w, w ∈ e'.target → e'.symm w ∉ K → ψ.inChart j e' he' w = 0) :
    lbL2Inner g E k ψ α =
      ∫ x : EucSpace (2 * d),
        ⟪altCoordEquiv d k (α.inChart i e he (eucRealCoordEquiv d x)),
          cinfChartMetricOp g e he k x
            (if eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ E.cover i then
              (Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d x))) : ℂ) •
                altCoordEquiv d k (ψ.inChart i e he (eucRealCoordEquiv d x))
            else 0)⟫_ℂ := by
  classical
  obtain ⟨ρ, hρ, hρ_sub, V_ρ, _, hVρ_sub, hρ_one⟩ :=
    exists_smooth_cutoff_one_on_compact (d := d) hK_cpt (E.cover i).isOpen hK_cov
  let ψ_wt : CInfDifferentialForm d M k :=
    cinfSmulFun (lbWeightCutoff E i ρ) (fun e' he' ↦ lbWeightCutoff_smooth E i hρ hρ_sub e' he')
      (lbMulCutoff E i k ρ hρ hρ_sub ψ)
  let α_cut : CInfDifferentialForm d M k := lbMulCutoff E i k ρ hρ hρ_sub α
  have htop_eq : lbInnerTopForm g E hk ψ α =
      CInfDifferentialForm.castDeg (by omega : k + (2 * d - k) = 2 * d)
        (cinfWedge d M k (2 * d - k) ψ_wt (cinfHodgeStar g k (cinfConjForm d M k α_cut))) := by
    apply CInfDifferentialForm.ext; intro e' he' w
    by_cases hw : w ∈ e'.target
    · rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e' he' hw, cinfConjForm_inChart]
      by_cases hK : e'.symm w ∈ K
      · have hi : e'.symm w ∈ E.cover i := hK_cov hK
        have hρ1 : ρ (e'.symm w) = 1 := hρ_one (e'.symm w) (hVρ_sub hK)
        rw [lbInnerTopForm_inChart_of_mem g E hk ψ α i he' hw hi]
        dsimp only [ψ_wt, α_cut]
        rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw,
          lbWeightCutoff_of_mem E i ρ hi, hρ1, mul_one,
          lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub ψ he' hw hi,
          lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub α he' hw hi,
          hρ1, Complex.ofReal_one, one_smul, one_smul, altWedge_smul_left,
          altDomCast_smul_complex]
      · obtain ⟨j, hj⟩ := E.covers (e'.symm w)
        rw [lbInnerTopForm_inChart_of_mem g E hk ψ α j he' hw hj, hψ_supp j e' he' w hw hK,
          altWedge_zero_left_form, map_zero, smul_zero]
        have hψwt0 : ψ_wt.inChart e' he' w = 0 := by
          dsimp only [ψ_wt]
          rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
          by_cases hmem : e'.symm w ∈ tsupport ρ
          · rw [lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub ψ he' hw (hρ_sub hmem),
              hψ_supp i e' he' w hw hK, smul_zero, smul_zero]
          · rw [lbMulCutoff_vanish_outside E i k ρ hρ hρ_sub ψ he' hmem, smul_zero]
        rw [hψwt0, altWedge_zero_left_form, map_zero]
    · rw [(lbInnerTopForm g E hk ψ α).zero_outside e' he' w hw,
        (CInfDifferentialForm.castDeg _ _).zero_outside e' he' w hw]
  have hψwt_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K → ψ_wt.inChart e' he' w = 0 :=
    fun e' he' w hw hnotK ↦ by
      dsimp only [ψ_wt]
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      by_cases hmem : e'.symm w ∈ tsupport ρ
      · rw [lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub ψ he' hw (hρ_sub hmem),
          hψ_supp i e' he' w hw hnotK, smul_zero, smul_zero]
      · rw [lbMulCutoff_vanish_outside E i k ρ hρ hρ_sub ψ he' hmem, smul_zero]
  rw [lbL2Inner_of_le g E hk, htop_eq, ← cinfFormL2Inner_of_le hk,
    cinfFormL2Inner_eq_eucIntegral_of_support_subset g he ψ_wt α_cut K hK_cpt hK_src hψwt_supp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ K
  · have hi : e.symm (eucRealCoordEquiv d x) ∈ E.cover i := hK_cov hx.2
    have hρ1 : ρ (e.symm (eucRealCoordEquiv d x)) = 1 := hρ_one _ (hVρ_sub hx.2)
    have hcond : eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ E.cover i :=
      ⟨hx.1, hi⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    dsimp only [cinfFormInEucChart, ψ_wt, α_cut]
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hx.1, lbWeightCutoff_of_mem E i ρ hi, hρ1, mul_one,
      lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub ψ he hx.1 hi,
      lbMulCutoff_inChart_of_mem E i k ρ hρ hρ_sub α he hx.1 hi,
      hρ1, Complex.ofReal_one, one_smul, one_smul, map_smul]
  · have hψ0_l : cinfFormInEucChart d k e he ψ_wt x = 0 := by
      dsimp only [cinfFormInEucChart]
      by_cases hxt : eucRealCoordEquiv d x ∈ e.target
      · have hnotK : e.symm (eucRealCoordEquiv d x) ∉ K := fun hK ↦ hx ⟨hxt, hK⟩
        rw [hψwt_supp e he _ hxt hnotK, map_zero]
      · rw [ψ_wt.zero_outside e he _ hxt, map_zero]
    have hψ0_r : (if eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ E.cover i
        then (Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d x))) : ℂ) •
          altCoordEquiv d k (ψ.inChart i e he (eucRealCoordEquiv d x))
        else 0) = 0 := by
      by_cases hcond : eucRealCoordEquiv d x ∈ e.target ∧
          e.symm (eucRealCoordEquiv d x) ∈ E.cover i
      · have hnotK : e.symm (eucRealCoordEquiv d x) ∉ K := fun hK ↦ hx ⟨hcond.1, hK⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
          hψ_supp i e he _ hcond.1 hnotK, map_zero, smul_zero]
      · exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
    rw [hψ0_l, hψ0_r, map_zero, inner_zero_right, inner_zero_right]

private lemma contDiffAt_clm_apply_complex_26b {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : E → (V →L[ℂ] V)} {u : E → V} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun z ↦ A z (u z)) x := by
  let R : (V →L[ℂ] V) →L[ℝ] (V →L[ℝ] V) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun T ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ T.le_opNorm v
  exact (R.contDiff.contDiffAt.comp x hA).clm_apply hu

/-- Helper: if `η` is `C^∞` on open `V ⊆ U_e` and `∫ ⟪η x, A x (φ x)⟫ = 0` for all `φ ∈ C_c^∞(V)`,
then `η = 0` on `V`. -/
lemma eq_zero_of_integral_inner_metricOp_eq_zero_26b (g : KahlerManifoldMetric d M)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (k : ℕ)
    {V : Set (EucSpace (2 * d))} (hV : IsOpen V)
    (hV_sub : V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    {η : EucSpace (2 * d) → AltFiber d k} (hη_cd : ContDiffOn ℝ ∞ η V)
    (hzero : ∀ (φ : EucSpace (2 * d) → AltFiber d k),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x, ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) = 0) :
    ∀ x ∈ V, η x = 0 := by
  intro x₀ hx₀
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let χb : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hχ_sub : tsupport (χb : EucSpace (2 * d) → ℝ) ⊆ V := fun x hx ↦ by
    apply hδ_sub
    have h1 : x ∈ Metric.closedBall x₀ (δ / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball]; linarith
  let φ : EucSpace (2 * d) → AltFiber d k := fun x ↦ χb x • η x
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_smul_of_tsupport_subset_open hV χb.contDiff hχ_sub hη_cd
  have hφ_supp : HasCompactSupport φ := hasCompactSupport_smul_right χb.hasCompactSupport _
  have hφ_sub : tsupport φ ⊆ V :=
    (closure_minimal (fun x hx ↦ by
      rw [Function.mem_support] at hx
      exact subset_closure fun h0 ↦ hx (by simp [φ, h0])) isClosed_closure).trans hχ_sub
  have hint0 := hzero φ hφ_cd hφ_supp hφ_sub
  let fR : EucSpace (2 * d) → ℝ := fun x ↦ (⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ).re
  have hf_cont : Continuous fR := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ V
    · exact Complex.continuous_re.continuousAt.comp
        ((hη_cd.continuousOn.continuousAt (hV.mem_nhds hx)).inner
          (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
            ((e.open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds
              (hV_sub hx))).clm_apply hφ_cd.continuous.continuousAt))
    · have hev0 : fR =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
        simp [fR, hz]
      exact continuousAt_const.congr hev0.symm
  have hf_nn : ∀ x, 0 ≤ fR x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hxu : eucRealCoordEquiv d x ∈ e.target := hV_sub (hφ_sub hx)
      dsimp only [fR, φ]
      rw [← Complex.coe_smul (χb x), map_smul, inner_smul_right, Complex.re_ofReal_mul]
      refine mul_nonneg χb.nonneg ?_
      by_cases hη0 : η x = 0
      · simp [hη0]
      · exact ((cinfChartMetricOp_hermitian_and_pos g e he hxu).2 (η x) hη0).1.le
    · simp [fR, image_eq_zero_of_notMem_tsupport hx]
  have hf_pos : 0 < fR x₀ := by
    have h1 : χb x₀ = 1 := χb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    dsimp only [fR, φ]; rw [h1, one_smul]
    exact ((cinfChartMetricOp_hermitian_and_pos g e he (hV_sub hx₀)).2 (η x₀) hne).1
  have hf_int_C : Integrable (fun x ↦ ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) volume := by
    have hcontC : Continuous (fun x ↦ ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact (hη_cd.continuousOn.continuousAt (hV.mem_nhds hx)).inner
          (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
            ((e.open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds
              (hV_sub hx))).clm_apply hφ_cd.continuous.continuousAt)
      · have hev0 : (fun z ↦ ⟪η z, cinfChartMetricOp g e he k z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcontC.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hf_int : Integrable fR volume := Complex.reCLM.integrable_comp hf_int_C
  have hintR0 : (∫ x, fR x) = 0 := by
    rw [show (∫ x, fR x) = (∫ x, ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ).re from
      Complex.reCLM.integral_comp_comm hf_int_C, hint0, Complex.zero_re]
  have hf_ae0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hintR0
  have hW_pos : 0 < volume {x | 0 < fR x} :=
    (isOpen_lt continuous_const hf_cont).measure_pos volume ⟨x₀, hf_pos⟩
  have hW_zero : volume {x | 0 < fR x} = 0 :=
    measure_mono_null (t := {x | fR x ≠ 0}) (fun x hx ↦ ne_of_gt hx) (ae_iff.mp hf_ae0)
  exact hW_pos.ne' hW_zero

/-- **Twisted Localization Theorem (`isWeakEllipticSol_lbLocH1`)**:
For any weak `H¹_E` solution `w` of `Δ''_E w = f`, its chart localization
`chartLocH1 ... ρ (lbEnergyToManifoldH1 ... ρ_out w)` is a weak elliptic `H^1` solution
(`IsWeakEllipticSol`) of `(lbChartEllipticDataOn ...) u_loc = 2 • f_{i,e}` on `ball x₀ (r/2)`! -/
theorem isWeakEllipticSol_lbLocH1 [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {x₀ : EucSpace (2 * d)} {r c_G C₀ : ℝ} (hr : 0 < r) (hcG : 0 < c_G) (hC₀ : 0 ≤ C₀)
    (hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
    (hgard : ∀ (u : EucSpace (2 * d) → AltFiber d (d + 1))
      (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
      tsupport u ⊆ Metric.ball x₀ r →
      c_G * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
        (∫ x, ⟪(chartEllipticData g e he (d + 1)).apply u x,
          cinfChartMetricOp g e he (d + 1) x (u x)⟫_ℂ).re +
        C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2)
    (hcov_ball : e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ r) ⊆ (E.cover i : Set M))
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ r))
    (hρ_one : ∀ y ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)), ρ y = 1)
    (ρ_out : M → ℝ)
    (hρ_out : ∀ e', e' ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ (ρ_out ∘ e'.symm) e'.target)
    (hρ_out_sub : tsupport ρ_out ⊆ (E.cover i : Set M))
    {V_out : Set M} (hVout_open : IsOpen V_out) (hVout_sub : tsupport ρ ⊆ V_out)
    (hρ_out_one : ∀ x ∈ V_out, ρ_out x = 1)
    {w : LbDbarEnergy hd g E hc hcurv} {f : LineBundleCInfForm E (d + 1)}
    (hweak : ∀ ψ : LineBundleCInfForm E (d + 1),
      ⟪lbEnergyToL2 hd g E hc hcurv w,
        lbSmoothToL2 g E (d + 1) (lbLaplacianDbar g E (d + 1) ψ)⟫_ℂ =
      ⟪lbSmoothToL2 g E (d + 1) f, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ) :
    IsWeakEllipticSol (lbChartEllipticDataOn hd g E i e he hr hcb ρ_out hρ_out hρ_out_sub)
      (chartLocH1 g e he (d + 1) hr hcG hC₀ hcb hgard ρ hρ hρ_sub
        (lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w))
      (fun x ↦ (2 : ℂ) • altCoordEquiv d (d + 1) (f.inChart i e he (eucRealCoordEquiv d x))) := by
  intro φ hφ_cd hφ_supp hφ_sub
  classical
  let V : Set (EucSpace (2 * d)) := Metric.ball x₀ (r / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_sub : V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun x hx ↦
    hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
  have hρ_cov : tsupport ρ ⊆ (E.cover i : Set M) := hρ_sub.trans hcov_ball
  let L := lbChartEllipticDataOn hd g E i e he hr hcb ρ_out hρ_out hρ_out_sub
  let U_ei : Set (EucSpace (2 * d)) :=
    (eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' (E.cover i : Set M))
  have hUei_open : IsOpen U_ei :=
    (e.isOpen_inter_preimage_symm (E.cover i).isOpen).preimage (eucRealCoordEquiv d).continuous
  have hV_sub_Uei : V ⊆ U_ei := fun x hx ↦
    ⟨hV_sub hx, hcov_ball ⟨eucRealCoordEquiv d x,
      ⟨x, by rw [Metric.mem_ball] at hx ⊢; linarith, rfl⟩, rfl⟩⟩
  -- Build `φ_tilde x = e^{φ_i(x)} A(x)⁻¹ (φ x)` and lift it to a global test form `ψ`:
  let φ_tilde : EucSpace (2 * d) → AltFiber d (d + 1) := fun x ↦
    if x ∈ U_ei then
      (Real.exp (E.weight i (e.symm (eucRealCoordEquiv d x))) : ℂ) •
        cinfChartMetricOpInv g e he (d + 1) x (φ x)
    else 0
  have hφt_cd : ContDiff ℝ ∞ φ_tilde := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U_ei
    · have hAinv := (contDiffOn_cinfChartMetricOpInv g e he (d + 1)).contDiffAt
        ((e.open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds hx.1)
      have hwt : ContDiffAt ℝ ∞
          (fun z ↦ Real.exp (E.weight i (e.symm (eucRealCoordEquiv d z)))) x :=
        Real.contDiff_exp.contDiffAt.comp x
          (((E.weight_smooth i e he).comp (eucRealCoordEquiv d).contDiff.contDiffOn
            fun _ hz ↦ hz).contDiffAt (hUei_open.mem_nhds hx))
      have hev : φ_tilde =ᶠ[𝓝 x] fun z ↦
          (Real.exp (E.weight i (e.symm (eucRealCoordEquiv d z))) : ℂ) •
            cinfChartMetricOpInv g e he (d + 1) z (φ z) := by
        filter_upwards [hUei_open.mem_nhds hx] with z hz
        exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hwt).smul
        (contDiffAt_clm_apply_complex_26b hAinv hφ_cd.contDiffAt)).congr_of_eventuallyEq hev
    · have hnot : x ∉ tsupport φ := fun hts ↦ hx (hV_sub_Uei (hφ_sub hts))
      have hev0 : φ_tilde =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        by_cases hzu : z ∈ U_ei <;> simp [φ_tilde, hzu, hz]
      exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
  have hφt_supp : HasCompactSupport φ_tilde :=
    hφ_supp.mono fun x hx h0 ↦ hx (by
      dsimp only [φ_tilde]; by_cases hxu : x ∈ U_ei <;> simp [hxu, h0])
  have hφt_tsupp_V : tsupport φ_tilde ⊆ V :=
    (closure_minimal (fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_cases hxu : x ∈ U_ei
      · exact subset_closure fun h0 ↦ hx (by simp [φ_tilde, hxu, h0])
      · simp [φ_tilde, hxu] at hx) isClosed_closure).trans hφ_sub
  have hφt_sub : tsupport φ_tilde ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
    hφt_tsupp_V.trans hV_sub
  have hφt_cov : e.symm '' (eucRealCoordEquiv d '' tsupport φ_tilde) ⊆ (E.cover i : Set M) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hV_sub_Uei (hφt_tsupp_V hx)).2
  let ψ : LineBundleCInfForm E (d + 1) :=
    lbFormOfChartCompactSupport E i e he (d + 1) φ_tilde hφt_cd hφt_supp hφt_sub hφt_cov
  let K_ψ : Set M := e.symm '' (eucRealCoordEquiv d '' tsupport φ_tilde)
  have hKψ_tgt : eucRealCoordEquiv d '' tsupport φ_tilde ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact hφt_sub hx
  have hKψ_cpt : IsCompact K_ψ :=
    (hφt_supp.isCompact.image (eucRealCoordEquiv d).continuous).image_of_continuousOn
      (e.continuousOn_symm.mono hKψ_tgt)
  have hKψ_src : K_ψ ⊆ e.source := by
    rintro _ ⟨w', hw', rfl⟩; exact e.map_target (hKψ_tgt hw')
  have hψ_supp : ∀ j e' he' w', w' ∈ e'.target → e'.symm w' ∉ K_ψ → ψ.inChart j e' he' w' = 0 :=
    fun _ _ _ _ hw' hnotK ↦
      lbFormOfChartCompactSupport_vanish_outside E i e he (d + 1) φ_tilde
        hφt_cd hφt_supp hφt_sub hφt_cov _ hw' hnotK
  -- Fundamental test-form identity: `⟪lbSmoothToL2 α, lbSmoothToL2 ψ⟫ = ∫ ⟪α_{i,e} x, φ x⟫`!
  have hpair_ψ : ∀ α : LineBundleCInfForm E (d + 1),
      ⟪lbSmoothToL2 g E (d + 1) α, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ =
        ∫ x, ⟪altCoordEquiv d (d + 1) (α.inChart i e he (eucRealCoordEquiv d x)), φ x⟫_ℂ :=
    fun α ↦ by
      rw [inner_lbSmoothToL2, lbL2Inner_eq_eucIntegral_of_support_subset g E i (by omega) he ψ α
        K_ψ hKψ_cpt hKψ_src hφt_cov hψ_supp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; congr 1
      by_cases hx : x ∈ U_ei
      · have hcond : eucRealCoordEquiv d x ∈ e.target ∧
            e.symm (eucRealCoordEquiv d x) ∈ E.cover i := hx
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
          lbFormOfChartCompactSupport_inChart_self E i e he (d + 1) φ_tilde
            hφt_cd hφt_supp hφt_sub hφt_cov hx.1 hx.2]
        dsimp only [φ_tilde]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, smul_smul, ← Complex.ofReal_mul,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul,
          cinfChartMetricOp_apply_inv g e he (d + 1) hx.1 (φ x)]
      · have hnotc : ¬ (eucRealCoordEquiv d x ∈ e.target ∧
            e.symm (eucRealCoordEquiv d x) ∈ E.cover i) := hx
        rw [ite_eq_right_iff.mpr fun h ↦ (hnotc h).elim, map_zero]
        exact (image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hV_sub_Uei (hφ_sub hts))).symm
  -- Step 1: Identify RHS with `⟪lbEnergyToL2 w, lbSmoothToL2 (2 • lbLaplacianDbar ψ)⟫_ℂ`:
  have hRHS : ∫ x, ⟪(2 : ℂ) • altCoordEquiv d (d + 1) (f.inChart i e he (eucRealCoordEquiv d x)),
        φ x⟫_ℂ =
      ⟪lbEnergyToL2 hd g E hc hcurv w,
        lbSmoothToL2 g E (d + 1) ((2 : ℂ) • lbLaplacianDbar g E (d + 1) ψ)⟫_ℂ := by
    have h1 : (∫ x, ⟪(2 : ℂ) • altCoordEquiv d (d + 1) (f.inChart i e he (eucRealCoordEquiv d x)),
          φ x⟫_ℂ) =
        ⟪lbSmoothToL2 g E (d + 1) ((2 : ℂ) • f), lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := by
      rw [hpair_ψ ((2 : ℂ) • f)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [LineBundleCInfForm.inChart_smul, map_smul]
    rw [h1, map_smul, map_smul, inner_smul_left, inner_smul_right, hweak ψ,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [hRHS]
  -- Step 2: Express LHS as continuous `Lp` pairings in `v : LbDbarEnergy`:
  have hGφ_cd : ∀ a b : Fin (2 * d), ContDiff ℝ ∞ (fun x ↦
      ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
        ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x) := fun a b ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · have hG := (L.Ginv_smooth a b).contDiffAt (hV_open.mem_nhds hx)
      have hdG := (eucPartial_contDiffOn_open hV_open (L.Ginv_smooth a b) a).contDiffAt
        (hV_open.mem_nhds hx)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hG).smul
        (eucPartial_contDiff a hφ_cd).contDiffAt).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hdG).smul hφ_cd.contDiffAt)
    · have hnot : x ∉ tsupport φ := fun hts ↦ hx (hφ_sub hts)
      have hevφ : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hevdφ : eucPartial a φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hevφ.eventuallyEq_nhds] with z hz
        dsimp only [eucPartial]; rw [hz.fderiv_eq]; simp
      have hev0 : (fun z ↦ ((L.Ginv z a b : ℝ) : ℂ) • eucPartial a φ z +
          ((eucPartial a (fun y ↦ L.Ginv y a b) z : ℝ) : ℂ) • φ z) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hevφ, hevdφ] with z hz1 hz2; simp [hz1, hz2]
      exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
  have hGφ_supp : ∀ a b : Fin (2 * d), HasCompactSupport (fun x ↦
      ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
        ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x) := fun a b ↦
    HasCompactSupport.add
      ((eucPartial_hasCompactSupport a hφ_supp).mono fun x hx h0 ↦ hx (by simp [h0]))
      (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  let adjR : (AltFiber d (d + 1) →L[ℂ] AltFiber d (d + 1)) →L[ℝ]
      (AltFiber d (d + 1) →L[ℂ] AltFiber d (d + 1)) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
      map_smul' := fun s T ↦ by
        change ContinuousLinearMap.adjoint ((s : ℂ) • T) = s • ContinuousLinearMap.adjoint T
        rw [map_smulₛₗ, Complex.conj_ofReal]; rfl
      cont := ContinuousLinearMap.adjoint.continuous }
  have hBφ_cd : ∀ a : Fin (2 * d),
      ContDiff ℝ ∞ (fun x ↦ ContinuousLinearMap.adjoint (L.B a x) (φ x)) := fun a ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · exact contDiffAt_clm_apply_complex_26b
        (adjR.contDiff.contDiffAt.comp x ((L.B_smooth a).contDiffAt (hV_open.mem_nhds hx)))
        hφ_cd.contDiffAt
    · have hev0 : (fun z ↦ ContinuousLinearMap.adjoint (L.B a z) (φ z)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
        simp [hz]
      exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
  have hBφ_supp : ∀ a : Fin (2 * d),
      HasCompactSupport (fun x ↦ ContinuousLinearMap.adjoint (L.B a x) (φ x)) := fun a ↦
    hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  have hCφ_cd : ContDiff ℝ ∞ (fun x ↦ ContinuousLinearMap.adjoint (L.C x) (φ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · exact contDiffAt_clm_apply_complex_26b
        (adjR.contDiff.contDiffAt.comp x (L.C_smooth.contDiffAt (hV_open.mem_nhds hx)))
        hφ_cd.contDiffAt
    · have hev0 : (fun z ↦ ContinuousLinearMap.adjoint (L.C z) (φ z)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
        simp [hz]
      exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
  have hCφ_supp : HasCompactSupport (fun x ↦ ContinuousLinearMap.adjoint (L.C x) (φ x)) :=
    hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  let wG : Fin (2 * d) → Fin (2 * d) →
      Lp (AltFiber d (d + 1)) 2 (volume : Measure (EucSpace (2 * d))) :=
    fun a b ↦ ((hGφ_supp a b).toSchwartzMap (hGφ_cd a b)).toLp 2 volume
  let wB : Fin (2 * d) → Lp (AltFiber d (d + 1)) 2 (volume : Measure (EucSpace (2 * d))) :=
    fun a ↦ ((hBφ_supp a).toSchwartzMap (hBφ_cd a)).toLp 2 volume
  let wC : Lp (AltFiber d (d + 1)) 2 (volume : Measure (EucSpace (2 * d))) :=
    (hCφ_supp.toSchwartzMap hCφ_cd).toLp 2 volume
  let locH : LbDbarEnergy hd g E hc hcurv →L[ℂ] SobolevH (2 * d) (AltFiber d (d + 1)) 1 1 :=
    (chartLocH1 g e he (d + 1) hr hcG hC₀ hcb hgard ρ hρ hρ_sub).comp
      (lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub)
  have hLHS_eq_L2 : ∀ v : LbDbarEnergy hd g E hc hcurv,
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          ∫ x, ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1 (sobolevDeriv b 1 1 (locH v)) x,
            ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
              ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) +
        (∑ a : Fin (2 * d),
          ∫ x, ⟪L.B a x (sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
            (sobolevDeriv a 1 1 (locH v)) x), φ x⟫_ℂ) +
        (∫ x, ⟪L.C x (sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevEmbed 1 0 (by omega) (lam := 1) (locH v)) x), φ x⟫_ℂ) =
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1 (sobolevDeriv b 1 1 (locH v)), wG a b⟫_ℂ) +
        (∑ a : Fin (2 * d),
          ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1 (sobolevDeriv a 1 1 (locH v)), wB a⟫_ℂ) +
        ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevEmbed 1 0 (by omega) (lam := 1) (locH v)), wC⟫_ℂ := fun v ↦ by
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [((hGφ_supp a b).toSchwartzMap (hGφ_cd a b)).coeFn_toLp 2 volume] with x hx
        rw [hx]; rfl
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [((hBφ_supp a).toSchwartzMap (hBφ_cd a)).coeFn_toLp 2 volume] with x hx
        rw [hx, ← ContinuousLinearMap.adjoint_inner_right]; rfl
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hCφ_supp.toSchwartzMap hCφ_cd).coeFn_toLp 2 volume] with x hx
      rw [hx, ← ContinuousLinearMap.adjoint_inner_right]; rfl
  change _ = _
  rw [show chartLocH1 g e he (d + 1) hr hcG hC₀ hcb hgard ρ hρ hρ_sub
      (lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w) = locH w from rfl,
    hLHS_eq_L2 w]
  -- Step 3: Density induction on `LbDbarEnergy` via `lbBidegToEnergy_denseRange`:
  have hcont_L : Continuous (fun v : LbDbarEnergy hd g E hc hcurv ↦
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1 (sobolevDeriv b 1 1 (locH v)), wG a b⟫_ℂ) +
        (∑ a : Fin (2 * d),
          ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1 (sobolevDeriv a 1 1 (locH v)), wB a⟫_ℂ) +
        ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevEmbed 1 0 (by omega) (lam := 1) (locH v)), wC⟫_ℂ) := by
    have hsum : ∀ (s : Finset (Fin (2 * d))) (F : Fin (2 * d) → LbDbarEnergy hd g E hc hcurv → ℂ),
        (∀ j ∈ s, Continuous (F j)) → Continuous (fun v ↦ ∑ j ∈ s, F j v) := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hF j (Finset.mem_insert_self j s)).add
          (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))
    refine ((hsum Finset.univ _ fun a _ ↦ hsum Finset.univ _ fun b _ ↦
      (((sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1).continuous.comp
        ((sobolevDeriv b 1 1).continuous.comp locH.continuous)).inner continuous_const)).add
      (hsum Finset.univ _ fun a _ ↦
        (((sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1).continuous.comp
          ((sobolevDeriv a 1 1).continuous.comp locH.continuous)).inner continuous_const))).add
      (((sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1).continuous.comp
        ((sobolevEmbed 1 0 (by omega) (lam := 1)).continuous.comp locH.continuous)).inner
        continuous_const)
  have hcont_R : Continuous (fun v : LbDbarEnergy hd g E hc hcurv ↦
      ⟪lbEnergyToL2 hd g E hc hcurv v,
        lbSmoothToL2 g E (d + 1) ((2 : ℂ) • lbLaplacianDbar g E (d + 1) ψ)⟫_ℂ) :=
    (lbEnergyToL2 hd g E hc hcurv).continuous.inner continuous_const
  refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv) w
    (isClosed_eq hcont_L hcont_R) fun α ↦ ?_
  rw [← hLHS_eq_L2 (lbBidegToEnergy hd g E hc hcurv α), lbEnergyToL2_lbBidegToEnergy]
  have hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  let β_out := lbMulCutoff E i (d + 1) ρ_out hρ_out hρ_out_sub α.val
  have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he (d + 1) hcb_r ρ hρ hρ_sub β_out
  let u_e : EucSpace (2 * d) → AltFiber d (d + 1) :=
    cinfFormInEucChart d (d + 1) e he (cinfSmulFun ρ hρ β_out)
  have hcut_eq : cinfSmulFun ρ hρ β_out = lbMulCutoff E i (d + 1) ρ hρ hρ_cov α.val := by
    apply CInfDifferentialForm.ext; intro e' he' w'
    by_cases hw' : w' ∈ e'.target
    · rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw']
      by_cases hmem : e'.symm w' ∈ tsupport ρ
      · have hi : e'.symm w' ∈ E.cover i := hρ_cov hmem
        rw [lbMulCutoff_inChart_of_mem E i (d + 1) ρ_out hρ_out hρ_out_sub α.val he' hw' hi,
          hρ_out_one (e'.symm w') (hVout_sub hmem), Complex.ofReal_one, one_smul,
          lbMulCutoff_inChart_of_mem E i (d + 1) ρ hρ hρ_cov α.val he' hw' hi]
      · rw [image_eq_zero_of_notMem_tsupport hmem, Complex.ofReal_zero, zero_smul,
          lbMulCutoff_vanish_outside E i (d + 1) ρ hρ hρ_cov α.val he' hmem]
    · rw [(cinfSmulFun ρ hρ β_out).zero_outside e' he' w' hw',
        (lbMulCutoff E i (d + 1) ρ hρ hρ_cov α.val).zero_outside e' he' w' hw']
  have hloc_α : locH (lbBidegToEnergy hd g E hc hcurv α) =
      ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1 := by
    dsimp only [locH, ContinuousLinearMap.comp_apply]
    rw [lbEnergyToManifoldH1_lbBidegToEnergy, chartLocH1_smoothToH1]
  rw [hloc_α]
  have hu_ae : sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
      (sobolevEmbed 1 0 (by omega) (lam := 1) (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1))
      =ᵐ[volume] u_e := by
    rw [sobolevEmbed_ccInfToSobolevH]
    change sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
      (schwartzFourierToSobolevH 0 1 (hsm.2.1.toSchwartzMap hsm.1)) =ᵐ[volume] u_e
    rw [sobolevToL2_schwartzFourierToSobolevH]
    exact (hsm.2.1.toSchwartzMap hsm.1).coeFn_toLp 2 volume
  have hdu_ae : ∀ a : Fin (2 * d),
      sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
        (sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1)) =ᵐ[volume]
      eucPartial a u_e := fun a ↦ by
    rw [sobolevDeriv_ccInfToSobolevH]
    change sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
      (schwartzFourierToSobolevH 0 1
        ((eucPartial_hasCompactSupport a hsm.2.1).toSchwartzMap (eucPartial_contDiff a hsm.1)))
      =ᵐ[volume] eucPartial a u_e
    rw [sobolevToL2_schwartzFourierToSobolevH]
    exact ((eucPartial_hasCompactSupport a hsm.2.1).toSchwartzMap
      (eucPartial_contDiff a hsm.1)).coeFn_toLp 2 volume
  have hG_ibp : ∀ a b : Fin (2 * d),
      (∫ x, ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevDeriv b 1 1 (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1)) x,
        ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
          ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) =
      ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ := fun a b ↦ by
    have h1 : (∫ x, ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevDeriv b 1 1 (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1)) x,
        ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
          ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) =
        ∫ x, ⟪eucPartial b u_e x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
            ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ := by
      refine integral_congr_ae ?_; filter_upwards [hdu_ae b] with x hx; rw [hx]
    rw [h1]
    let χb : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
    have hχb_sub : tsupport (χb : EucSpace (2 * d) → ℝ) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
      fun x hx ↦ by
        have hx1 : x ∈ Metric.closedBall x₀ (3 * r / 4) := by
          simpa [χb, ContDiffBump.tsupport_eq] using hx
        exact hcb (by rw [Metric.mem_closedBall] at hx1 ⊢; linarith)
    let Gcut : EucSpace (2 * d) → ℝ := fun x ↦ χb x * L.Ginv x a b
    have hGcut_cd : ContDiff ℝ ∞ Gcut :=
      contDiff_smul_of_tsupport_subset_open
        (e.open_target.preimage (eucRealCoordEquiv d).continuous) χb.contDiff hχb_sub
        ((chartEllipticData g e he (d + 1)).Ginv_smooth a b)
    have hGcut_supp : HasCompactSupport Gcut := hasCompactSupport_smul_right χb.hasCompactSupport _
    let fS : 𝓢(EucSpace (2 * d), AltFiber d (d + 1)) :=
      LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) (hsm.2.1.toSchwartzMap hsm.1)
    let gS : 𝓢(EucSpace (2 * d), AltFiber d (d + 1)) :=
      mulSchwartz (scalarMulOp (AltFiber d (d + 1)) (fun x ↦ (Gcut x : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hGcut_cd))
        (scalarMulOp_hasCompactSupport (hGcut_supp.mono fun x hx h0 ↦ hx (by simp [h0])))
        (hφ_supp.toSchwartzMap hφ_cd)
    have hGcut_on_V : ∀ x ∈ V, Gcut x = L.Ginv x a b := fun x hx ↦ by
      simp [Gcut, χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
    have hdGcut_on_V : ∀ x ∈ V, eucPartial a Gcut x = eucPartial a (fun y ↦ L.Ginv y a b) x :=
      fun x hx ↦ by
        have hev : Gcut =ᶠ[𝓝 x] fun y ↦ L.Ginv y a b := by
          filter_upwards [hV_open.mem_nhds hx] with y hy; exact hGcut_on_V y hy
        dsimp only [eucPartial]; rw [hev.fderiv_eq]
    have hfg_ibp := integral_inner_lineDerivOp_left a fS gS
    have hlhs_eq : (∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ) =
        - ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfS_eq : (fS : EucSpace (2 * d) → AltFiber d (d + 1)) = eucPartial b u_e := by
        funext z; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
      have hdfS : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x =
          eucSecondPartial a b u_e x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfS_eq]; rfl
      have hgS : gS x = (Gcut x : ℂ) • φ x := by
        simp [gS, mulSchwartz_apply, scalarMulOp]
      dsimp only; rw [hdfS, hgS]
      by_cases hx : x ∈ tsupport φ
      · rw [hGcut_on_V x (hφ_sub hx), neg_smul, inner_neg_left, neg_neg,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hrhs_eq : (∫ x, ⟪fS x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x⟫_ℂ) =
        ∫ x, ⟪eucPartial b u_e x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
            ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfS_x : fS x = eucPartial b u_e x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
      have hdgS : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x =
          (Gcut x : ℂ) • eucPartial a φ x + ((eucPartial a Gcut x : ℝ) : ℂ) • φ x := by
        dsimp only [gS]
        rw [lineDerivOp_mulSchwartz, add_apply, mulSchwartz_apply, mulSchwartz_apply]
        have hφ_ld : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (hφ_supp.toSchwartzMap hφ_cd) x = eucPartial a φ x := by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
        rw [hφ_ld]; congr 1
        have hdop : eucPartial a (scalarMulOp (AltFiber d (d + 1)) (fun z ↦ (Gcut z : ℂ))) x =
            scalarMulOp (AltFiber d (d + 1)) (fun z ↦ ((eucPartial a Gcut z : ℝ) : ℂ)) x := by
          let Lsm : ℝ →L[ℝ] (AltFiber d (d + 1) →L[ℂ] AltFiber d (d + 1)) :=
            { toFun := fun t ↦ (t : ℂ) • ContinuousLinearMap.id ℂ (AltFiber d (d + 1))
              map_add' := fun t₁ t₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp [add_smul]
              map_smul' := fun s t ↦ ContinuousLinearMap.ext fun v ↦ by simp [mul_smul]
              cont := Complex.ofRealCLM.continuous.smul continuous_const }
          have hfun : scalarMulOp (AltFiber d (d + 1)) (fun z ↦ (Gcut z : ℂ)) = Lsm ∘ Gcut := by
            funext z; exact ContinuousLinearMap.ext fun v ↦ by simp [scalarMulOp, Lsm]
          dsimp only [eucPartial]
          rw [hfun, fderiv_comp x Lsm.differentiableAt
            (hGcut_cd.contDiffAt.differentiableAt (by simp)), Lsm.fderiv]; rfl
        rw [hdop]; rfl
      dsimp only; rw [hfS_x, hdgS]
      by_cases hx : x ∈ tsupport φ
      · rw [hGcut_on_V x (hφ_sub hx), hdGcut_on_V x (hφ_sub hx)]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hdφ0 : eucPartial a φ x = 0 := by
          dsimp only [eucPartial]; rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]; simp
        simp [hφ0, hdφ0]
    have hfg' : (∫ x, ⟪fS x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x⟫_ℂ) =
        - ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ := by
      rw [hfg_ibp, neg_neg]
    rw [← hrhs_eq, hfg', hlhs_eq, neg_neg]
  have hB_eq : ∀ a : Fin (2 * d),
      (∫ x, ⟪L.B a x (sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
          (sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1)) x), φ x⟫_ℂ) =
      ∫ x, ⟪L.B a x (eucPartial a u_e x), φ x⟫_ℂ := fun a ↦ by
    refine integral_congr_ae ?_; filter_upwards [hdu_ae a] with x hx; rw [hx]
  have hC_eq : (∫ x, ⟪L.C x (sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
        (sobolevEmbed 1 0 (by omega) (lam := 1) (ccInfToSobolevH 1 1 u_e hsm.1 hsm.2.1)) x),
      φ x⟫_ℂ) = ∫ x, ⟪L.C x (u_e x), φ x⟫_ℂ := by
    refine integral_congr_ae ?_; filter_upwards [hu_ae] with x hx; rw [hx]
  simp_rw [hG_ibp, hB_eq, hC_eq]
  have hint_G : ∀ a b : Fin (2 * d),
      Integrable (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ) volume :=
    fun a b ↦ by
      have hcont : Continuous
          (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ V
        · exact ((((Complex.ofRealCLM.continuous.continuousAt.comp
            ((L.Ginv_smooth a b).continuousOn.continuousAt (hV_open.mem_nhds hx))).neg).smul
            (eucPartial_contDiff a (eucPartial_contDiff b hsm.1)).continuous.continuousAt).inner
            hφ_cd.continuous.continuousAt)
        · have hev0 : (fun z ↦
              ⟪-((L.Ginv z a b : ℝ) : ℂ) • eucSecondPartial a b u_e z, φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
            simp [hz]
          exact continuousAt_const.congr hev0.symm
      exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_B : ∀ a : Fin (2 * d),
      Integrable (fun x ↦ ⟪L.B a x (eucPartial a u_e x), φ x⟫_ℂ) volume := fun a ↦ by
    have hcont : Continuous (fun x ↦ ⟪L.B a x (eucPartial a u_e x), φ x⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact (((L.B_smooth a).continuousOn.continuousAt (hV_open.mem_nhds hx)).clm_apply
          (eucPartial_contDiff a hsm.1).continuous.continuousAt).inner hφ_cd.continuous.continuousAt
      · have hev0 : (fun z ↦ ⟪L.B a z (eucPartial a u_e z), φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_C : Integrable (fun x ↦ ⟪L.C x (u_e x), φ x⟫_ℂ) volume := by
    have hcont : Continuous (fun x ↦ ⟪L.C x (u_e x), φ x⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact ((L.C_smooth.continuousOn.continuousAt (hV_open.mem_nhds hx)).clm_apply
          hsm.1.continuous.continuousAt).inner hφ_cd.continuous.continuousAt
      · have hev0 : (fun z ↦ ⟪L.C z (u_e z), φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hsum_int :
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ) +
        (∑ a : Fin (2 * d), ∫ x, ⟪L.B a x (eucPartial a u_e x), φ x⟫_ℂ) +
        (∫ x, ⟪L.C x (u_e x), φ x⟫_ℂ) =
      ∫ x, ⟪L.apply u_e x, φ x⟫_ℂ := by
    have hint_able : ∀ (s : Finset (Fin (2 * d))) (F : Fin (2 * d) → EucSpace (2 * d) → ℂ),
        (∀ j ∈ s, Integrable (F j) volume) →
        Integrable (fun x ↦ ∑ j ∈ s, F j x) volume := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have hfun : (fun x ↦ ∑ k ∈ insert j s, F k x) = fun x ↦ F j x + ∑ k ∈ s, F k x :=
          funext fun x ↦ Finset.sum_insert hj
        rw [hfun]
        exact (hF j (Finset.mem_insert_self j s)).add
          (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))
    have hint_sum : ∀ (s : Finset (Fin (2 * d))) (F : Fin (2 * d) → EucSpace (2 * d) → ℂ),
        (∀ j ∈ s, Integrable (F j) volume) →
        (∫ x, ∑ j ∈ s, F j x) = ∑ j ∈ s, ∫ x, F j x := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have hfun : (fun x ↦ ∑ k ∈ insert j s, F k x) = fun x ↦ F j x + ∑ k ∈ s, F k x :=
          funext fun x ↦ Finset.sum_insert hj
        rw [hfun, Finset.sum_insert hj,
          integral_add (hF j (Finset.mem_insert_self j s))
            (hint_able s F fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)),
          ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]
    have h1 : ∀ a : Fin (2 * d),
        (∑ b : Fin (2 * d), ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ) =
        ∫ x, ∑ b : Fin (2 * d), ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ :=
      fun a ↦ (hint_sum Finset.univ _ fun b _ ↦ hint_G a b).symm
    simp_rw [h1]
    have h2 := (hint_sum Finset.univ _ fun a _ ↦
      hint_able Finset.univ _ fun b _ ↦ hint_G a b).symm
    have h3 := (hint_sum Finset.univ _ fun a _ ↦ hint_B a).symm
    have hint_GG := hint_able Finset.univ _ fun a _ ↦
      hint_able Finset.univ _ fun b _ ↦ hint_G a b
    have hint_BB := hint_able Finset.univ _ fun a _ ↦ hint_B a
    have hint_GB : Integrable (fun x ↦
        (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u_e x, φ x⟫_ℂ) +
        (∑ a : Fin (2 * d), ⟪L.B a x (eucPartial a u_e x), φ x⟫_ℂ)) volume :=
      hint_GG.add hint_BB
    rw [h2, h3, ← integral_add hint_GG hint_BB, ← integral_add hint_GB hint_C]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ScalarEllipticData.apply]
    simp only [inner_add_left, inner_neg_left, sum_inner, neg_smul, Finset.sum_neg_distrib]
  rw [hsum_int]
  -- On `tsupport φ ⊆ V`, `L.apply u_e x = 2 • (lbLaplacianDbar α)_{i,e} x`!
  have hfinal_int : (∫ x, ⟪L.apply u_e x, φ x⟫_ℂ) =
      ∫ x, ⟪altCoordEquiv d (d + 1)
        (((2 : ℂ) • lbLaplacianDbar g E (d + 1) α.val).inChart i e he (eucRealCoordEquiv d x)),
        φ x⟫_ℂ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hu_eq : u_e =
          cinfFormInEucChart d (d + 1) e he (lbMulCutoff E i (d + 1) ρ hρ hρ_cov α.val) := by
        dsimp only [u_e]; rw [hcut_eq]
      rw [hu_eq, ← lbLaplacianDbar_inEucChart_eq_apply hd g E i e he hr hcb ρ hρ hρ_cov hρ_one
        ρ_out hρ_out hρ_out_sub hVout_open hVout_sub hρ_out_one α.val (hφ_sub hx),
        LineBundleCInfForm.inChart_smul, map_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hfinal_int, ← hpair_ψ ((2 : ℂ) • lbLaplacianDbar g E (d + 1) α.val),
    inner_lbSmoothToL2, inner_lbSmoothToL2, lbL2Inner_smul_right, lbL2Inner_smul_left,
    lbL2Inner_laplacianDbar_left]
  simp

/-- **Global `C^∞` Elliptic Regularity for the Twisted `∂̄`-Laplacian**
(`lbGlobalEllipticRegularity`): every weak `H¹_E` solution `w : LbDbarEnergy` of `Δ''_E w = f`
(with smooth `f`) is represented by a global smooth `(d, 1)`-form `w_sm` satisfying
`lbEnergyToL2 w = lbSmoothToL2 w_sm`, `lbLaplacianDbar g E (d + 1) w_sm = f`, and
`w_sm ∈ LineBundleBidegreeForms E (d + 1) d`! -/
theorem lbGlobalEllipticRegularity [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    {w : LbDbarEnergy hd g E hc hcurv} {f : LineBundleCInfForm E (d + 1)}
    (hweak : ∀ ψ : LineBundleCInfForm E (d + 1),
      ⟪lbEnergyToL2 hd g E hc hcurv w,
        lbSmoothToL2 g E (d + 1) (lbLaplacianDbar g E (d + 1) ψ)⟫_ℂ =
      ⟪lbSmoothToL2 g E (d + 1) f, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ) :
    ∃ w_sm : LineBundleCInfForm E (d + 1),
      lbEnergyToL2 hd g E hc hcurv w = lbSmoothToL2 g E (d + 1) w_sm ∧
      lbLaplacianDbar g E (d + 1) w_sm = f ∧
      w_sm ∈ LineBundleBidegreeForms E (d + 1) d := by
  classical
  let := isManifold_real_infty d M
  -- Step 1: At every `p : M`, obtain a trivializing Gårding ball `V_p` and smooth local `gLoc p`:
  have hloc_pt : ∀ p : M,
      ∃ (i : Fin E.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) M) (x₀ : EucSpace (2 * d)) (r : ℝ) (_hr : 0 < r)
        (_hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target)
        (_hcov : e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ r) ⊆ (E.cover i : Set M))
        (gLoc : EucSpace (2 * d) → AltFiber d (d + 1)),
        p ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) ∧
        ContDiffOn ℝ ∞ gLoc (Metric.ball x₀ (r / 2)) ∧
        (∀ ψ : LineBundleCInfForm E (d + 1),
          ∀ K : Set M, IsCompact K →
            K ⊆ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)) →
          (∀ j e' he' w', w' ∈ e'.target → e'.symm w' ∉ K → ψ.inChart j e' he' w' = 0) →
          ⟪lbEnergyToL2 hd g E hc hcurv w, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ =
            ∫ x, ⟪gLoc x, cinfChartMetricOp g e he (d + 1) x
              (if eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ E.cover i then
                (Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d x))) : ℂ) •
                  altCoordEquiv d (d + 1) (ψ.inChart i e he (eucRealCoordEquiv d x))
              else 0)⟫_ℂ) := fun p ↦ by
    obtain ⟨i, hi_p⟩ := E.covers p
    let e := chartAt (Fin d → ℂ) p
    have he : e ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
    let x₀ : EucSpace (2 * d) := (eucRealCoordEquiv d).symm (e p)
    have hx₀ : x₀ ∈ (eucRealCoordEquiv d) ⁻¹' e.target := by
      change eucRealCoordEquiv d ((eucRealCoordEquiv d).symm (e p)) ∈ e.target
      rw [(eucRealCoordEquiv d).apply_symm_apply]; exact e.map_source (mem_chart_source _ _)
    obtain ⟨r_g, hr_g, c_G, hc_G, C₀, hC₀, hcb_g, hgard_g⟩ :=
      weighted_local_garding_inequality g e he (d + 1) hx₀
    let U_ei : Set (EucSpace (2 * d)) :=
      (eucRealCoordEquiv d) ⁻¹' (e.target ∩ e.symm ⁻¹' (E.cover i : Set M))
    have hUei_open : IsOpen U_ei :=
      (e.isOpen_inter_preimage_symm (E.cover i).isOpen).preimage (eucRealCoordEquiv d).continuous
    have hx₀_ei : x₀ ∈ U_ei := by
      refine ⟨hx₀, ?_⟩
      change e.symm (eucRealCoordEquiv d ((eucRealCoordEquiv d).symm (e p))) ∈ E.cover i
      rw [(eucRealCoordEquiv d).apply_symm_apply, e.left_inv (mem_chart_source _ _)]; exact hi_p
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUei_open x₀ hx₀_ei
    let r : ℝ := min r_g δ
    have hr : 0 < r := lt_min hr_g hδ_pos
    have hr_le_g : r ≤ r_g := min_le_left _ _
    have hr_le_δ : r ≤ δ := min_le_right _ _
    have hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_g
    have hgard : ∀ (u : EucSpace (2 * d) → AltFiber d (d + 1)) (hu_cd : ContDiff ℝ ∞ u)
        (hu_supp : HasCompactSupport u), tsupport u ⊆ Metric.ball x₀ r →
        c_G * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
          (∫ x, ⟪(chartEllipticData g e he (d + 1)).apply u x,
            cinfChartMetricOp g e he (d + 1) x (u x)⟫_ℂ).re +
          C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 := fun u h1 h2 hsub ↦
      hgard_g u h1 h2 (hsub.trans (Metric.ball_subset_ball hr_le_g))
    have hcov_ball : e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ r) ⊆ (E.cover i : Set M) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hδ_sub (Metric.ball_subset_ball hr_le_δ hx)).2
    have hcb_34 : Metric.closedBall x₀ (3 * r / 4) ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
    have hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv d) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
    let ρ := chartBumpToManifold e x₀ (r_in := r / 2) (r_out := 3 * r / 4)
      (by positivity) (by linarith)
    obtain ⟨hρ_cd, hρ_sub, hρ_one_cb⟩ :=
      chartBumpToManifold_props e he x₀ (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
        (by positivity) (by linarith) (by linarith) hcb_34
    have hρ_one : ∀ y ∈ e.symm '' (eucRealCoordEquiv d '' Metric.ball x₀ (r / 2)), ρ y = 1 := by
      rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hρ_one_cb _ ⟨eucRealCoordEquiv d x, ⟨x, Metric.ball_subset_closedBall hx, rfl⟩, rfl⟩
    have hKρ_cpt : IsCompact (tsupport ρ) :=
      isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
    obtain ⟨ρ_out, hρ_out, hρ_out_sub, V_out, hVout_open, hVout_sub, hρ_out_one⟩ :=
      exists_smooth_cutoff_one_on_compact (d := d) hKρ_cpt (E.cover i).isOpen
        (hρ_sub.trans hcov_ball)
    let V : Set (EucSpace (2 * d)) := Metric.ball x₀ (r / 2)
    have hV_sub : V ⊆ (eucRealCoordEquiv d) ⁻¹' e.target := fun x hx ↦
      hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
    have hV_sub_Uei : V ⊆ U_ei := fun x hx ↦
      ⟨hV_sub hx, hcov_ball ⟨eucRealCoordEquiv d x,
        ⟨x, by rw [Metric.mem_ball] at hx ⊢; linarith, rfl⟩, rfl⟩⟩
    have hf_cd : ContDiffOn ℝ ∞
        (fun x ↦ (2 : ℂ) •
          altCoordEquiv d (d + 1) (f.inChart i e he (eucRealCoordEquiv d x))) V := by
      let coordR := (altCoordEquiv d (d + 1)).toContinuousLinearMap.restrictScalars ℝ
      have h1 : ContDiffOn ℝ ∞ (fun x ↦ altCoordEquiv d (d + 1)
            (f.inChart i e he (eucRealCoordEquiv d x))) V :=
        (coordR.contDiff.comp_contDiffOn (f.contDiffOn i e he)).comp
          (eucRealCoordEquiv d).contDiff.contDiffOn fun x hx ↦ hV_sub_Uei hx
      exact (contDiffOn_const (c := (2 : ℂ))).smul h1
    have hsol := isWeakEllipticSol_lbLocH1 hd g E hc hcurv i e he hr hc_G hC₀ hcb hgard hcov_ball
      ρ hρ_cd hρ_sub hρ_one ρ_out hρ_out hρ_out_sub hVout_open hVout_sub hρ_out_one hweak
    obtain ⟨gLoc, hgLoc_cd, hgLoc_ae⟩ :=
      interior_elliptic_regularity_infty Metric.isOpen_ball
        (lbChartEllipticDataOn hd g E i e he hr hcb ρ_out hρ_out hρ_out_sub) hf_cd hsol
    refine ⟨i, e, he, x₀, r, hr, hcb, hcov_ball, gLoc, ?_, hgLoc_cd, ?_⟩
    · refine ⟨e p, ⟨x₀, Metric.mem_ball_self (by positivity),
        (eucRealCoordEquiv d).apply_symm_apply _⟩, e.left_inv (mem_chart_source _ _)⟩
    · intro ψ K hK_cpt hK_sub hψ_supp
      let locL := chartLocL2 g e he (d + 1) hr hcb_r ρ hρ_cd hρ_sub
      let locH := chartLocH1 g e he (d + 1) hr hc_G hC₀ hcb hgard ρ hρ_cd hρ_sub
      have hloc_compat : locL (manifoldH1ToL2 g (d + 1)
            (lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w)) =
          sobolevEmbed 1 0 (by omega) (lam := 1)
            (locH (lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w)) := by
        let uH := lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w
        change locL (manifoldH1ToL2 g (d + 1) uH) =
          sobolevEmbed 1 0 (by omega) (lam := 1) (locH uH)
        refine DenseRange.induction_on (smoothToH1_denseRange g (d + 1)) uH
          (isClosed_eq (locL.comp (manifoldH1ToL2 g (d + 1))).continuous
            ((sobolevEmbed 1 0 (by omega) (lam := 1)).comp locH).continuous) fun α ↦ ?_
        simp only [manifoldH1ToL2_smoothToH1]
        rw [chartLocL2_smoothToL2, chartLocH1_smoothToH1, sobolevEmbed_ccInfToSobolevH]
      let K_euc : Set (EucSpace (2 * d)) := (eucRealCoordEquiv d).symm '' (e '' K)
      have hK_src : K ⊆ e.source := hK_sub.trans (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact e.map_target (hV_sub hx))
      have hK_cov : K ⊆ (E.cover i : Set M) := hK_sub.trans (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hV_sub_Uei hx).2)
      have hKeuc_cpt : IsCompact K_euc :=
        (hK_cpt.image_of_continuousOn (e.continuousOn.mono hK_src)).image
          (eucRealCoordEquiv d).symm.continuous
      have hKeuc_sub : K_euc ⊆ V := by
        rintro _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
        rcases hK_sub hyK with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [e.right_inv (hV_sub hx), (eucRealCoordEquiv d).symm_apply_apply]; exact hx
      let ψ_wt_e : EucSpace (2 * d) → AltFiber d (d + 1) := fun x ↦
        if eucRealCoordEquiv d x ∈ e.target ∧ e.symm (eucRealCoordEquiv d x) ∈ E.cover i then
          (Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d x))) : ℂ) •
            altCoordEquiv d (d + 1) (ψ.inChart i e he (eucRealCoordEquiv d x))
        else 0
      have hψwte_zero : ∀ x ∉ K_euc, ψ_wt_e x = 0 := fun x hx ↦ by
        dsimp only [ψ_wt_e]
        by_cases hcond : eucRealCoordEquiv d x ∈ e.target ∧
            e.symm (eucRealCoordEquiv d x) ∈ E.cover i
        · have hnotK : e.symm (eucRealCoordEquiv d x) ∉ K := fun hmem ↦ hx
            ⟨eucRealCoordEquiv d x, ⟨e.symm (eucRealCoordEquiv d x), hmem, e.right_inv hcond.1⟩,
              (eucRealCoordEquiv d).symm_apply_apply x⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hψ_supp i e he _ hcond.1 hnotK,
            map_zero, smul_zero]
        · exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
      let Aψ : EucSpace (2 * d) → AltFiber d (d + 1) := fun x ↦
        if x ∈ U_ei then cinfChartMetricOp g e he (d + 1) x (ψ_wt_e x) else 0
      have hAψ_eq : ∀ x, Aψ x = cinfChartMetricOp g e he (d + 1) x (ψ_wt_e x) := fun x ↦ by
        by_cases hx : x ∈ U_ei
        · exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
        · have hnotK : x ∉ K_euc := fun h ↦ hx (hV_sub_Uei (hKeuc_sub h))
          dsimp only [Aψ]
          rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hψwte_zero x hnotK, map_zero]
      have hAψ_cd : ContDiff ℝ ∞ Aψ := by
        rw [contDiff_iff_contDiffAt]; intro x
        by_cases hx : x ∈ U_ei
        · let coordR := (altCoordEquiv d (d + 1)).toContinuousLinearMap.restrictScalars ℝ
          have hψ_cd : ContDiffAt ℝ ∞
              (fun z ↦ altCoordEquiv d (d + 1) (ψ.inChart i e he (eucRealCoordEquiv d z))) x :=
            ((coordR.contDiff.comp_contDiffOn (ψ.contDiffOn i e he)).comp
              (eucRealCoordEquiv d).contDiff.contDiffOn fun _ hz ↦ hz).contDiffAt
              (hUei_open.mem_nhds hx)
          have hwt_cd : ContDiffAt ℝ ∞
              (fun z ↦ Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d z)))) x :=
            Real.contDiff_exp.contDiffAt.comp x
              ((((E.weight_smooth i e he).comp (eucRealCoordEquiv d).contDiff.contDiffOn
                fun _ hz ↦ hz).contDiffAt (hUei_open.mem_nhds hx)).neg)
          have hA_cd := (contDiffOn_cinfChartMetricOp (k := d + 1) g e he).contDiffAt
            ((e.open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds hx.1)
          have hev : Aψ =ᶠ[𝓝 x] fun z ↦ cinfChartMetricOp g e he (d + 1) z
              ((Real.exp (-E.weight i (e.symm (eucRealCoordEquiv d z))) : ℂ) •
                altCoordEquiv d (d + 1) (ψ.inChart i e he (eucRealCoordEquiv d z))) := by
            filter_upwards [hUei_open.mem_nhds hx] with z hz
            have hcond : eucRealCoordEquiv d z ∈ e.target ∧
                e.symm (eucRealCoordEquiv d z) ∈ E.cover i := hz
            dsimp only [Aψ, ψ_wt_e]
            rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          exact (contDiffAt_clm_apply_complex_26b hA_cd
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hwt_cd).smul
              hψ_cd)).congr_of_eventuallyEq hev
        · have hnotK : x ∉ K_euc := fun h ↦ hx (hV_sub_Uei (hKeuc_sub h))
          have hev0 : Aψ =ᶠ[𝓝 x] 0 := by
            filter_upwards [hKeuc_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with z hz
            rw [hAψ_eq z, hψwte_zero z hz, map_zero]; rfl
          exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
      have hAψ_supp : HasCompactSupport Aψ :=
        HasCompactSupport.of_support_subset_isCompact hKeuc_cpt fun x hx ↦ by
          by_contra hnotK
          rw [Function.mem_support, hAψ_eq x, hψwte_zero x hnotK, map_zero] at hx; exact hx rfl
      let wAψ : Lp (AltFiber d (d + 1)) 2 (volume : Measure (EucSpace (2 * d))) :=
        (hAψ_supp.toSchwartzMap hAψ_cd).toLp 2 volume
      have hpair_L2 : ∀ v : LbL2 g E (d + 1),
          ⟪v, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ =
            ⟪sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
              (locL (lbL2ToManifoldL2 g E i (d + 1) ρ_out hρ_out hρ_out_sub v)), wAψ⟫_ℂ :=
        fun v ↦ by
        refine DenseRange.induction_on (lbSmoothToL2_denseRange g E (d + 1)) v
          (isClosed_eq (continuous_id.inner continuous_const)
            (((sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1).continuous.comp
              (locL.comp (lbL2ToManifoldL2 g E i (d + 1) ρ_out hρ_out hρ_out_sub)).continuous).inner
              continuous_const)) fun α ↦ ?_
        rw [inner_lbSmoothToL2, lbL2Inner_eq_eucIntegral_of_support_subset g E i (by omega) he ψ α
          K hK_cpt hK_src hK_cov hψ_supp, lbL2ToManifoldL2_lbSmoothToL2, chartLocL2_smoothToL2,
          L2.inner_def]
        let β_out := lbMulCutoff E i (d + 1) ρ_out hρ_out hρ_out_sub α
        have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he (d + 1) hcb_r ρ hρ_cd
          hρ_sub β_out
        have hloc_ae : sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
            (ccInfToSobolevH 0 1 (cinfFormInEucChart d (d + 1) e he (cinfSmulFun ρ hρ_cd β_out))
              hsm.1 hsm.2.1) =ᵐ[volume]
            cinfFormInEucChart d (d + 1) e he (cinfSmulFun ρ hρ_cd β_out) := by
          change sobolevToL2 (2 * d) (AltFiber d (d + 1)) 1
            (schwartzFourierToSobolevH 0 1 (hsm.2.1.toSchwartzMap hsm.1)) =ᵐ[volume] _
          rw [sobolevToL2_schwartzFourierToSobolevH]
          exact (hsm.2.1.toSchwartzMap hsm.1).coeFn_toLp 2 volume
        refine integral_congr_ae ?_
        filter_upwards [hloc_ae,
          (hAψ_supp.toSchwartzMap hAψ_cd).coeFn_toLp 2 volume] with x hx1 hx2
        rw [hx1, hx2]
        change ⟪_, cinfChartMetricOp g e he (d + 1) x (ψ_wt_e x)⟫_ℂ = ⟪_, Aψ x⟫_ℂ
        rw [hAψ_eq x]
        by_cases hxK : x ∈ K_euc
        · have hxV : x ∈ V := hKeuc_sub hxK
          have hxt : eucRealCoordEquiv d x ∈ e.target := hV_sub hxV
          have hxi : e.symm (eucRealCoordEquiv d x) ∈ E.cover i := (hV_sub_Uei hxV).2
          have hρ1 : ρ (e.symm (eucRealCoordEquiv d x)) = 1 :=
            hρ_one _ ⟨eucRealCoordEquiv d x, ⟨x, hxV, rfl⟩, rfl⟩
          have hts : e.symm (eucRealCoordEquiv d x) ∈ tsupport ρ :=
            subset_closure (by rw [Function.mem_support, hρ1]; exact one_ne_zero)
          have hρo1 : ρ_out (e.symm (eucRealCoordEquiv d x)) = 1 :=
            hρ_out_one _ (hVout_sub hts)
          dsimp only [cinfFormInEucChart, β_out]
          rw [cinfSmulFun_inChart_of_mem _ _ _ _ hxt, hρ1, Complex.ofReal_one, one_smul,
            lbMulCutoff_inChart_of_mem E i (d + 1) ρ_out hρ_out hρ_out_sub α he hxt hxi,
            hρo1, Complex.ofReal_one, one_smul]
        · rw [hψwte_zero x hxK, map_zero, inner_zero_right, inner_zero_right]
      rw [hpair_L2 (lbEnergyToL2 hd g E hc hcurv w),
        ← manifoldH1ToL2_lbEnergyToManifoldH1 hd g E hc hcurv i ρ_out hρ_out hρ_out_sub w,
        hloc_compat, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgLoc_ae,
        (hAψ_supp.toSchwartzMap hAψ_cd).coeFn_toLp 2 volume] with x hxg hxw
      rw [hxw]
      change ⟪_, Aψ x⟫_ℂ = ⟪gLoc x, cinfChartMetricOp g e he (d + 1) x (ψ_wt_e x)⟫_ℂ
      rw [hAψ_eq x]
      by_cases hxK : x ∈ K_euc
      · rw [hxg (hKeuc_sub hxK)]
      · rw [hψwte_zero x hxK, map_zero, inner_zero_right, inner_zero_right]
  choose iPt ePt hePt xPt rPt hrPt hcbPt hcovPt gLoc hpIn hgLoc_cd hpairPt using hloc_pt
  let VPt : M → Set (EucSpace (2 * d)) := fun p ↦ Metric.ball (xPt p) (rPt p / 2)
  have hVPt_sub : ∀ p, VPt p ⊆ (eucRealCoordEquiv d) ⁻¹' (ePt p).target := fun p x hx ↦
    hcbPt p (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith [hrPt p])
  let WPt : M → Set M := fun p ↦ (ePt p).symm '' (eucRealCoordEquiv d '' VPt p)
  have hWPt_open : ∀ p, IsOpen (WPt p) := fun p ↦ by
    have hball_sub : eucRealCoordEquiv d '' VPt p ⊆ (ePt p).target := by
      rintro _ ⟨x, hx, rfl⟩; exact hVPt_sub p hx
    have hEq : WPt p = (ePt p).source ∩ (ePt p) ⁻¹' (eucRealCoordEquiv d '' VPt p) := by
      ext y; constructor
      · rintro ⟨w', hw', rfl⟩
        exact ⟨(ePt p).map_target (hball_sub hw'),
          by simpa [(ePt p).right_inv (hball_sub hw')] using hw'⟩
      · rintro ⟨hy, hwy⟩; exact ⟨ePt p y, hwy, (ePt p).left_inv hy⟩
    rw [hEq]
    exact (ePt p).continuousOn.isOpen_inter_preimage (ePt p).open_source
      ((eucRealCoordEquiv d).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  have hWPt_src : ∀ p, WPt p ⊆ (ePt p).source := fun p ↦ by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (ePt p).map_target (hVPt_sub p hx)
  have hWPt_cov : ∀ p, WPt p ⊆ (E.cover (iPt p) : Set M) := fun p ↦ by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hcovPt p ⟨eucRealCoordEquiv d x,
      ⟨x, by rw [Metric.mem_ball] at hx ⊢; linarith [hrPt p], rfl⟩, rfl⟩
  -- Step 2: Overlap compatibility — on `WPt p ∩ WPt q`, `gLoc p` & `gLoc q` match via `E.trans`!
  have hoverlap : ∀ (p q : M) (y : M), y ∈ WPt p → y ∈ WPt q →
      E.trans (iPt p) (iPt q) y •
        (((altCoordEquiv d (d + 1)).symm
            (gLoc q ((eucRealCoordEquiv d).symm (ePt q y)))).compContinuousLinearMap
          (fderiv ℝ ((ePt p).symm.trans (ePt q)) (ePt p y))) =
      (altCoordEquiv d (d + 1)).symm (gLoc p ((eucRealCoordEquiv d).symm (ePt p y))) := by
    intro p q y hyp hyq
    let O_euc : Set (EucSpace (2 * d)) :=
      VPt p ∩ (fun x ↦ (ePt p).symm (eucRealCoordEquiv d x)) ⁻¹' WPt q
    have hO_open : IsOpen O_euc := by
      have h1 : IsOpen (eucRealCoordEquiv d '' VPt p ∩ (ePt p).symm ⁻¹' WPt q) :=
        ((ePt p).continuousOn_symm.mono (by
          rintro _ ⟨x, hx, rfl⟩; exact hVPt_sub p hx)).isOpen_inter_preimage
          ((eucRealCoordEquiv d).toHomeomorph.isOpenMap _ Metric.isOpen_ball) (hWPt_open q)
      have hEq : O_euc = (eucRealCoordEquiv d) ⁻¹'
          (eucRealCoordEquiv d '' VPt p ∩ (ePt p).symm ⁻¹' WPt q) := by
        ext x; simp [O_euc, (eucRealCoordEquiv d).injective.mem_set_image]
      rw [hEq]; exact h1.preimage (eucRealCoordEquiv d).continuous
    have hx_p_O : (eucRealCoordEquiv d).symm (ePt p y) ∈ O_euc := by
      rcases hyp with ⟨_, ⟨x, hx, rfl⟩, hy_eq⟩
      have hwx : ePt p y = eucRealCoordEquiv d x := by
        rw [← hy_eq, (ePt p).right_inv (hVPt_sub p hx)]
      rw [hwx, (eucRealCoordEquiv d).symm_apply_apply]
      exact ⟨hx, by change (ePt p).symm (eucRealCoordEquiv d x) ∈ WPt q; rw [hy_eq]; exact hyq⟩
    let η_q : EucSpace (2 * d) → AltFiber d (d + 1) := fun x ↦
      altCoordEquiv d (d + 1)
        (E.trans (iPt p) (iPt q) ((ePt p).symm (eucRealCoordEquiv d x)) •
          (((altCoordEquiv d (d + 1)).symm
            (gLoc q ((eucRealCoordEquiv d).symm
              (((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x))))).compContinuousLinearMap
            (fderiv ℝ ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x))))
    have hO_sub_tr : eucRealCoordEquiv d '' O_euc ⊆ ((ePt p).symm.trans (ePt q)).source := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨hVPt_sub p hx.1, hWPt_src q hx.2⟩
    have hηq_cd : ContDiffOn ℝ ∞ η_q O_euc := by
      have htr : ContDiffOn ℝ ∞ ((ePt p).symm.trans (ePt q))
          (((ePt p).symm.trans (ePt q)).source) :=
        (chartTransition_contDiffOn_real (hePt p) (hePt q)).of_le (by simp)
      let W_tr : Set (Fin d → ℂ) := eucRealCoordEquiv d '' O_euc
      have hWtr_open : IsOpen W_tr := (eucRealCoordEquiv d).toHomeomorph.isOpenMap _ hO_open
      let symmR := (altCoordEquiv d (d + 1)).symm.toContinuousLinearMap.restrictScalars ℝ
      have hinner : ContDiffOn ℝ ∞
          (fun w' ↦ (altCoordEquiv d (d + 1)).symm
            (gLoc q ((eucRealCoordEquiv d).symm (((ePt p).symm.trans (ePt q)) w')))) W_tr := by
        refine symmR.contDiff.comp_contDiffOn
          ((hgLoc_cd q).comp ((eucRealCoordEquiv d).symm.contDiff.comp_contDiffOn
            (htr.mono hO_sub_tr)) ?_)
        rintro _ ⟨x, hx, rfl⟩
        rcases hx.2 with ⟨_, ⟨z, hz, rfl⟩, hy'⟩
        have h1 : ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x) = eucRealCoordEquiv d z := by
          calc ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x)
              = ePt q ((ePt p).symm (eucRealCoordEquiv d x)) := rfl
            _ = ePt q ((ePt q).symm (eucRealCoordEquiv d z)) := congrArg (ePt q) hy'.symm
            _ = eucRealCoordEquiv d z := (ePt q).right_inv (hVPt_sub q hz)
        dsimp only; rw [h1, (eucRealCoordEquiv d).symm_apply_apply]; exact hz
      have hpull := contDiffOn_compCLM_fderiv hWtr_open (htr.mono hO_sub_tr) hinner
      have hWtr_sub : W_tr ⊆ (ePt p).target ∩ (ePt p).symm ⁻¹'
          ((E.cover (iPt p) : Set M) ∩ (E.cover (iPt q) : Set M)) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hVPt_sub p hx.1, hWPt_cov p ⟨_, ⟨x, hx.1, rfl⟩, rfl⟩, hWPt_cov q hx.2⟩
      have htrans_cd : ContDiffOn ℝ ∞ (E.trans (iPt p) (iPt q) ∘ (ePt p).symm) W_tr :=
        ((E.trans_hol (iPt p) (iPt q) (ePt p) (hePt p)).restrict_scalars ℝ).mono hWtr_sub
      let coordR := (altCoordEquiv d (d + 1)).toContinuousLinearMap.restrictScalars ℝ
      exact (coordR.contDiff.comp_contDiffOn (htrans_cd.smul hpull)).comp
        (eucRealCoordEquiv d).contDiff.contDiffOn fun x hx ↦ ⟨x, hx, rfl⟩
    have hdiff_zero : ∀ x ∈ O_euc, gLoc p x - η_q x = 0 := by
      have hgp_O : ContDiffOn ℝ ∞ (gLoc p) O_euc := (hgLoc_cd p).mono fun _ hx ↦ hx.1
      refine eq_zero_of_integral_inner_metricOp_eq_zero_26b g (ePt p) (hePt p) (d + 1) hO_open
        (fun x hx ↦ hVPt_sub p hx.1) (hgp_O.sub hηq_cd) ?_
      intro φ hφ_cd hφ_supp hφ_sub
      -- Lift `φ_tilde x = e^{φ_{i_p}} φ x` to a global bundle test form `ψ`:
      let U_p : Set (EucSpace (2 * d)) :=
        (eucRealCoordEquiv d) ⁻¹' ((ePt p).target ∩ (ePt p).symm ⁻¹' (E.cover (iPt p) : Set M))
      have hUp_open : IsOpen U_p :=
        ((ePt p).isOpen_inter_preimage_symm (E.cover (iPt p)).isOpen).preimage
          (eucRealCoordEquiv d).continuous
      have hO_sub_Up : O_euc ⊆ U_p := fun x hx ↦
        ⟨hVPt_sub p hx.1, hWPt_cov p ⟨_, ⟨x, hx.1, rfl⟩, rfl⟩⟩
      let φ_t : EucSpace (2 * d) → AltFiber d (d + 1) := fun x ↦
        if x ∈ U_p then
          (Real.exp (E.weight (iPt p) ((ePt p).symm (eucRealCoordEquiv d x))) : ℂ) • φ x
        else 0
      have hφt_cd : ContDiff ℝ ∞ φ_t := by
        rw [contDiff_iff_contDiffAt]; intro x
        by_cases hx : x ∈ U_p
        · have hwt : ContDiffAt ℝ ∞
              (fun z ↦ Real.exp (E.weight (iPt p) ((ePt p).symm (eucRealCoordEquiv d z)))) x :=
            Real.contDiff_exp.contDiffAt.comp x
              (((E.weight_smooth (iPt p) (ePt p) (hePt p)).comp
                (eucRealCoordEquiv d).contDiff.contDiffOn fun _ hz ↦ hz).contDiffAt
                (hUp_open.mem_nhds hx))
          have hev : φ_t =ᶠ[𝓝 x] fun z ↦
              (Real.exp (E.weight (iPt p) ((ePt p).symm (eucRealCoordEquiv d z))) : ℂ) • φ z := by
            filter_upwards [hUp_open.mem_nhds hx] with z hz
            exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
          exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hwt).smul
            hφ_cd.contDiffAt).congr_of_eventuallyEq hev
        · have hev0 : φ_t =ᶠ[𝓝 x] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
              fun hts ↦ hx (hO_sub_Up (hφ_sub hts))] with z hz
            by_cases hzu : z ∈ U_p <;> simp [φ_t, hzu, hz]
          exact (contDiffAt_const (c := (0 : AltFiber d (d + 1)))).congr_of_eventuallyEq hev0
      have hφt_supp : HasCompactSupport φ_t :=
        hφ_supp.mono fun x hx h0 ↦ hx (by
          dsimp only [φ_t]; by_cases hxu : x ∈ U_p <;> simp [hxu, h0])
      have hφt_tsupp_O : tsupport φ_t ⊆ O_euc :=
        (closure_minimal (fun x hx ↦ by
          rw [Function.mem_support] at hx
          by_cases hxu : x ∈ U_p
          · exact subset_closure fun h0 ↦ hx (by simp [φ_t, hxu, h0])
          · simp [φ_t, hxu] at hx) isClosed_closure).trans hφ_sub
      have hφt_sub_U : tsupport φ_t ⊆ (eucRealCoordEquiv d) ⁻¹' (ePt p).target :=
        hφt_tsupp_O.trans fun _ hx ↦ hVPt_sub p hx.1
      have hφt_cov : (ePt p).symm '' (eucRealCoordEquiv d '' tsupport φ_t) ⊆
          (E.cover (iPt p) : Set M) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hO_sub_Up (hφt_tsupp_O hx)).2
      let ψ := lbFormOfChartCompactSupport E (iPt p) (ePt p) (hePt p) (d + 1)
        φ_t hφt_cd hφt_supp hφt_sub_U hφt_cov
      let K_ψ : Set M := (ePt p).symm '' (eucRealCoordEquiv d '' tsupport φ_t)
      have hKψ_tgt : eucRealCoordEquiv d '' tsupport φ_t ⊆ (ePt p).target := by
        rintro _ ⟨x, hx, rfl⟩; exact hφt_sub_U hx
      have hKψ_cpt : IsCompact K_ψ :=
        (hφt_supp.isCompact.image (eucRealCoordEquiv d).continuous).image_of_continuousOn
          ((ePt p).continuousOn_symm.mono hKψ_tgt)
      have hKψ_Wp : K_ψ ⊆ WPt p := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, (hφt_tsupp_O hx).1, rfl⟩, rfl⟩
      have hKψ_Wq : K_ψ ⊆ WPt q := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hφt_tsupp_O hx).2
      have hψ_supp : ∀ j e' he' w', w' ∈ e'.target → e'.symm w' ∉ K_ψ → ψ.inChart j e' he' w' = 0 :=
        fun _ _ _ _ hw' hnotK ↦
          lbFormOfChartCompactSupport_vanish_outside E (iPt p) (ePt p) (hePt p) (d + 1)
            φ_t hφt_cd hφt_supp hφt_sub_U hφt_cov _ hw' hnotK
      have hψ_wt_p : ∀ x,
          (if eucRealCoordEquiv d x ∈ (ePt p).target ∧
              (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt p) then
            (Real.exp (-E.weight (iPt p) ((ePt p).symm (eucRealCoordEquiv d x))) : ℂ) •
              altCoordEquiv d (d + 1) (ψ.inChart (iPt p) (ePt p) (hePt p) (eucRealCoordEquiv d x))
          else 0) = φ x := fun x ↦ by
        by_cases hx : x ∈ U_p
        · have hcond : eucRealCoordEquiv d x ∈ (ePt p).target ∧
              (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt p) := hx
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
            lbFormOfChartCompactSupport_inChart_self E (iPt p) (ePt p) (hePt p) (d + 1)
              φ_t hφt_cd hφt_supp hφt_sub_U hφt_cov hx.1 hx.2]
          dsimp only [φ_t]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, smul_smul, ← Complex.ofReal_mul,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
        · have hnotc : ¬ (eucRealCoordEquiv d x ∈ (ePt p).target ∧
              (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt p)) := hx
          rw [ite_eq_right_iff.mpr fun h ↦ (hnotc h).elim]
          exact (image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hO_sub_Up (hφ_sub hts))).symm
      -- Build smooth global `β_q` agreeing with `gLoc q` on `K_ψ`:
      let K_q_euc : Set (EucSpace (2 * d)) := (eucRealCoordEquiv d).symm '' (ePt q '' K_ψ)
      have hKq_cpt : IsCompact K_q_euc :=
        (hKψ_cpt.image_of_continuousOn ((ePt q).continuousOn.mono
          (hKψ_Wq.trans (hWPt_src q)))).image (eucRealCoordEquiv d).symm.continuous
      have hKq_sub : K_q_euc ⊆ VPt q := by
        rintro _ ⟨_, ⟨z, hzK, rfl⟩, rfl⟩
        rcases hKψ_Wq hzK with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [(ePt q).right_inv (hVPt_sub q hx), (eucRealCoordEquiv d).symm_apply_apply]; exact hx
      have hχq_ex : ∃ χ_q : EucSpace (2 * d) → ℝ, ContDiff ℝ ∞ χ_q ∧ HasCompactSupport χ_q ∧
          tsupport χ_q ⊆ VPt q ∧ ∀ z ∈ K_q_euc, χ_q z = 1 := by
        by_cases hne : K_q_euc.Nonempty
        · obtain ⟨zmax, hzmax, hmax⟩ := hKq_cpt.exists_isMaxOn hne
            (continuous_id.dist continuous_const).continuousOn
          have hlt : dist zmax (xPt q) < rPt q / 2 := Metric.mem_ball.mp (hKq_sub hzmax)
          let r_in : ℝ := max (dist zmax (xPt q)) (rPt q / 4)
          have hrin_pos : 0 < r_in := lt_of_lt_of_le (by positivity [hrPt q]) (le_max_right _ _)
          have hrin_lt : r_in < rPt q / 2 := max_lt hlt (by linarith [hrPt q])
          let χb : ContDiffBump (xPt q) :=
            ⟨r_in, (r_in + rPt q / 2) / 2, hrin_pos, by linarith⟩
          refine ⟨χb, χb.contDiff, χb.hasCompactSupport, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · have h1 : z ∈ Metric.closedBall (xPt q) ((r_in + rPt q / 2) / 2) := by
              simpa [χb, ContDiffBump.tsupport_eq] using hz
            rw [Metric.mem_closedBall] at h1; exact Metric.mem_ball.mpr (by linarith)
          · exact χb.one_of_mem_closedBall (Metric.mem_closedBall.mpr
              ((hmax hz).trans (le_max_left _ _)))
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun z hz ↦ by
            rw [hne] at hz; exact hz.elim⟩
      obtain ⟨χ_q, hχq_cd, hχq_supp, hχq_sub, hχq_one⟩ := hχq_ex
      let gq_cut : EucSpace (2 * d) → AltFiber d (d + 1) := fun z ↦ χ_q z • gLoc q z
      have hgqc_cd : ContDiff ℝ ∞ gq_cut :=
        contDiff_smul_of_tsupport_subset_open Metric.isOpen_ball hχq_cd hχq_sub (hgLoc_cd q)
      have hgqc_supp : HasCompactSupport gq_cut := hasCompactSupport_smul_right hχq_supp _
      have hgqc_tsupp_V : tsupport gq_cut ⊆ VPt q :=
        (closure_minimal (fun z hz ↦ by
          rw [Function.mem_support] at hz
          exact subset_closure fun h0 ↦ hz (by simp [gq_cut, h0])) isClosed_closure).trans hχq_sub
      have hgqc_sub : tsupport gq_cut ⊆ (eucRealCoordEquiv d) ⁻¹' (ePt q).target :=
        hgqc_tsupp_V.trans (hVPt_sub q)
      have hgqc_cov : (ePt q).symm '' (eucRealCoordEquiv d '' tsupport gq_cut) ⊆
          (E.cover (iPt q) : Set M) := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hWPt_cov q ⟨_, ⟨z, hgqc_tsupp_V hz, rfl⟩, rfl⟩
      let β_q := lbFormOfChartCompactSupport E (iPt q) (ePt q) (hePt q) (d + 1)
        gq_cut hgqc_cd hgqc_supp hgqc_sub hgqc_cov
      have hβq_on_p : ∀ x ∈ tsupport φ_t,
          altCoordEquiv d (d + 1)
            (β_q.inChart (iPt p) (ePt p) (hePt p) (eucRealCoordEquiv d x)) = η_q x := fun x hx ↦ by
        have hxO := hφt_tsupp_O hx
        have hmem_tr : eucRealCoordEquiv d x ∈ ((ePt p).symm.trans (ePt q)).source :=
          hO_sub_tr ⟨x, hxO, rfl⟩
        have hxi_p : (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt p) :=
          (hO_sub_Up hxO).2
        have hxi_q : (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt q) := hWPt_cov q hxO.2
        have hbc := β_q.bundle_compat (iPt p) (iPt q) (ePt p) (hePt p) (eucRealCoordEquiv d x)
          (hVPt_sub p hxO.1) hxi_p hxi_q
        have hpb := β_q.pullback_compat (iPt q) (ePt p) (hePt p) (ePt q) (hePt q)
          (eucRealCoordEquiv d x) hmem_tr hxi_q
        rw [hbc, ← hpb]
        dsimp only [η_q]; congr 2; congr 1
        have hq_mem : (eucRealCoordEquiv d).symm (((ePt p).symm.trans (ePt q))
            (eucRealCoordEquiv d x)) ∈ K_q_euc :=
          ⟨((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x),
            ⟨(ePt p).symm (eucRealCoordEquiv d x),
              ⟨eucRealCoordEquiv d x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have hq_t : ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x) ∈ (ePt q).target :=
          (ePt q).map_source hmem_tr.2
        have hq_i : (ePt q).symm (((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x)) ∈
            E.cover (iPt q) := by
          have h2 : (ePt p).symm (eucRealCoordEquiv d x) ∈ (ePt q).source := hmem_tr.2
          change (ePt q).symm (ePt q ((ePt p).symm (eucRealCoordEquiv d x))) ∈ E.cover (iPt q)
          rw [(ePt q).left_inv h2]; exact hxi_q
        have h2 := lbFormOfChartCompactSupport_inChart_self E (iPt q) (ePt q) (hePt q) (d + 1)
          gq_cut hgqc_cd hgqc_supp hgqc_sub hgqc_cov
          (x := (eucRealCoordEquiv d).symm (((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv d x)))
          (by simpa [(eucRealCoordEquiv d).apply_symm_apply] using hq_t)
          (by simpa [(eucRealCoordEquiv d).apply_symm_apply] using hq_i)
        rw [(eucRealCoordEquiv d).apply_symm_apply] at h2
        have h3 := congrArg (altCoordEquiv d (d + 1)).symm h2
        rw [(altCoordEquiv d (d + 1)).symm_apply_apply] at h3
        rw [h3]; dsimp only [gq_cut]; rw [hχq_one _ hq_mem, one_smul]
      have hIp : (∫ x, ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) =
          ⟪lbEnergyToL2 hd g E hc hcurv w, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := by
        rw [hpairPt p ψ K_ψ hKψ_cpt hKψ_Wp hψ_supp]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [hψ_wt_p x]
      have hIq : (∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) =
          ⟪lbEnergyToL2 hd g E hc hcurv w, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := by
        have hL2_p : lbL2Inner g E (d + 1) ψ β_q =
            ∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ := by
          rw [lbL2Inner_eq_eucIntegral_of_support_subset g E (iPt p) (by omega) (hePt p) ψ β_q
            K_ψ hKψ_cpt (hKψ_Wp.trans (hWPt_src p)) (hKψ_Wp.trans (hWPt_cov p)) hψ_supp]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [hψ_wt_p x]
          by_cases hx : x ∈ tsupport φ_t
          · rw [hβq_on_p x hx]
          · have hφ0 : φ x = 0 := by
              by_cases hxu : x ∈ U_p
              · have h0 : φ_t x = 0 := image_eq_zero_of_notMem_tsupport hx
                dsimp only [φ_t] at h0
                rw [ite_eq_left_iff.mpr fun h ↦ (h hxu).elim] at h0
                have hne : (Real.exp (E.weight (iPt p)
                    ((ePt p).symm (eucRealCoordEquiv d x))) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
                exact (smul_eq_zero.mp h0).resolve_left hne
              · exact image_eq_zero_of_notMem_tsupport fun hts ↦ hxu (hO_sub_Up (hφ_sub hts))
            simp [hφ0]
        have hL2_q : lbL2Inner g E (d + 1) ψ β_q =
            ⟪lbEnergyToL2 hd g E hc hcurv w, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := by
          rw [lbL2Inner_eq_eucIntegral_of_support_subset g E (iPt q) (by omega) (hePt q) ψ β_q
            K_ψ hKψ_cpt (hKψ_Wq.trans (hWPt_src q)) (hKψ_Wq.trans (hWPt_cov q)) hψ_supp,
            hpairPt q ψ K_ψ hKψ_cpt hKψ_Wq hψ_supp]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
          by_cases hz : z ∈ K_q_euc
          · have hzV : z ∈ VPt q := hKq_sub hz
            have hzt : eucRealCoordEquiv d z ∈ (ePt q).target := hVPt_sub q hzV
            have hzi : (ePt q).symm (eucRealCoordEquiv d z) ∈ E.cover (iPt q) :=
              hWPt_cov q ⟨_, ⟨z, hzV, rfl⟩, rfl⟩
            rw [lbFormOfChartCompactSupport_inChart_self E (iPt q) (ePt q) (hePt q) (d + 1)
              gq_cut hgqc_cd hgqc_supp hgqc_sub hgqc_cov hzt hzi]
            dsimp only [gq_cut]; rw [hχq_one z hz, one_smul]
          · by_cases hcond : eucRealCoordEquiv d z ∈ (ePt q).target ∧
                (ePt q).symm (eucRealCoordEquiv d z) ∈ E.cover (iPt q)
            · have hnotK : (ePt q).symm (eucRealCoordEquiv d z) ∉ K_ψ := fun hmem ↦ hz
                ⟨eucRealCoordEquiv d z,
                  ⟨(ePt q).symm (eucRealCoordEquiv d z), hmem, (ePt q).right_inv hcond.1⟩,
                  (eucRealCoordEquiv d).symm_apply_apply z⟩
              rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
                hψ_supp (iPt q) (ePt q) (hePt q) _ hcond.1 hnotK,
                map_zero, smul_zero, map_zero, inner_zero_right, inner_zero_right]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, map_zero,
                inner_zero_right, inner_zero_right]
        exact hL2_p.symm.trans hL2_q
      have hint_p : Integrable
          (fun x ↦ ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) volume := by
        have hcont : Continuous
            (fun x ↦ ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) := by
          rw [continuous_iff_continuousAt]; intro x
          by_cases hx : x ∈ O_euc
          · exact ((hgLoc_cd p).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hx.1)).inner
              (((contDiffOn_cinfChartMetricOp g (ePt p) (hePt p)).continuousOn.continuousAt
                (((ePt p).open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds
                  (hVPt_sub p hx.1))).clm_apply hφ_cd.continuous.continuousAt)
          · have hev0 : (fun z ↦
                ⟪gLoc p z, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)]
                with z hz; simp [hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hint_q : Integrable
          (fun x ↦ ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) volume := by
        have hcont : Continuous
            (fun x ↦ ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) := by
          rw [continuous_iff_continuousAt]; intro x
          by_cases hx : x ∈ O_euc
          · exact (hηq_cd.continuousOn.continuousAt (hO_open.mem_nhds hx)).inner
              (((contDiffOn_cinfChartMetricOp g (ePt p) (hePt p)).continuousOn.continuousAt
                (((ePt p).open_target.preimage (eucRealCoordEquiv d).continuous).mem_nhds
                  (hVPt_sub p hx.1))).clm_apply hφ_cd.continuous.continuousAt)
          · have hev0 : (fun z ↦
                ⟪η_q z, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)]
                with z hz; simp [hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hsub : (∫ x, ⟪gLoc p x - η_q x,
            cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) =
          (∫ x, ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) -
          (∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) (d + 1) x (φ x)⟫_ℂ) := by
        simp_rw [inner_sub_left]; exact integral_sub hint_p hint_q
      rw [hsub, hIp, hIq, sub_self]
    have h0 := sub_eq_zero.mp (hdiff_zero _ hx_p_O)
    have h1 := congrArg (altCoordEquiv d (d + 1)).symm h0
    dsimp only [η_q] at h1
    rw [(altCoordEquiv d (d + 1)).symm_apply_apply, (eucRealCoordEquiv d).apply_symm_apply,
      (ePt p).left_inv (hWPt_src p hyp)] at h1
    have htr_val : ((ePt p).symm.trans (ePt q)) (ePt p y) = ePt q y := by
      change ePt q ((ePt p).symm (ePt p y)) = ePt q y; rw [(ePt p).left_inv (hWPt_src p hyp)]
    rw [htr_val] at h1
    exact h1.symm
  -- Step 3: Glue `{gLoc p}` into global smooth `w_sm : LineBundleCInfForm E (d + 1)`!
  let w_sm : LineBundleCInfForm E (d + 1) :=
    { inChart := fun j e _ w' ↦
        if w' ∈ e.target ∧ e.symm w' ∈ E.cover j then
          let p := e.symm w'
          E.trans j (iPt p) p •
            (((altCoordEquiv d (d + 1)).symm
              (gLoc p ((eucRealCoordEquiv d).symm (ePt p p)))).compContinuousLinearMap
              (fderiv ℝ (e.symm.trans (ePt p)) w'))
        else 0
      zero_outside := fun j e _ w' hw' ↦
        ite_eq_right_iff.mpr fun h ↦ (hw'.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2)).elim
      contDiffOn := fun j e he w₀ hw₀ ↦ by
        let p₀ := e.symm w₀
        let U_loc : Set (Fin d → ℂ) :=
          e.target ∩ e.symm ⁻¹' ((E.cover j : Set M) ∩ WPt p₀)
        have hUloc_open : IsOpen U_loc :=
          e.isOpen_inter_preimage_symm ((E.cover j).isOpen.inter (hWPt_open p₀))
        have hw₀_U : w₀ ∈ U_loc := ⟨hw₀.1, hw₀.2, hpIn p₀⟩
        have hUloc_sub_tr : U_loc ⊆ (e.symm.trans (ePt p₀)).source := fun w' hw' ↦
          ⟨hw'.1, hWPt_src p₀ hw'.2.2⟩
        have htr : ContDiffOn ℝ ∞ (e.symm.trans (ePt p₀)) U_loc :=
          ((chartTransition_contDiffOn_real he (hePt p₀)).of_le
            (le_top : (∞ : WithTop ℕ∞) ≤ ω)).mono hUloc_sub_tr
        let symmR := (altCoordEquiv d (d + 1)).symm.toContinuousLinearMap.restrictScalars ℝ
        have hinner : ContDiffOn ℝ ∞
            (fun w' ↦ (altCoordEquiv d (d + 1)).symm
              (gLoc p₀ ((eucRealCoordEquiv d).symm ((e.symm.trans (ePt p₀)) w')))) U_loc := by
          refine symmR.contDiff.comp_contDiffOn
            ((hgLoc_cd p₀).comp ((eucRealCoordEquiv d).symm.contDiff.comp_contDiffOn htr) ?_)
          intro w' hw'
          rcases hw'.2.2 with ⟨_, ⟨x, hx, rfl⟩, hy'⟩
          have hval : (e.symm.trans (ePt p₀)) w' = eucRealCoordEquiv d x := by
            calc (e.symm.trans (ePt p₀)) w' = ePt p₀ (e.symm w') := rfl
              _ = ePt p₀ ((ePt p₀).symm (eucRealCoordEquiv d x)) := congrArg (ePt p₀) hy'.symm
              _ = eucRealCoordEquiv d x := (ePt p₀).right_inv (hVPt_sub p₀ hx)
          dsimp only; rw [hval, (eucRealCoordEquiv d).symm_apply_apply]; exact hx
        have hpull := contDiffOn_compCLM_fderiv hUloc_open htr hinner
        have htrans_cd : ContDiffOn ℝ ∞ (E.trans j (iPt p₀) ∘ e.symm) U_loc :=
          ((E.trans_hol j (iPt p₀) e he).restrict_scalars ℝ).mono
            fun w' hw' ↦ ⟨hw'.1, hw'.2.1, hWPt_cov p₀ hw'.2.2⟩
        have hev : (fun w' ↦ if w' ∈ e.target ∧ e.symm w' ∈ E.cover j then
              E.trans j (iPt (e.symm w')) (e.symm w') •
                (((altCoordEquiv d (d + 1)).symm
                  (gLoc (e.symm w') ((eucRealCoordEquiv d).symm
                    (ePt (e.symm w') (e.symm w'))))).compContinuousLinearMap
                  (fderiv ℝ (e.symm.trans (ePt (e.symm w'))) w')) else 0) =ᶠ[𝓝 w₀]
            (fun w' ↦ E.trans j (iPt p₀) (e.symm w') •
              (((altCoordEquiv d (d + 1)).symm
                (gLoc p₀ ((eucRealCoordEquiv d).symm
                  ((e.symm.trans (ePt p₀)) w')))).compContinuousLinearMap
                (fderiv ℝ (e.symm.trans (ePt p₀)) w'))) := by
          filter_upwards [hUloc_open.mem_nhds hw₀_U] with w' hw'
          have hcond : w' ∈ e.target ∧ e.symm w' ∈ E.cover j := ⟨hw'.1, hw'.2.1⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          let p := e.symm w'
          have hov := hoverlap p p₀ p (hpIn p) hw'.2.2
          have hfd_comp : fderiv ℝ (e.symm.trans (ePt p₀)) w' =
              (fderiv ℝ ((ePt p).symm.trans (ePt p₀)) (ePt p p)).comp
                (fderiv ℝ (e.symm.trans (ePt p)) w') := by
            have hev_t : (e.symm.trans (ePt p₀)) =ᶠ[𝓝 w']
                ((ePt p).symm.trans (ePt p₀)) ∘ (e.symm.trans (ePt p)) := by
              let V_t := U_loc ∩ (e.symm.trans (ePt p)).source
              have hVt_open : IsOpen V_t := hUloc_open.inter (e.symm.trans (ePt p)).open_source
              filter_upwards [hVt_open.mem_nhds ⟨hw', ⟨hw'.1, hWPt_src p (hpIn p)⟩⟩] with z hz
              have hzp : e.symm z ∈ (ePt p).source := hz.2.2
              change ePt p₀ (e.symm z) = ePt p₀ ((ePt p).symm (ePt p (e.symm z)))
              rw [(ePt p).left_inv hzp]
            have hd1 : DifferentiableAt ℝ (e.symm.trans (ePt p)) w' :=
              (((chartTransition_contDiffOn_real he (hePt p)).of_le
                (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
                ((e.symm.trans (ePt p)).open_source.mem_nhds
                  ⟨hw'.1, hWPt_src p (hpIn p)⟩)).differentiableAt (by simp)
            have hd2 : DifferentiableAt ℝ ((ePt p).symm.trans (ePt p₀)) (ePt p p) :=
              (((chartTransition_contDiffOn_real (hePt p) (hePt p₀)).of_le
                (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
                (((ePt p).symm.trans (ePt p₀)).open_source.mem_nhds
                  ⟨(ePt p).map_source (hWPt_src p (hpIn p)), by
                    change (ePt p).symm (ePt p p) ∈ (ePt p₀).source
                    rw [(ePt p).left_inv (hWPt_src p (hpIn p))]
                    exact hWPt_src p₀ hw'.2.2⟩)).differentiableAt (by simp)
            rw [hev_t.fderiv_eq, fderiv_comp w' hd2 hd1]; rfl
          rw [hfd_comp, ← hov]
          ext v
          change E.trans j (iPt p) p * (E.trans (iPt p) (iPt p₀) p *
              ((altCoordEquiv d (d + 1)).symm
                (gLoc p₀ ((eucRealCoordEquiv d).symm (ePt p₀ p)))) _) =
            E.trans j (iPt p₀) p *
              ((altCoordEquiv d (d + 1)).symm
                (gLoc p₀ ((eucRealCoordEquiv d).symm (ePt p₀ p)))) _
          rw [← mul_assoc,
            E.trans_cocycle j (iPt p) (iPt p₀) hw'.2.1 (hWPt_cov p (hpIn p))
              (hWPt_cov p₀ hw'.2.2)]
          rfl
        exact (((htrans_cd.smul hpull).contDiffAt
          (hUloc_open.mem_nhds hw₀_U)).congr_of_eventuallyEq hev).contDiffWithinAt
      pullback_compat := fun j e₁ he₁ e₂ he₂ w' hw' hj ↦ by
        have hw1 : w' ∈ e₁.target := hw'.1
        have hw2 : (e₁.symm.trans e₂) w' ∈ e₂.target := e₂.map_source hw'.2
        have hsymm : e₂.symm ((e₁.symm.trans e₂) w') = e₁.symm w' := e₂.left_inv hw'.2
        have hc1 : w' ∈ e₁.target ∧ e₁.symm w' ∈ E.cover j := ⟨hw1, hj⟩
        have hc2 : (e₁.symm.trans e₂) w' ∈ e₂.target ∧
            e₂.symm ((e₁.symm.trans e₂) w') ∈ E.cover j := by rw [hsymm]; exact ⟨hw2, hj⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc2).elim, ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
          hsymm]
        let p := e₁.symm w'
        have hfd : fderiv ℝ (e₁.symm.trans (ePt p)) w' =
            (fderiv ℝ (e₂.symm.trans (ePt p)) ((e₁.symm.trans e₂) w')).comp
              (fderiv ℝ (e₁.symm.trans e₂) w') := by
          have hev : (e₁.symm.trans (ePt p)) =ᶠ[𝓝 w']
              (e₂.symm.trans (ePt p)) ∘ (e₁.symm.trans e₂) := by
            let V := (e₁.symm.trans e₂).source ∩ (e₁.symm.trans (ePt p)).source
            have hV_open : IsOpen V :=
              (e₁.symm.trans e₂).open_source.inter (e₁.symm.trans (ePt p)).open_source
            filter_upwards [hV_open.mem_nhds ⟨hw', ⟨hw'.1, hWPt_src p (hpIn p)⟩⟩] with z hz
            have hz2 : e₁.symm z ∈ e₂.source := hz.1.2
            change ePt p (e₁.symm z) = ePt p (e₂.symm (e₂ (e₁.symm z)))
            rw [e₂.left_inv hz2]
          have hd1 : DifferentiableAt ℝ (e₁.symm.trans e₂) w' :=
            (((chartTransition_contDiffOn_real he₁ he₂).of_le
              (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
              ((e₁.symm.trans e₂).open_source.mem_nhds hw')).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (e₂.symm.trans (ePt p)) ((e₁.symm.trans e₂) w') :=
            (((chartTransition_contDiffOn_real he₂ (hePt p)).of_le
              (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
              ((e₂.symm.trans (ePt p)).open_source.mem_nhds
                ⟨hw2, by
                  change e₂.symm ((e₁.symm.trans e₂) w') ∈ (ePt p).source
                  rw [hsymm]; exact hWPt_src p (hpIn p)⟩)).differentiableAt (by simp)
          rw [hev.fderiv_eq, fderiv_comp w' hd2 hd1]
        dsimp only; rw [hfd]; ext v; rfl
      bundle_compat := fun j₁ j₂ e _ w' hw' h1 h2 ↦ by
        have hc1 : w' ∈ e.target ∧ e.symm w' ∈ E.cover j₁ := ⟨hw', h1⟩
        have hc2 : w' ∈ e.target ∧ e.symm w' ∈ E.cover j₂ := ⟨hw', h2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim,
          smul_smul, E.trans_cocycle j₁ j₂ (iPt (e.symm w')) h1 h2 (hWPt_cov _ (hpIn _))] }
  have hwsm_on_VPt : ∀ p x, x ∈ VPt p →
      altCoordEquiv d (d + 1) (w_sm.inChart (iPt p) (ePt p) (hePt p) (eucRealCoordEquiv d x)) =
        gLoc p x := fun p x hx ↦ by
    have hxt : eucRealCoordEquiv d x ∈ (ePt p).target := hVPt_sub p hx
    let y := (ePt p).symm (eucRealCoordEquiv d x)
    have hyp : y ∈ WPt p := ⟨eucRealCoordEquiv d x, ⟨x, hx, rfl⟩, rfl⟩
    have hov := hoverlap p y y hyp (hpIn y)
    have hepy : ePt p y = eucRealCoordEquiv d x := (ePt p).right_inv hxt
    rw [hepy, (eucRealCoordEquiv d).symm_apply_apply] at hov
    have hcond : eucRealCoordEquiv d x ∈ (ePt p).target ∧ y ∈ E.cover (iPt p) :=
      ⟨hxt, hWPt_cov p hyp⟩
    dsimp only [w_sm]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    change altCoordEquiv d (d + 1) (E.trans (iPt p) (iPt y) y • _) = _
    rw [hov, (altCoordEquiv d (d + 1)).apply_symm_apply]
  -- Step 4: Identify `lbEnergyToL2 w = lbSmoothToL2 w_sm` via finite partition of unity!
  have hw_eq_wsm : lbEnergyToL2 hd g E hc hcurv w = lbSmoothToL2 g E (d + 1) w_sm := by
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover WPt hWPt_open
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpIn p⟩)
    let N := F.card
    let idx : Fin N ≃ {p : M // p ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let W_fin : Fin N → Set M := fun k ↦ WPt (idx k).val
    have hWfin_cov : (Set.univ : Set M) ⊆ ⋃ k : Fin N, W_fin k := fun y hy ↦ by
      have h1 := hF_cov hy; rw [Set.mem_iUnion₂] at h1
      obtain ⟨p, hpF, hyp⟩ := h1
      exact Set.mem_iUnion.mpr ⟨idx.symm ⟨p, hpF⟩, by simpa [W_fin] using hyp⟩
    obtain ⟨fP, hfP_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Fin d → ℂ))
      isClosed_univ W_fin (fun k ↦ hWPt_open _) hWfin_cov
    have hfP_cd : ∀ (k : Fin N) (e : OpenPartialHomeomorph M (Fin d → ℂ)),
        e ∈ atlas (Fin d → ℂ) M → ContDiffOn ℝ ∞ ((fP k) ∘ e.symm) e.target :=
      fun k e he w' hw' ↦ by
        let y : M := e.symm w'
        let c := chartAt (Fin d → ℂ) y
        have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
        have hfx : ContDiffOn ℝ ∞ ((fP k) ∘ c.symm) c.target := by
          have h0 := (contMDiff_iff.mp (fP k).contMDiff).2 y (fP k y)
          simpa [c, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id,
            Set.inter_univ, Set.univ_inter] using h0
        have htr : ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source :=
          (chartTransition_contDiffOn_real he hc).of_le (by simp)
        have hmem_tr : w' ∈ (e.symm.trans c).source := ⟨hw', mem_chart_source _ _⟩
        have hev : ((fP k) ∘ e.symm) =ᶠ[𝓝 w'] ((fP k) ∘ c.symm) ∘ (e.symm.trans c) := by
          filter_upwards [(e.symm.trans c).open_source.mem_nhds hmem_tr] with z hz
          have hzc : e.symm z ∈ c.source := hz.2
          change fP k (e.symm z) = fP k (c.symm (c (e.symm z))); rw [c.left_inv hzc]
        exact (((hfx.contDiffAt (c.open_target.mem_nhds
          (c.map_source (mem_chart_source _ _)))).comp w'
          (htr.contDiffAt ((e.symm.trans c).open_source.mem_nhds hmem_tr))).congr_of_eventuallyEq
          hev).contDiffWithinAt
    have hinner_eq : ∀ ψ : LineBundleCInfForm E (d + 1),
        ⟪lbEnergyToL2 hd g E hc hcurv w, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ =
          ⟪lbSmoothToL2 g E (d + 1) w_sm, lbSmoothToL2 g E (d + 1) ψ⟫_ℂ := fun ψ ↦ by
      have hsum_ψ : ∑ k : Fin N, lbSmulFun E (d + 1) (fP k) (hfP_cd k) ψ = ψ := by
        apply LineBundleCInfForm.ext; intro j e he w'
        by_cases hcond : w' ∈ e.target ∧ e.symm w' ∈ E.cover j
        · rw [LineBundleCInfForm.inChart_sum]
          ext v
          rw [ContinuousAlternatingMap.sum_apply]
          have hterm : ∀ k : Fin N,
              (lbSmulFun E (d + 1) (fP k) (hfP_cd k) ψ).inChart j e he w' v =
              (fP k (e.symm w') : ℂ) * ψ.inChart j e he w' v := fun k ↦ by
            rw [lbSmulFun_inChart_of_mem (hfP_cd k) ψ j he hcond.1 hcond.2]; rfl
          simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
          have h1 : ∑ k : Fin N, fP k (e.symm w') = 1 := by
            have := fP.sum_eq_one (Set.mem_univ (e.symm w'))
            rwa [finsum_eq_sum_of_fintype] at this
          rw [h1, Complex.ofReal_one, one_mul]
        · have hnot : w' ∉ e.target ∨ e.symm w' ∉ E.cover j := not_and_or.mp hcond
          rw [LineBundleCInfForm.inChart_sum, ψ.zero_outside j e he w' hnot]
          exact Finset.sum_eq_zero fun k _ ↦
            (lbSmulFun E (d + 1) (fP k) (hfP_cd k) ψ).zero_outside j e he w' hnot
      rw [← hsum_ψ, map_sum, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let p := (idx k).val
      let ψ_k := lbSmulFun E (d + 1) (fP k) (hfP_cd k) ψ
      let K_k : Set M := tsupport (fP k)
      have hKk_cpt : IsCompact K_k :=
        isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
      have hKk_sub : K_k ⊆ WPt p := hfP_sub k
      have hψk_supp : ∀ j e' he' w', w' ∈ e'.target → e'.symm w' ∉ K_k →
          ψ_k.inChart j e' he' w' = 0 := fun j e' he' w' hw' hnotK ↦ by
        by_cases hj : e'.symm w' ∈ E.cover j
        · rw [lbSmulFun_inChart_of_mem (hfP_cd k) ψ j he' hw' hj,
            image_eq_zero_of_notMem_tsupport hnotK, Complex.ofReal_zero, zero_smul]
        · exact ψ_k.zero_outside j e' he' w' (Or.inr hj)
      rw [hpairPt p ψ_k K_k hKk_cpt hKk_sub hψk_supp, inner_lbSmoothToL2,
        lbL2Inner_eq_eucIntegral_of_support_subset g E (iPt p) (by omega) (hePt p) ψ_k w_sm
          K_k hKk_cpt (hKk_sub.trans (hWPt_src p)) (hKk_sub.trans (hWPt_cov p)) hψk_supp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      by_cases hx : x ∈ VPt p
      · rw [hwsm_on_VPt p x hx]
      · by_cases hcond : eucRealCoordEquiv d x ∈ (ePt p).target ∧
            (ePt p).symm (eucRealCoordEquiv d x) ∈ E.cover (iPt p)
        · have hnotK : (ePt p).symm (eucRealCoordEquiv d x) ∉ K_k := fun hmem ↦ by
            rcases hKk_sub hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
            have hxz : x = z := (eucRealCoordEquiv d).injective (by
              rw [← (ePt p).right_inv hcond.1, ← hEq, (ePt p).right_inv (hVPt_sub p hz)])
            exact hx (hxz ▸ hz)
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
            hψk_supp (iPt p) (ePt p) (hePt p) _ hcond.1 hnotK,
            map_zero, smul_zero, map_zero, inner_zero_right, inner_zero_right]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, map_zero,
            inner_zero_right, inner_zero_right]
    have hall : ∀ v : LbL2 g E (d + 1),
        ⟪lbEnergyToL2 hd g E hc hcurv w - lbSmoothToL2 g E (d + 1) w_sm, v⟫_ℂ = 0 := fun v ↦ by
      refine DenseRange.induction_on (lbSmoothToL2_denseRange g E (d + 1)) v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun ψ ↦ ?_
      rw [inner_sub_left, hinner_eq ψ, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  -- Step 5: Deduce `lbLaplacianDbar g E (d + 1) w_sm = f` and `w_sm ∈ LineBundleBidegreeForms`!
  have hΔ_eq : lbLaplacianDbar g E (d + 1) w_sm = f := by
    have hL2_eq : ∀ ψ : LineBundleCInfForm E (d + 1),
        lbL2Inner g E (d + 1) ψ (lbLaplacianDbar g E (d + 1) w_sm - f) = 0 := fun ψ ↦ by
      rw [← inner_lbSmoothToL2, map_sub, inner_sub_left, inner_lbSmoothToL2,
        ← lbL2Inner_laplacianDbar_left, ← inner_lbSmoothToL2, ← hw_eq_wsm, hweak ψ, sub_self]
    exact sub_eq_zero.mp ((lbL2Inner_self_eq_zero_iff g E _).mp (hL2_eq _))
  have hw_bideg : w_sm ∈ LineBundleBidegreeForms E (d + 1) d := by
    have horth : ∀ r : ℕ, r ≤ d + 1 → r ≠ d → lbBidegreeProj E (d + 1) r w_sm = 0 :=
      fun r hr hne ↦ by
      have h0 : ⟪lbSmoothToL2 g E (d + 1) w_sm,
          lbSmoothToL2 g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm)⟫_ℂ = 0 := by
        rw [← hw_eq_wsm]
        refine DenseRange.induction_on (lbBidegToEnergy_denseRange hd g E hc hcurv) w
          (isClosed_eq ((lbEnergyToL2 hd g E hc hcurv).continuous.inner continuous_const)
            continuous_const) fun α ↦ ?_
        rw [lbEnergyToL2_lbBidegToEnergy, inner_lbSmoothToL2]
        exact lbL2Inner_bidegree_eq_zero g E hr (by omega) hne
          (mem_lbBidegreeForms_iff.mpr (lbBidegreeProj_idem _)) α.property
      rw [inner_lbSmoothToL2] at h0
      have hself : lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm) w_sm =
          lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm)
            (lbBidegreeProj E (d + 1) r w_sm) := by
        have h1 : lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm) w_sm =
            lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm)
              (∑ j ∈ Finset.range (d + 2), lbBidegreeProj E (d + 1) j w_sm) := by
          rw [sum_lbBidegreeProj w_sm]
        have hsum_r : ∀ (s : Finset ℕ) (F : ℕ → LineBundleCInfForm E (d + 1)),
            lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm) (∑ j ∈ s, F j) =
            ∑ j ∈ s, lbL2Inner g E (d + 1) (lbBidegreeProj E (d + 1) r w_sm) (F j) := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp [lbL2Inner_zero_right]
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, lbL2Inner_add_right, ih]
        rw [h1, hsum_r, Finset.sum_eq_single r]
        · intro j hj hne'
          exact lbL2Inner_bidegree_eq_zero g E hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            hne'.symm (mem_lbBidegreeForms_iff.mpr (lbBidegreeProj_idem _))
            (mem_lbBidegreeForms_iff.mpr (lbBidegreeProj_idem _))
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      rw [hself] at h0
      exact (lbL2Inner_self_eq_zero_iff g E _).mp h0
    rw [mem_lbBidegreeForms_iff]
    conv_rhs => rw [← sum_lbBidegreeProj w_sm]
    rw [Finset.sum_eq_single d]
    · intro r hr hne; exact horth r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  exact ⟨w_sm, hw_eq_wsm, hΔ_eq, hw_bideg⟩

/-- **Hörmander `L²` Smooth `∂̄`-Existence Theorem (`exists_smooth_dbar_sol_of_pos_curv`)**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` of complex dimension `d ≥ 1` and EVERY
Hermitian holomorphic line bundle `E` with strictly positive curvature `Θ(E) ≥ c · ω_g` (`c > 0`),
for every `∂̄_E`-closed smooth `(d, 1)`-form `f`, there exists a smooth `(d, 0)`-form `u` solving
`∂̄_E u = f` with the sharp Hörmander `L²` estimate
`‖u‖²_{L²(E)} ≤ (1 / (2 c)) ‖f‖²_{L²(E)}`! -/
theorem exists_smooth_dbar_sol_of_pos_curv [CompactSpace M] [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M)
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
      c * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
        (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re)
    {f : LineBundleCInfForm E (d + 1)}
    (hf : f ∈ LineBundleBidegreeForms E (d + 1) d)
    (hf_closed : lbDbar E (d + 1) f = 0) :
    ∃ u : LineBundleCInfForm E d,
      u ∈ LineBundleBidegreeForms E d d ∧
      lbDbar E d u = f ∧
      (lbL2Inner g E d u u).re ≤ (1 / (2 * c)) * (lbL2Inner g E (d + 1) f f).re := by
  let w := lbWeakDbarLaplacianSol hd g E hc hcurv f
  have hweak := lbWeakDbarLaplacianSol_weak_all hd g E hc hcurv hf
  obtain ⟨w_sm, _, hΔ, hw_bideg⟩ := lbGlobalEllipticRegularity hd g E hc hcurv hweak
  let u : LineBundleCInfForm E d := lbDbarStar g E d w_sm
  have hu_bideg : u ∈ LineBundleBidegreeForms E d d :=
    (lbDbarStar_mem_bidegreeForms (by omega : d ≤ d + 1) g hw_bideg).2 le_rfl
  -- Show `r := ∂̄*_E (∂̄_E w_sm) = 0`, hence `∂̄_E u = f`:
  let r_form : LineBundleCInfForm E (d + 1) := lbDbarStar g E (d + 1) (lbDbar E (d + 1) w_sm)
  have hsum_f : r_form + lbDbar E d u = f :=
    (add_comm r_form (lbDbar E d u)).trans hΔ
  have hr_closed : lbDbar E (d + 1) r_form = 0 := by
    have h1 := congrArg (lbDbar E (d + 1)) hsum_f
    rw [map_add, lbDbar_sq, add_zero, hf_closed] at h1
    exact h1
  have hr_zero : r_form = 0 := by
    apply (lbL2Inner_self_eq_zero_iff g E r_form).mp
    dsimp only [r_form]
    rw [← lbL2Inner_conj_symm, ← lbL2Inner_dbar_left, hr_closed, lbL2Inner_zero_left, star_zero]
  have hdbar_u : lbDbar E d u = f := by rw [hr_zero, zero_add] at hsum_f; exact hsum_f
  -- Sharp Hörmander `L²` bound via Bochner–Kodaira–Nakano + Cauchy–Schwarz on `w_sm`:
  have hnorm_u_eq : (lbL2Inner g E d u u).re = (lbL2Inner g E (d + 1) f w_sm).re := by
    have h1 : lbL2Inner g E d u u = lbL2Inner g E (d + 1) f w_sm := by
      dsimp only [u]; rw [← lbL2Inner_dbar_left, hdbar_u]
    rw [h1]
  have hbkn_le : 2 * c * (lbL2Inner g E (d + 1) w_sm w_sm).re ≤ (lbL2Inner g E d u u).re := by
    have hbkn := bochner_kodaira_nakano_ineq hd g E hcurv hw_bideg
    have hdw0 : (lbL2Inner g E (d + 2) (lbDbar E (d + 1) w_sm) (lbDbar E (d + 1) w_sm)).re = 0 := by
      have h1 : lbL2Inner g E (d + 2) (lbDbar E (d + 1) w_sm) (lbDbar E (d + 1) w_sm) = 0 := by
        rw [lbL2Inner_dbar_left]; change lbL2Inner g E (d + 1) w_sm r_form = 0
        rw [hr_zero, lbL2Inner_zero_right]
      rw [h1, Complex.zero_re]
    linarith
  have hcs : (lbL2Inner g E d u u).re ^ 2 ≤
      (lbL2Inner g E (d + 1) f f).re * (lbL2Inner g E (d + 1) w_sm w_sm).re := by
    let pf : LbL2PreForm g E (d + 1) := ⟨f⟩
    let pw : LbL2PreForm g E (d + 1) := ⟨w_sm⟩
    have h1 : (lbL2Inner g E d u u).re ≤ ‖pw‖ * ‖pf‖ := by
      rw [hnorm_u_eq]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm pw pf)
    have h2 : (lbL2Inner g E d u u).re ^ 2 ≤ (‖pw‖ * ‖pf‖) ^ 2 :=
      pow_le_pow_left₀ (lbL2Inner_self_nonneg g E u) h1 2
    rw [mul_pow, LbL2PreForm.norm_sq_eq, LbL2PreForm.norm_sq_eq, mul_comm] at h2
    exact h2
  have hbound : (lbL2Inner g E d u u).re ≤ (1 / (2 * c)) * (lbL2Inner g E (d + 1) f f).re := by
    have hunn := lbL2Inner_self_nonneg g E u
    have hfnn := lbL2Inner_self_nonneg g E f
    by_cases hu0 : (lbL2Inner g E d u u).re = 0
    · rw [hu0]; positivity
    · have hupos : 0 < (lbL2Inner g E d u u).re := lt_of_le_of_ne hunn (Ne.symm hu0)
      have hmul : (2 * c) * (lbL2Inner g E d u u).re ^ 2 ≤
          (lbL2Inner g E (d + 1) f f).re * (lbL2Inner g E d u u).re := by
        calc (2 * c) * (lbL2Inner g E d u u).re ^ 2
            ≤ (2 * c) * ((lbL2Inner g E (d + 1) f f).re *
                (lbL2Inner g E (d + 1) w_sm w_sm).re) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (lbL2Inner g E (d + 1) f f).re * (2 * c * (lbL2Inner g E (d + 1) w_sm w_sm).re) := by
              ring
          _ ≤ (lbL2Inner g E (d + 1) f f).re * (lbL2Inner g E d u u).re :=
              mul_le_mul_of_nonneg_left hbkn_le hfnn
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
  exact ⟨u, hu_bideg, hdbar_u, hbound⟩

end TwistedDbarEllipticRegularity

-- === SECTION 4: Fixed ε-Weighted Hörmander Global Holomorphic Section Theorem ===

section HormanderGlobalSection

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

/-- 1D holomorphic `L²` mean-value inequality on a disc `B(c, r)`:
`π r² ‖f c‖² ≤ ∫_{B(c, r)} ‖f z‖² dz`. -/
lemma cauchy_meanValue_sq_1d {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (Metric.closedBall c r))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c r)) :
    Real.pi * r ^ 2 * ‖f c‖ ^ 2 ≤ ∫ z in Metric.ball c r, ‖f z‖ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Identify `circleMap c R θ = c + Complex.polarCoord.symm (R, θ)`:
  have hcm : ∀ R θ : ℝ, circleMap c R θ = c + Complex.polarCoord.symm (R, θ) := fun R θ ↦ by
    simp only [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  have hpc : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    have : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
        Complex.equivRealProdCLM.symm ∘ polarCoord.symm := rfl
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  -- Step 1: On each circle of radius `R ∈ (0, r)`, `2π ‖f c‖² ≤ ∫_{(-π, π)} ‖f(c + R e^{iθ})‖²`:
  have hcirc : ∀ R ∈ Set.Ioo (0 : ℝ) r,
      2 * Real.pi * ‖f c‖ ^ 2 ≤
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (c + Complex.polarCoord.symm (R, θ))‖ ^ 2 := by
    intro R hR
    have hR_pos : 0 < R := hR.1
    have hR_lt : R < r := hR.2
    have hdc : DiffContOnCl ℂ f (Metric.ball c |R|) := by
      rw [abs_of_pos hR_pos]
      refine ⟨hf_diff.mono (Metric.ball_subset_ball hR_lt.le), ?_⟩
      rw [closure_ball c hR_pos.ne']
      exact hf_cont.mono (Metric.closedBall_subset_closedBall hR_lt.le)
    have hmv : Real.circleAverage f c R = f c := hdc.circleAverage
    rw [Real.circleAverage_eq_integral_add (-Real.pi),
      intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap c R θ))] at hmv
    have hbd1 : ‖f c‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, ‖f (c + Complex.polarCoord.symm (R, θ))‖ := by
      rw [← hmv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h2pi.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pi.le)
      have h1 : 0 + -Real.pi = -Real.pi := by ring
      have h2 : 2 * Real.pi + -Real.pi = Real.pi := by ring
      rw [h1, h2]
      calc ‖∫ θ in (-Real.pi)..Real.pi, f (circleMap c R θ)‖
          ≤ ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap c R θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ θ in (-Real.pi)..Real.pi, ‖f (c + Complex.polarCoord.symm (R, θ))‖ := by
            simp_rw [hcm]
    -- Apply Cauchy–Schwarz `0 ≤ ∫ (g θ - A)² dθ`:
    let g : ℝ → ℝ := fun θ ↦ ‖f (c + Complex.polarCoord.symm (R, θ))‖
    have hg_cont : ContinuousOn g (Set.uIcc (-Real.pi) Real.pi) := by
      have hmap : Set.MapsTo (fun θ : ℝ ↦ c + Complex.polarCoord.symm (R, θ))
          (Set.uIcc (-Real.pi) Real.pi) (Metric.closedBall c r) := fun θ _ ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
          abs_of_pos hR_pos]
        exact hR_lt.le
      exact (hf_cont.comp (continuous_const.add
        (hpc.comp (continuous_const.prodMk continuous_id))).continuousOn hmap).norm
    let A : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ
    have hcs : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (g θ - A) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ sq_nonneg _
    have hgi : IntervalIntegrable g volume (-Real.pi) Real.pi :=
      hg_cont.intervalIntegrable
    have hgi2 : IntervalIntegrable (fun θ ↦ g θ ^ 2) volume (-Real.pi) Real.pi :=
      (hg_cont.pow 2).intervalIntegrable
    have hexp : (∫ θ in (-Real.pi)..Real.pi, (g θ - A) ^ 2) =
        (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) - 2 * Real.pi * A ^ 2 := by
      have hpt : (fun θ ↦ (g θ - A) ^ 2) = fun θ ↦ g θ ^ 2 - (2 * A) * g θ + A ^ 2 := by
        funext θ; ring
      rw [hpt, intervalIntegral.integral_add (hgi2.sub (hgi.const_mul (2 * A)))
        intervalIntegrable_const,
        intervalIntegral.integral_sub hgi2 (hgi.const_mul (2 * A)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
      have hAg : ∫ θ in (-Real.pi)..Real.pi, g θ = 2 * Real.pi * A := by
        dsimp only [A]; field_simp [h2pi.ne']
      rw [hsub, hAg]; ring
    have hle_sq : ‖f c‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
    have h2pi_le : 2 * Real.pi * ‖f c‖ ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 := by
      nlinarith
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at h2pi_le
    exact h2pi_le
  -- Step 2: Integrate `R * (2π ‖f c‖²) ≤ ∫_θ R * ‖f(c + polarCoord.symm (R, θ))‖²` over `(0, r)`:
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * ‖f (c + Complex.polarCoord.symm p)‖ ^ 2
  have hF_cont : ContinuousOn F (Set.Icc 0 r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ c + Complex.polarCoord.symm p)
        (Set.Icc 0 r ×ˢ Set.Icc (-Real.pi) Real.pi) (Metric.closedBall c r) := fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
        abs_of_nonneg hp.1.1]
      exact hp.1.2
    exact continuous_fst.continuousOn.mul
      (((hf_cont.comp (continuous_const.add hpc).continuousOn hmap).norm).pow 2)
  have hF_int : IntegrableOn F (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hbox_le : Real.pi * r ^ 2 * ‖f c‖ ^ 2 ≤
      ∫ p in Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi, F p := by
    change Real.pi * r ^ 2 * ‖f c‖ ^ 2 ≤
      ∫ p in Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi, F p ∂(volume.prod volume)
    rw [MeasureTheory.setIntegral_prod F hF_int]
    have hlhs : Real.pi * r ^ 2 * ‖f c‖ ^ 2 =
        ∫ R in Set.Ioo 0 r, R * (2 * Real.pi * ‖f c‖ ^ 2) := by
      rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le, integral_id]
      ring
    rw [hlhs]
    have hint_lhs : IntegrableOn (fun R : ℝ ↦ R * (2 * Real.pi * ‖f c‖ ^ 2))
        (Set.Ioo 0 r) volume :=
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hF_int' : Integrable F ((volume.restrict (Set.Ioo 0 r)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact hF_int
    have hint_rhs : IntegrableOn (fun R : ℝ ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, F (R, θ))
        (Set.Ioo 0 r) volume := hF_int'.integral_prod_left
    refine MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun R hR ↦ ?_
    have hpull : (∫ θ in Set.Ioo (-Real.pi) Real.pi, F (R, θ)) =
        R * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (c + Complex.polarCoord.symm (R, θ))‖ ^ 2 :=
      integral_const_mul R _
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (hcirc R hR) hR.1.le
  -- Step 3: Change variables via `Complex.integral_comp_polarCoord_symm` + translation:
  let G : ℂ → ℝ := (Metric.ball c r).indicator (fun z ↦ ‖f z‖ ^ 2)
  have hpol_eq : (∫ p in Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi, F p) =
      ∫ z in Metric.ball c r, ‖f z‖ ^ 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    change _ = ∫ z : ℂ, G z
    rw [← MeasureTheory.integral_add_left_eq_self G c,
      ← Complex.integral_comp_polarCoord_symm (fun w : ℂ ↦ G (c + w))]
    have hsub : Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      Set.prod_mono (fun _ hx ↦ hx.1) Subset.rfl
    have hpt : Set.EqOn
        ((Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator F)
        (fun p : ℝ × ℝ ↦ p.1 • G (c + Complex.polarCoord.symm p))
        polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      by_cases hlt : p.1 < r
      · have hbox : p ∈ Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hlt⟩, hp2⟩
        have hball : c + Complex.polarCoord.symm p ∈ Metric.ball c r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
            abs_of_pos hp1]
          exact hlt
        dsimp only [G, F]
        rw [Set.indicator_of_mem hbox, Set.indicator_of_mem hball, smul_eq_mul]
      · have hnotbox : p ∉ Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hlt h.1.2
        have hnotball : c + Complex.polarCoord.symm p ∉ Metric.ball c r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
            abs_of_pos hp1]
          exact hlt
        dsimp only [G]
        rw [Set.indicator_of_notMem hnotbox, Set.indicator_of_notMem hnotball, smul_zero]
    rw [← MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
      MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_right.mpr hsub]
  linarith

/-- Iterated `d`-dimensional holomorphic `L²` mean-value inequality on a polydisc `P(z₀, r)`:
`(π r²)^d ‖h z₀‖² ≤ ∫_{P(z₀, r)} ‖h z‖² dz`. -/
lemma iterated_cauchy_meanValue_sq : ∀ (d : ℕ) (z₀ : Fin d → ℂ) {r : ℝ}, 0 < r →
    ∀ {h : (Fin d → ℂ) → ℂ},
      ContinuousOn h (Set.univ.pi fun j ↦ Metric.closedBall (z₀ j) r) →
      DifferentiableOn ℂ h (Set.univ.pi fun j ↦ Metric.ball (z₀ j) r) →
      (Real.pi * r ^ 2) ^ d * ‖h z₀‖ ^ 2 ≤
        ∫ z in (Set.univ.pi fun j ↦ Metric.ball (z₀ j) r), ‖h z‖ ^ 2 := by
  intro d
  induction d with
  | zero =>
    intro z₀ r _ h _ _
    have hpi : (Set.univ.pi fun j : Fin 0 ↦ Metric.ball (z₀ j) r) = Set.univ := by
      ext z; simp
    rw [pow_zero, one_mul, hpi, MeasureTheory.setIntegral_univ]
    have hconst : (fun z : Fin 0 → ℂ ↦ ‖h z‖ ^ 2) = fun _ ↦ ‖h z₀‖ ^ 2 := by
      funext z; rw [Subsingleton.elim z z₀]
    rw [hconst, MeasureTheory.integral_const]
    have hvol : volume.real (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℂ)) =
          Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) := by ext t; simp
      have h1 : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
        rw [huniv]
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ))
          (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set ℂ)) = 1
        rw [Measure.pi_pi]
        exact Finset.prod_eq_one fun j _ ↦ j.elim0
      rw [Measure.real, h1, ENNReal.toReal_one]
    rw [hvol, one_smul]
  | succ d ih =>
    intro z₀ r hr h hh_cont hh_diff
    let z' : Fin d → ℂ := fun j ↦ z₀ j.succ
    let P_d : Set (Fin d → ℂ) := Set.univ.pi fun j ↦ Metric.ball (z' j) r
    let Pc_d : Set (Fin d → ℂ) := Set.univ.pi fun j ↦ Metric.closedBall (z' j) r
    let P_all : Set (Fin (d + 1) → ℂ) := Set.univ.pi fun j ↦ Metric.ball (z₀ j) r
    let Pc_all : Set (Fin (d + 1) → ℂ) := Set.univ.pi fun j ↦ Metric.closedBall (z₀ j) r
    let h' : (Fin d → ℂ) → ℂ := fun w ↦ h (Fin.cons (z₀ 0) w)
    -- Apply IH to `h'` on `P_d`:
    have hcons_cont : Continuous (fun p : ℂ × (Fin d → ℂ) ↦
        (Fin.cons p.1 p.2 : Fin (d + 1) → ℂ)) :=
      continuous_pi fun j ↦ by
        refine Fin.cases (motive := fun k ↦ Continuous fun p : ℂ × (Fin d → ℂ) ↦
          (Fin.cons p.1 p.2 : Fin (d + 1) → ℂ) k) ?_ (fun i ↦ ?_) j
        · exact continuous_fst
        · exact (continuous_apply i).comp continuous_snd
    have hcons_maps_c : Set.MapsTo (fun w : Fin d → ℂ ↦ Fin.cons (z₀ 0) w) Pc_d Pc_all := by
      intro w hw j _
      refine Fin.cases ?_ (fun i ↦ hw i trivial) j
      exact Metric.mem_closedBall_self hr.le
    have hcons_maps_o : Set.MapsTo (fun w : Fin d → ℂ ↦ Fin.cons (z₀ 0) w) P_d P_all := by
      intro w hw j _
      refine Fin.cases ?_ (fun i ↦ hw i trivial) j
      exact Metric.mem_ball_self hr
    have hh'_cont : ContinuousOn h' Pc_d :=
      hh_cont.comp (hcons_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        hcons_maps_c
    have hh'_diff : DifferentiableOn ℂ h' P_d := by
      have hl : Differentiable ℂ (fun w : Fin d → ℂ ↦
          (Fin.cons (z₀ 0) w : Fin (d + 1) → ℂ)) := by
        rw [differentiable_pi]
        intro j
        refine Fin.cases (motive := fun k ↦ Differentiable ℂ fun w : Fin d → ℂ ↦
          (Fin.cons (z₀ 0) w : Fin (d + 1) → ℂ) k)
          (differentiable_const _) (fun i ↦ differentiable_apply i) j
      exact hh_diff.comp hl.differentiableOn hcons_maps_o
    have hih := ih z' hr hh'_cont hh'_diff
    have hz0_eq : Fin.cons (z₀ 0) z' = z₀ := by
      funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [show h' z' = h z₀ from congrArg h hz0_eq] at hih
    -- Apply 1D mean-value inequality on `z ↦ h (Fin.cons z w)` for every `w ∈ P_d`:
    have h1d : ∀ w ∈ P_d, Real.pi * r ^ 2 * ‖h' w‖ ^ 2 ≤
        ∫ a in Metric.ball (z₀ 0) r, ‖h (Fin.cons a w)‖ ^ 2 := fun w hw ↦ by
      have hmap_c : Set.MapsTo (fun a : ℂ ↦ Fin.cons a w) (Metric.closedBall (z₀ 0) r) Pc_all := by
        intro a ha j _
        exact Fin.cases ha (fun i ↦ Metric.ball_subset_closedBall (hw i trivial)) j
      have hmap_o : Set.MapsTo (fun a : ℂ ↦ Fin.cons a w) (Metric.ball (z₀ 0) r) P_all := by
        intro a ha j _
        exact Fin.cases ha (fun i ↦ hw i trivial) j
      have hc1 : ContinuousOn (fun a : ℂ ↦ h (Fin.cons a w)) (Metric.closedBall (z₀ 0) r) :=
        hh_cont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const)).continuousOn hmap_c
      have hd1 : DifferentiableOn ℂ (fun a : ℂ ↦ h (Fin.cons a w)) (Metric.ball (z₀ 0) r) := by
        have hl : Differentiable ℂ (fun a : ℂ ↦ (Fin.cons a w : Fin (d + 1) → ℂ)) := by
          rw [differentiable_pi]
          intro j
          exact Fin.cases (motive := fun k ↦ Differentiable ℂ fun a : ℂ ↦
            (Fin.cons a w : Fin (d + 1) → ℂ) k)
            differentiable_id (fun _ ↦ differentiable_const _) j
        exact hh_diff.comp hl.differentiableOn hmap_o
      exact cauchy_meanValue_sq_1d hr hc1 hd1
    -- Integrate `h1d` over `w ∈ P_d` and apply Fubini + `volume_preserving_piFinSuccAbove`:
    have hPc_cpt : IsCompact Pc_all := isCompact_univ_pi fun j ↦ isCompact_closedBall (z₀ j) r
    have hPcd_cpt : IsCompact Pc_d := isCompact_univ_pi fun j ↦ isCompact_closedBall (z' j) r
    have hF_int : IntegrableOn (fun p : ℂ × (Fin d → ℂ) ↦ ‖h (Fin.cons p.1 p.2)‖ ^ 2)
        (Metric.ball (z₀ 0) r ×ˢ P_d) (volume.prod volume) := by
      have hmap : Set.MapsTo (fun p : ℂ × (Fin d → ℂ) ↦ Fin.cons p.1 p.2)
          (Metric.closedBall (z₀ 0) r ×ˢ Pc_d) Pc_all := by
        rintro ⟨a, w⟩ ⟨ha, hw⟩ j _
        exact Fin.cases ha (fun i ↦ hw i trivial) j
      have hcont : ContinuousOn (fun p : ℂ × (Fin d → ℂ) ↦ ‖h (Fin.cons p.1 p.2)‖ ^ 2)
          (Metric.closedBall (z₀ 0) r ×ˢ Pc_d) :=
        ((hh_cont.comp hcons_cont.continuousOn hmap).norm).pow 2
      exact (hcont.integrableOn_compact ((isCompact_closedBall _ _).prod hPcd_cpt)).mono_set
        (Set.prod_mono Metric.ball_subset_closedBall
          (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall))
    have hF_int' : Integrable (fun p : ℂ × (Fin d → ℂ) ↦ ‖h (Fin.cons p.1 p.2)‖ ^ 2)
        ((volume.restrict (Metric.ball (z₀ 0) r)).prod (volume.restrict P_d)) := by
      rw [Measure.prod_restrict]; exact hF_int
    have hh'_int : IntegrableOn (fun w : Fin d → ℂ ↦ Real.pi * r ^ 2 * ‖h' w‖ ^ 2) P_d volume :=
      (((continuousOn_const.mul (hh'_cont.norm.pow 2)).integrableOn_compact hPcd_cpt).mono_set
        (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall))
    have hPd_meas : MeasurableSet P_d := MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
    have hint_le : (Real.pi * r ^ 2) ^ (d + 1) * ‖h z₀‖ ^ 2 ≤
        ∫ p in Metric.ball (z₀ 0) r ×ˢ P_d, ‖h (Fin.cons p.1 p.2)‖ ^ 2 ∂(volume.prod volume) := by
      calc (Real.pi * r ^ 2) ^ (d + 1) * ‖h z₀‖ ^ 2
          = (Real.pi * r ^ 2) * ((Real.pi * r ^ 2) ^ d * ‖h z₀‖ ^ 2) := by ring
        _ ≤ (Real.pi * r ^ 2) * ∫ w in P_d, ‖h' w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ∫ w in P_d, Real.pi * r ^ 2 * ‖h' w‖ ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ w in P_d, ∫ a in Metric.ball (z₀ 0) r, ‖h (Fin.cons a w)‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_on hh'_int hF_int'.integral_prod_right hPd_meas h1d
        _ = ∫ p, ‖h (Fin.cons p.1 p.2)‖ ^ 2
              ∂((volume.restrict (Metric.ball (z₀ 0) r)).prod (volume.restrict P_d)) :=
            (MeasureTheory.integral_prod_symm _ hF_int').symm
        _ = ∫ p in Metric.ball (z₀ 0) r ×ˢ P_d, ‖h (Fin.cons p.1 p.2)‖ ^ 2
              ∂(volume.prod volume) := by rw [Measure.prod_restrict]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0
    have hpre : e ⁻¹' (Metric.ball (z₀ 0) r ×ˢ P_d) = P_all := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, e,
        MeasurableEquiv.piFinSuccAbove_apply, P_d, P_all, z']
      constructor
      · rintro ⟨h0, hs⟩ j
        exact Fin.cases h0 hs j
      · intro hz
        exact ⟨hz 0, fun i ↦ hz i.succ⟩
    have he_eq : ∫ p in Metric.ball (z₀ 0) r ×ˢ P_d, ‖h (Fin.cons p.1 p.2)‖ ^ 2
        ∂(volume.prod volume) = ∫ z in P_all, ‖h z‖ ^ 2 := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ _, hpre]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball) fun z _ ↦ ?_
      have hfz : Fin.cons (e z).1 (e z).2 = z := by
        funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      rw [hfz]
    rw [← he_eq]
    exact hint_le

/-- Smooth logarithmic weight potential `log (∑_j |w_j - z₀_j|² + ε)` on `ℂ^d`. -/
def logNormSqAddEps (z₀ : Fin d → ℂ) (ε : ℝ) (w : Fin d → ℂ) : ℝ :=
  Real.log (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε)

/-- Real Euclidean inner product on `Fin d → ℂ`: `∑_j (Re(a_j) Re(b_j) + Im(a_j) Im(b_j))`. -/
def realEucInnerC (a b : Fin d → ℂ) : ℝ :=
  ∑ j : Fin d, ((a j).re * (b j).re + (a j).im * (b j).im)

lemma realEucInnerC_eq_re_sum_conj (a b : Fin d → ℂ) :
    realEucInnerC a b = (∑ j : Fin d, star (a j) * b j).re := by
  simp only [realEucInnerC, Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]

lemma realEucInnerC_I_right (a b : Fin d → ℂ) :
    realEucInnerC a (Complex.I • b) = -(∑ j : Fin d, star (a j) * b j).im := by
  rw [realEucInnerC_eq_re_sum_conj]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma realEucInnerC_self (v : Fin d → ℂ) :
    realEucInnerC v v = ∑ j : Fin d, Complex.normSq (v j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_apply]

lemma realEucInnerC_I_self (v : Fin d → ℂ) :
    realEucInnerC (Complex.I • v) (Complex.I • v) = ∑ j : Fin d, Complex.normSq (v j) := by
  rw [realEucInnerC_self]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_mul]

lemma normSq_sum_conj_mul_le (a b : Fin d → ℂ) :
    Complex.normSq (∑ j : Fin d, star (a j) * b j) ≤
      (∑ j : Fin d, Complex.normSq (a j)) * (∑ j : Fin d, Complex.normSq (b j)) := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ j : Fin d, star (a j) * b j‖ ≤ ∑ j : Fin d, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_star])
  have h2 : ‖∑ j : Fin d, star (a j) * b j‖ ^ 2 ≤ (∑ j : Fin d, ‖a j‖ * ‖b j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun j ↦ ‖a j‖) (fun j ↦ ‖b j‖)
  simp_rw [← Complex.normSq_eq_norm_sq] at hcs
  exact h2.trans hcs

lemma sum_normSq_sub_add_pos (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) (w : Fin d → ℂ) :
    0 < ∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) hε

lemma contDiff_logNormSqAddEps (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (logNormSqAddEps z₀ ε) := by
  refine ContDiff.log ?_ fun w ↦ (sum_normSq_sub_add_pos z₀ hε w).ne'
  refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  have hsub : ContDiff ℝ ∞ (fun w : Fin d → ℂ ↦ w j - z₀ j) :=
    (contDiff_apply ℝ _ j).sub contDiff_const
  have hEq : (fun w : Fin d → ℂ ↦ Complex.normSq (w j - z₀ j)) =
      fun w ↦ (w j - z₀ j).re * (w j - z₀ j).re + (w j - z₀ j).im * (w j - z₀ j).im :=
    funext fun w ↦ Complex.normSq_apply _
  rw [hEq]
  exact ((Complex.reCLM.contDiff.comp hsub).mul (Complex.reCLM.contDiff.comp hsub)).add
    ((Complex.imCLM.contDiff.comp hsub).mul (Complex.imCLM.contDiff.comp hsub))

/-- Explicit `ℝ`-linear functional `u ↦ realEucInnerC a u`. -/
def realEucInnerCLM (a : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin d,
    ((a j).re • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) +
     (a j).im • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)))

@[simp]
lemma realEucInnerCLM_apply (a u : Fin d → ℂ) :
    realEucInnerCLM a u = realEucInnerC a u := by
  simp [realEucInnerCLM, realEucInnerC]

/-- Explicit `ℝ`-linear map `a ↦ realEucInnerCLM a`. -/
def realEucInnerCLML : (Fin d → ℂ) →L[ℝ] ((Fin d → ℂ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := realEucInnerCLM
      map_add' := fun a b ↦ by
        ext u; simp only [realEucInnerCLM_apply, add_apply, realEucInnerC,
          Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r a ↦ by
        ext u; simp only [realEucInnerCLM_apply, smul_apply, realEucInnerC,
          Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }

lemma hasFDerivAt_sum_normSq_sub (z₀ : Fin d → ℂ) (w : Fin d → ℂ) :
    HasFDerivAt (fun y : Fin d → ℂ ↦ ∑ j : Fin d, Complex.normSq (y j - z₀ j))
      ((2 : ℝ) • realEucInnerCLM (w - z₀)) w := by
  have hterm : ∀ j : Fin d,
      HasFDerivAt (fun y : Fin d → ℂ ↦ Complex.normSq (y j - z₀ j))
        ((2 : ℝ) • ((w j - z₀ j).re •
            (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) +
          (w j - z₀ j).im •
            (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)))) w := fun j ↦ by
    have hEq : (fun y : Fin d → ℂ ↦ Complex.normSq (y j - z₀ j)) =
        fun y ↦ (y j - z₀ j).re * (y j - z₀ j).re + (y j - z₀ j).im * (y j - z₀ j).im :=
      funext fun y ↦ Complex.normSq_apply _
    rw [hEq]
    have hsub : HasFDerivAt (fun y : Fin d → ℂ ↦ y j - z₀ j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j) w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt.sub_const (z₀ j)
    have hre : HasFDerivAt (fun y : Fin d → ℂ ↦ (y j - z₀ j).re)
        (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) w :=
      Complex.reCLM.hasFDerivAt.comp w hsub
    have him : HasFDerivAt (fun y : Fin d → ℂ ↦ (y j - z₀ j).im)
        (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) w :=
      Complex.imCLM.hasFDerivAt.comp w hsub
    have hsum := (hre.mul hre).add (him.mul him)
    convert hsum using 1
    ext u; simp; ring
  have htot := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hL : (2 : ℝ) • realEucInnerCLM (w - z₀) =
      ∑ j : Fin d, (2 : ℝ) • ((w j - z₀ j).re •
          (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) +
        (w j - z₀ j).im • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j))) := by
    ext u
    simp only [realEucInnerCLM, smul_apply, sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
  rw [hL]
  exact htot

lemma hasFDerivAt_logNormSqAddEps (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) (w : Fin d → ℂ) :
    HasFDerivAt (logNormSqAddEps z₀ ε)
      ((2 / (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε)) • realEucInnerCLM (w - z₀)) w := by
  have hS : HasFDerivAt (fun y : Fin d → ℂ ↦ ∑ j : Fin d, Complex.normSq (y j - z₀ j) + ε)
      ((2 : ℝ) • realEucInnerCLM (w - z₀)) w :=
    (hasFDerivAt_sum_normSq_sub z₀ w).add_const ε
  have hlog := hS.log (sum_normSq_sub_add_pos z₀ hε w).ne'
  have hL : (2 / (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε)) • realEucInnerCLM (w - z₀) =
      (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε)⁻¹ • ((2 : ℝ) • realEucInnerCLM (w - z₀)) := by
    ext u; simp only [smul_apply, smul_eq_mul, realEucInnerCLM_apply]; ring
  rw [hL]
  exact hlog

lemma fderiv_logNormSqAddEps_eq (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (logNormSqAddEps z₀ ε) =
      fun w ↦ (2 / (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε)) •
        realEucInnerCLM (w - z₀) :=
  funext fun w ↦ (hasFDerivAt_logNormSqAddEps z₀ hε w).fderiv

lemma fderiv_fderiv_logNormSqAddEps_apply (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε)
    (w v u : Fin d → ℂ) :
    fderiv ℝ (fderiv ℝ (logNormSqAddEps z₀ ε)) w v u =
      (2 * (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε) * realEucInnerC v u -
        4 * realEucInnerC (w - z₀) v * realEucInnerC (w - z₀) u) /
        (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε) ^ 2 := by
  rw [fderiv_logNormSqAddEps_eq z₀ hε]
  let S : (Fin d → ℂ) → ℝ := fun y ↦ ∑ j : Fin d, Complex.normSq (y j - z₀ j) + ε
  have hS_pos : 0 < S w := sum_normSq_sub_add_pos z₀ hε w
  have hS_der : HasFDerivAt S ((2 : ℝ) • realEucInnerCLM (w - z₀)) w :=
    (hasFDerivAt_sum_normSq_sub z₀ w).add_const ε
  have hinv_der : HasFDerivAt (fun y ↦ 2 / S y)
      ((-2 / S w ^ 2) • ((2 : ℝ) • realEucInnerCLM (w - z₀))) w := by
    have h1 := ((hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt w hS_der).const_mul (2 : ℝ)
    have hfun : (fun y ↦ 2 / S y) = fun y ↦ 2 * (S y)⁻¹ := funext fun y ↦ div_eq_mul_inv 2 (S y)
    have hL : (-2 / S w ^ 2) • ((2 : ℝ) • realEucInnerCLM (w - z₀)) =
        (2 : ℝ) • (-((S w ^ 2)⁻¹) • ((2 : ℝ) • realEucInnerCLM (w - z₀))) := by
      ext x; simp only [smul_apply, smul_eq_mul, realEucInnerCLM_apply]; ring
    rw [hfun, hL]
    exact h1
  have hlin_der : HasFDerivAt (fun y : Fin d → ℂ ↦ realEucInnerCLM (y - z₀))
      realEucInnerCLML w := by
    have hsub : HasFDerivAt (fun y : Fin d → ℂ ↦ y - z₀) (ContinuousLinearMap.id ℝ _) w :=
      (hasFDerivAt_id (𝕜 := ℝ) w).sub_const z₀
    have hcomp := realEucInnerCLML.hasFDerivAt.comp w hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hsm : HasFDerivAt (fun y : Fin d → ℂ ↦ (2 / S y) • realEucInnerCLM (y - z₀))
      ((2 / S w) • realEucInnerCLML +
        ((-2 / S w ^ 2) • ((2 : ℝ) • realEucInnerCLM (w - z₀))).smulRight
          (realEucInnerCLM (w - z₀))) w :=
    hinv_der.fun_smul hlin_der
  change fderiv ℝ (fun y : Fin d → ℂ ↦ (2 / S y) • realEucInnerCLM (y - z₀)) w v u = _
  rw [hsm.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, realEucInnerCLM_apply]
  have hLvu : (realEucInnerCLML v) u = realEucInnerC v u := realEucInnerCLM_apply v u
  rw [hLvu]
  dsimp only [S]
  have hS_ne : (∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε) ≠ 0 := hS_pos.ne'
  field_simp [hS_ne]
  ring

/-- **Pointwise Plurisubharmonicity of `log (∑ |w_j - z₀_j|² + ε)`**:
`ddbar(log (∑ |w_j - z₀_j|² + ε))_w(v, i v) ≥ 0` identically for EVERY `w, v` and `ε > 0`! -/
lemma extDeriv_localChernConn_logNormSqAddEps_nonneg (z₀ : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε)
    (w v : Fin d → ℂ) :
    0 ≤ (extDeriv (localChernConn (logNormSqAddEps z₀ ε)) w ![v, Complex.I • v]).re := by
  rw [extDeriv_localChernConn_apply_pair isOpen_univ (contDiff_logNormSqAddEps z₀ hε).contDiffOn
    (Set.mem_univ w) v (Complex.I • v), Complex.ofReal_re]
  have hI2 : Complex.I • (Complex.I • v) = (-1 : ℝ) • v := by
    ext j
    change Complex.I * (Complex.I * v j) = ((-1 : ℝ) : ℂ) * v j
    rw [← mul_assoc, Complex.I_mul_I]; simp
  rw [hI2, map_smul, neg_one_smul, fderiv_fderiv_logNormSqAddEps_apply z₀ hε w v v,
    fderiv_fderiv_logNormSqAddEps_apply z₀ hε w (Complex.I • v) (Complex.I • v),
    realEucInnerC_self, realEucInnerC_I_self, realEucInnerC_eq_re_sum_conj,
    realEucInnerC_I_right]
  let S : ℝ := ∑ j : Fin d, Complex.normSq (w j - z₀ j) + ε
  let A : ℝ := ∑ j : Fin d, Complex.normSq (v j)
  let Z : ℂ := ∑ j : Fin d, star (w j - z₀ j) * v j
  have hS_pos : 0 < S := sum_normSq_sub_add_pos z₀ hε w
  have hZ : Z.re * Z.re + (-Z.im) * (-Z.im) = Complex.normSq Z := by
    rw [Complex.normSq_apply]; ring
  have hsimpl : -(1 / 4 : ℝ) *
      (-((2 * S * A - 4 * Z.re * Z.re) / S ^ 2) -
        (2 * S * A - 4 * (-Z.im) * (-Z.im)) / S ^ 2) =
      (S * A - Complex.normSq Z) / S ^ 2 := by
    rw [← hZ]; field_simp [hS_pos.ne']; ring
  change 0 ≤ -(1 / 4 : ℝ) *
    (-((2 * S * A - 4 * Z.re * Z.re) / S ^ 2) -
      (2 * S * A - 4 * (-Z.im) * (-Z.im)) / S ^ 2)
  rw [hsimpl]
  refine div_nonneg ?_ (sq_nonneg S)
  have hcs := normSq_sum_conj_mul_le (w - z₀) v
  simp only [Pi.sub_apply] at hcs
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hS_ge : ∑ j : Fin d, Complex.normSq (w j - z₀ j) ≤ S := by dsimp only [S]; linarith
  have hmul : (∑ j : Fin d, Complex.normSq (w j - z₀ j)) * A ≤ S * A :=
    mul_le_mul_of_nonneg_right hS_ge hAnn
  linarith

open Classical in
/-- Global cutoff-localized weight function `ψ_ε(x) = (d + 1) * χ(e₀ x) * log (∑ |e₀ x - z₀|² + ε)`
supported inside `e₀.symm '' Metric.closedBall z₀ r₀`. -/
def localizedLogWeight (e₀ : OpenPartialHomeomorph M (Fin d → ℂ)) (z₀ : Fin d → ℂ)
    (χ : ContDiffBump z₀) (ε : ℝ) (x : M) : ℝ :=
  if x ∈ e₀.source then ((d : ℝ) + 1) * χ (e₀ x) * logNormSqAddEps z₀ ε (e₀ x) else 0

lemma localizedLogWeight_smooth [T2Space M]
    {e₀ : OpenPartialHomeomorph M (Fin d → ℂ)} (he₀ : e₀ ∈ atlas (Fin d → ℂ) M)
    {z₀ : Fin d → ℂ} (χ : ContDiffBump z₀) (hχ_sub : Metric.closedBall z₀ χ.rOut ⊆ e₀.target)
    {ε : ℝ} (hε : 0 < ε)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) :
    ContDiffOn ℝ ∞ (localizedLogWeight e₀ z₀ χ ε ∘ e.symm) e.target := by
  let K : Set M := e₀.symm '' Metric.closedBall z₀ χ.rOut
  have hK_cpt : IsCompact K := (isCompact_closedBall z₀ χ.rOut).image_of_continuousOn
    (e₀.continuousOn_invFun.mono hχ_sub)
  have hK_closed : IsClosed K := hK_cpt.isClosed
  intro w hw
  by_cases hmem : e.symm w ∈ e₀.source
  · have htr_mem : w ∈ (e.symm.trans e₀).source := ⟨hw, hmem⟩
    have htr_cd : ContDiffAt ℝ ∞ (e.symm.trans e₀) w :=
      (((holChartTransition_contDiffOn he he₀).contDiffAt
        ((e.symm.trans e₀).open_source.mem_nhds htr_mem)).restrict_scalars ℝ).of_le (by simp)
    have hloc_cd : ContDiff ℝ ∞ (fun y : Fin d → ℂ ↦
        ((d : ℝ) + 1) * χ y * logNormSqAddEps z₀ ε y) :=
      (contDiff_const.mul χ.contDiff).mul (contDiff_logNormSqAddEps z₀ hε)
    have hcomp := hloc_cd.contDiffAt.comp w htr_cd
    have hev : (localizedLogWeight e₀ z₀ χ ε ∘ e.symm) =ᶠ[𝓝 w]
        fun y ↦ ((d : ℝ) + 1) * χ ((e.symm.trans e₀) y) *
          logNormSqAddEps z₀ ε ((e.symm.trans e₀) y) := by
      filter_upwards [(e.symm.trans e₀).open_source.mem_nhds htr_mem] with y hy
      have hy0 : e.symm y ∈ e₀.source := hy.2
      simp only [Function.comp_apply, localizedLogWeight, hy0, ↓reduceIte]
      rfl
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hnotK : e.symm w ∉ K := by
      rintro ⟨y, hy, hyeq⟩
      exact hmem (hyeq ▸ e₀.map_target (hχ_sub hy))
    have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' Kᶜ) :=
      e.isOpen_inter_preimage_symm hK_closed.isOpen_compl
    have hev : (localizedLogWeight e₀ z₀ χ ε ∘ e.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds ⟨hw, hnotK⟩] with y hy
      simp only [Function.comp_apply, localizedLogWeight]
      split_ifs with hy0
      · have hnotB : e₀ (e.symm y) ∉ Metric.closedBall z₀ χ.rOut := by
          intro hB
          exact hy.2 ⟨e₀ (e.symm y), hB, e₀.left_inv hy0⟩
        have hχ0 : χ (e₀ (e.symm y)) = 0 :=
          χ.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hnotB; exact hnotB.le)
        simp [hχ0]
      · rfl
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Uniform Lower Curvature Bound for `ddbarForm (localizedLogWeight e₀ z₀ χ ε)`**:
There exists a SINGLE constant `C₀ ≥ 0`, **independent of `ε ∈ (0, 1]`**, such that
`-C₀ · ω_g(v, i v) ≤ ddbar(ψ_ε)(v, i v)` globally in EVERY atlas chart of `(M, g)`! -/
lemma exists_uniform_ddbar_localizedLogWeight_ge [T2Space M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M)
    {e₀ : OpenPartialHomeomorph M (Fin d → ℂ)} (he₀ : e₀ ∈ atlas (Fin d → ℂ) M)
    {z₀ : Fin d → ℂ} (χ : ContDiffBump z₀)
    (hχ_sub : Metric.closedBall z₀ χ.rOut ⊆ e₀.target) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
        (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
        -C₀ * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
          ((ddbarForm (localizedLogWeight e₀ z₀ χ ε)
            (localizedLogWeight_smooth he₀ χ hχ_sub hε)).inChart e he w
              ![v, Complex.I • v]).re := by
  -- Step 1: Uniform positive lower bound `c_g > 0` for `ω_g(v, i v)` on `closedBall z₀ χ.rOut`:
  let K₀ : Set (Fin d → ℂ) := Metric.closedBall z₀ χ.rOut
  have hK₀_cpt : IsCompact K₀ := isCompact_closedBall z₀ χ.rOut
  let S₁ : Set (Fin d → ℂ) := Metric.sphere 0 1
  have hS₁_cpt : IsCompact S₁ := isCompact_sphere 0 1
  have hS₁_ne : S₁.Nonempty := by
    let v0 : Fin d → ℂ := Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℂ)
    refine ⟨v0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [v0]
    rw [Pi.norm_single, norm_one]
  have hK₀_ne : K₀.Nonempty := ⟨z₀, Metric.mem_closedBall_self χ.rOut_pos.le⟩
  have hω_cont : ContinuousOn
      (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        (g.kahlerForm.inChart e₀ he₀ p.1 ![p.2, Complex.I • p.2]).re) (K₀ ×ˢ S₁) := by
    have hform : ContinuousOn (g.kahlerForm.inChart e₀ he₀) e₀.target :=
      ((SmoothDifferentialForm.toCInf 2 g.kahlerForm).contDiffOn e₀ he₀).continuousOn
    have hv_exp : ∀ v : Fin d → ℂ,
        v = ∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) • stdRealBasis d a := fun v ↦ by
      have h1 : (eucRealCoordEquiv d).symm v =
          ∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) •
            EuclideanSpace.single a (1 : ℝ) := by
        ext b
        simp [Pi.single_apply]
      conv_lhs => rw [← (eucRealCoordEquiv d).apply_symm_apply v, h1, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, eucRealCoordEquiv_single]
    have hdiag_eq : ∀ (α : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin d → ℂ),
        α ![v, Complex.I • v] = ∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          (((eucRealCoordEquiv d).symm v a * (eucRealCoordEquiv d).symm v b : ℝ) : ℂ) *
            α ![stdRealBasis d a, Complex.I • stdRealBasis d b] := fun α v ↦ by
      have hIv : Complex.I • v =
          ∑ b : Fin (2 * d), ((eucRealCoordEquiv d).symm v b) •
            (Complex.I • stdRealBasis d b) := by
        conv_lhs => rw [hv_exp v, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ (smul_comm _ _ _).symm
      have harg1 : ![v, Complex.I • v] = Function.update ![v, Complex.I • v] 0
          (∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) • stdRealBasis d a) := by
        funext i; fin_cases i; exacts [hv_exp v, rfl]
      rw [harg1]
      change α.toAlternatingMap _ = _
      rw [α.toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [α.toAlternatingMap.map_update_smul]
      have harg2 : Function.update ![v, Complex.I • v] 0 (stdRealBasis d a) =
          Function.update ![stdRealBasis d a, Complex.I • v] 1
            (∑ b : Fin (2 * d), ((eucRealCoordEquiv d).symm v b) •
              (Complex.I • stdRealBasis d b)) := by
        funext i; fin_cases i; exacts [rfl, hIv]
      rw [harg2, α.toAlternatingMap.map_update_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [α.toAlternatingMap.map_update_smul]
      have harg3 : Function.update ![stdRealBasis d a, Complex.I • v] 1
          (Complex.I • stdRealBasis d b) = ![stdRealBasis d a, Complex.I • stdRealBasis d b] := by
        funext i; fin_cases i <;> rfl
      rw [harg3]
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap, Complex.real_smul,
        Complex.ofReal_mul]
      ring
    have hfun : (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        g.kahlerForm.inChart e₀ he₀ p.1 ![p.2, Complex.I • p.2]) =
        fun p ↦ ∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
          (((eucRealCoordEquiv d).symm p.2 a * (eucRealCoordEquiv d).symm p.2 b : ℝ) : ℂ) *
            g.kahlerForm.inChart e₀ he₀ p.1 ![stdRealBasis d a, Complex.I • stdRealBasis d b] :=
      funext fun p ↦ hdiag_eq _ _
    have hsum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (F : ι → (Fin d → ℂ) × (Fin d → ℂ) → ℂ),
        (∀ i ∈ s, ContinuousOn (F i) (K₀ ×ˢ S₁)) →
        ContinuousOn (fun p ↦ ∑ i ∈ s, F i p) (K₀ ×ˢ S₁) := by
      intro ι _ s F hF
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have hEq : (fun p ↦ ∑ i ∈ insert a s, F i p) = fun p ↦ F a p + ∑ i ∈ s, F i p :=
          funext fun p ↦ Finset.sum_insert ha
        rw [hEq]
        exact (hF a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have h1 : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        g.kahlerForm.inChart e₀ he₀ p.1 ![p.2, Complex.I • p.2]) (K₀ ×ˢ S₁) := by
      rw [hfun]
      refine hsum_cont Finset.univ _ fun a _ ↦ hsum_cont Finset.univ _ fun b _ ↦ ?_
      have hc_a : Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
          (eucRealCoordEquiv d).symm p.2 a) :=
        (EuclideanSpace.proj a).continuous.comp
          ((eucRealCoordEquiv d).symm.continuous.comp continuous_snd)
      have hc_b : Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
          (eucRealCoordEquiv d).symm p.2 b) :=
        (EuclideanSpace.proj b).continuous.comp
          ((eucRealCoordEquiv d).symm.continuous.comp continuous_snd)
      have hc_coef : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
          (((eucRealCoordEquiv d).symm p.2 a * (eucRealCoordEquiv d).symm p.2 b : ℝ) : ℂ))
          (K₀ ×ˢ S₁) :=
        (Complex.continuous_ofReal.comp (hc_a.mul hc_b)).continuousOn
      have hc_ev : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
          g.kahlerForm.inChart e₀ he₀ p.1 ![stdRealBasis d a, Complex.I • stdRealBasis d b])
          (K₀ ×ˢ S₁) :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          ![stdRealBasis d a, Complex.I • stdRealBasis d b]).continuous.comp_continuousOn
          (hform.comp continuous_fst.continuousOn fun p hp ↦ hχ_sub hp.1)
      exact hc_coef.mul hc_ev
    exact Complex.continuous_re.comp_continuousOn h1
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    (hK₀_cpt.prod hS₁_cpt).exists_isMinOn (hK₀_ne.prod hS₁_ne) hω_cont
  let c_g : ℝ := (g.kahlerForm.inChart e₀ he₀ p_min.1 ![p_min.2, Complex.I • p_min.2]).re
  have hc_min : ∀ y ∈ K₀, ∀ u ∈ S₁,
      c_g ≤ (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re :=
    fun y hy u hu ↦ hp_min (Set.mk_mem_prod hy hu)
  have hcg_pos : 0 < c_g := by
    have hv_ne : p_min.2 ≠ 0 := by
      intro h0
      have h1 : ‖p_min.2‖ = 1 := by simpa [S₁, Metric.mem_sphere] using hp_min_mem.2
      simp [h0] at h1
    exact g.pos e₀ he₀ (hχ_sub hp_min_mem.1) p_min.2 hv_ne
  have hω_ge : ∀ y ∈ K₀, ∀ v : Fin d → ℂ,
      c_g * ‖v‖ ^ 2 ≤ (g.kahlerForm.inChart e₀ he₀ y ![v, Complex.I • v]).re := by
    intro y hy v
    by_cases hv : v = 0
    · subst hv
      have h0 : g.kahlerForm.inChart e₀ he₀ y
          ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
        (g.kahlerForm.inChart e₀ he₀ y).map_coord_zero
          (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
      rw [h0]; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
      have hu_mem : u ∈ S₁ := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hle : c_g ≤ (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re :=
        hc_min y hy u hu_mem
      have hscale : g.kahlerForm.inChart e₀ he₀ y ![v, Complex.I • v] =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u] := by
        have hv_eq : v = ‖v‖ • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
        have hIv : Complex.I • v = ‖v‖ • (Complex.I • u) := by
          conv_lhs => rw [hv_eq]
          rw [smul_comm]
        have h1 := (g.kahlerForm.inChart e₀ he₀ y).map_update_smul ![u, Complex.I • v] 0 ‖v‖ u
        have h2 := (g.kahlerForm.inChart e₀ he₀ y).map_update_smul ![u, Complex.I • u] 1 ‖v‖
          (Complex.I • u)
        have hu1 : Function.update ![u, Complex.I • v] 0 (‖v‖ • u) = ![v, Complex.I • v] := by
          funext i; fin_cases i
          · exact hv_eq.symm
          · rfl
        have hu2 : Function.update ![u, Complex.I • v] 0 u = ![u, Complex.I • v] := by
          funext i; fin_cases i <;> rfl
        have hu3 : Function.update ![u, Complex.I • u] 1 (‖v‖ • (Complex.I • u)) =
            ![u, Complex.I • v] := by
          funext i; fin_cases i
          · rfl
          · exact hIv.symm
        have hu4 : Function.update ![u, Complex.I • u] 1 (Complex.I • u) =
            ![u, Complex.I • u] := by
          funext i; fin_cases i <;> rfl
        rw [hu1, hu2] at h1; rw [hu3, hu4] at h2
        rw [h1, h2]
        simp only [Complex.real_smul, Complex.ofReal_pow]
        ring
      rw [hscale, Complex.re_ofReal_mul]
      calc c_g * ‖v‖ ^ 2 = ‖v‖ ^ 2 * c_g := mul_comm _ _
        _ ≤ ‖v‖ ^ 2 * (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
  -- Step 2: Uniform bounds on `χ, Dχ, D²χ` on `K₀` and on `log S, D(log S), D²(log S)`:
  have hχ_cd : ContDiff ℝ ∞ (χ : (Fin d → ℂ) → ℝ) := χ.contDiff
  have hDχ_cd : ContDiff ℝ ∞ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) :=
    hχ_cd.fderiv_right (m := ∞) (by simp)
  have hD2χ_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ))) :=
    hDχ_cd.fderiv_right (m := ∞) (by simp)
  have hDχ_cont : Continuous (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) := hDχ_cd.continuous
  have hD2χ_cont : Continuous (fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ))) := hD2χ_cd.continuous
  obtain ⟨B1, hB1⟩ := hK₀_cpt.exists_bound_of_continuousOn hDχ_cont.continuousOn
  obtain ⟨B2, hB2⟩ := hK₀_cpt.exists_bound_of_continuousOn hD2χ_cont.continuousOn
  let M1 : ℝ := max B1 0
  let M2 : ℝ := max B2 0
  let rIn : ℝ := χ.rIn
  let rOut : ℝ := χ.rOut
  have hrIn_pos : 0 < rIn := χ.rIn_pos
  have hrOut_pos : 0 < rOut := χ.rOut_pos
  -- Uniform bounds on the annulus `rIn ≤ ‖y - z₀‖ ≤ rOut` for all `ε ∈ (0, 1]`:
  let Smin : ℝ := rIn ^ 2
  let Smax : ℝ := (d : ℝ) * rOut ^ 2 + 1
  have hSmin_pos : 0 < Smin := sq_pos_of_pos hrIn_pos
  have hSmax_pos : 0 < Smax := by positivity
  let L0 : ℝ := max |Real.log Smin| |Real.log Smax|
  let L1 : ℝ := (2 * (d : ℝ) * rOut) / Smin
  let L2 : ℝ := (2 * (d : ℝ) * Smax + 4 * ((d : ℝ) * rOut) ^ 2) / Smin ^ 2
  let M_ann : ℝ := ((d : ℝ) + 1) * (M2 * L0 + 2 * M1 * L1 + L2)
  have hMann_nn : 0 ≤ M_ann := by
    have hM1 : 0 ≤ M1 := le_max_right _ _
    have hM2 : 0 ≤ M2 := le_max_right _ _
    have hL0 : 0 ≤ L0 := le_trans (abs_nonneg _) (le_max_left _ _)
    have hL1 : 0 ≤ L1 := by positivity
    have hL2 : 0 ≤ L2 := by positivity
    positivity
  let C₀ : ℝ := M_ann / c_g
  refine ⟨C₀, div_nonneg hMann_nn hcg_pos.le, fun ε hε hε1 ↦ ?_⟩
  let ψ := localizedLogWeight e₀ z₀ χ ε
  let hψ := localizedLogWeight_smooth he₀ χ hχ_sub hε
  let φ_loc : (Fin d → ℂ) → ℝ := fun y ↦ ((d : ℝ) + 1) * χ y * logNormSqAddEps z₀ ε y
  have hφ_cd : ContDiff ℝ ∞ φ_loc :=
    (contDiff_const.mul χ.contDiff).mul (contDiff_logNormSqAddEps z₀ hε)
  -- First prove the bound in chart `e₀` at every `y ∈ e₀.target`:
  have hbound_e0 : ∀ y ∈ e₀.target, ∀ u : Fin d → ℂ,
      -C₀ * (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re ≤
        ((ddbarForm ψ hψ).inChart e₀ he₀ y ![u, Complex.I • u]).re := by
    intro y hy u
    rw [ddbarForm_inChart_of_mem ψ hψ he₀ hy]
    have hev_e0 : (ψ ∘ e₀.symm) =ᶠ[𝓝 y] φ_loc := by
      filter_upwards [e₀.open_target.mem_nhds hy] with q hq
      have hqs : e₀.symm q ∈ e₀.source := e₀.map_target hq
      simp only [Function.comp_apply, ψ, localizedLogWeight, hqs, ↓reduceIte, e₀.right_inv hq,
        φ_loc]
    have hdd_eq : extDeriv (localChernConn (ψ ∘ e₀.symm)) y =
        extDeriv (localChernConn φ_loc) y := by
      have hev_c : localChernConn (ψ ∘ e₀.symm) =ᶠ[𝓝 y] localChernConn φ_loc := by
        filter_upwards [e₀.open_target.mem_nhds hy] with q hq
        have hev_q : (ψ ∘ e₀.symm) =ᶠ[𝓝 q] φ_loc := by
          filter_upwards [e₀.open_target.mem_nhds hq] with z hz
          have hzs : e₀.symm z ∈ e₀.source := e₀.map_target hz
          simp only [Function.comp_apply, ψ, localizedLogWeight, hzs, ↓reduceIte, e₀.right_inv hz,
            φ_loc]
        ext v; rw [localChernConn_apply, localChernConn_apply, hev_q.fderiv_eq]
      exact hev_c.extDeriv_eq
    rw [hdd_eq]
    have hω_nn : 0 ≤ (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re := by
      by_cases hu : u = 0
      · subst hu
        have h0 : g.kahlerForm.inChart e₀ he₀ y
            ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
          (g.kahlerForm.inChart e₀ he₀ y).map_coord_zero
            (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
        rw [h0]; simp
      · exact (g.pos e₀ he₀ hy u hu).le
    have hC0_nn : 0 ≤ C₀ := div_nonneg hMann_nn hcg_pos.le
    by_cases hy_in : y ∈ Metric.ball z₀ χ.rIn
    · -- Inside `ball z₀ χ.rIn`, `χ ≡ 1` locally, so `ddbar φ_loc ≥ 0 ≥ -C₀ ω_g`!
      have hev_in : φ_loc =ᶠ[𝓝 y] fun q ↦ ((d : ℝ) + 1) * logNormSqAddEps z₀ ε q := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball hy_in] with q hq
        change ((d : ℝ) + 1) * χ q * logNormSqAddEps z₀ ε q = _
        have hq' : χ q = 1 := hq
        rw [hq', mul_one]
      have hev_c : localChernConn φ_loc =ᶠ[𝓝 y]
          localChernConn (fun q ↦ ((d : ℝ) + 1) * logNormSqAddEps z₀ ε q) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_in] with q hq
        have hev_q : φ_loc =ᶠ[𝓝 q] fun z ↦ ((d : ℝ) + 1) * logNormSqAddEps z₀ ε z := by
          filter_upwards [χ.eventuallyEq_one_of_mem_ball hq] with z hz
          have hz' : χ z = 1 := hz
          simp [φ_loc, hz']
        ext v; rw [localChernConn_apply, localChernConn_apply, hev_q.fderiv_eq]
      rw [hev_c.extDeriv_eq, extDeriv_localChernConn_const_mul isOpen_univ ((d : ℝ) + 1)
        (contDiff_logNormSqAddEps z₀ hε).contDiffOn (Set.mem_univ y),
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
      have hpos := extDeriv_localChernConn_logNormSqAddEps_nonneg z₀ hε y u
      nlinarith
    · by_cases hy_out : y ∉ K₀
      · -- Outside `closedBall z₀ χ.rOut`, `φ_loc ≡ 0` locally, so `ddbar φ_loc = 0 ≥ -C₀ ω_g`!
        have hev_c : localChernConn φ_loc =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy_out] with q hq
          have hev_q : φ_loc =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq] with z hz
            rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz
            simp [φ_loc, χ.zero_of_le_dist hz.le]
          ext v; rw [localChernConn_apply, hev_q.fderiv_eq]; simp
        rw [hev_c.extDeriv_eq]
        have h0 : extDeriv (fun _ : Fin d → ℂ ↦ (0 : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) y = 0 := by
          ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
        rw [h0]
        change -C₀ * (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re ≤ (0 : ℂ).re
        rw [Complex.zero_re]
        nlinarith
      · -- On the compact annulus `y ∈ K₀ \ ball z₀ χ.rIn`: apply uniform Hessian bound!
        push Not at hy_out
        have hy_ge : rIn ≤ ‖y - z₀‖ := by
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_in; exact hy_in
        have hy_le : ‖y - z₀‖ ≤ rOut := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy_out; exact hy_out
        let S_y : ℝ := ∑ j : Fin d, Complex.normSq (y j - z₀ j) + ε
        have hSy_ge : Smin ≤ S_y := by
          -- There exists `j₀ : Fin d` with `‖y j₀ - z₀ j₀‖ = ‖y - z₀‖ ≥ rIn`:
          have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne_fin (fun j : Fin d ↦ ‖y j - z₀ j‖₊)
          have hnorm_eq : ‖y - z₀‖ = ‖y j₀ - z₀ j₀‖ := by
            rw [Pi.norm_def]
            have : (Finset.univ : Finset (Fin d)).sup (fun j ↦ ‖(y - z₀) j‖₊) =
                (Finset.univ : Finset (Fin d)).sup' hne_fin (fun j ↦ ‖y j - z₀ j‖₊) := by
              rw [Finset.sup'_eq_sup]; rfl
            rw [this, hj₀]; rfl
          have hsq : rIn ^ 2 ≤ Complex.normSq (y j₀ - z₀ j₀) := by
            rw [Complex.normSq_eq_norm_sq, ← hnorm_eq]
            exact pow_le_pow_left₀ hrIn_pos.le hy_ge 2
          have hsum_ge : Complex.normSq (y j₀ - z₀ j₀) ≤
              ∑ j : Fin d, Complex.normSq (y j - z₀ j) :=
            Finset.single_le_sum (f := fun j : Fin d ↦ Complex.normSq (y j - z₀ j))
              (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j₀)
          dsimp only [Smin, S_y]; linarith
        have hSy_le : S_y ≤ Smax := by
          have hsum_le : ∑ j : Fin d, Complex.normSq (y j - z₀ j) ≤ (d : ℝ) * rOut ^ 2 := by
            calc ∑ j : Fin d, Complex.normSq (y j - z₀ j)
                ≤ ∑ _j : Fin d, rOut ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                  rw [Complex.normSq_eq_norm_sq]
                  exact pow_le_pow_left₀ (norm_nonneg _)
                    ((norm_le_pi_norm (y - z₀) j).trans hy_le) 2
              _ = (d : ℝ) * rOut ^ 2 := by simp
          dsimp only [S_y, Smax]; linarith
        have hSy_pos : 0 < S_y := lt_of_lt_of_le hSmin_pos hSy_ge
        -- Uniform bounds on `|log S_y|`, `|D(log S) a|`, `|D²(log S) a b|`:
        have hL0_bd : |logNormSqAddEps z₀ ε y| ≤ L0 := by
          change |Real.log S_y| ≤ max |Real.log Smin| |Real.log Smax|
          rw [abs_le]
          have hlog_le : Real.log S_y ≤ Real.log Smax := Real.log_le_log hSy_pos hSy_le
          have hlog_ge : Real.log Smin ≤ Real.log S_y := Real.log_le_log hSmin_pos hSy_ge
          constructor
          · linarith [neg_abs_le (Real.log Smin), le_max_left |Real.log Smin| |Real.log Smax|]
          · linarith [le_abs_self (Real.log Smax), le_max_right |Real.log Smin| |Real.log Smax|]
        have hEuc_bd : ∀ a b : Fin d → ℂ, |realEucInnerC a b| ≤ (d : ℝ) * ‖a‖ * ‖b‖ := fun a b ↦ by
          rw [realEucInnerC_eq_re_sum_conj]
          calc |(∑ j : Fin d, star (a j) * b j).re|
              ≤ ‖∑ j : Fin d, star (a j) * b j‖ := Complex.abs_re_le_norm _
            _ ≤ ∑ j : Fin d, ‖star (a j) * b j‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin d, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, norm_star]
                exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j) (norm_nonneg _)
                  (norm_nonneg _)
            _ = (d : ℝ) * ‖a‖ * ‖b‖ := by simp [mul_assoc]
        have hL1_bd : ∀ a : Fin d → ℂ,
            |fderiv ℝ (logNormSqAddEps z₀ ε) y a| ≤ L1 * ‖a‖ := fun a ↦ by
          rw [fderiv_logNormSqAddEps_eq z₀ hε]
          simp only [smul_apply, smul_eq_mul, realEucInnerCLM_apply]
          change |2 / S_y * realEucInnerC (y - z₀) a| ≤ L1 * ‖a‖
          rw [abs_mul, abs_of_pos (div_pos two_pos hSy_pos)]
          have h1 := hEuc_bd (y - z₀) a
          have h2 : (d : ℝ) * ‖y - z₀‖ * ‖a‖ ≤ (d : ℝ) * rOut * ‖a‖ := by
            gcongr
          calc (2 / S_y) * |realEucInnerC (y - z₀) a|
              ≤ (2 / Smin) * ((d : ℝ) * rOut * ‖a‖) := by
                refine mul_le_mul (div_le_div_of_nonneg_left two_pos.le hSmin_pos hSy_ge)
                  (h1.trans h2) (abs_nonneg _) (by positivity)
            _ = L1 * ‖a‖ := by dsimp only [L1]; ring
        have hL2_bd : ∀ a b : Fin d → ℂ,
            |fderiv ℝ (fderiv ℝ (logNormSqAddEps z₀ ε)) y a b| ≤ L2 * ‖a‖ * ‖b‖ := fun a b ↦ by
          rw [fderiv_fderiv_logNormSqAddEps_apply z₀ hε y a b]
          change |(2 * S_y * realEucInnerC a b -
              4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b) / S_y ^ 2| ≤ _
          rw [abs_div, abs_of_pos (sq_pos_of_pos hSy_pos)]
          have hnum : |2 * S_y * realEucInnerC a b -
              4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b| ≤
              (2 * (d : ℝ) * Smax + 4 * ((d : ℝ) * rOut) ^ 2) * ‖a‖ * ‖b‖ := by
            have ht1 : |2 * S_y * realEucInnerC a b| ≤ 2 * (d : ℝ) * Smax * ‖a‖ * ‖b‖ := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * S_y)]
              calc 2 * S_y * |realEucInnerC a b|
                  ≤ 2 * Smax * ((d : ℝ) * ‖a‖ * ‖b‖) := by
                    refine mul_le_mul (by linarith) (hEuc_bd a b) (abs_nonneg _) (by positivity)
                _ = 2 * (d : ℝ) * Smax * ‖a‖ * ‖b‖ := by ring
            have ht2 : |4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b| ≤
                4 * ((d : ℝ) * rOut) ^ 2 * ‖a‖ * ‖b‖ := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have ha' : |realEucInnerC (y - z₀) a| ≤ (d : ℝ) * rOut * ‖a‖ :=
                (hEuc_bd (y - z₀) a).trans (by gcongr)
              have hb' : |realEucInnerC (y - z₀) b| ≤ (d : ℝ) * rOut * ‖b‖ :=
                (hEuc_bd (y - z₀) b).trans (by gcongr)
              calc 4 * |realEucInnerC (y - z₀) a| * |realEucInnerC (y - z₀) b|
                  ≤ 4 * ((d : ℝ) * rOut * ‖a‖) * ((d : ℝ) * rOut * ‖b‖) := by
                    have hmul' := mul_le_mul ha' hb' (abs_nonneg _) (by positivity)
                    linarith
                _ = 4 * ((d : ℝ) * rOut) ^ 2 * ‖a‖ * ‖b‖ := by ring
            calc |2 * S_y * realEucInnerC a b -
                    4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b|
                ≤ |2 * S_y * realEucInnerC a b| +
                    |4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b| := abs_sub _ _
              _ ≤ 2 * (d : ℝ) * Smax * ‖a‖ * ‖b‖ + 4 * ((d : ℝ) * rOut) ^ 2 * ‖a‖ * ‖b‖ :=
                  add_le_add ht1 ht2
              _ = (2 * (d : ℝ) * Smax + 4 * ((d : ℝ) * rOut) ^ 2) * ‖a‖ * ‖b‖ := by ring
          calc |2 * S_y * realEucInnerC a b -
                  4 * realEucInnerC (y - z₀) a * realEucInnerC (y - z₀) b| / S_y ^ 2
              ≤ ((2 * (d : ℝ) * Smax + 4 * ((d : ℝ) * rOut) ^ 2) * ‖a‖ * ‖b‖) / Smin ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos hSmin_pos)
                  (pow_le_pow_left₀ hSmin_pos.le hSy_ge 2)
            _ = L2 * ‖a‖ * ‖b‖ := by dsimp only [L2]; ring
        -- Product rule for `fderiv ℝ (fderiv ℝ φ_loc) y a a` and norm bound:
        have hHess_bd : ∀ a : Fin d → ℂ,
            |fderiv ℝ (fderiv ℝ φ_loc) y a a| ≤ M_ann * ‖a‖ ^ 2 := fun a ↦ by
          let fL := logNormSqAddEps z₀ ε
          have hfL_cd : ContDiff ℝ ∞ fL := contDiff_logNormSqAddEps z₀ hε
          have hfd_prod : fderiv ℝ φ_loc = fun q ↦
              (((d : ℝ) + 1) * fL q) • fderiv ℝ (χ : (Fin d → ℂ) → ℝ) q +
              (((d : ℝ) + 1) * χ q) • fderiv ℝ fL q := by
            funext q
            have h1 := ((hχ_cd.differentiable (by simp) q).hasFDerivAt.const_mul
              ((d : ℝ) + 1)).fun_mul (hfL_cd.differentiable (by simp) q).hasFDerivAt
            have hEq : φ_loc = fun z ↦ (((d : ℝ) + 1) * χ z) * fL z := rfl
            rw [hEq, h1.fderiv]
            ext x; simp; ring
          have hder1 : HasFDerivAt
              (fun q ↦ (((d : ℝ) + 1) * fL q) • fderiv ℝ (χ : (Fin d → ℂ) → ℝ) q)
              (((((d : ℝ) + 1) * fL y) • fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y) +
                (((d : ℝ) + 1) • fderiv ℝ fL y).smulRight
                  (fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y)) y := by
            have hA := (hfL_cd.differentiable (by simp) y).hasFDerivAt.const_mul ((d : ℝ) + 1)
            have hB := (hDχ_cd.differentiable (by simp) y).hasFDerivAt
            exact hA.fun_smul hB
          have hder2 : HasFDerivAt
              (fun q ↦ (((d : ℝ) + 1) * χ q) • fderiv ℝ fL q)
              (((((d : ℝ) + 1) * χ y) • fderiv ℝ (fderiv ℝ fL) y) +
                (((d : ℝ) + 1) • fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y).smulRight
                  (fderiv ℝ fL y)) y := by
            have hA := (hχ_cd.differentiable (by simp) y).hasFDerivAt.const_mul ((d : ℝ) + 1)
            have hB := ((hfL_cd.fderiv_right (m := ∞) (by simp)).differentiable
              (by simp) y).hasFDerivAt
            exact hA.fun_smul hB
          rw [hfd_prod, (hder1.fun_add hder2).fderiv]
          simp only [add_apply, smul_apply,
            ContinuousLinearMap.smulRight_apply, smul_eq_mul]
          have hχ1 : |fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a| ≤ M1 * ‖a‖ :=
            (ContinuousLinearMap.le_opNorm _ a).trans
              (mul_le_mul_of_nonneg_right ((hB1 y hy_out).trans (le_max_left _ _)) (norm_nonneg a))
          have hχ2 : |fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a a| ≤ M2 * ‖a‖ ^ 2 := by
            have h1 := ContinuousLinearMap.le_opNorm
              (fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a) a
            have h2 := ContinuousLinearMap.le_opNorm
              (fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y) a
            calc |fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a a|
                ≤ ‖fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a‖ * ‖a‖ := h1
              _ ≤ (‖fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y‖ * ‖a‖) * ‖a‖ :=
                  mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
              _ ≤ (M2 * ‖a‖) * ‖a‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right ((hB2 y hy_out).trans (le_max_left _ _))
                      (norm_nonneg a)) (norm_nonneg a)
              _ = M2 * ‖a‖ ^ 2 := by ring
          have hd1_pos : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
          have htA : |((d : ℝ) + 1) * fL y *
              fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a a| ≤
              ((d : ℝ) + 1) * (M2 * L0) * ‖a‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hd1_pos]
            have hmul := mul_le_mul hL0_bd hχ2 (abs_nonneg _)
              (le_trans (abs_nonneg _) (le_max_left _ _))
            nlinarith
          have htB : |((d : ℝ) + 1) * fderiv ℝ fL y a *
              fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a| ≤
              ((d : ℝ) + 1) * (M1 * L1) * ‖a‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hd1_pos]
            have hmul := mul_le_mul (hL1_bd a) hχ1 (abs_nonneg _) (by positivity)
            nlinarith
          have htC : |((d : ℝ) + 1) * χ y * fderiv ℝ (fderiv ℝ fL) y a a| ≤
              ((d : ℝ) + 1) * L2 * ‖a‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hd1_pos, abs_of_nonneg χ.nonneg]
            have hle1 : χ y ≤ 1 := χ.le_one
            have hmul := mul_le_mul hle1 (hL2_bd a a) (abs_nonneg _) zero_le_one
            nlinarith
          have htD : |((d : ℝ) + 1) * fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a * fderiv ℝ fL y a| ≤
              ((d : ℝ) + 1) * (M1 * L1) * ‖a‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hd1_pos]
            have hmul := mul_le_mul hχ1 (hL1_bd a) (abs_nonneg _)
              (mul_nonneg (le_max_right _ _) (norm_nonneg _))
            nlinarith
          calc |((d : ℝ) + 1) * fL y * fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a a +
                  ((d : ℝ) + 1) * fderiv ℝ fL y a * fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a +
                  (((d : ℝ) + 1) * χ y * fderiv ℝ (fderiv ℝ fL) y a a +
                    ((d : ℝ) + 1) * fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a * fderiv ℝ fL y a)|
              ≤ |((d : ℝ) + 1) * fL y * fderiv ℝ (fderiv ℝ (χ : (Fin d → ℂ) → ℝ)) y a a| +
                |((d : ℝ) + 1) * fderiv ℝ fL y a * fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a| +
                (|((d : ℝ) + 1) * χ y * fderiv ℝ (fderiv ℝ fL) y a a| +
                 |((d : ℝ) + 1) * fderiv ℝ (χ : (Fin d → ℂ) → ℝ) y a * fderiv ℝ fL y a|) := by
                refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
            _ ≤ ((d : ℝ) + 1) * (M2 * L0) * ‖a‖ ^ 2 + ((d : ℝ) + 1) * (M1 * L1) * ‖a‖ ^ 2 +
                (((d : ℝ) + 1) * L2 * ‖a‖ ^ 2 + ((d : ℝ) + 1) * (M1 * L1) * ‖a‖ ^ 2) := by
                linarith
            _ = M_ann * ‖a‖ ^ 2 := by dsimp only [M_ann]; ring
        -- Combine Hessian bound with `extDeriv_localChernConn_apply_pair` and `hω_ge`:
        rw [extDeriv_localChernConn_apply_pair isOpen_univ hφ_cd.contDiffOn (Set.mem_univ y)
          u (Complex.I • u), Complex.ofReal_re]
        have hI2 : Complex.I • (Complex.I • u) = (-1 : ℝ) • u := by
          ext j
          change Complex.I * (Complex.I * u j) = ((-1 : ℝ) : ℂ) * u j
          rw [← mul_assoc, Complex.I_mul_I]; simp
        rw [hI2, map_smul, neg_one_smul]
        have hIu_norm : ‖Complex.I • u‖ = ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        have h1 := (abs_le.mp (hHess_bd u)).1
        have h2 := (abs_le.mp (hHess_bd (Complex.I • u))).1
        rw [hIu_norm] at h2
        have hdd_ge : -(M_ann * ‖u‖ ^ 2) ≤
            -(1 / 4 : ℝ) * (-fderiv ℝ (fderiv ℝ φ_loc) y u u -
              fderiv ℝ (fderiv ℝ φ_loc) y (Complex.I • u) (Complex.I • u)) := by
          have hMnn : 0 ≤ M_ann * ‖u‖ ^ 2 := mul_nonneg hMann_nn (sq_nonneg _)
          linarith
        have hωu := hω_ge y hy_out u
        have hC0_eq : -C₀ * (g.kahlerForm.inChart e₀ he₀ y ![u, Complex.I • u]).re ≤
            -(M_ann * ‖u‖ ^ 2) := by
          have h1' : M_ann * ‖u‖ ^ 2 = C₀ * (c_g * ‖u‖ ^ 2) := by
            dsimp only [C₀]; field_simp [hcg_pos.ne']
          rw [h1']
          nlinarith [div_nonneg hMann_nn hcg_pos.le]
        linarith
  -- Step 3: Transfer from chart `e₀` to EVERY atlas chart `e` via holomorphic chart pullback:
  intro e he w hw v
  let K : Set M := e₀.symm '' K₀
  have hK_cpt : IsCompact K := hK₀_cpt.image_of_continuousOn (e₀.continuousOn_invFun.mono hχ_sub)
  by_cases hmem : e.symm w ∈ e₀.source
  · have htr_mem : w ∈ (e.symm.trans e₀).source := ⟨hw, hmem⟩
    let τ := e.symm.trans e₀
    have htr_diffC : DifferentiableAt ℂ τ w :=
      ((holChartTransition_contDiffOn he he₀).contDiffAt
        (τ.open_source.mem_nhds htr_mem)).differentiableAt (by simp)
    have hfI : fderiv ℝ τ w (Complex.I • v) = Complex.I • fderiv ℝ τ w v := by
      rw [(htr_diffC.hasFDerivAt.restrictScalars ℝ).fderiv]
      change (fderiv ℂ τ w) (Complex.I • v) = Complex.I • (fderiv ℂ τ w) v
      exact map_smul (fderiv ℂ τ w) Complex.I v
    have hvec : (fderiv ℝ τ w) ∘ ![v, Complex.I • v] =
        ![fderiv ℝ τ w v, Complex.I • fderiv ℝ τ w v] := by
      funext i; fin_cases i
      · rfl
      · exact hfI
    have hdd_pb := congrArg (fun α ↦ α ![v, Complex.I • v])
      ((ddbarForm ψ hψ).pullback_compat e he e₀ he₀ w htr_mem)
    have hω_pb := congrArg (fun α ↦ α ![v, Complex.I • v])
      (g.kahlerForm.pullback_compat e he e₀ he₀ w htr_mem)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hdd_pb hω_pb
    change ((ddbarForm ψ hψ).inChart e₀ he₀ (τ w)) ((fderiv ℝ τ w) ∘ ![v, Complex.I • v]) = _
      at hdd_pb
    change (g.kahlerForm.inChart e₀ he₀ (τ w)) ((fderiv ℝ τ w) ∘ ![v, Complex.I • v]) = _ at hω_pb
    rw [hvec] at hdd_pb hω_pb
    rw [← hdd_pb, ← hω_pb]
    exact hbound_e0 (τ w) (e₀.map_source hmem) (fderiv ℝ τ w v)
  · have hnotK : e.symm w ∉ K := by
      rintro ⟨y, hy, hyeq⟩
      exact hmem (hyeq ▸ e₀.map_target (hχ_sub hy))
    have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' Kᶜ) :=
      e.isOpen_inter_preimage_symm hK_cpt.isClosed.isOpen_compl
    have hev_c : localChernConn (ψ ∘ e.symm) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [hU_open.mem_nhds ⟨hw, hnotK⟩] with q hq
      have hev_q : (ψ ∘ e.symm) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hq] with z hz
        simp only [Function.comp_apply, ψ, localizedLogWeight]
        split_ifs with hz0
        · have hnotB : e₀ (e.symm z) ∉ K₀ := fun hB ↦ hz.2 ⟨e₀ (e.symm z), hB, e₀.left_inv hz0⟩
          rw [Metric.mem_closedBall, not_le] at hnotB
          simp [χ.zero_of_le_dist hnotB.le]
        · rfl
      ext x; rw [localChernConn_apply, hev_q.fderiv_eq]; simp
    rw [ddbarForm_inChart_of_mem ψ hψ he hw, hev_c.extDeriv_eq]
    have h0 : extDeriv (fun _ : Fin d → ℂ ↦ (0 : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) w = 0 := by
      ext x; rw [extDeriv_apply (differentiableAt_const _)]; simp
    rw [h0]
    change -C₀ * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤ (0 : ℂ).re
    rw [Complex.zero_re]
    have hω_nn : 0 ≤ (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re := by
      by_cases hv : v = 0
      · subst hv
        have h0' : g.kahlerForm.inChart e he w
            ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
          (g.kahlerForm.inChart e he w).map_coord_zero
            (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
        rw [h0']; simp
      · exact (g.pos e he hw v hv).le
    have hC0_nn : 0 ≤ C₀ := div_nonneg hMann_nn hcg_pos.le
    nlinarith

/-- Pointwise scaling of a 2-form on diagonal pairs `(r • u, i (r • u))`. -/
lemma altTwoForm_diag_scale (α : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (r : ℝ) (u : Fin d → ℂ) :
    α ![r • u, Complex.I • (r • u)] = ((r ^ 2 : ℝ) : ℂ) * α ![u, Complex.I • u] := by
  have h1 := α.map_update_smul ![u, Complex.I • (r • u)] 0 r u
  have h2 := α.map_update_smul ![u, Complex.I • u] 1 r (Complex.I • u)
  have hu1 : Function.update ![u, Complex.I • (r • u)] 0 (r • u) =
      ![r • u, Complex.I • (r • u)] := by funext i; fin_cases i <;> rfl
  have hu2 : Function.update ![u, Complex.I • (r • u)] 0 u =
      ![u, Complex.I • (r • u)] := by funext i; fin_cases i <;> rfl
  have hu3 : Function.update ![u, Complex.I • u] 1 (r • (Complex.I • u)) =
      ![u, Complex.I • (r • u)] := by
    funext i; fin_cases i
    · rfl
    · exact smul_comm r Complex.I u
  have hu4 : Function.update ![u, Complex.I • u] 1 (Complex.I • u) =
      ![u, Complex.I • u] := by funext i; fin_cases i <;> rfl
  rw [hu1, hu2] at h1; rw [hu3, hu4] at h2
  rw [h1, h2]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  ring

/-- Continuity of `(w, v) ↦ (α.inChart e he w ![v, i v]).re` for any `C^∞` 2-form `α`. -/
lemma continuousOn_cinfTwoForm_diag (α : CInfDifferentialForm d M 2)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {K S : Set (Fin d → ℂ)} (hK : K ⊆ e.target) :
    ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
      (α.inChart e he p.1 ![p.2, Complex.I • p.2]).re) (K ×ˢ S) := by
  have hform : ContinuousOn (α.inChart e he) e.target := (α.contDiffOn e he).continuousOn
  have hv_exp : ∀ v : Fin d → ℂ,
      v = ∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) • stdRealBasis d a := fun v ↦ by
    have h1 : (eucRealCoordEquiv d).symm v =
        ∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) •
          EuclideanSpace.single a (1 : ℝ) := by
      ext b; simp [Pi.single_apply]
    conv_lhs => rw [← (eucRealCoordEquiv d).apply_symm_apply v, h1, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, eucRealCoordEquiv_single]
  have hdiag_eq : ∀ (β : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin d → ℂ),
      β ![v, Complex.I • v] = ∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
        (((eucRealCoordEquiv d).symm v a * (eucRealCoordEquiv d).symm v b : ℝ) : ℂ) *
          β ![stdRealBasis d a, Complex.I • stdRealBasis d b] := fun β v ↦ by
    have hIv : Complex.I • v =
        ∑ b : Fin (2 * d), ((eucRealCoordEquiv d).symm v b) •
          (Complex.I • stdRealBasis d b) := by
      conv_lhs => rw [hv_exp v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ (smul_comm _ _ _).symm
    have harg1 : ![v, Complex.I • v] = Function.update ![v, Complex.I • v] 0
        (∑ a : Fin (2 * d), ((eucRealCoordEquiv d).symm v a) • stdRealBasis d a) := by
      funext i; fin_cases i; exacts [hv_exp v, rfl]
    rw [harg1]
    change β.toAlternatingMap _ = _
    rw [β.toAlternatingMap.map_update_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [β.toAlternatingMap.map_update_smul]
    have harg2 : Function.update ![v, Complex.I • v] 0 (stdRealBasis d a) =
        Function.update ![stdRealBasis d a, Complex.I • v] 1
          (∑ b : Fin (2 * d), ((eucRealCoordEquiv d).symm v b) •
            (Complex.I • stdRealBasis d b)) := by
      funext i; fin_cases i; exacts [rfl, hIv]
    rw [harg2, β.toAlternatingMap.map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [β.toAlternatingMap.map_update_smul]
    have harg3 : Function.update ![stdRealBasis d a, Complex.I • v] 1
        (Complex.I • stdRealBasis d b) = ![stdRealBasis d a, Complex.I • stdRealBasis d b] := by
      funext i; fin_cases i <;> rfl
    rw [harg3]
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  have hsum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (F : ι → (Fin d → ℂ) × (Fin d → ℂ) → ℂ),
      (∀ i ∈ s, ContinuousOn (F i) (K ×ˢ S)) →
      ContinuousOn (fun p ↦ ∑ i ∈ s, F i p) (K ×ˢ S) := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have hEq : (fun p ↦ ∑ i ∈ insert a s, F i p) = fun p ↦ F a p + ∑ i ∈ s, F i p :=
        funext fun p ↦ Finset.sum_insert ha
      rw [hEq]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hfun : (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
      α.inChart e he p.1 ![p.2, Complex.I • p.2]) =
      fun p ↦ ∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
        (((eucRealCoordEquiv d).symm p.2 a * (eucRealCoordEquiv d).symm p.2 b : ℝ) : ℂ) *
          α.inChart e he p.1 ![stdRealBasis d a, Complex.I • stdRealBasis d b] :=
    funext fun p ↦ hdiag_eq _ _
  have h1 : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
      α.inChart e he p.1 ![p.2, Complex.I • p.2]) (K ×ˢ S) := by
    rw [hfun]
    refine hsum_cont Finset.univ _ fun a _ ↦ hsum_cont Finset.univ _ fun b _ ↦ ?_
    have hc_a : Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        (eucRealCoordEquiv d).symm p.2 a) :=
      (EuclideanSpace.proj a).continuous.comp
        ((eucRealCoordEquiv d).symm.continuous.comp continuous_snd)
    have hc_b : Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        (eucRealCoordEquiv d).symm p.2 b) :=
      (EuclideanSpace.proj b).continuous.comp
        ((eucRealCoordEquiv d).symm.continuous.comp continuous_snd)
    have hc_coef : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        (((eucRealCoordEquiv d).symm p.2 a * (eucRealCoordEquiv d).symm p.2 b : ℝ) : ℂ))
        (K ×ˢ S) :=
      (Complex.continuous_ofReal.comp (hc_a.mul hc_b)).continuousOn
    have hc_ev : ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        α.inChart e he p.1 ![stdRealBasis d a, Complex.I • stdRealBasis d b]) (K ×ˢ S) :=
      (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
        ![stdRealBasis d a, Complex.I • stdRealBasis d b]).continuous.comp_continuousOn
        (hform.comp continuous_fst.continuousOn fun p hp ↦ hK hp.1)
    exact hc_coef.mul hc_ev
  exact Complex.continuous_re.comp_continuousOn h1

/-- Every Hermitian holomorphic line bundle `E` on a compact Kähler manifold `(M, g)` (`d ≥ 1`) has
a global lower curvature bound `Θ(E)(v, i v) ≥ -C_E · ω_g(v, i v)`. -/
lemma exists_curvature_lower_bound [CompactSpace M]
    (hd : 1 ≤ d) (g : KahlerManifoldMetric d M) (E : HermHolLineBundle d M) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧
      ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
        (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
        -C_E * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
          (E.curvatureForm.inChart e he w ![v, Complex.I • v]).re := by
  classical
  let S₁ : Set (Fin d → ℂ) := Metric.sphere 0 1
  have hS₁_cpt : IsCompact S₁ := isCompact_sphere 0 1
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  -- Local bound on a small chart ball around each `p : M`:
  have hloc : ∀ p : M, ∃ (r : ℝ) (B : ℝ),
      0 < r ∧ 0 ≤ B ∧
      Metric.closedBall (chartAt (Fin d → ℂ) p p) r ⊆ (chartAt (Fin d → ℂ) p).target ∧
      ∀ y ∈ Metric.closedBall (chartAt (Fin d → ℂ) p p) r, ∀ v : Fin d → ℂ,
        -B * (g.kahlerForm.inChart (chartAt (Fin d → ℂ) p) (chart_mem_atlas _ p) y
            ![v, Complex.I • v]).re ≤
          (E.curvatureForm.inChart (chartAt (Fin d → ℂ) p) (chart_mem_atlas _ p) y
            ![v, Complex.I • v]).re := by
    intro p
    let c := chartAt (Fin d → ℂ) p
    have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p
    have hcp : c p ∈ c.target := c.map_source (mem_chart_source _ p)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp c.open_target (c p) hcp
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := half_pos hρ_pos
    have hr_sub : Metric.closedBall (c p) r ⊆ c.target :=
      (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hρ_sub
    let Kp := Metric.closedBall (c p) r
    have hKp_cpt : IsCompact Kp := isCompact_closedBall (c p) r
    have hKp_ne : Kp.Nonempty := ⟨c p, Metric.mem_closedBall_self hr_pos.le⟩
    have hω_cont := continuousOn_cinfTwoForm_diag (SmoothDifferentialForm.toCInf 2 g.kahlerForm)
      hc (S := S₁) hr_sub
    have hΘ_cont := continuousOn_cinfTwoForm_diag E.curvatureForm hc (S := S₁) hr_sub
    obtain ⟨q_min, hq_mem, hq_min⟩ :=
      (hKp_cpt.prod hS₁_cpt).exists_isMinOn (hKp_ne.prod hS₁_ne) hω_cont
    let c_p : ℝ := (g.kahlerForm.inChart c hc q_min.1 ![q_min.2, Complex.I • q_min.2]).re
    have hcp_pos : 0 < c_p := by
      have hv_ne : q_min.2 ≠ 0 := by
        intro h0
        have h1 : ‖q_min.2‖ = 1 := by simpa [S₁, Metric.mem_sphere] using hq_mem.2
        simp [h0] at h1
      exact g.pos c hc (hr_sub hq_mem.1) q_min.2 hv_ne
    obtain ⟨M_raw, hM_raw⟩ := (hKp_cpt.prod hS₁_cpt).exists_bound_of_continuousOn hΘ_cont
    let M_p : ℝ := max M_raw 0
    have hMp_nn : 0 ≤ M_p := le_max_right _ _
    refine ⟨r, M_p / c_p, hr_pos, div_nonneg hMp_nn hcp_pos.le, hr_sub, fun y hy v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      have h0g : g.kahlerForm.inChart c hc y ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
        (g.kahlerForm.inChart c hc y).map_coord_zero
          (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
      have h0E : E.curvatureForm.inChart c hc y
          ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
        (E.curvatureForm.inChart c hc y).map_coord_zero
          (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
      rw [h0g, h0E]; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
      have hu_mem : u ∈ S₁ := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hv_eq : v = ‖v‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
      have hω_min : c_p ≤ (g.kahlerForm.inChart c hc y ![u, Complex.I • u]).re :=
        hq_min (Set.mk_mem_prod hy hu_mem)
      have hΘ_bd : |(E.curvatureForm.inChart c hc y ![u, Complex.I • u]).re| ≤ M_p :=
        (hM_raw (y, u) (Set.mk_mem_prod hy hu_mem)).trans (le_max_left _ _)
      have hΘ_ge : -M_p ≤ (E.curvatureForm.inChart c hc y ![u, Complex.I • u]).re :=
        (abs_le.mp hΘ_bd).1
      have hsg : (g.kahlerForm.inChart c hc y ![v, Complex.I • v]).re =
          ‖v‖ ^ 2 * (g.kahlerForm.inChart c hc y ![u, Complex.I • u]).re := by
        conv_lhs => rw [hv_eq]
        rw [altTwoForm_diag_scale, Complex.re_ofReal_mul]
      have hsE : (E.curvatureForm.inChart c hc y ![v, Complex.I • v]).re =
          ‖v‖ ^ 2 * (E.curvatureForm.inChart c hc y ![u, Complex.I • u]).re := by
        conv_lhs => rw [hv_eq]
        rw [altTwoForm_diag_scale, Complex.re_ofReal_mul]
      rw [hsg, hsE]
      have h1 : -(M_p / c_p) * (g.kahlerForm.inChart c hc y ![u, Complex.I • u]).re ≤ -M_p := by
        have hmul : (M_p / c_p) * c_p ≤
            (M_p / c_p) * (g.kahlerForm.inChart c hc y ![u, Complex.I • u]).re :=
          mul_le_mul_of_nonneg_left hω_min (div_nonneg hMp_nn hcp_pos.le)
        rw [div_mul_cancel₀ _ hcp_pos.ne'] at hmul
        linarith
      nlinarith [sq_nonneg ‖v‖]
  choose rOf BOf hrOf hBOf hrSub hBnd using hloc
  let U_p : M → Set M := fun p ↦ (chartAt (Fin d → ℂ) p).symm ''
    Metric.ball (chartAt (Fin d → ℂ) p p) (rOf p)
  have hUp_open : ∀ p : M, IsOpen (U_p p) := fun p ↦ by
    let c := chartAt (Fin d → ℂ) p
    have hsub : Metric.ball (c p) (rOf p) ⊆ c.target :=
      Metric.ball_subset_closedBall.trans (hrSub p)
    have hEq : U_p p = c.source ∩ c ⁻¹' Metric.ball (c p) (rOf p) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨c.map_target (hsub hy), ?_⟩
        change c (c.symm y) ∈ Metric.ball (c p) (rOf p)
        rw [c.right_inv (hsub hy)]; exact hy
      · rintro ⟨hx, hcx⟩
        exact ⟨c x, hcx, c.left_inv hx⟩
    rw [hEq]
    exact c.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U_p hUp_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, chartAt (Fin d → ℂ) x x, Metric.mem_ball_self (hrOf x),
      (chartAt (Fin d → ℂ) x).left_inv (mem_chart_source _ x)⟩
  let C_E : ℝ := ∑ p ∈ S, BOf p
  have hCE_nn : 0 ≤ C_E := Finset.sum_nonneg fun p _ ↦ hBOf p
  refine ⟨C_E, hCE_nn, fun e he w hw v ↦ ?_⟩
  obtain ⟨p, hpS, hxp⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (e.symm w)))
  obtain ⟨y, hy_ball, hy_eq⟩ := hxp
  let c := chartAt (Fin d → ℂ) p
  have hc : c ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ p
  have hy_cl : y ∈ Metric.closedBall (c p) (rOf p) := Metric.ball_subset_closedBall hy_ball
  have hy_tgt : y ∈ c.target := hrSub p hy_cl
  have hmem_c : e.symm w ∈ c.source := by rw [← hy_eq]; exact c.map_target hy_tgt
  have htr_mem : w ∈ (e.symm.trans c).source := ⟨hw, hmem_c⟩
  let τ := e.symm.trans c
  have hτ_eq : τ w = y := by
    change c (e.symm w) = y
    rw [← hy_eq, c.right_inv hy_tgt]
  have htr_diffC : DifferentiableAt ℂ τ w :=
    ((holChartTransition_contDiffOn he hc).contDiffAt
      (τ.open_source.mem_nhds htr_mem)).differentiableAt (by simp)
  have hfI : fderiv ℝ τ w (Complex.I • v) = Complex.I • fderiv ℝ τ w v := by
    rw [(htr_diffC.hasFDerivAt.restrictScalars ℝ).fderiv]
    change (fderiv ℂ τ w) (Complex.I • v) = Complex.I • (fderiv ℂ τ w) v
    exact map_smul (fderiv ℂ τ w) Complex.I v
  have hvec : (fderiv ℝ τ w) ∘ ![v, Complex.I • v] =
      ![fderiv ℝ τ w v, Complex.I • fderiv ℝ τ w v] := by
    funext i; fin_cases i; exacts [rfl, hfI]
  have hΘ_pb := congrArg (fun α ↦ α ![v, Complex.I • v])
    (E.curvatureForm.pullback_compat e he c hc w htr_mem)
  have hω_pb := congrArg (fun α ↦ α ![v, Complex.I • v])
    (g.kahlerForm.pullback_compat e he c hc w htr_mem)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hΘ_pb hω_pb
  change (E.curvatureForm.inChart c hc (τ w)) ((fderiv ℝ τ w) ∘ ![v, Complex.I • v]) = _ at hΘ_pb
  change (g.kahlerForm.inChart c hc (τ w)) ((fderiv ℝ τ w) ∘ ![v, Complex.I • v]) = _ at hω_pb
  rw [hvec, hτ_eq] at hΘ_pb hω_pb
  rw [← hΘ_pb, ← hω_pb]
  have hBp_le : BOf p ≤ C_E := Finset.single_le_sum (fun q _ ↦ hBOf q) hpS
  have hω_nn : 0 ≤ (g.kahlerForm.inChart c hc y
      ![fderiv ℝ τ w v, Complex.I • fderiv ℝ τ w v]).re := by
    by_cases hv' : fderiv ℝ τ w v = 0
    · rw [hv']
      have h0 : g.kahlerForm.inChart c hc y
          ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
        (g.kahlerForm.inChart c hc y).map_coord_zero
          (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
      rw [h0]; simp
    · exact (g.pos c hc hy_tgt _ hv').le
  have h1 := hBnd p y hy_cl (fderiv ℝ τ w v)
  nlinarith

/-- Pure real arithmetic lemma for the single fixed `ε₀`-choice in the Hörmander estimate. -/
private lemma hormander_eps_lt_quarter {d : ℕ} {c_κ M₀ ε₀ x : ℝ}
    (hcκ : 0 < c_κ) (hM₀ : 0 ≤ M₀) (hε₀ : 0 < ε₀)
    (hε_C1 : ε₀ ≤ 1 / (4 * (((d : ℝ) + 1) ^ (d + 1) * (M₀ / 2) / (c_κ * Real.pi ^ d) + 1)))
    (hint : (c_κ * (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ))) *
        ((Real.pi * ε₀) ^ d * x) ≤ M₀ / 2) :
    x < 1 / 4 := by
  let W : ℝ := c_κ * (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ))
  let C₁ : ℝ := ((d : ℝ) + 1) ^ (d + 1) * (M₀ / 2) / (c_κ * Real.pi ^ d)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW_pos : 0 < W := mul_pos hcκ (zpow_pos (by positivity) _)
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hcoef_pos : 0 < W * (Real.pi * ε₀) ^ d := mul_pos hW_pos (pow_pos (mul_pos hpi hε₀) d)
  have hcoef_eq : W * (Real.pi * ε₀) ^ d =
      c_κ * Real.pi ^ d / (((d : ℝ) + 1) ^ (d + 1) * ε₀) := by
    dsimp only [W]
    rw [zpow_neg, zpow_natCast, mul_pow, mul_pow, pow_succ ε₀ d]
    have hd1 : ((d : ℝ) + 1) ^ (d + 1) ≠ 0 := by positivity
    have hεd : ε₀ ^ d ≠ 0 := pow_ne_zero d hε₀.ne'
    field_simp [hd1, hεd, hε₀.ne']
  have hle_C1 : x ≤ C₁ * ε₀ := by
    have h1 : x ≤ (M₀ / 2) / (W * (Real.pi * ε₀) ^ d) :=
      (le_div_iff₀' hcoef_pos).mpr (by linarith)
    have h2 : (M₀ / 2) / (W * (Real.pi * ε₀) ^ d) = C₁ * ε₀ := by
      rw [hcoef_eq]; dsimp only [C₁]
      have hpi_ne : Real.pi ^ d ≠ 0 := pow_ne_zero d hpi.ne'
      have hd1_ne : ((d : ℝ) + 1) ^ (d + 1) ≠ 0 := by positivity
      field_simp [hcκ.ne', hpi_ne, hd1_ne, hε₀.ne']
    rwa [h2] at h1
  have hlt_q : C₁ * ε₀ < 1 / 4 := by
    have h1 : C₁ * ε₀ ≤ C₁ * (1 / (4 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hε_C1 hC1_nn
    have h2 : C₁ * (1 / (4 * (C₁ + 1))) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  linarith

/-- **Hörmander–Kodaira Global Holomorphic Section Theorem on Compact Kähler Manifolds**
(`exists_nonzero_holomorphic_section_twist_of_kahler`):
Given ANY compact Hausdorff Kähler manifold `(M, g)` of complex dimension `d : ℕ`, ANY positive
Hermitian holomorphic line bundle `H` with `Θ(H) = ω_g`, ANY Hermitian holomorphic line bundle `L`,
and ANY basepoint `p₀ : M`, there exists `k : ℕ` and a global holomorphic section
`s ∈ H⁰(M, L ⊗ H^{⊗ k})` that does **NOT** vanish at `p₀` (`s.nonvanishingAt p₀`)!

Proved via the **single fixed smooth `ε₀`-weighted Hörmander `L²` method** (zero singular weights,
zero `ε → 0` weak limits, zero custom axioms). -/
theorem exists_nonzero_holomorphic_section_twist_of_kahler [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric d M) (H : HermHolLineBundle d M)
    (hH : H.curvatureForm = SmoothDifferentialForm.toCInf 2 g.kahlerForm)
    (L : HermHolLineBundle d M) (p₀ : M) :
    ∃ (k : ℕ) (s : HolomorphicLineBundleSection (L.tensor (H.pow k))),
      s.nonvanishingAt p₀ := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · -- Dimension `d = 0`: every `0`-dimensional manifold is discrete; take `k = 0` directly!
    let E := L.tensor (H.pow 0)
    obtain ⟨i₀, hi₀⟩ := E.covers p₀
    let s : HolomorphicLineBundleSection E :=
      { localVal := fun j x ↦ if x = p₀ ∧ x ∈ E.cover j then E.trans j i₀ p₀ else 0
        hol := fun j e _ ↦ by
          have hconst : (fun x ↦ if x = p₀ ∧ x ∈ E.cover j then E.trans j i₀ p₀ else 0) ∘ e.symm =
              fun _ ↦ if e.symm Fin.elim0 = p₀ ∧ e.symm Fin.elim0 ∈ E.cover j then
                E.trans j i₀ p₀ else 0 := by
            funext w; change (if e.symm w = p₀ ∧ e.symm w ∈ E.cover j then _ else 0) = _
            rw [Subsingleton.elim w Fin.elim0]
          rw [hconst]
          exact contDiffOn_const
        compat := fun i j {x} hi hj ↦ by
          by_cases hxp : x = p₀
          · subst hxp
            simp only [hi, hj, and_self, ↓reduceIte]
            exact (E.trans_cocycle i j i₀ hi hj hi₀).symm
          · simp [hxp] }
    refine ⟨0, s, i₀, hi₀, ?_⟩
    change (if p₀ = p₀ ∧ p₀ ∈ E.cover i₀ then E.trans i₀ i₀ p₀ else 0) ≠ 0
    simp [hi₀, E.trans_self i₀ hi₀]
  · -- Dimension `d ≥ 1`: single fixed smooth `ε₀`-weighted Hörmander construction!
    have hd : 1 ≤ d := hd_pos
    obtain ⟨cov⟩ := exists_finiteHolomorphicChartCover d M
    obtain ⟨a₀, ha₀⟩ := cov.covers p₀
    let e₀ := cov.chart a₀
    have he₀ : e₀ ∈ atlas (Fin d → ℂ) M := cov.chart_mem a₀
    let z₀ : Fin d → ℂ := e₀ p₀
    have hz₀_t : z₀ ∈ e₀.target := e₀.map_source ha₀
    have he₀_symm_z₀ : e₀.symm z₀ = p₀ := e₀.left_inv ha₀
    obtain ⟨iL, hiL⟩ := L.covers p₀
    obtain ⟨iH, hiH⟩ := H.covers p₀
    let U₀ : Set (Fin d → ℂ) :=
      e₀.target ∩ e₀.symm ⁻¹' ((L.cover iL : Set M) ∩ (H.cover iH : Set M))
    have hU₀_open : IsOpen U₀ :=
      e₀.isOpen_inter_preimage_symm ((L.cover iL).isOpen.inter (H.cover iH).isOpen)
    have hz₀_U₀ : z₀ ∈ U₀ := ⟨hz₀_t, by
      change e₀.symm z₀ ∈ (L.cover iL : Set M) ∩ (H.cover iH : Set M)
      rw [he₀_symm_z₀]; exact ⟨hiL, hiH⟩⟩
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hU₀_open z₀ hz₀_U₀
    let r₀ : ℝ := ρ₀ / 2
    have hr₀_pos : 0 < r₀ := half_pos hρ₀_pos
    have hr₀_sub : Metric.closedBall z₀ r₀ ⊆ U₀ :=
      (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith)).trans hρ₀_sub
    have hr₀_tgt : Metric.closedBall z₀ r₀ ⊆ e₀.target := fun w hw ↦ (hr₀_sub hw).1
    let χ : ContDiffBump z₀ := ⟨r₀ / 2, r₀, by linarith, by linarith⟩
    let η : ContDiffBump z₀ := ⟨r₀ / 4, r₀ / 2, by linarith, by linarith⟩
    have hη_rIn : η.rIn = r₀ / 4 := rfl
    have hη_rOut : η.rOut = r₀ / 2 := rfl
    have hχ_rIn : χ.rIn = r₀ / 2 := rfl
    have hχ_rOut : χ.rOut = r₀ := rfl
    -- Step 1: Fix ONE twist exponent `k : ℕ` (independent of `ε ∈ (0, 1]`):
    obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := exists_uniform_ddbar_localizedLogWeight_ge hd g he₀ χ hr₀_tgt
    obtain ⟨C_L, hCL_nn, hCL_bd⟩ := exists_curvature_lower_bound hd g L
    let Kinv := anticanonicalOfCover g cov
    obtain ⟨C_K, hCK_nn, hCK_bd⟩ := exists_curvature_lower_bound hd g Kinv
    let k : ℕ := Nat.ceil (C_L + C_K + C₀ + 1)
    have hk_ge : C_L + C_K + C₀ + 1 ≤ (k : ℝ) := Nat.le_ceil _
    let L_k : HermHolLineBundle d M := L.tensor (H.pow k)
    let E_k : HermHolLineBundle d M := L_k.tensor Kinv
    let iLH : Fin L_k.numOpens := finProdFinEquiv (iL, iH)
    let p_00 : Fin E_k.numOpens := finProdFinEquiv (iLH, a₀)
    have hp00_mem : ∀ w ∈ Metric.closedBall z₀ r₀, e₀.symm w ∈ E_k.cover p_00 := fun w hw ↦ by
      have hU := hr₀_sub hw
      change (e₀.symm w ∈ L.cover (finProdFinEquiv.symm (finProdFinEquiv.symm p_00).1).1 ∧
          e₀.symm w ∈ (H.pow k).cover (finProdFinEquiv.symm (finProdFinEquiv.symm p_00).1).2) ∧
        e₀.symm w ∈ (cov.chart (finProdFinEquiv.symm p_00).2).source
      simp only [p_00, iLH, Equiv.symm_apply_apply]
      exact ⟨⟨hU.2.1, hU.2.2⟩, e₀.map_target hU.1⟩
    have hp0_iLH : p₀ ∈ L_k.cover iLH := by
      change p₀ ∈ L.cover (finProdFinEquiv.symm iLH).1 ∧
        p₀ ∈ (H.pow k).cover (finProdFinEquiv.symm iLH).2
      simp only [iLH, Equiv.symm_apply_apply]; exact ⟨hiL, hiH⟩
    -- Curvature positivity for EVERY `ε ∈ (0, 1]`: `Θ(E_k.addWeight ψ_ε) ≥ 1 · ω_g`!
    have hcurv_pos : ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
          (w : Fin d → ℂ), w ∈ e.target → ∀ v : Fin d → ℂ,
          (1 : ℝ) * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re ≤
            ((E_k.addWeight (localizedLogWeight e₀ z₀ χ ε)
              (localizedLogWeight_smooth he₀ χ hr₀_tgt hε)).curvatureForm.inChart
                e he w ![v, Complex.I • v]).re := by
      intro ε hε hε1 e he w hw v
      rw [HermHolLineBundle.curvatureForm_addWeight,
        HermHolLineBundle.curvatureForm_tensor, HermHolLineBundle.curvatureForm_tensor,
        HermHolLineBundle.curvatureForm_pow, hH]
      simp only [CInfDifferentialForm.inChart_add, CInfDifferentialForm.inChart_smul,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        Complex.add_re]
      have hk_re : ((k : ℂ) * (SmoothDifferentialForm.toCInf 2 g.kahlerForm).inChart e he w
          ![v, Complex.I • v]).re =
          (k : ℝ) * (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re := by
        change (((k : ℝ) : ℂ) * g.kahlerForm.inChart e he w ![v, Complex.I • v]).re = _
        exact Complex.re_ofReal_mul (k : ℝ) _
      rw [hk_re]
      have h1 := hCL_bd e he w hw v
      have h2 := hCK_bd e he w hw v
      have h3 := hC₀_bd ε hε hε1 e he w hw v
      have hω_nn : 0 ≤ (g.kahlerForm.inChart e he w ![v, Complex.I • v]).re := by
        by_cases hv : v = 0
        · subst hv
          have h0 : g.kahlerForm.inChart e he w
              ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)] = 0 :=
            (g.kahlerForm.inChart e he w).map_coord_zero
              (m := ![(0 : Fin d → ℂ), Complex.I • (0 : Fin d → ℂ)]) (i := 0) rfl
          rw [h0]; simp
        · exact (g.pos e he hw v hv).le
      nlinarith
    -- Step 2: Construct the fixed bump `(d, 0)`-form `σ₀` (independent of `ε`) and `f₀ = ∂̄ σ₀`:
    let φ_η : EucSpace (2 * d) → AltFiber d d :=
      fun x ↦ (η (eucRealCoordEquiv d x) : ℂ) • altCoordEquiv d d (stdTopHolForm d)
    have hφ_cd : ContDiff ℝ ∞ φ_η := by
      have hη_cd : ContDiff ℝ ∞ (η : (Fin d → ℂ) → ℝ) := η.contDiff
      exact (Complex.ofRealCLM.contDiff.comp (hη_cd.comp (eucRealCoordEquiv d).contDiff)).smul
        contDiff_const
    have hφ_tsupp : tsupport φ_η ⊆ (eucRealCoordEquiv d) ⁻¹' Metric.closedBall z₀ (r₀ / 2) := by
      have hcl : IsClosed ((eucRealCoordEquiv d) ⁻¹' Metric.closedBall z₀ (r₀ / 2)) :=
        Metric.isClosed_closedBall.preimage (eucRealCoordEquiv d).continuous
      refine closure_minimal (fun x hx ↦ ?_) hcl
      change eucRealCoordEquiv d x ∈ Metric.closedBall z₀ (r₀ / 2)
      by_contra hnot
      rw [Metric.mem_closedBall, not_le] at hnot
      have h0 : η (eucRealCoordEquiv d x) = 0 := η.zero_of_le_dist hnot.le
      exact hx (by simp [φ_η, h0])
    have hφ_supp : HasCompactSupport φ_η := by
      have hcpt : IsCompact ((eucRealCoordEquiv d) ⁻¹' Metric.closedBall z₀ (r₀ / 2)) := by
        rw [← (eucRealCoordEquiv d).image_symm_eq_preimage]
        exact (isCompact_closedBall z₀ (r₀ / 2)).image (eucRealCoordEquiv d).symm.continuous
      exact hcpt.of_isClosed_subset (isClosed_tsupport φ_η) hφ_tsupp
    have hhalf_sub : Metric.closedBall z₀ (r₀ / 2) ⊆ Metric.closedBall z₀ r₀ :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hφ_sub : tsupport φ_η ⊆ (eucRealCoordEquiv d) ⁻¹' e₀.target :=
      hφ_tsupp.trans (Set.preimage_mono (hhalf_sub.trans hr₀_tgt))
    have hφ_cov : e₀.symm '' (eucRealCoordEquiv d '' tsupport φ_η) ⊆ (E_k.cover p_00 : Set M) := by
      rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact hp00_mem _ (hhalf_sub (hφ_tsupp hx))
    let σ₀ : LineBundleCInfForm E_k d :=
      lbFormOfChartCompactSupport E_k p_00 e₀ he₀ d φ_η hφ_cd hφ_supp hφ_sub hφ_cov
    have hσ₀_self : ∀ w ∈ Metric.closedBall z₀ r₀,
        σ₀.inChart p_00 e₀ he₀ w = (η w : ℂ) • stdTopHolForm d := fun w hw ↦ by
      let x := (eucRealCoordEquiv d).symm w
      have hx_eq : eucRealCoordEquiv d x = w := (eucRealCoordEquiv d).apply_symm_apply w
      have h1 := lbFormOfChartCompactSupport_inChart_self E_k p_00 e₀ he₀ d φ_η hφ_cd hφ_supp
        hφ_sub hφ_cov (x := x) (by rw [hx_eq]; exact hr₀_tgt hw)
        (by rw [hx_eq]; exact hp00_mem w hw)
      have h2 := congrArg (altCoordEquiv d d).symm h1
      rw [ContinuousLinearEquiv.symm_apply_apply, hx_eq] at h2
      dsimp only [φ_η] at h2
      rw [hx_eq, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h2
      exact h2
    have hσ₀_bideg : σ₀ ∈ LineBundleBidegreeForms E_k d d := by
      rw [mem_lbBidegreeForms_iff]
      apply LineBundleCInfForm.ext_on_mem; intro j e' he' w hw hj
      rw [lbBidegreeProj_inChart]
      by_cases hmem : e'.symm w ∈ e₀.symm '' (eucRealCoordEquiv d '' tsupport φ_η)
      · rcases hmem with ⟨y, ⟨x, hx, rfl⟩, hy_eq⟩
        have hy_cl : eucRealCoordEquiv d x ∈ Metric.closedBall z₀ r₀ := hhalf_sub (hφ_tsupp hx)
        have hy_tgt : eucRealCoordEquiv d x ∈ e₀.target := hr₀_tgt hy_cl
        have hmem_e0 : e'.symm w ∈ e₀.source := by
          rw [← hy_eq]; exact e₀.map_target hy_tgt
        have hmem_p00 : e'.symm w ∈ E_k.cover p_00 := by
          rw [← hy_eq]; exact hp00_mem _ hy_cl
        have htr_mem : w ∈ (e'.symm.trans e₀).source := ⟨hw, hmem_e0⟩
        have htr_eq : (e'.symm.trans e₀) w = eucRealCoordEquiv d x := by
          change e₀ (e'.symm w) = _; rw [← hy_eq, e₀.right_inv hy_tgt]
        rw [σ₀.bundle_compat j p_00 e' he' w hw hj hmem_p00,
          ← σ₀.pullback_compat p_00 e' he' e₀ he₀ w htr_mem hmem_p00, htr_eq,
          hσ₀_self _ hy_cl]
        rw [pointwiseBidegreeProj_eq_self_iff le_rfl]
        intro z v
        have htr_diffC : DifferentiableAt ℂ (e'.symm.trans e₀) w :=
          ((holChartTransition_contDiffOn he' he₀).contDiffAt
            ((e'.symm.trans e₀).open_source.mem_nhds htr_mem)).differentiableAt (by simp)
        have hf_smul : ∀ u : Fin d → ℂ,
            fderiv ℝ (e'.symm.trans e₀) w (z • u) = z • fderiv ℝ (e'.symm.trans e₀) w u :=
          fun u ↦ by
            rw [(htr_diffC.hasFDerivAt.restrictScalars ℝ).fderiv]
            exact map_smul (fderiv ℂ (e'.symm.trans e₀) w) z u
        have hstd := (pointwiseBidegreeProj_eq_self_iff le_rfl (stdTopHolForm d)).mp
          (stdTopHolForm_bidegree d) z (fderiv ℝ (e'.symm.trans e₀) w ∘ v)
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
        have hcomp : (fderiv ℝ (e'.symm.trans e₀) w) ∘ (fun i ↦ z • v i) =
            fun i ↦ z • (fderiv ℝ (e'.symm.trans e₀) w ∘ v) i := by
          funext i; exact hf_smul (v i)
        rw [hcomp, hstd]; ring
      · rw [lbFormOfChartCompactSupport_vanish_outside E_k p_00 e₀ he₀ d φ_η hφ_cd hφ_supp
          hφ_sub hφ_cov he' hw hmem, map_zero]
    let f₀ : LineBundleCInfForm E_k (d + 1) := lbDbar E_k d σ₀
    have hf₀_bideg : f₀ ∈ LineBundleBidegreeForms E_k (d + 1) d :=
      lbDbar_mem_bidegreeForms le_rfl hσ₀_bideg
    have hf₀_closed : lbDbar E_k (d + 1) f₀ = 0 := lbDbar_sq σ₀
    -- Show `f₀` vanishes outside the compact annulus `r₀ / 4 ≤ ‖w - z₀‖ ≤ r₀ / 2` in chart `e₀`:
    let K_ann : Set M :=
      e₀.symm '' (Metric.closedBall z₀ (r₀ / 2) \ Metric.ball z₀ (r₀ / 4))
    have hf₀_vanish : ∀ (j : Fin E_k.numOpens) (e' : OpenPartialHomeomorph M (Fin d → ℂ))
        (he' : e' ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ),
        w ∈ e'.target → e'.symm w ∈ E_k.cover j → e'.symm w ∉ K_ann →
        f₀.inChart j e' he' w = 0 := by
      intro j e' he' w hw hj hnot_ann
      by_cases hball : e'.symm w ∈ e₀.symm '' Metric.ball z₀ (r₀ / 4)
      · rcases hball with ⟨y, hy_b, hy_eq⟩
        have hy_cl : y ∈ Metric.closedBall z₀ r₀ :=
          (Metric.ball_subset_closedBall.trans hhalf_sub)
            (Metric.ball_subset_ball (by linarith) hy_b)
        have hy_tgt : y ∈ e₀.target := hr₀_tgt hy_cl
        have hmem_e0 : e'.symm w ∈ e₀.source := by rw [← hy_eq]; exact e₀.map_target hy_tgt
        have hmem_p00 : e'.symm w ∈ E_k.cover p_00 := by rw [← hy_eq]; exact hp00_mem y hy_cl
        have htr_mem : w ∈ (e'.symm.trans e₀).source := ⟨hw, hmem_e0⟩
        have htr_eq : (e'.symm.trans e₀) w = y := by
          change e₀ (e'.symm w) = y; rw [← hy_eq, e₀.right_inv hy_tgt]
        rw [f₀.bundle_compat j p_00 e' he' w hw hj hmem_p00,
          ← f₀.pullback_compat p_00 e' he' e₀ he₀ w htr_mem hmem_p00, htr_eq,
          lbDbar_inChart_of_mem σ₀ p_00 he₀ hy_tgt (hp00_mem y hy_cl)]
        have hev : σ₀.inChart p_00 e₀ he₀ =ᶠ[𝓝 y] fun _ ↦ stdTopHolForm d := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy_b] with q hq
          have hq_cl : q ∈ Metric.closedBall z₀ r₀ :=
            (Metric.ball_subset_closedBall.trans hhalf_sub)
              (Metric.ball_subset_ball (by linarith) hq)
          have hη1 : η q = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
          rw [hσ₀_self q hq_cl, hη1, Complex.ofReal_one, one_smul]
        have hdb0 : localDbar (σ₀.inChart p_00 e₀ he₀) y = 0 := by
          rw [localDbar_eq_of_eventuallyEq hev]
          dsimp only [localDbar]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have h0 : extDeriv (fun _ : Fin d → ℂ ↦
              pointwiseBidegreeProj d d p (stdTopHolForm d)) y = 0 := by
            ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
          rw [h0, map_zero]
        rw [hdb0]; ext v; simp
      · -- Outside `e₀.symm '' Metric.closedBall z₀ (r₀ / 2)`: `σ₀` vanishes on a neighborhood!
        have hnot_cl : e'.symm w ∉ e₀.symm '' Metric.closedBall z₀ (r₀ / 2) := by
          rintro ⟨y, hy_c, hy_eq⟩
          by_cases hy_b : y ∈ Metric.ball z₀ (r₀ / 4)
          · exact hball ⟨y, hy_b, hy_eq⟩
          · exact hnot_ann ⟨y, ⟨hy_c, hy_b⟩, hy_eq⟩
        let K_half : Set M := e₀.symm '' Metric.closedBall z₀ (r₀ / 2)
        have hKh_cpt : IsCompact K_half := (isCompact_closedBall z₀ (r₀ / 2)).image_of_continuousOn
          (e₀.continuousOn_invFun.mono (hhalf_sub.trans hr₀_tgt))
        have hU_open : IsOpen (e'.target ∩ e'.symm ⁻¹' K_halfᶜ) :=
          e'.isOpen_inter_preimage_symm hKh_cpt.isClosed.isOpen_compl
        have hev0 : σ₀.inChart j e' he' =ᶠ[𝓝 w] fun _ ↦ 0 := by
          filter_upwards [hU_open.mem_nhds ⟨hw, hnot_cl⟩] with q hq
          refine lbFormOfChartCompactSupport_vanish_outside E_k p_00 e₀ he₀ d φ_η hφ_cd hφ_supp
            hφ_sub hφ_cov he' hq.1 ?_
          rintro ⟨y, ⟨x, hx, rfl⟩, hy_eq⟩
          exact hq.2 ⟨eucRealCoordEquiv d x, hφ_tsupp hx, hy_eq⟩
        rw [lbDbar_inChart_of_mem σ₀ j he' hw hj, localDbar_eq_of_eventuallyEq hev0]
        dsimp only [localDbar]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have h0 : extDeriv (fun _ : Fin d → ℂ ↦
            pointwiseBidegreeProj d d p (0 : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)) w = 0 := by
          ext v; rw [extDeriv_apply (differentiableAt_const _)]; simp
        rw [h0, map_zero]
    -- Step 3: Uniform `L²` bound `‖f_ε‖²_{E_{k,ε}} ≤ M₀` independent of `ε ∈ (0, 1]`:
    let C_ann : ℝ := ((r₀ / 4) ^ 2) ^ (-((d + 1 : ℕ) : ℤ))
    have hCann_pos : 0 < C_ann := zpow_pos (sq_pos_of_pos (by linarith)) _
    let M₀ : ℝ := C_ann * (lbL2Inner g E_k (d + 1) f₀ f₀).re
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg hCann_pos.le (lbL2Inner_self_nonneg g E_k f₀)
    have hf_L2_bd : ∀ (ε : ℝ) (hε : 0 < ε),
        let ψ_ε := localizedLogWeight e₀ z₀ χ ε
        let hψ_ε := localizedLogWeight_smooth he₀ χ hr₀_tgt hε
        let f_ε := LineBundleCInfForm.toAddWeight E_k ψ_ε hψ_ε (d + 1) f₀
        (lbL2Inner g (E_k.addWeight ψ_ε hψ_ε) (d + 1) f_ε f_ε).re ≤ M₀ := by
      intro ε hε ψ_ε hψ_ε f_ε
      have hhk : d + 1 ≤ 2 * d := by omega
      rw [lbL2Inner_of_le g _ hhk]
      dsimp only [M₀]
      rw [lbL2Inner_of_le g _ hhk]
      have hdiff_nn : 0 ≤ (manifoldIntegral d M
          ((C_ann : ℂ) • lbInnerTopForm g E_k hhk f₀ f₀ -
            lbInnerTopForm g (E_k.addWeight ψ_ε hψ_ε) hhk f_ε f_ε)).re := by
        refine manifoldIntegral_re_nonneg_of_nonneg _ fun e' he' w hw ↦ ?_
        obtain ⟨j, hj⟩ := E_k.covers (e'.symm w)
        have hre_E : ∀ (E' : HermHolLineBundle d M) (α : LineBundleCInfForm E' (d + 1))
            (i' : Fin E'.numOpens), e'.symm w ∈ E'.cover i' →
            ((lbInnerTopForm g E' hhk α α).inChart e' he' w (stdRealBasis d)).re =
              Real.exp (-E'.weight i' (e'.symm w)) *
                (altInner (g.kahlerForm.inChart e' he' w) (d + 1) (α.inChart i' e' he' w)
                  (conjAltForm (α.inChart i' e' he' w))).re *
                volVal (g.kahlerForm.inChart e' he' w) := fun E' α i' hi' ↦ by
          rw [lbInnerTopForm_inChart_of_mem g E' hhk α α i' he' hw hi',
            altWedge_hodgeStar hhk _ (g.real e' he' w) (g.oneOne e' he' w) (g.pos e' he' hw),
            ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re,
            (altInner_self_nonneg_and_pos _ (g.real e' he' w) (g.oneOne e' he' w)
              (g.pos e' he' hw) _).1, zero_mul, sub_zero, mul_assoc]
          rfl
        change 0 ≤ ((C_ann : ℂ) *
            (lbInnerTopForm g E_k hhk f₀ f₀).inChart e' he' w (stdRealBasis d) -
          (lbInnerTopForm g (E_k.addWeight ψ_ε hψ_ε) hhk f_ε f_ε).inChart e' he' w
            (stdRealBasis d)).re
        rw [Complex.sub_re, Complex.re_ofReal_mul, hre_E E_k f₀ j hj,
          hre_E (E_k.addWeight ψ_ε hψ_ε) f_ε j hj]
        change 0 ≤ C_ann * (Real.exp (-E_k.weight j (e'.symm w)) *
              (altInner (g.kahlerForm.inChart e' he' w) (d + 1) (f₀.inChart j e' he' w)
                (conjAltForm (f₀.inChart j e' he' w))).re *
              volVal (g.kahlerForm.inChart e' he' w)) -
            Real.exp (-(E_k.weight j (e'.symm w) + ψ_ε (e'.symm w))) *
              (altInner (g.kahlerForm.inChart e' he' w) (d + 1) (f₀.inChart j e' he' w)
                (conjAltForm (f₀.inChart j e' he' w))).re *
              volVal (g.kahlerForm.inChart e' he' w)
        by_cases hann : e'.symm w ∈ K_ann
        · rcases hann with ⟨y, ⟨hy_cl, hy_nb⟩, hy_eq⟩
          have hy_tgt : y ∈ e₀.target := hr₀_tgt (hhalf_sub hy_cl)
          have hmem_e0 : e'.symm w ∈ e₀.source := by rw [← hy_eq]; exact e₀.map_target hy_tgt
          have he0_val : e₀ (e'.symm w) = y := by rw [← hy_eq, e₀.right_inv hy_tgt]
          have hχ1 : χ y = 1 := χ.one_of_mem_closedBall hy_cl
          have hψ_val : ψ_ε (e'.symm w) = ((d : ℝ) + 1) * logNormSqAddEps z₀ ε y := by
            simp only [ψ_ε, localizedLogWeight, hmem_e0, ↓reduceIte, he0_val, hχ1, mul_one]
          have hS_ge : (r₀ / 4) ^ 2 ≤ ∑ m : Fin d, Complex.normSq (y m - z₀ m) + ε := by
            have hy_ge : r₀ / 4 ≤ ‖y - z₀‖ := by
              rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_nb; exact hy_nb
            have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
              ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne_fin (fun m : Fin d ↦ ‖y m - z₀ m‖₊)
            have hnorm_eq : ‖y - z₀‖ = ‖y j₀ - z₀ j₀‖ := by
              rw [Pi.norm_def]
              have : (Finset.univ : Finset (Fin d)).sup (fun m ↦ ‖(y - z₀) m‖₊) =
                  (Finset.univ : Finset (Fin d)).sup' hne_fin (fun m ↦ ‖y m - z₀ m‖₊) := by
                rw [Finset.sup'_eq_sup]; rfl
              rw [this, hj₀]; rfl
            have hsq : (r₀ / 4) ^ 2 ≤ Complex.normSq (y j₀ - z₀ j₀) := by
              rw [Complex.normSq_eq_norm_sq, ← hnorm_eq]
              exact pow_le_pow_left₀ (by linarith) hy_ge 2
            have hsum_ge : Complex.normSq (y j₀ - z₀ j₀) ≤
                ∑ m : Fin d, Complex.normSq (y m - z₀ m) :=
              Finset.single_le_sum (f := fun m : Fin d ↦ Complex.normSq (y m - z₀ m))
                (fun m _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j₀)
            linarith
          have hexp_le : Real.exp (-ψ_ε (e'.symm w)) ≤ C_ann := by
            rw [hψ_val]
            have hS_pos : 0 < ∑ m : Fin d, Complex.normSq (y m - z₀ m) + ε :=
              sum_normSq_sub_add_pos z₀ hε y
            have h1 : Real.exp (-(((d : ℝ) + 1) * logNormSqAddEps z₀ ε y)) =
                ((∑ m : Fin d, Complex.normSq (y m - z₀ m) + ε) ^ (d + 1))⁻¹ := by
              rw [logNormSqAddEps, show -(((d : ℝ) + 1) * Real.log _) =
                  -((d + 1 : ℕ) * Real.log _) by push_cast; ring,
                Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hS_pos]
            have h2 : C_ann = (((r₀ / 4) ^ 2) ^ (d + 1))⁻¹ := by
              dsimp only [C_ann]; rw [zpow_neg, zpow_natCast]
            rw [h1, h2]
            exact inv_anti₀ (pow_pos (sq_pos_of_pos (by linarith)) _)
              (pow_le_pow_left₀ (sq_nonneg _) hS_ge (d + 1))
          have hfac : Real.exp (-(E_k.weight j (e'.symm w) + ψ_ε (e'.symm w))) =
              Real.exp (-E_k.weight j (e'.symm w)) * Real.exp (-ψ_ε (e'.symm w)) := by
            rw [neg_add, Real.exp_add]
          rw [hfac]
          have hA_nn : 0 ≤ Real.exp (-E_k.weight j (e'.symm w)) *
              (altInner (g.kahlerForm.inChart e' he' w) (d + 1) (f₀.inChart j e' he' w)
                (conjAltForm (f₀.inChart j e' he' w))).re *
              volVal (g.kahlerForm.inChart e' he' w) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (altInner_self_nonneg_and_pos _ (g.real e' he' w) (g.oneOne e' he' w)
                (g.pos e' he' hw) _).2.1)
              (kahlerTwoForm_volume_pos _ (g.real e' he' w) (g.oneOne e' he' w)
                (g.pos e' he' hw)).2.le
          nlinarith
        · rw [hf₀_vanish j e' he' w hw hj hann]
          have h0 : altInner (g.kahlerForm.inChart e' he' w) (d + 1) 0 (conjAltForm 0) = 0 := by
            simp [altInner]
          rw [h0, Complex.zero_re]; simp
      rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff_nn
      linarith
    -- Step 4: Positive metric weight lower bound `c_κ > 0` on `K_in = closedBall z₀ (r₀ / 4)`:
    let K_in : Set (Fin d → ℂ) := Metric.closedBall z₀ (r₀ / 4)
    have hKin_cpt : IsCompact K_in := isCompact_closedBall z₀ (r₀ / 4)
    have hKin_ne : K_in.Nonempty := ⟨z₀, Metric.mem_closedBall_self (by linarith)⟩
    have hKin_sub : K_in ⊆ Metric.closedBall z₀ r₀ :=
      Metric.closedBall_subset_closedBall (by linarith)
    let Ω_σ : CInfDifferentialForm d M (2 * d) :=
      lbInnerTopForm g E_k (by omega : d ≤ 2 * d) σ₀ σ₀
    have hκ_cont : ContinuousOn (fun w : Fin d → ℂ ↦ (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re)
        K_in :=
      Complex.continuous_re.comp_continuousOn
        ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            (stdRealBasis d)).continuous.comp_continuousOn
          ((Ω_σ.contDiffOn e₀ he₀).continuousOn.mono (hKin_sub.trans hr₀_tgt)))
    obtain ⟨w_min, hw_min_mem, hw_min⟩ := hKin_cpt.exists_isMinOn hKin_ne hκ_cont
    let c_κ : ℝ := (Ω_σ.inChart e₀ he₀ w_min (stdRealBasis d)).re
    have hcκ_pos : 0 < c_κ := by
      have hw_cl : w_min ∈ Metric.closedBall z₀ r₀ := hKin_sub hw_min_mem
      have hw_t : w_min ∈ e₀.target := hr₀_tgt hw_cl
      have hw_p : e₀.symm w_min ∈ E_k.cover p_00 := hp00_mem w_min hw_cl
      have hη1 : η w_min = 1 := η.one_of_mem_closedBall hw_min_mem
      have hσ_eq : σ₀.inChart p_00 e₀ he₀ w_min = stdTopHolForm d := by
        rw [hσ₀_self w_min hw_cl, hη1, Complex.ofReal_one, one_smul]
      dsimp only [c_κ, Ω_σ]
      rw [lbInnerTopForm_inChart_of_mem g E_k (by omega : d ≤ 2 * d) σ₀ σ₀ p_00 he₀ hw_t hw_p,
        hσ_eq, altWedge_hodgeStar (by omega : d ≤ 2 * d) _ (g.real e₀ he₀ w_min)
          (g.oneOne e₀ he₀ w_min) (g.pos e₀ he₀ hw_t),
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re,
        (altInner_self_nonneg_and_pos _ (g.real e₀ he₀ w_min) (g.oneOne e₀ he₀ w_min)
          (g.pos e₀ he₀ hw_t) _).1, zero_mul, sub_zero]
      exact mul_pos (Real.exp_pos _) (mul_pos
        ((altInner_self_nonneg_and_pos _ (g.real e₀ he₀ w_min) (g.oneOne e₀ he₀ w_min)
          (g.pos e₀ he₀ hw_t) _).2.2 (stdTopHolForm_ne_zero d))
        (kahlerTwoForm_volume_pos _ (g.real e₀ he₀ w_min) (g.oneOne e₀ he₀ w_min)
          (g.pos e₀ he₀ hw_t)).2)
    -- Step 5: Pick ONE explicit `ε₀ > 0` and solve `∂̄_{E_{k,ε₀}} u = f_{ε₀}` via Hörmander `L²`:
    let C₁ : ℝ := ((d : ℝ) + 1) ^ (d + 1) * (M₀ / 2) / (c_κ * Real.pi ^ d)
    have hC₁_nn : 0 ≤ C₁ := by positivity
    let ε₀ : ℝ := min 1 (min ((r₀ / 4) ^ 2 / 4) (1 / (4 * (C₁ + 1))))
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    have hε₀_r : ε₀ ≤ (r₀ / 4) ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hε₀_C1 : ε₀ ≤ 1 / (4 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    let ψ₀ := localizedLogWeight e₀ z₀ χ ε₀
    let hψ₀ := localizedLogWeight_smooth he₀ χ hr₀_tgt hε₀_pos
    let E_ε := E_k.addWeight ψ₀ hψ₀
    let f_ε := LineBundleCInfForm.toAddWeight E_k ψ₀ hψ₀ (d + 1) f₀
    have hf_ε_bideg : f_ε ∈ LineBundleBidegreeForms E_ε (d + 1) d := by
      rw [mem_lbBidegreeForms_iff]
      apply LineBundleCInfForm.ext_on_mem; intro j e' he' w hw hj
      rw [lbBidegreeProj_inChart]
      exact congrArg (fun γ ↦ γ.inChart j e' he' w) (mem_lbBidegreeForms_iff.mp hf₀_bideg)
    have hf_ε_closed : lbDbar E_ε (d + 1) f_ε = 0 := by
      rw [lbDbar_toAddWeight, hf₀_closed, map_zero]
    obtain ⟨u, hu_bideg, hu_dbar, hu_L2⟩ := exists_smooth_dbar_sol_of_pos_curv hd g E_ε zero_lt_one
      (hcurv_pos ε₀ hε₀_pos hε₀_le1) hf_ε_bideg hf_ε_closed
    have hu_le_halfM : (lbL2Inner g E_ε d u u).re ≤ M₀ / 2 := by
      have h1 := hf_L2_bd ε₀ hε₀_pos
      linarith
    -- Step 6: Extract `s : HolomorphicLineBundleSection L_k` from `τ := σ₀ - u`:
    let τ : LineBundleCInfForm E_k d :=
      σ₀ - (LineBundleCInfForm.toAddWeight E_k ψ₀ hψ₀ d).symm u
    have hτ_bideg : τ ∈ LineBundleBidegreeForms E_k d d := by
      refine Submodule.sub_mem _ hσ₀_bideg ?_
      rw [mem_lbBidegreeForms_iff]
      apply LineBundleCInfForm.ext_on_mem; intro j e' he' w hw hj
      rw [lbBidegreeProj_inChart]
      exact congrArg (fun γ ↦ γ.inChart j e' he' w) (mem_lbBidegreeForms_iff.mp hu_bideg)
    have hτ_dbar_global : lbDbar E_k d τ = 0 := by
      apply (LineBundleCInfForm.toAddWeight E_k ψ₀ hψ₀ (d + 1)).injective
      rw [map_zero, ← lbDbar_toAddWeight, map_sub, LinearEquiv.apply_symm_apply, map_sub,
        lbDbar_toAddWeight, hu_dbar]
      exact sub_self f_ε
    have hτ_dbar : ∀ (p : Fin E_k.numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ),
        w ∈ e.target → e.symm w ∈ E_k.cover p → localDbar (τ.inChart p e he) w = 0 := by
      intro p e he w hw hp
      rw [← lbDbar_inChart_of_mem τ p he hw hp, hτ_dbar_global]; rfl
    let s : HolomorphicLineBundleSection L_k :=
      holomorphicSectionOfAnticanonicalTopForm g cov L_k τ hτ_bideg hτ_dbar
    -- Step 7: Show `‖1 - s.localVal iLH p₀‖² < 1/4` via `iterated_cauchy_meanValue_sq`:
    let r_ε : ℝ := Real.sqrt ε₀
    have hrε_pos : 0 < r_ε := Real.sqrt_pos.mpr hε₀_pos
    have hrε_sq : r_ε ^ 2 = ε₀ := Real.sq_sqrt hε₀_pos.le
    have hrε_lt : r_ε < r₀ / 4 := by
      have h1 : r_ε ≤ (r₀ / 4) / 2 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ (r₀ / 4) / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    let h_u : (Fin d → ℂ) → ℂ := fun w ↦ 1 - s.localVal iLH (e₀.symm w)
    have hP_ball : (Set.univ.pi fun j : Fin d ↦ Metric.ball (z₀ j) r_ε) = Metric.ball z₀ r_ε := by
      ext w
      simp only [Set.mem_univ_pi, Metric.mem_ball, dist_pi_lt_iff hrε_pos]
    have hPc_ball : (Set.univ.pi fun j : Fin d ↦ Metric.closedBall (z₀ j) r_ε) =
        Metric.closedBall z₀ r_ε := by
      ext w
      simp [Metric.mem_closedBall, dist_pi_le_iff hrε_pos.le]
    have hPc_sub_Kin : Metric.closedBall z₀ r_ε ⊆ K_in :=
      Metric.closedBall_subset_closedBall hrε_lt.le
    have hhu_eq : ∀ w ∈ K_in, h_u w = u.inChart p_00 e₀ he₀ w (stdComplexBasis d) := fun w hw ↦ by
      have hw_cl : w ∈ Metric.closedBall z₀ r₀ := hKin_sub hw
      have hw_t : w ∈ e₀.target := hr₀_tgt hw_cl
      have hw_src : e₀.symm w ∈ e₀.source := e₀.map_target hw_t
      have hw_iLH : e₀.symm w ∈ L_k.cover iLH := by
        change e₀.symm w ∈ L.cover (finProdFinEquiv.symm iLH).1 ∧
          e₀.symm w ∈ (H.pow k).cover (finProdFinEquiv.symm iLH).2
        simp only [iLH, Equiv.symm_apply_apply]
        exact (hr₀_sub hw_cl).2
      have hs_eq := holomorphicSectionOfAnticanonicalTopForm_localVal_eq g cov L_k τ hτ_bideg
        hτ_dbar iLH a₀ hw_iLH hw_src
      rw [e₀.right_inv hw_t] at hs_eq
      dsimp only [h_u, s]
      rw [hs_eq]
      change 1 - (σ₀.inChart p_00 e₀ he₀ w (stdComplexBasis d) -
        u.inChart p_00 e₀ he₀ w (stdComplexBasis d)) = _
      have hη1 : η w = 1 := η.one_of_mem_closedBall hw
      rw [hσ₀_self w hw_cl, hη1, Complex.ofReal_one, one_smul, stdTopHolForm_stdComplexBasis]
      ring
    have hhu_hol : ContDiffOn ℂ ∞ h_u K_in := by
      have hsub : K_in ⊆ e₀.target ∩ e₀.symm ⁻¹' (L_k.cover iLH : Set M) := fun w hw ↦ by
        have hw_cl := hKin_sub hw
        refine ⟨hr₀_tgt hw_cl, ?_⟩
        change e₀.symm w ∈ L.cover (finProdFinEquiv.symm iLH).1 ∧
          e₀.symm w ∈ (H.pow k).cover (finProdFinEquiv.symm iLH).2
        simp only [iLH, Equiv.symm_apply_apply]
        exact (hr₀_sub hw_cl).2
      exact contDiffOn_const.sub ((s.hol iLH e₀ he₀).mono hsub)
    have hmv := iterated_cauchy_meanValue_sq d z₀ hrε_pos
      (h := h_u) (hPc_ball ▸ hhu_hol.continuousOn.mono hPc_sub_Kin)
      (hP_ball ▸ (hhu_hol.differentiableOn (by simp)).mono
        (Metric.ball_subset_closedBall.trans hPc_sub_Kin))
    rw [hrε_sq, hP_ball] at hmv
    -- Compare `∫_{B(z₀, r_ε)} ‖h_u w‖²` against `‖u‖²_{E_ε} ≤ M₀ / 2` via cutoff `ρ_η`:
    let ρ_η : M → ℝ := fun x ↦ if x ∈ e₀.source then η (e₀ x) else 0
    have hρη_cd : ∀ e : OpenPartialHomeomorph M (Fin d → ℂ), e ∈ atlas (Fin d → ℂ) M →
        ContDiffOn ℝ ∞ (ρ_η ∘ e.symm) e.target := fun e he ↦ by
      let Kh : Set M := e₀.symm '' Metric.closedBall z₀ (r₀ / 2)
      have hKh_cpt : IsCompact Kh := (isCompact_closedBall z₀ (r₀ / 2)).image_of_continuousOn
        (e₀.continuousOn_invFun.mono (hhalf_sub.trans hr₀_tgt))
      intro w hw
      by_cases hmem : e.symm w ∈ e₀.source
      · have htr_mem : w ∈ (e.symm.trans e₀).source := ⟨hw, hmem⟩
        have htr_cd : ContDiffAt ℝ ∞ (e.symm.trans e₀) w :=
          (((holChartTransition_contDiffOn he he₀).contDiffAt
            ((e.symm.trans e₀).open_source.mem_nhds htr_mem)).restrict_scalars ℝ).of_le (by simp)
        have hη_cd : ContDiff ℝ ∞ (η : (Fin d → ℂ) → ℝ) := η.contDiff
        have hev : (ρ_η ∘ e.symm) =ᶠ[𝓝 w] fun y ↦ η ((e.symm.trans e₀) y) := by
          filter_upwards [(e.symm.trans e₀).open_source.mem_nhds htr_mem] with y hy
          have hy0 : e.symm y ∈ e₀.source := hy.2
          simp only [Function.comp_apply, ρ_η, hy0, ↓reduceIte]; rfl
        exact ((hη_cd.contDiffAt.comp w htr_cd).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hnotK : e.symm w ∉ Kh := by
          rintro ⟨y, hy, hyeq⟩; exact hmem (hyeq ▸ e₀.map_target (hr₀_tgt (hhalf_sub hy)))
        have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' Khᶜ) :=
          e.isOpen_inter_preimage_symm hKh_cpt.isClosed.isOpen_compl
        have hev : (ρ_η ∘ e.symm) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hU_open.mem_nhds ⟨hw, hnotK⟩] with y hy
          simp only [Function.comp_apply, ρ_η]
          split_ifs with hy0
          · have hnotB : e₀ (e.symm y) ∉ Metric.closedBall z₀ (r₀ / 2) := fun hB ↦
              hy.2 ⟨e₀ (e.symm y), hB, e₀.left_inv hy0⟩
            rw [Metric.mem_closedBall, not_le] at hnotB
            exact η.zero_of_le_dist hnotB.le
          · rfl
        exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt
    let Ω_u : CInfDifferentialForm d M (2 * d) :=
      lbInnerTopForm g E_ε (by omega : d ≤ 2 * d) u u
    let Ω_cut : CInfDifferentialForm d M (2 * d) := cinfSmulFun ρ_η hρη_cd Ω_u
    have hΩu_nn : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
        (w : Fin d → ℂ), w ∈ e.target → 0 ≤ (Ω_u.inChart e he w (stdRealBasis d)).re := by
      intro e he w hw
      obtain ⟨j, hj⟩ := E_ε.covers (e.symm w)
      dsimp only [Ω_u]
      rw [lbInnerTopForm_inChart_of_mem g E_ε (by omega : d ≤ 2 * d) u u j he hw hj,
        altWedge_hodgeStar (by omega : d ≤ 2 * d) _ (g.real e he w) (g.oneOne e he w)
          (g.pos e he hw),
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re,
        (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).1,
        zero_mul, sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).2.1
        (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).2.le)
    have hcut_le_u : (manifoldIntegral d M Ω_cut).re ≤ (lbL2Inner g E_ε d u u).re := by
      rw [lbL2Inner_of_le g E_ε (by omega : d ≤ 2 * d)]
      have hdiff_nn : 0 ≤ (manifoldIntegral d M (Ω_u - Ω_cut)).re := by
        refine manifoldIntegral_re_nonneg_of_nonneg _ fun e he w hw ↦ ?_
        have hρ_le1 : ρ_η (e.symm w) ≤ 1 := by
          dsimp only [ρ_η]; split_ifs; exacts [η.le_one, zero_le_one]
        change 0 ≤ (Ω_u.inChart e he w (stdRealBasis d) -
          Ω_cut.inChart e he w (stdRealBasis d)).re
        have hcut_w : Ω_cut.inChart e he w (stdRealBasis d) =
            (ρ_η (e.symm w) : ℂ) * Ω_u.inChart e he w (stdRealBasis d) := by
          dsimp only [Ω_cut, cinfSmulFun]; simp [hw]
        rw [hcut_w, Complex.sub_re, Complex.re_ofReal_mul]
        nlinarith [hΩu_nn e he w hw]
      rw [map_sub, Complex.sub_re] at hdiff_nn
      linarith
    -- Express `manifoldIntegral d M Ω_cut` as an integral in chart `e₀`:
    let K_half : Set M := e₀.symm '' Metric.closedBall z₀ (r₀ / 2)
    have hKh_cpt : IsCompact K_half := (isCompact_closedBall z₀ (r₀ / 2)).image_of_continuousOn
      (e₀.continuousOn_invFun.mono (hhalf_sub.trans hr₀_tgt))
    have hKh_src : K_half ⊆ e₀.source := by
      rintro _ ⟨y, hy, rfl⟩; exact e₀.map_target (hr₀_tgt (hhalf_sub hy))
    have hΩcut_supp : ∀ (e' : OpenPartialHomeomorph M (Fin d → ℂ))
        (he' : e' ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ),
        w ∈ e'.target → e'.symm w ∉ K_half → Ω_cut.inChart e' he' w = 0 := by
      intro e' he' w hw hnotK
      dsimp only [Ω_cut, cinfSmulFun]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hw, ↓reduceIte]
      have hρ0 : ρ_η (e'.symm w) = 0 := by
        dsimp only [ρ_η]; split_ifs with h0
        · have hnotB : e₀ (e'.symm w) ∉ Metric.closedBall z₀ (r₀ / 2) := fun hB ↦
            hnotK ⟨e₀ (e'.symm w), hB, e₀.left_inv h0⟩
          rw [Metric.mem_closedBall, not_le] at hnotB
          exact η.zero_of_le_dist hnotB.le
        · rfl
      rw [hρ0, Complex.ofReal_zero, zero_smul]
    have hcut_chart : (manifoldIntegral d M Ω_cut).re =
        ∫ w in Metric.closedBall z₀ (r₀ / 2), (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re := by
      rw [manifoldIntegral_eq_chartIntegral_of_support_subset he₀ Ω_cut K_half hKh_cpt hKh_src
        hΩcut_supp]
      dsimp only [chartIntegral]
      have hΩ_cont_K : ContinuousOn (fun w : Fin d → ℂ ↦ Ω_cut.inChart e₀ he₀ w (stdRealBasis d))
          (Metric.closedBall z₀ (r₀ / 2)) :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            (stdRealBasis d)).continuous.comp_continuousOn
          ((Ω_cut.contDiffOn e₀ he₀).continuousOn.mono (hhalf_sub.trans hr₀_tgt))
      have hΩ_int_K : IntegrableOn (fun w : Fin d → ℂ ↦ Ω_cut.inChart e₀ he₀ w (stdRealBasis d))
          (Metric.closedBall z₀ (r₀ / 2)) volume :=
        hΩ_cont_K.integrableOn_compact (isCompact_closedBall _ _)
      have hEq_set : (∫ w in e₀.target, Ω_cut.inChart e₀ he₀ w (stdRealBasis d)) =
          ∫ w in Metric.closedBall z₀ (r₀ / 2), Ω_cut.inChart e₀ he₀ w (stdRealBasis d) := by
        symm
        rw [← Set.inter_eq_right.mpr (hhalf_sub.trans hr₀_tgt),
          ← MeasureTheory.setIntegral_indicator measurableSet_closedBall]
        refine MeasureTheory.setIntegral_congr_fun e₀.open_target.measurableSet fun w hw ↦ ?_
        by_cases hcl : w ∈ Metric.closedBall z₀ (r₀ / 2)
        · rw [Set.indicator_of_mem hcl]
        · rw [Set.indicator_of_notMem hcl]
          have hnotK : e₀.symm w ∉ K_half := by
            rintro ⟨y, hy, hyeq⟩
            have hy_eq : y = w := by
              have h1 := congrArg e₀ hyeq
              rwa [e₀.right_inv (hr₀_tgt (hhalf_sub hy)), e₀.right_inv hw] at h1
            exact hcl (hy_eq ▸ hy)
          rw [hΩcut_supp e₀ he₀ w hw hnotK]; rfl
      rw [hEq_set]
      exact (Complex.reCLM.integral_comp_comm hΩ_int_K).symm
    -- Pointwise lower bound on `Metric.ball z₀ r_ε`:
    let W_ε : ℝ := c_κ * (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ))
    have hWε_pos : 0 < W_ε := mul_pos hcκ_pos (zpow_pos (by positivity) _)
    have hpt_lb : ∀ w ∈ Metric.ball z₀ r_ε,
        W_ε * ‖h_u w‖ ^ 2 ≤ (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re := by
      intro w hw_b
      have hw_Kin : w ∈ K_in := hPc_sub_Kin (Metric.ball_subset_closedBall hw_b)
      have hw_cl : w ∈ Metric.closedBall z₀ r₀ := hKin_sub hw_Kin
      have hw_t : w ∈ e₀.target := hr₀_tgt hw_cl
      have hw_src : e₀.symm w ∈ e₀.source := e₀.map_target hw_t
      have hw_p : e₀.symm w ∈ E_k.cover p_00 := hp00_mem w hw_cl
      have hη1 : η w = 1 := η.one_of_mem_closedBall hw_Kin
      have hχ1 : χ w = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
        (by linarith) hw_Kin)
      have hρ1 : ρ_η (e₀.symm w) = 1 := by
        simp only [ρ_η, hw_src, ↓reduceIte, e₀.right_inv hw_t, hη1]
      have hcut_eq : (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re =
          (Ω_u.inChart e₀ he₀ w (stdRealBasis d)).re := by
        dsimp only [Ω_cut, cinfSmulFun]; simp [hw_t, hρ1]
      rw [hcut_eq]
      -- Express `u.inChart p_00 e₀ he₀ w = h_u w • stdTopHolForm d`:
      have hu_pt_bi : pointwiseBidegreeProj d d d (u.inChart p_00 e₀ he₀ w) =
          u.inChart p_00 e₀ he₀ w :=
        congrArg (fun γ ↦ γ.inChart p_00 e₀ he₀ w) (mem_lbBidegreeForms_iff.mp hu_bideg)
      have hu_smul : u.inChart p_00 e₀ he₀ w = h_u w • stdTopHolForm d := by
        rw [hhu_eq w hw_Kin]
        exact topHolForm_eq_smul_stdTopHolForm hu_pt_bi
      have hσ_eq : σ₀.inChart p_00 e₀ he₀ w = stdTopHolForm d := by
        rw [hσ₀_self w hw_cl, hη1, Complex.ofReal_one, one_smul]
      -- Compute `Ω_u` vs `Ω_σ`:
      have hΩu_eq : (Ω_u.inChart e₀ he₀ w (stdRealBasis d)).re =
          Real.exp (-ψ₀ (e₀.symm w)) * ‖h_u w‖ ^ 2 *
            (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re := by
        dsimp only [Ω_u, Ω_σ]
        rw [lbInnerTopForm_inChart_of_mem g E_ε (by omega : d ≤ 2 * d) u u p_00 he₀ hw_t hw_p,
          lbInnerTopForm_inChart_of_mem g E_k (by omega : d ≤ 2 * d) σ₀ σ₀ p_00 he₀ hw_t hw_p,
          hu_smul, hσ_eq, conjAltForm_smul_complex, map_smul, altWedge_smul_left,
          altWedge_smul_right, altDomCast_smul_complex, altDomCast_smul_complex,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hmul_z : h_u w * star (h_u w) = ((‖h_u w‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hwt_split : Real.exp (-E_ε.weight p_00 (e₀.symm w)) =
            Real.exp (-E_k.weight p_00 (e₀.symm w)) * Real.exp (-ψ₀ (e₀.symm w)) := by
          change Real.exp (-(E_k.weight p_00 (e₀.symm w) + ψ₀ (e₀.symm w))) = _
          rw [neg_add, Real.exp_add]
        rw [hwt_split, Complex.ofReal_mul]
        have hrearr :
            ((Real.exp (-E_k.weight p_00 (e₀.symm w)) : ℂ) *
              (Real.exp (-ψ₀ (e₀.symm w)) : ℂ)) *
              (h_u w * (star (h_u w) *
                (altDomCast (by omega : d + (2 * d - d) = 2 * d)
                  (altWedge (stdTopHolForm d) (altHodgeStar (by omega : d ≤ 2 * d)
                    (g.kahlerForm.inChart e₀ he₀ w) (conjAltForm (stdTopHolForm d)))))
                  (stdRealBasis d))) =
            ((Real.exp (-ψ₀ (e₀.symm w)) * ‖h_u w‖ ^ 2 : ℝ) : ℂ) *
              ((Real.exp (-E_k.weight p_00 (e₀.symm w)) : ℂ) *
                (altDomCast (by omega : d + (2 * d - d) = 2 * d)
                  (altWedge (stdTopHolForm d) (altHodgeStar (by omega : d ≤ 2 * d)
                    (g.kahlerForm.inChart e₀ he₀ w) (conjAltForm (stdTopHolForm d)))))
                  (stdRealBasis d)) := by
          rw [← mul_assoc (h_u w), hmul_z, Complex.ofReal_mul]; ring
        rw [hrearr, Complex.re_ofReal_mul]
      rw [hΩu_eq]
      -- Lower-bound `exp(-ψ₀ (e₀.symm w))` on `Metric.ball z₀ r_ε`:
      have hS_le : ∑ m : Fin d, Complex.normSq (w m - z₀ m) + ε₀ ≤ ((d : ℝ) + 1) * ε₀ := by
        have hsum_le : ∑ m : Fin d, Complex.normSq (w m - z₀ m) ≤ (d : ℝ) * ε₀ := by
          calc ∑ m : Fin d, Complex.normSq (w m - z₀ m)
              ≤ ∑ _m : Fin d, ε₀ := Finset.sum_le_sum fun m _ ↦ by
                rw [Complex.normSq_eq_norm_sq, ← hrε_sq]
                have hm_lt : ‖w m - z₀ m‖ < r_ε := by
                  have h1 : ‖w - z₀‖ < r_ε := by
                    simpa [Metric.mem_ball, dist_eq_norm] using hw_b
                  exact (norm_le_pi_norm (w - z₀) m).trans_lt h1
                exact pow_le_pow_left₀ (norm_nonneg _) hm_lt.le 2
            _ = (d : ℝ) * ε₀ := by simp
        linarith
      have hexp_ge : (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ)) ≤ Real.exp (-ψ₀ (e₀.symm w)) := by
        have hψ_val : ψ₀ (e₀.symm w) = ((d : ℝ) + 1) * logNormSqAddEps z₀ ε₀ w := by
          simp only [ψ₀, localizedLogWeight, hw_src, ↓reduceIte, e₀.right_inv hw_t, hχ1, mul_one]
        rw [hψ_val]
        have hS_pos : 0 < ∑ m : Fin d, Complex.normSq (w m - z₀ m) + ε₀ :=
          sum_normSq_sub_add_pos z₀ hε₀_pos w
        have h1 : Real.exp (-(((d : ℝ) + 1) * logNormSqAddEps z₀ ε₀ w)) =
            ((∑ m : Fin d, Complex.normSq (w m - z₀ m) + ε₀) ^ (d + 1))⁻¹ := by
          rw [logNormSqAddEps, show -(((d : ℝ) + 1) * Real.log _) =
              -((d + 1 : ℕ) * Real.log _) by push_cast; ring,
            Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hS_pos]
        rw [h1, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos hS_pos _) (pow_le_pow_left₀ hS_pos.le hS_le (d + 1))
      have hκ_ge : c_κ ≤ (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re := hw_min hw_Kin
      have h1 : c_κ * (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ)) ≤
          Real.exp (-ψ₀ (e₀.symm w)) * (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re := by
        rw [mul_comm c_κ]
        exact mul_le_mul hexp_ge hκ_ge hcκ_pos.le (Real.exp_pos _).le
      calc W_ε * ‖h_u w‖ ^ 2
          = (c_κ * (((d : ℝ) + 1) * ε₀) ^ (-((d + 1 : ℕ) : ℤ))) * ‖h_u w‖ ^ 2 := rfl
        _ ≤ (Real.exp (-ψ₀ (e₀.symm w)) * (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re) *
              ‖h_u w‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Real.exp (-ψ₀ (e₀.symm w)) * ‖h_u w‖ ^ 2 *
              (Ω_σ.inChart e₀ he₀ w (stdRealBasis d)).re := by ring
    -- Integrate `hpt_lb` over `Metric.ball z₀ r_ε ⊆ Metric.closedBall z₀ (r₀ / 2)`:
    have hB_sub_half : Metric.ball z₀ r_ε ⊆ Metric.closedBall z₀ (r₀ / 2) :=
      (Metric.ball_subset_closedBall.trans hPc_sub_Kin).trans
        (Metric.closedBall_subset_closedBall (by linarith))
    have hΩcut_re_nn : ∀ w ∈ Metric.closedBall z₀ (r₀ / 2),
        0 ≤ (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re := fun w hw ↦ by
      have hw_t : w ∈ e₀.target := hr₀_tgt (hhalf_sub hw)
      have hcut_w : Ω_cut.inChart e₀ he₀ w (stdRealBasis d) =
          (ρ_η (e₀.symm w) : ℂ) * Ω_u.inChart e₀ he₀ w (stdRealBasis d) := by
        dsimp only [Ω_cut, cinfSmulFun]; simp [hw_t]
      rw [hcut_w, Complex.re_ofReal_mul]
      have hρ_nn : 0 ≤ ρ_η (e₀.symm w) := by
        dsimp only [ρ_η]; split_ifs; exacts [η.nonneg, le_rfl]
      exact mul_nonneg hρ_nn (hΩu_nn e₀ he₀ w hw_t)
    have hΩcut_re_int : IntegrableOn
        (fun w : Fin d → ℂ ↦ (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re)
        (Metric.closedBall z₀ (r₀ / 2)) volume :=
      (Complex.continuous_re.comp_continuousOn
        ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          (stdRealBasis d)).continuous.comp_continuousOn
          ((Ω_cut.contDiffOn e₀ he₀).continuousOn.mono
            (hhalf_sub.trans hr₀_tgt)))).integrableOn_compact (isCompact_closedBall _ _)
    have hhu_int : IntegrableOn (fun w : Fin d → ℂ ↦ W_ε * ‖h_u w‖ ^ 2)
        (Metric.ball z₀ r_ε) volume :=
      ((continuousOn_const.mul (hhu_hol.continuousOn.norm.pow 2)).integrableOn_compact
        hKin_cpt).mono_set (Metric.ball_subset_closedBall.trans hPc_sub_Kin)
    have hint_chain : W_ε * ((Real.pi * ε₀) ^ d * ‖h_u z₀‖ ^ 2) ≤ M₀ / 2 := by
      calc W_ε * ((Real.pi * ε₀) ^ d * ‖h_u z₀‖ ^ 2)
          ≤ W_ε * ∫ w in Metric.ball z₀ r_ε, ‖h_u w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hmv hWε_pos.le
        _ = ∫ w in Metric.ball z₀ r_ε, W_ε * ‖h_u w‖ ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ w in Metric.ball z₀ r_ε, (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re :=
            MeasureTheory.setIntegral_mono_on hhu_int (hΩcut_re_int.mono_set hB_sub_half)
              measurableSet_ball hpt_lb
        _ ≤ ∫ w in Metric.closedBall z₀ (r₀ / 2), (Ω_cut.inChart e₀ he₀ w (stdRealBasis d)).re :=
            MeasureTheory.setIntegral_mono_set hΩcut_re_int
              (ae_restrict_of_forall_mem measurableSet_closedBall hΩcut_re_nn)
              (ae_of_all _ fun _ hx ↦ hB_sub_half hx)
        _ = (manifoldIntegral d M Ω_cut).re := hcut_chart.symm
        _ ≤ (lbL2Inner g E_ε d u u).re := hcut_le_u
        _ ≤ M₀ / 2 := hu_le_halfM
    have hhu_z0_lt : ‖h_u z₀‖ ^ 2 < 1 / 4 :=
      hormander_eps_lt_quarter hcκ_pos hM₀_nn hε₀_pos hε₀_C1 hint_chain
    have hs_ne : s.localVal iLH p₀ ≠ 0 := by
      intro hs0
      have h1 : h_u z₀ = 1 := by
        dsimp only [h_u]; rw [he₀_symm_z₀, hs0, sub_zero]
      rw [h1, norm_one, one_pow] at hhu_z0_lt
      exact absurd hhu_z0_lt (by norm_num)
    exact ⟨k, s, iLH, hp0_iLH, hs_ne⟩

/-- **Hörmander–Kodaira Global Holomorphic Section Theorem on Smooth Projective Varieties**
(`exists_nonzero_holomorphic_section_twist`):
For EVERY smooth complex projective variety `toSpecC : X ⟶ Spec ℂ` of ANY dimension `d : ℕ`,
EVERY projective embedding `e : ProjectiveEmbedding toSpecC`, EVERY Hermitian holomorphic line
bundle `L` on `X(ℂ)`, and EVERY complex point `p₀ : ComplexPoints toSpecC`, there exists `k : ℕ`
and a global holomorphic section `s ∈ H⁰(X(ℂ), L ⊗ 𝒪_X(k))` nonvanishing at `p₀`! -/
theorem exists_nonzero_holomorphic_section_twist
    {X : AlgebraicGeometry.Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [AlgebraicGeometry.SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC)
    (L : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         HermHolLineBundle d (ComplexPoints toSpecC))
    (p₀ : ComplexPoints toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∃ (k : ℕ) (s : HolomorphicLineBundleSection
        (L.tensor ((HermHolLineBundle.hyperplane (d := d) e).pow k))),
      s.nonvanishingAt p₀ := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  exact exists_nonzero_holomorphic_section_twist_of_kahler
    (e.holomorphicImmersion (d := d)).inducedKahlerMetric
    (HermHolLineBundle.hyperplane (d := d) e)
    (HermHolLineBundle.curvatureForm_hyperplane (d := d) e)
    L p₀

end HormanderGlobalSection

end HodgeConjecture.Cohomology
