/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CInfKahlerHarmonics
public import HodgeConjecture.Cohomology.EuclideanSobolevElliptic
public import HodgeConjecture.Cohomology.FiniteCohomologyAndPoincare
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Phase 22, Module 22C: Global Elliptic Hodge Decomposition on Compact Kähler Manifolds
# & Unconditional Canonical Pure `ℚ`-Hodge Structure for Every Smooth Projective Variety

This module combines Module 22A (`CInfKahlerHarmonics.lean`) and Module 22B
(`EuclideanSobolevElliptic.lean`) to prove the **Elliptic Hodge Decomposition Theorem** on every
compact Hausdorff Kähler manifold `(M, g)` and the **Unconditional Canonical Pure `ℚ`-Hodge
Structure** on `H^k_{sing}(X(ℂ), ℚ)` for **EVERY** smooth projective complex variety
`X / Spec ℂ` and **EVERY** `k : ℕ` (completing Item 3 of the Zero-Interface-Trap Roadmap).
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum InnerProductSpace SchwartzMap
open MeasureTheory Set Filter TopologicalSpace HodgeConjecture.Cycles

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: Kompakt Kähler Manifoldlarında Geometrik L² ve Dirichlet H¹ Hilbert Uzayları ===

section PreFormStructs

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]

/-- Pre-Hilbert wrapper around `CInfDifferentialForm n M k` carrying the geometric `L²` inner
product `⟪x, y⟫_ℂ = cinfFormL2Inner g k y.form x.form` (conjugate-linear in `x`, `ℂ`-linear in
`y`, matching Mathlib's `InnerProductSpace ℂ` convention). -/
structure L2PreForm (g : KahlerManifoldMetric n M) (k : ℕ) where
  form : CInfDifferentialForm n M k

namespace L2PreForm

variable {g : KahlerManifoldMetric n M} {k : ℕ}

@[ext]
lemma ext {x y : L2PreForm g k} (h : x.form = y.form) : x = y := by
  cases x; cases y; congr

instance : Zero (L2PreForm g k) := ⟨⟨0⟩⟩
instance : Add (L2PreForm g k) := ⟨fun x y ↦ ⟨x.form + y.form⟩⟩
instance : Neg (L2PreForm g k) := ⟨fun x ↦ ⟨-x.form⟩⟩
instance : Sub (L2PreForm g k) := ⟨fun x y ↦ ⟨x.form - y.form⟩⟩
instance : SMul ℂ (L2PreForm g k) := ⟨fun c x ↦ ⟨c • x.form⟩⟩

@[simp] lemma form_zero : (0 : L2PreForm g k).form = 0 := rfl
@[simp] lemma form_add (x y : L2PreForm g k) : (x + y).form = x.form + y.form := rfl
@[simp] lemma form_neg (x : L2PreForm g k) : (-x).form = -x.form := rfl
@[simp] lemma form_sub (x y : L2PreForm g k) : (x - y).form = x.form - y.form := rfl
@[simp] lemma form_smul (c : ℂ) (x : L2PreForm g k) : (c • x).form = c • x.form := rfl

instance : AddCommGroup (L2PreForm g k) where
  add_assoc a b c := ext (add_assoc a.form b.form c.form)
  zero_add a := ext (zero_add a.form)
  add_zero a := ext (add_zero a.form)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.form)
  add_comm a b := ext (add_comm a.form b.form)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.form b.form)

instance : Module ℂ (L2PreForm g k) where
  one_smul a := ext (one_smul ℂ a.form)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.form)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.form b.form)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.form)
  zero_smul a := ext (zero_smul ℂ a.form)

/-- `InnerProductSpace.Core` for the geometric `L²` inner product on `L2PreForm g k`. -/
@[instance_reducible]
def innerCore [CompactSpace M] [T2Space M] : InnerProductSpace.Core ℂ (L2PreForm g k) where
  inner x y := cinfFormL2Inner g k y.form x.form
  conj_inner_symm x y := by
    change star (cinfFormL2Inner g k x.form y.form) = cinfFormL2Inner g k y.form x.form
    exact cinfFormL2Inner_conj_symm g y.form x.form
  re_inner_nonneg x := cinfFormL2Inner_self_nonneg g x.form
  definite x hx := by
    apply ext
    exact (cinfFormL2Inner_self_eq_zero_iff g x.form).mp hx
  add_left x y z := cinfFormL2Inner_add_right g z.form x.form y.form
  smul_left x y r := by
    change cinfFormL2Inner g k y.form (r • x.form) = star r * cinfFormL2Inner g k y.form x.form
    exact cinfFormL2Inner_smul_right g r y.form x.form

instance [CompactSpace M] [T2Space M] : NormedAddCommGroup (L2PreForm g k) :=
  (innerCore (g := g) (k := k)).toNormedAddCommGroup

instance [CompactSpace M] [T2Space M] : InnerProductSpace ℂ (L2PreForm g k) :=
  InnerProductSpace.ofCore (innerCore (g := g) (k := k)).toCore

lemma inner_def [CompactSpace M] [T2Space M] (x y : L2PreForm g k) :
    ⟪x, y⟫_ℂ = cinfFormL2Inner g k y.form x.form := rfl

lemma norm_sq_eq [CompactSpace M] [T2Space M] (x : L2PreForm g k) :
    ‖x‖ ^ 2 = (cinfFormL2Inner g k x.form x.form).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  rfl

end L2PreForm

/-- Pre-Hilbert wrapper around `CInfDifferentialForm n M k` carrying the Dirichlet `H¹` inner
product `⟪x, y⟫_ℂ = dirichletInner g k y.form x.form`. -/
structure H1PreForm (g : KahlerManifoldMetric n M) (k : ℕ) where
  form : CInfDifferentialForm n M k

namespace H1PreForm

variable {g : KahlerManifoldMetric n M} {k : ℕ}

@[ext]
lemma ext {x y : H1PreForm g k} (h : x.form = y.form) : x = y := by
  cases x; cases y; congr

instance : Zero (H1PreForm g k) := ⟨⟨0⟩⟩
instance : Add (H1PreForm g k) := ⟨fun x y ↦ ⟨x.form + y.form⟩⟩
instance : Neg (H1PreForm g k) := ⟨fun x ↦ ⟨-x.form⟩⟩
instance : Sub (H1PreForm g k) := ⟨fun x y ↦ ⟨x.form - y.form⟩⟩
instance : SMul ℂ (H1PreForm g k) := ⟨fun c x ↦ ⟨c • x.form⟩⟩

@[simp] lemma form_zero : (0 : H1PreForm g k).form = 0 := rfl
@[simp] lemma form_add (x y : H1PreForm g k) : (x + y).form = x.form + y.form := rfl
@[simp] lemma form_neg (x : H1PreForm g k) : (-x).form = -x.form := rfl
@[simp] lemma form_sub (x y : H1PreForm g k) : (x - y).form = x.form - y.form := rfl
@[simp] lemma form_smul (c : ℂ) (x : H1PreForm g k) : (c • x).form = c • x.form := rfl

instance : AddCommGroup (H1PreForm g k) where
  add_assoc a b c := ext (add_assoc a.form b.form c.form)
  zero_add a := ext (zero_add a.form)
  add_zero a := ext (add_zero a.form)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.form)
  add_comm a b := ext (add_comm a.form b.form)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.form b.form)

instance : Module ℂ (H1PreForm g k) where
  one_smul a := ext (one_smul ℂ a.form)
  mul_smul c₁ c₂ a := ext (mul_smul c₁ c₂ a.form)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.form b.form)
  add_smul c₁ c₂ a := ext (add_smul c₁ c₂ a.form)
  zero_smul a := ext (zero_smul ℂ a.form)

end H1PreForm

end PreFormStructs

section HilbertSpaces

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
  [CompactSpace M] [T2Space M]

/-- Dirichlet inner product on `CInfDifferentialForm n M k`:
`⟪dα, dβ⟫_{L²} + ⟪d*α, d*β⟫_{L²} + ⟪α, β⟫_{L²}` (omitting `d*` when `k = 0`).
Linear in `α`, conjugate-linear in `β`. -/
def dirichletInner (g : KahlerManifoldMetric n M) :
    (k : ℕ) → CInfDifferentialForm n M k → CInfDifferentialForm n M k → ℂ
  | 0, α, β =>
      cinfFormL2Inner g 1 (cinfExtDeriv n M 0 α) (cinfExtDeriv n M 0 β) +
        cinfFormL2Inner g 0 α β
  | k + 1, α, β =>
      cinfFormL2Inner g (k + 2) (cinfExtDeriv n M (k + 1) α) (cinfExtDeriv n M (k + 1) β) +
        cinfFormL2Inner g k (cinfDStar g k α) (cinfDStar g k β) +
        cinfFormL2Inner g (k + 1) α β

lemma cinfFormL2Inner_dStar_left (g : KahlerManifoldMetric n M) {k : ℕ}
    (α : CInfDifferentialForm n M (k + 1)) (β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k (cinfDStar g k α) β =
      cinfFormL2Inner g (k + 1) α (cinfExtDeriv n M k β) := by
  have h := cinfFormL2Inner_extDeriv_left g β α
  have h1 := cinfFormL2Inner_conj_symm g (cinfDStar g k α) β
  have h2 := cinfFormL2Inner_conj_symm g α (cinfExtDeriv n M k β)
  rw [← h1, ← h2, h]

lemma dirichletInner_eq_laplacian (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : CInfDifferentialForm n M k) :
    dirichletInner g k α β = cinfFormL2Inner g k (cinfLaplacianDeRham g k α + α) β := by
  cases k with
  | zero =>
    dsimp only [dirichletInner, cinfLaplacianDeRham]
    rw [cinfFormL2Inner_add_left, LinearMap.comp_apply, cinfFormL2Inner_dStar_left]
  | succ k =>
    dsimp only [dirichletInner, cinfLaplacianDeRham]
    conv_rhs =>
      rw [cinfFormL2Inner_add_left, LinearMap.add_apply, cinfFormL2Inner_add_left,
        LinearMap.comp_apply, LinearMap.comp_apply,
        cinfFormL2Inner_extDeriv_left g (cinfDStar g k α) β,
        cinfFormL2Inner_dStar_left g (cinfExtDeriv n M (k + 1) α) β]
    ring

lemma dirichletInner_conj_symm (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : CInfDifferentialForm n M k) :
    dirichletInner g k α β = star (dirichletInner g k β α) := by
  cases k with
  | zero =>
    dsimp only [dirichletInner]
    rw [star_add, cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm]
  | succ k =>
    dsimp only [dirichletInner]
    rw [star_add, star_add, cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm,
      cinfFormL2Inner_conj_symm]

lemma dirichletInner_add_right (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β₁ β₂ : CInfDifferentialForm n M k) :
    dirichletInner g k α (β₁ + β₂) = dirichletInner g k α β₁ + dirichletInner g k α β₂ := by
  rw [dirichletInner_eq_laplacian, dirichletInner_eq_laplacian, dirichletInner_eq_laplacian]
  exact cinfFormL2Inner_add_right g _ β₁ β₂

lemma dirichletInner_smul_right (g : KahlerManifoldMetric n M) (k : ℕ) (c : ℂ)
    (α β : CInfDifferentialForm n M k) :
    dirichletInner g k α (c • β) = star c * dirichletInner g k α β := by
  rw [dirichletInner_eq_laplacian, dirichletInner_eq_laplacian]
  exact cinfFormL2Inner_smul_right g c _ β

lemma dirichletInner_self_ge_l2 (g : KahlerManifoldMetric n M) (k : ℕ)
    (α : CInfDifferentialForm n M k) :
    (cinfFormL2Inner g k α α).re ≤ (dirichletInner g k α α).re := by
  cases k with
  | zero =>
    dsimp only [dirichletInner]
    rw [Complex.add_re]
    linarith [cinfFormL2Inner_self_nonneg g (cinfExtDeriv n M 0 α)]
  | succ k =>
    dsimp only [dirichletInner]
    rw [Complex.add_re, Complex.add_re]
    linarith [cinfFormL2Inner_self_nonneg g (cinfExtDeriv n M (k + 1) α),
      cinfFormL2Inner_self_nonneg g (cinfDStar g k α)]

/-- `InnerProductSpace.Core` for the Dirichlet `H¹` inner product on `H1PreForm g k`. -/
@[instance_reducible]
def H1PreForm.innerCore (g : KahlerManifoldMetric n M) (k : ℕ) :
    InnerProductSpace.Core ℂ (H1PreForm g k) where
  inner x y := dirichletInner g k y.form x.form
  conj_inner_symm x y := by
    change star (dirichletInner g k x.form y.form) = dirichletInner g k y.form x.form
    exact (dirichletInner_conj_symm g k y.form x.form).symm
  re_inner_nonneg x :=
    (cinfFormL2Inner_self_nonneg g x.form).trans (dirichletInner_self_ge_l2 g k x.form)
  definite x hx := by
    apply H1PreForm.ext
    have hle := dirichletInner_self_ge_l2 g k x.form
    have hnn := cinfFormL2Inner_self_nonneg g x.form
    rw [hx, Complex.zero_re] at hle
    have hre0 : (cinfFormL2Inner g k x.form x.form).re = 0 := le_antisymm hle hnn
    by_contra hne
    exact (cinfFormL2Inner_self_pos g hne).ne' hre0
  add_left x y z := dirichletInner_add_right g k z.form x.form y.form
  smul_left x y r := dirichletInner_smul_right g k r y.form x.form

instance H1PreForm.instNormedAddCommGroup (g : KahlerManifoldMetric n M) (k : ℕ) :
    NormedAddCommGroup (H1PreForm g k) :=
  (H1PreForm.innerCore g k).toNormedAddCommGroup

instance H1PreForm.instInnerProductSpace (g : KahlerManifoldMetric n M) (k : ℕ) :
    InnerProductSpace ℂ (H1PreForm g k) :=
  InnerProductSpace.ofCore (H1PreForm.innerCore g k).toCore

lemma H1PreForm.norm_sq_eq {g : KahlerManifoldMetric n M} {k : ℕ} (x : H1PreForm g k) :
    ‖x‖ ^ 2 = (dirichletInner g k x.form x.form).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  rfl

/-- Complete geometric `L²` Hilbert space of `k`-forms on a compact Kähler manifold `(M, g)`. -/
abbrev ManifoldL2 (g : KahlerManifoldMetric n M) (k : ℕ) :=
  UniformSpace.Completion (L2PreForm g k)

/-- Complete Dirichlet `H¹` Hilbert space of `k`-forms on a compact Kähler manifold `(M, g)`. -/
abbrev ManifoldH1 (g : KahlerManifoldMetric n M) (k : ℕ) :=
  UniformSpace.Completion (H1PreForm g k)

/-- Canonical `ℂ`-linear embedding of smooth `C^∞` forms into `ManifoldL2 g k`. -/
def smoothToL2 (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] ManifoldL2 g k where
  toFun α := ((⟨α⟩ : L2PreForm g k) : ManifoldL2 g k)
  map_add' α β := UniformSpace.Completion.coe_add (⟨α⟩ : L2PreForm g k) ⟨β⟩
  map_smul' c α := UniformSpace.Completion.coe_smul c (⟨α⟩ : L2PreForm g k)

/-- Canonical `ℂ`-linear embedding of smooth `C^∞` forms into `ManifoldH1 g k`. -/
def smoothToH1 (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] ManifoldH1 g k where
  toFun α := ((⟨α⟩ : H1PreForm g k) : ManifoldH1 g k)
  map_add' α β := UniformSpace.Completion.coe_add (⟨α⟩ : H1PreForm g k) ⟨β⟩
  map_smul' c α := UniformSpace.Completion.coe_smul c (⟨α⟩ : H1PreForm g k)

lemma smoothToL2_denseRange (g : KahlerManifoldMetric n M) (k : ℕ) :
    DenseRange (smoothToL2 g k) := by
  intro x
  have hmem := UniformSpace.Completion.denseRange_coe (α := L2PreForm g k) x
  have hrange : Set.range (fun y : L2PreForm g k ↦ (y : ManifoldL2 g k)) =
      Set.range (smoothToL2 g k) := by
    ext z
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.form, hy⟩, fun ⟨α, hα⟩ ↦ ⟨⟨α⟩, hα⟩⟩
  rwa [hrange] at hmem

lemma smoothToH1_denseRange (g : KahlerManifoldMetric n M) (k : ℕ) :
    DenseRange (smoothToH1 g k) := by
  intro x
  have hmem := UniformSpace.Completion.denseRange_coe (α := H1PreForm g k) x
  have hrange : Set.range (fun y : H1PreForm g k ↦ (y : ManifoldH1 g k)) =
      Set.range (smoothToH1 g k) := by
    ext z
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.form, hy⟩, fun ⟨α, hα⟩ ↦ ⟨⟨α⟩, hα⟩⟩
  rwa [hrange] at hmem

lemma inner_smoothToL2 (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : CInfDifferentialForm n M k) :
    ⟪smoothToL2 g k α, smoothToL2 g k β⟫_ℂ = cinfFormL2Inner g k β α :=
  UniformSpace.Completion.inner_coe (⟨α⟩ : L2PreForm g k) (⟨β⟩ : L2PreForm g k)

lemma inner_smoothToH1 (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : CInfDifferentialForm n M k) :
    ⟪smoothToH1 g k α, smoothToH1 g k β⟫_ℂ = dirichletInner g k β α :=
  UniformSpace.Completion.inner_coe (⟨α⟩ : H1PreForm g k) (⟨β⟩ : H1PreForm g k)

lemma norm_smoothToL2_sq (g : KahlerManifoldMetric n M) (k : ℕ)
    (α : CInfDifferentialForm n M k) :
    ‖smoothToL2 g k α‖ ^ 2 = (cinfFormL2Inner g k α α).re := by
  change ‖((⟨α⟩ : L2PreForm g k) : ManifoldL2 g k)‖ ^ 2 = _
  rw [UniformSpace.Completion.norm_coe]
  exact L2PreForm.norm_sq_eq ⟨α⟩

lemma norm_smoothToH1_sq (g : KahlerManifoldMetric n M) (k : ℕ)
    (α : CInfDifferentialForm n M k) :
    ‖smoothToH1 g k α‖ ^ 2 = (dirichletInner g k α α).re := by
  change ‖((⟨α⟩ : H1PreForm g k) : ManifoldH1 g k)‖ ^ 2 = _
  rw [UniformSpace.Completion.norm_coe]
  exact H1PreForm.norm_sq_eq ⟨α⟩

lemma smoothToL2_injective (g : KahlerManifoldMetric n M) (k : ℕ) :
    Function.Injective (smoothToL2 g k) := by
  intro α β h
  change ((⟨α⟩ : L2PreForm g k) : ManifoldL2 g k) = ((⟨β⟩ : L2PreForm g k) : ManifoldL2 g k) at h
  have h0 : (⟨α⟩ : L2PreForm g k) = ⟨β⟩ := UniformSpace.Completion.coe_injective (L2PreForm g k) h
  exact congrArg L2PreForm.form h0

/-- Continuous `ℂ`-linear inclusion `ι : ManifoldH1 g k →L[ℂ] ManifoldL2 g k` with `‖ι u‖ ≤ ‖u‖`. -/
def manifoldH1ToL2 (g : KahlerManifoldMetric n M) (k : ℕ) :
    ManifoldH1 g k →L[ℂ] ManifoldL2 g k :=
  let pre : H1PreForm g k →L[ℂ] ManifoldL2 g k :=
    LinearMap.mkContinuous
      { toFun := fun x : H1PreForm g k ↦ smoothToL2 g k x.form
        map_add' := fun x y ↦ map_add (smoothToL2 g k) x.form y.form
        map_smul' := fun c x ↦ map_smul (smoothToL2 g k) c x.form }
      1 fun x ↦ by
        rw [one_mul]
        change ‖smoothToL2 g k x.form‖ ≤ ‖x‖
        have hsq : ‖smoothToL2 g k x.form‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [norm_smoothToL2_sq, H1PreForm.norm_sq_eq]
          exact dirichletInner_self_ge_l2 g k x.form
        nlinarith [norm_nonneg (smoothToL2 g k x.form), norm_nonneg x]
  pre.fromCompletion

lemma manifoldH1ToL2_smoothToH1 (g : KahlerManifoldMetric n M) (k : ℕ)
    (α : CInfDifferentialForm n M k) :
    manifoldH1ToL2 g k (smoothToH1 g k α) = smoothToL2 g k α :=
  ContinuousLinearMap.fromCompletion_apply_coe _ (⟨α⟩ : H1PreForm g k)

lemma norm_manifoldH1ToL2_le (g : KahlerManifoldMetric n M) (k : ℕ) (u : ManifoldH1 g k) :
    ‖manifoldH1ToL2 g k u‖ ≤ ‖u‖ := by
  refine DenseRange.induction_on (smoothToH1_denseRange g k) u
    (isClosed_le (manifoldH1ToL2 g k).continuous.norm continuous_norm) fun α ↦ ?_
  rw [manifoldH1ToL2_smoothToH1]
  have hsq : ‖smoothToL2 g k α‖ ^ 2 ≤ ‖smoothToH1 g k α‖ ^ 2 := by
    rw [norm_smoothToL2_sq, norm_smoothToH1_sq]
    exact dirichletInner_self_ge_l2 g k α
  nlinarith [norm_nonneg (smoothToL2 g k α), norm_nonneg (smoothToH1 g k α)]

/-- Exact Stokes identity extended by continuity to ALL `u ∈ ManifoldH1 g k` and smooth `φ`:
`⟪smoothToH1 φ, u⟫_{H¹} = ⟪smoothToL2 (Δ_d φ + φ), manifoldH1ToL2 u⟫_{L²}`! -/
lemma inner_smoothToH1_eq_laplacian (g : KahlerManifoldMetric n M) (k : ℕ)
    (φ : CInfDifferentialForm n M k) (u : ManifoldH1 g k) :
    ⟪smoothToH1 g k φ, u⟫_ℂ =
      ⟪smoothToL2 g k (cinfLaplacianDeRham g k φ + φ), manifoldH1ToL2 g k u⟫_ℂ := by
  refine DenseRange.induction_on (smoothToH1_denseRange g k) u
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (manifoldH1ToL2 g k).continuous)) fun ψ ↦ ?_
  rw [manifoldH1ToL2_smoothToH1, inner_smoothToH1, inner_smoothToL2, dirichletInner_conj_symm,
    dirichletInner_eq_laplacian, ← cinfFormL2Inner_conj_symm, star_star]

/-- **Injectivity of `ManifoldH1 g k →L[ℂ] ManifoldL2 g k`**! -/
theorem manifoldH1ToL2_injective (g : KahlerManifoldMetric n M) (k : ℕ) :
    Function.Injective (manifoldH1ToL2 g k) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hperp : ∀ v : ManifoldH1 g k, ⟪v, u⟫_ℂ = 0 := fun v ↦ by
    refine DenseRange.induction_on (smoothToH1_denseRange g k) v
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun φ ↦ ?_
    rw [inner_smoothToH1_eq_laplacian, hu, inner_zero_right]
  exact inner_self_eq_zero.mp (hperp u)

end HilbertSpaces

-- === BÖLÜM 2: Harita-Yerel Eliptik Veri, Metrik Ağırlıklı Gårding ve Global Rellich ===

section LocalGardingAndRellich

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]

lemma exists_coercive_const_of_pos_quad {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (hpos : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * G a b * v b) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G a b * v b := by
  by_cases hm : m = 0
  · subst hm; exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  · let S : Set (EucSpace m) := Metric.sphere 0 1
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1, ?_⟩
      simp [S]
    let Q : EucSpace m → ℝ := fun v ↦ ∑ a : Fin m, ∑ b : Fin m, v.ofLp a * G a b * v.ofLp b
    have hQ_cont : Continuous Q := by
      unfold Q
      fun_prop
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_cpt.exists_isMinOn hS_ne hQ_cont.continuousOn
    have hv₀_ne : v₀.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖v₀‖ = 1 := by simpa [S] using hv₀S
      have h2 : v₀ = 0 := by ext i; exact congrFun h0 i
      rw [h2, norm_zero] at h1; exact zero_ne_one h1
    have hc_pos : 0 < Q v₀ := hpos v₀.ofLp hv₀_ne
    refine ⟨Q v₀, hc_pos, fun v ↦ ?_⟩
    let ve : EucSpace m := (WithLp.equiv 2 (Fin m → ℝ)).symm v
    have hve_sq : ‖ve‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖v i‖ ^ 2 = (v i) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    by_cases hv0 : ve = 0
    · have hv_zero : ∀ i, v i = 0 := fun i ↦ congrArg (fun z : EucSpace m ↦ z.ofLp i) hv0
      simp [hv_zero]
    · have hnv : 0 < ‖ve‖ := norm_pos_iff.mpr hv0
      let u : EucSpace m := ‖ve‖⁻¹ • ve
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hmin : Q v₀ ≤ Q u := hv₀min huS
      have hQu : Q u = (‖ve‖ ^ 2)⁻¹ * ∑ a, ∑ b, v a * G a b * v b := by
        dsimp only [Q, u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        change (‖ve‖⁻¹ * v a) * G a b * (‖ve‖⁻¹ * v b) = (‖ve‖ ^ 2)⁻¹ * (v a * G a b * v b)
        ring
      rw [hQu] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖ve‖)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnv.ne'), one_mul] at hmul
      rw [← hve_sq, mul_comm]
      exact hmul

/-- Chart-local `ScalarEllipticData` for the Hodge–de Rham Laplacian `Δ_d` on any holomorphic chart
`e ∈ atlas (Fin n → ℂ) M`. -/
def chartEllipticData (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ) :
    ScalarEllipticData (2 * n) (AltFiber n k) ((eucRealCoordEquiv n) ⁻¹' e.target) :=
  let hex := cinfLaplacianDeRham_inChart_elliptic (k := k) g e he
  let B := Classical.choose hex
  let C := Classical.choose (Classical.choose_spec hex)
  let hspec := Classical.choose_spec (Classical.choose_spec hex)
  { Ginv := fun x ↦ (gramMatrix (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)))⁻¹
    Ginv_smooth := hspec.2.2.1
    Ginv_symm := fun x hx ↦ (hspec.2.2.2.1 x hx).1
    Ginv_pos := fun x hx ↦ exists_coercive_const_of_pos_quad _ (hspec.2.2.2.1 x hx).2
    B := B
    B_smooth := hspec.1
    C := C
    C_smooth := hspec.2.1 }

lemma cinfLaplacianDeRham_inEucChart_eq_apply (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (α : CInfDifferentialForm n M k) {x : EucSpace (2 * n)}
    (hx : x ∈ (eucRealCoordEquiv n) ⁻¹' e.target) :
    cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) x =
      (chartEllipticData g e he k).apply (cinfFormInEucChart n k e he α) x := by
  let hex := cinfLaplacianDeRham_inChart_elliptic (k := k) g e he
  exact (Classical.choose_spec (Classical.choose_spec hex)).2.2.2.2 α x hx

/-- Pointwise Kronecker coercivity: if `G` is a real symmetric positive-definite matrix (`≥ c_G I`)
and `A₀` is a Hermitian positive-definite operator on finite-dimensional `V`, then
`c_G * c_A * ∑ a, ‖w a‖² ≤ Re (∑ a, ∑ b, G_{ab} ⟪w b, A₀ (w a)⟫_ℂ)`. -/
private lemma real_symm_pos_hermitian_inner_re_ge {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {G : Matrix (Fin m) (Fin m) ℝ} {c_G : ℝ} (hcG : 0 < c_G)
    (hG : ∀ v : Fin m → ℝ, c_G * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G a b * v b)
    (A₀ : V →L[ℂ] V)
    (hA_symm : ∀ u v : V, ⟪A₀ u, v⟫_ℂ = ⟪u, A₀ v⟫_ℂ)
    (hA_pos : ∀ v : V, v ≠ 0 → 0 < (⟪v, A₀ v⟫_ℂ).re) :
    ∃ c_A > 0, ∀ w : Fin m → V,
      (c_G * c_A) * ∑ a : Fin m, ‖w a‖ ^ 2 ≤
        (∑ a : Fin m, ∑ b : Fin m, ((G a b : ℝ) : ℂ) * ⟪w b, A₀ (w a)⟫_ℂ).re := by
  let d := Module.finrank ℂ V
  have hT_symm : (A₀.toLinearMap).IsSymmetric := hA_symm
  let eb : OrthonormalBasis (Fin d) ℂ V := hT_symm.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hT_symm.eigenvalues rfl
  have hev_pos : ∀ j : Fin d, 0 < ev j := fun j ↦ by
    have hne : eb j ≠ 0 := eb.toBasis.ne_zero j
    have h1 : A₀ (eb j) = (ev j : ℂ) • eb j := hT_symm.apply_eigenvectorBasis rfl j
    have h2 := hA_pos (eb j) hne
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, eb.orthonormal.1 j] at h2
    simpa using h2
  by_cases hd0 : d = 0
  · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
    have hw0 : ∀ a, w a = 0 := fun a ↦ by
      have : Subsingleton V := Module.finrank_zero_iff.mp hd0
      exact Subsingleton.elim _ _
    simp [hw0]
  · have hne_d : (Finset.univ : Finset (Fin d)).Nonempty := by
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
      exact Finset.univ_nonempty
    set c_A : ℝ := Finset.univ.inf' hne_d ev
    have hcA_pos : 0 < c_A := by
      rw [Finset.lt_inf'_iff]; intro j _; exact hev_pos j
    have hcA_le : ∀ j : Fin d, c_A ≤ ev j := fun j ↦
      Finset.inf'_le (f := ev) (Finset.mem_univ j)
    refine ⟨c_A, hcA_pos, fun w ↦ ?_⟩
    have hnorm_exp : ∀ a : Fin m, ‖w a‖ ^ 2 =
        ∑ j : Fin d, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) := fun a ↦ by
      rw [← eb.sum_sq_norm_inner_right (w a)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hinner_re : ∀ a b : Fin m,
        (((G a b : ℝ) : ℂ) * ⟪w b, A₀ (w a)⟫_ℂ).re =
          ∑ j : Fin d, ev j *
            (G a b * ((⟪eb j, w b⟫_ℂ).re * (⟪eb j, w a⟫_ℂ).re) +
              G a b * ((⟪eb j, w b⟫_ℂ).im * (⟪eb j, w a⟫_ℂ).im)) := fun a b ↦ by
      rw [Complex.re_ofReal_mul]
      have hparse : ⟪w b, A₀ (w a)⟫_ℂ =
          ∑ j : Fin d, (ev j : ℂ) * ((starRingEnd ℂ (⟪eb j, w b⟫_ℂ)) * ⟪eb j, w a⟫_ℂ) := by
        rw [← eb.sum_inner_mul_inner (w b) (A₀ (w a))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : A₀ (eb j) = (ev j : ℂ) • eb j := hT_symm.apply_eigenvectorBasis rfl j
        have heig : ⟪eb j, A₀ (w a)⟫_ℂ = (ev j : ℂ) * ⟪eb j, w a⟫_ℂ := by
          rw [← hA_symm, h1, inner_smul_left]
          simp [Complex.conj_ofReal]
        rw [heig, inner_conj_symm]
        ring
      rw [hparse, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum, hinner_re, hnorm_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrhs_swap :
        ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin d, ev j *
            (G a b * ((⟪eb j, w b⟫_ℂ).re * (⟪eb j, w a⟫_ℂ).re) +
              G a b * ((⟪eb j, w b⟫_ℂ).im * (⟪eb j, w a⟫_ℂ).im)) =
        ∑ j : Fin d, ev j *
          (∑ a : Fin m, ∑ b : Fin m, (⟪eb j, w a⟫_ℂ).re * G a b * (⟪eb j, w b⟫_ℂ).re +
            ∑ a : Fin m, ∑ b : Fin m, (⟪eb j, w a⟫_ℂ).im * G a b * (⟪eb j, w b⟫_ℂ).im) := by
      trans (∑ a : Fin m, ∑ j : Fin d, ∑ b : Fin m, ev j *
          (G a b * ((⟪eb j, w b⟫_ℂ).re * (⟪eb j, w a⟫_ℂ).re) +
            G a b * ((⟪eb j, w b⟫_ℂ).im * (⟪eb j, w a⟫_ℂ).im)))
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_rhs => arg 2; ext a; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrhs_swap]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hre := hG (fun a ↦ (⟪eb j, w a⟫_ℂ).re)
    have him := hG (fun a ↦ (⟪eb j, w a⟫_ℂ).im)
    have hsum_nn : 0 ≤ ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) :=
      Finset.sum_nonneg fun a _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1 : c_G * ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) ≤
        (∑ a : Fin m, ∑ b : Fin m, (⟪eb j, w a⟫_ℂ).re * G a b * (⟪eb j, w b⟫_ℂ).re +
          ∑ a : Fin m, ∑ b : Fin m, (⟪eb j, w a⟫_ℂ).im * G a b * (⟪eb j, w b⟫_ℂ).im) := by
      rw [Finset.sum_add_distrib, mul_add]
      linarith
    have hmul_ev := mul_le_mul_of_nonneg_left h1 (hev_pos j).le
    have hlhs_eq : ∑ a : Fin m, c_G * c_A *
        ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) =
        c_G * c_A * ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    rw [hlhs_eq]
    calc c_G * c_A * ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2)
        ≤ c_G * ev j * ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcA_le j) hcG.le) hsum_nn
      _ = ev j * (c_G * ∑ a : Fin m, ((⟪eb j, w a⟫_ℂ).re ^ 2 + (⟪eb j, w a⟫_ℂ).im ^ 2)) := by
          ring
      _ ≤ _ := hmul_ev

/-- Uniform positive lower and upper bounds for `cinfChartMetricOp` on a compact closed ball
inside a chart. -/
lemma exists_metricOp_bounds_on_closedBall (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    ∃ m_A > 0, ∃ M_A > 0, ∀ x ∈ Metric.closedBall x₀ r, ∀ v : AltFiber n k,
      m_A * ‖v‖ ^ 2 ≤ (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re ∧
      (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re ≤ M_A * ‖v‖ ^ 2 ∧
      ‖cinfChartMetricOp g e he k x v‖ ≤ M_A * ‖v‖ := by
  let A := cinfChartMetricOp g e he k
  have hA_cont : ContinuousOn A (Metric.closedBall x₀ r) :=
    (contDiffOn_cinfChartMetricOp g e he).continuousOn.mono hsub
  have hcb_cpt : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hcb_ne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨x_max, _, hx_max⟩ := hcb_cpt.exists_isMaxOn hcb_ne hA_cont.norm
  set M_A : ℝ := max 1 ‖A x_max‖
  have hMA_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMA_ge : ∀ x ∈ Metric.closedBall x₀ r, ‖A x‖ ≤ M_A := fun x hx ↦
    le_trans (hx_max hx) (le_max_right _ _)
  have hMA_bound : ∀ x ∈ Metric.closedBall x₀ r, ∀ v : AltFiber n k,
      (⟪v, A x v⟫_ℂ).re ≤ M_A * ‖v‖ ^ 2 ∧ ‖A x v‖ ≤ M_A * ‖v‖ := fun x hx v ↦ by
    have hv1 : ‖A x v‖ ≤ M_A * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (A x) v).trans
        (mul_le_mul_of_nonneg_right (hMA_ge x hx) (norm_nonneg v))
    refine ⟨?_, hv1⟩
    calc (⟪v, A x v⟫_ℂ).re ≤ ‖⟪v, A x v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖A x v‖ := norm_inner_le_norm v (A x v)
      _ ≤ ‖v‖ * (M_A * ‖v‖) := mul_le_mul_of_nonneg_left hv1 (norm_nonneg v)
      _ = M_A * ‖v‖ ^ 2 := by ring
  by_cases hsub0 : Subsingleton (AltFiber n k)
  · refine ⟨1, zero_lt_one, M_A, hMA_pos, fun x hx v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0; simp
  · rw [not_subsingleton_iff_nontrivial] at hsub0
    obtain ⟨v_ne, hv_ne⟩ := exists_ne (0 : AltFiber n k)
    let S : Set (AltFiber n k) := Metric.sphere 0 1
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨‖v_ne‖⁻¹ • v_ne, by
      simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩
    let F : EucSpace (2 * n) × AltFiber n k → ℝ := fun p ↦ (⟪p.2, A p.1 p.2⟫_ℂ).re
    have hF_cont : ContinuousOn F (Metric.closedBall x₀ r ×ˢ S) := by
      have h1 : ContinuousOn (fun p : EucSpace (2 * n) × AltFiber n k ↦ A p.1 p.2)
          (Metric.closedBall x₀ r ×ˢ S) :=
        ContinuousOn.clm_apply (hA_cont.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_snd
      exact Complex.continuous_re.comp_continuousOn (continuousOn_snd.inner h1)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := (hcb_cpt.prod hS_cpt).exists_isMinOn (hcb_ne.prod hS_ne) hF_cont
    have hp₀2_ne : p₀.2 ≠ 0 := by
      intro h0
      have h1 : ‖p₀.2‖ = 1 := by simpa [S] using hp₀.2
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hmA_pos : 0 < F p₀ :=
      ((cinfChartMetricOp_hermitian_and_pos g e he (hsub hp₀.1)).2 p₀.2 hp₀2_ne).1
    refine ⟨F p₀, hmA_pos, M_A, hMA_pos, fun x hx v ↦ ⟨?_, hMA_bound x hx v⟩⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : AltFiber n k := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hmin : F p₀ ≤ F (x, u) := hp₀_min ⟨hx, huS⟩
      have hFu : F (x, u) = (‖v‖ ^ 2)⁻¹ * (⟪v, A x v⟫_ℂ).re := by
        dsimp only [F, u]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        ring
      rw [hFu] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnv.ne'), one_mul, mul_comm] at hmul
      exact hmul

private lemma integrable_finset_sum_local {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Metric-Weighted Local Gårding Inequality** for the Hodge–de Rham Laplacian `Δ_d` in a
holomorphic chart `e` weighted by `A(x) = cinfChartMetricOp g e he k x`. -/
theorem weighted_local_garding_inequality (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} (hx₀ : x₀ ∈ (eucRealCoordEquiv n) ⁻¹' e.target) :
    ∃ r > 0, ∃ c > 0, ∃ C₀ ≥ 0,
      Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target ∧
      ∀ (u : EucSpace (2 * n) → AltFiber n k)
        (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
        tsupport u ⊆ Metric.ball x₀ r →
        c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
          (∫ x, ⟪(chartEllipticData g e he k).apply u x,
            cinfChartMetricOp g e he k x (u x)⟫_ℂ).re +
          C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 := by
  let U : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (eucRealCoordEquiv n).continuous
  let L := chartEllipticData g e he k
  let A := cinfChartMetricOp g e he k
  have hA_cd : ContDiffOn ℝ ∞ A U := contDiffOn_cinfChartMetricOp g e he
  obtain ⟨c_G, hcG_pos, hG₀⟩ := L.Ginv_pos x₀ hx₀
  have hA₀ := cinfChartMetricOp_hermitian_and_pos (k := k) g e he hx₀
  obtain ⟨c_A, hcA_pos, hGA₀⟩ :=
    real_symm_pos_hermitian_inner_re_ge hcG_pos hG₀ (A x₀) hA₀.1 (fun v hv ↦ (hA₀.2 v hv).1)
  set c₀ : ℝ := c_G * c_A
  have hc₀_pos : 0 < c₀ := mul_pos hcG_pos hcA_pos
  -- Operator family `Q a b x = G^{ab}(x) • A(x)`:
  let Q : Fin (2 * n) → Fin (2 * n) → EucSpace (2 * n) → (AltFiber n k →L[ℂ] AltFiber n k) :=
    fun a b x ↦ ((L.Ginv x a b : ℝ) : ℂ) • A x
  have hQ_cd : ∀ a b, ContDiffOn ℝ ∞ (Q a b) U := fun a b ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (L.Ginv_smooth a b)).smul hA_cd
  -- Choose `r > 0` with `closedBall x₀ (2 * r) ⊆ U` and small oscillation of `Q a b`:
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set tol : ℝ := c₀ / (2 * (((2 * n : ℕ) : ℝ) ^ 2 + 1))
  have htol_pos : 0 < tol := by positivity
  have hrad_ab : ∀ a b : Fin (2 * n), ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ,
      ‖Q a b x - Q a b x₀‖ ≤ tol := fun a b ↦ by
    have hcont := (hQ_cd a b).continuousOn.continuousAt (hU.mem_nhds hx₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont tol htol_pos
    exact ⟨δ, hδ_pos, fun x hx ↦ by simpa [dist_eq_norm] using (hδ (Metric.mem_ball.mp hx)).le⟩
  choose δab hδab_pos hδab using hrad_ab
  have hr_ex : ∃ r > 0, Metric.closedBall x₀ (2 * r) ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ a b : Fin (2 * n), ‖Q a b x - Q a b x₀‖ ≤ tol := by
    by_cases hn0 : 2 * n = 0
    · refine ⟨r₁ / 3, by positivity, ?_, fun x _ a ↦ Fin.elim0 (hn0 ▸ a)⟩
      intro x hx; apply hr₁_sub
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; linarith
    · have hne : (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).Nonempty := by
        have : Nonempty (Fin (2 * n)) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        exact Finset.univ_nonempty
      set δmin := Finset.univ.inf' hne fun p : Fin (2 * n) × Fin (2 * n) ↦ δab p.1 p.2
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_inf'_iff]; intro p _; exact hδab_pos p.1 p.2
      refine ⟨min (r₁ / 3) δmin, lt_min (by positivity) hδmin_pos, ?_, fun x hx a b ↦ ?_⟩
      · intro x hx; apply hr₁_sub
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx
        have hle : min (r₁ / 3) δmin ≤ r₁ / 3 := min_le_left _ _
        linarith
      · apply hδab a b x
        rw [Metric.mem_ball] at hx ⊢
        have hle1 : min (r₁ / 3) δmin ≤ δmin := min_le_right _ _
        have hle2 : δmin ≤ δab a b :=
          Finset.inf'_le (f := fun p : Fin (2 * n) × Fin (2 * n) ↦ δab p.1 p.2)
            (Finset.mem_univ (a, b))
        linarith
  obtain ⟨r, hr_pos, hcb_sub, hosc⟩ := hr_ex
  -- Smooth bump `χb` equal to `1` on `closedBall x₀ r` and supported inside `U`:
  let χb : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr_pos, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (χb : EucSpace (2 * n) → ℝ) := χb.contDiff
  have hχ_supp : HasCompactSupport (χb : EucSpace (2 * n) → ℝ) := χb.hasCompactSupport
  have hχ_sub : tsupport (χb : EucSpace (2 * n) → ℝ) ⊆ U := fun x hx ↦ by
    apply hcb_sub
    have h1 : x ∈ Metric.closedBall x₀ (3 * r / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1 ⊢; linarith
  have hχ_one : ∀ x ∈ Metric.closedBall x₀ r, χb x = 1 := fun x hx ↦ χb.one_of_mem_closedBall hx
  -- Cut off `Q`, `A`, `B`, `C` globally using `χb`:
  let Qcut : Fin (2 * n) → Fin (2 * n) → EucSpace (2 * n) →
      (AltFiber n k →L[ℂ] AltFiber n k) := fun a b x ↦ χb x • Q a b x
  have hQcut_cd : ∀ a b, ContDiff ℝ ∞ (Qcut a b) := fun a b ↦
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (hQ_cd a b)
  have hQcut_supp : ∀ a b, HasCompactSupport (Qcut a b) := fun a b ↦
    hasCompactSupport_smul_right hχ_supp _
  let Acut : EucSpace (2 * n) → (AltFiber n k →L[ℂ] AltFiber n k) := fun x ↦ χb x • A x
  have hAcut_cd : ContDiff ℝ ∞ Acut := contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub hA_cd
  have hAcut_supp : HasCompactSupport Acut := hasCompactSupport_smul_right hχ_supp _
  let Bcut : Fin (2 * n) → EucSpace (2 * n) → (AltFiber n k →L[ℂ] AltFiber n k) :=
    fun a x ↦ χb x • L.B a x
  have hBcut_cd : ∀ a, ContDiff ℝ ∞ (Bcut a) := fun a ↦
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a)
  have hBcut_supp : ∀ a, HasCompactSupport (Bcut a) := fun a ↦
    hasCompactSupport_smul_right hχ_supp _
  let Ccut : EucSpace (2 * n) → (AltFiber n k →L[ℂ] AltFiber n k) := fun x ↦ χb x • L.C x
  have hCcut_cd : ContDiff ℝ ∞ Ccut :=
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth
  have hCcut_supp : HasCompactSupport Ccut := hasCompactSupport_smul_right hχ_supp _
  -- Uniform finite bounds:
  set MA : ℝ := supNormOp Acut
  have hMA_nn : 0 ≤ MA := supNormOp_nonneg _
  set MC : ℝ := supNormOp Ccut * MA
  have hMC_nn : 0 ≤ MC := mul_nonneg (supNormOp_nonneg _) hMA_nn
  let dQSup : Fin (2 * n) → Fin (2 * n) → ℝ := fun a b ↦ supNormOp (eucPartial a (Qcut a b))
  have hdQSup_nn : ∀ a b, 0 ≤ dQSup a b := fun a b ↦ supNormOp_nonneg _
  have hdQSup_ge : ∀ a b x, ‖eucPartial a (Qcut a b) x‖ ≤ dQSup a b := fun a b x ↦
    le_ciSup (bddAbove_norm_range_of_hasCompactSupport
      (eucPartial_contDiff a (hQcut_cd a b)).continuous
      (eucPartial_hasCompactSupport a (hQcut_supp a b))) x
  have hAcut_ge : ∀ x, ‖Acut x‖ ≤ MA := fun x ↦
    le_ciSup (bddAbove_norm_range_of_hasCompactSupport hAcut_cd.continuous hAcut_supp) x
  have hBcut_ge : ∀ a x, ‖Bcut a x‖ ≤ supNormOp (Bcut a) := fun a x ↦
    le_ciSup (bddAbove_norm_range_of_hasCompactSupport (hBcut_cd a).continuous (hBcut_supp a)) x
  have hCcut_ge : ∀ x, ‖Ccut x‖ ≤ supNormOp Ccut := fun x ↦
    le_ciSup (bddAbove_norm_range_of_hasCompactSupport hCcut_cd.continuous hCcut_supp) x
  set M₁ : ℝ := ∑ a : Fin (2 * n), (supNormOp (Bcut a) * MA + ∑ b : Fin (2 * n), dQSup b a)
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun a _ ↦
    add_nonneg (mul_nonneg (supNormOp_nonneg _) hMA_nn)
      (Finset.sum_nonneg fun b _ ↦ hdQSup_nn b a)
  set c : ℝ := c₀ / 4
  have hc_pos : 0 < c := by positivity
  set t : ℝ := c₀ / (4 * (M₁ + 1))
  have ht_pos : 0 < t := by positivity
  set C₀ : ℝ := MC + M₁ * t⁻¹ + c
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨r, hr_pos, c, hc_pos, C₀, hC₀_nn, hcb_sub, ?_⟩
  intro u hu_cd hu_supp hu_sub
  let uS : 𝓢(EucSpace (2 * n), AltFiber n k) := hu_supp.toSchwartzMap hu_cd
  have huS_apply : ∀ x, uS x = u x := fun x ↦ HasCompactSupport.toSchwartzMap_toFun hu_supp hu_cd x
  have hdu_cd : ∀ a : Fin (2 * n), ContDiff ℝ ∞ (eucPartial a u) := fun a ↦
    eucPartial_contDiff a hu_cd
  have hdu_supp : ∀ a : Fin (2 * n), HasCompactSupport (eucPartial a u) := fun a ↦
    eucPartial_hasCompactSupport a hu_supp
  -- Pointwise coercivity of `Q x` on `ball x₀ r` with constant `c₀ / 2`:
  have hQ_coerc : ∀ x ∈ Metric.ball x₀ r, ∀ w : Fin (2 * n) → AltFiber n k,
      (c₀ / 2) * ∑ a : Fin (2 * n), ‖w a‖ ^ 2 ≤
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, Q a b x (w a)⟫_ℂ).re := fun x hx w ↦ by
    have h0 : c₀ * ∑ a : Fin (2 * n), ‖w a‖ ^ 2 ≤
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, Q a b x₀ (w a)⟫_ℂ).re := by
      have h1 := hGA₀ w
      have heq : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, Q a b x₀ (w a)⟫_ℂ) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ((L.Ginv x₀ a b : ℝ) : ℂ) * ⟪w b, A x₀ (w a)⟫_ℂ :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          dsimp only [Q]
          rw [smul_apply, inner_smul_right]
      rw [heq]; exact h1
    have herr : |(∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪w b, (Q a b x - Q a b x₀) (w a)⟫_ℂ).re| ≤
        (c₀ / 2) * ∑ a : Fin (2 * n), ‖w a‖ ^ 2 := by
      have h1 : |(∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ⟪w b, (Q a b x - Q a b x₀) (w a)⟫_ℂ).re| ≤
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ‖w b‖ * (tol * ‖w a‖) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (norm_inner_le_norm _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hosc x hx a b) (norm_nonneg _))
      have h2 : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ‖w b‖ * (tol * ‖w a‖) =
          tol * (∑ a : Fin (2 * n), ‖w a‖) ^ 2 := by
        have : ∀ a : Fin (2 * n), ∑ b : Fin (2 * n), ‖w b‖ * (tol * ‖w a‖) =
            tol * (‖w a‖ * ∑ b : Fin (2 * n), ‖w b‖) := fun a ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have h3 : (∑ a : Fin (2 * n), ‖w a‖) ^ 2 ≤
          ((2 * n : ℕ) : ℝ) * ∑ a : Fin (2 * n), ‖w a‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * n)))
          (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖w a‖)
      have htol_m : tol * ((2 * n : ℕ) : ℝ) ≤ c₀ / 2 := by
        dsimp only [tol]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hm1 : ((2 * n : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 + 1 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
        nlinarith
      calc |(∑ a, ∑ b, ⟪w b, (Q a b x - Q a b x₀) (w a)⟫_ℂ).re|
          ≤ tol * (∑ a, ‖w a‖) ^ 2 := h2 ▸ h1
        _ ≤ tol * (((2 * n : ℕ) : ℝ) * ∑ a, ‖w a‖ ^ 2) := mul_le_mul_of_nonneg_left h3 htol_pos.le
        _ = (tol * ((2 * n : ℕ) : ℝ)) * ∑ a, ‖w a‖ ^ 2 := by ring
        _ ≤ (c₀ / 2) * ∑ a, ‖w a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right htol_m (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsplit : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, Q a b x (w a)⟫_ℂ) =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, Q a b x₀ (w a)⟫_ℂ) +
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪w b, (Q a b x - Q a b x₀) (w a)⟫_ℂ) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← inner_add_right, sub_apply, add_sub_cancel]
    rw [hsplit, Complex.add_re]
    linarith [neg_le_of_abs_le herr]
  -- Integration by parts on each `(a, b)` principal term:
  have hibp_ab : ∀ a b : Fin (2 * n),
      (∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) =
        (∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) +
        (∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ) := by
    intro a b
    let fS : 𝓢(EucSpace (2 * n), AltFiber n k) :=
      LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) uS
    let gS : 𝓢(EucSpace (2 * n), AltFiber n k) :=
      mulSchwartz (Qcut a b) (hQcut_cd a b) (hQcut_supp a b) uS
    have hfS_apply : ∀ x, fS x = eucPartial b u x := fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have heq : (uS : EucSpace (2 * n) → AltFiber n k) = u := funext huS_apply
      rw [heq]; rfl
    have hdfS_apply : ∀ x,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x =
          eucSecondPartial a b u x := fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have heq : (fS : EucSpace (2 * n) → AltFiber n k) = eucPartial b u := funext hfS_apply
      rw [heq]; rfl
    have hdgS_apply : ∀ x,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x =
          Qcut a b x (eucPartial a u x) + eucPartial a (Qcut a b) x (u x) := fun x ↦ by
      dsimp only [gS]
      rw [lineDerivOp_mulSchwartz, add_apply, mulSchwartz_apply, mulSchwartz_apply, huS_apply]
      have hld : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) uS x =
          eucPartial a u x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have heq : (uS : EucSpace (2 * n) → AltFiber n k) = u := funext huS_apply
        rw [heq]; rfl
      rw [hld]
    have hlhs :
        (∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) =
          - ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hdfS_apply]
      change ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ =
        -⟪eucSecondPartial a b u x, Qcut a b x (u x)⟫_ℂ
      rw [neg_smul, inner_neg_left, inner_smul_left, Complex.conj_ofReal]
      congr 1
      dsimp only [Qcut, Q, Acut]
      simp only [smul_apply, ← Complex.coe_smul (χb x), inner_smul_right]
      ring
    rw [hlhs, integral_inner_lineDerivOp_left a fS gS, neg_neg]
    have hint1 : Integrable (fun x ↦ ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) volume :=
      ((hdu_cd b).continuous.inner
        (contDiff_clm_apply_complex (hQcut_cd a b) (hdu_cd a)).continuous
      ).integrable_of_hasCompactSupport
        ((hdu_supp b).mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint2 : Integrable
        (fun x ↦ ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ) volume :=
      ((hdu_cd b).continuous.inner
        (contDiff_clm_apply_complex (eucPartial_contDiff a (hQcut_cd a b)) hu_cd).continuous
      ).integrable_of_hasCompactSupport
        (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hfS_apply, hdgS_apply, inner_add_right]
  -- Expand `∫ ⟪L.apply u x, A x (u x)⟫_ℂ`:
  have hpt_eq : ∀ x : EucSpace (2 * n),
      ⟪L.apply u x, A x (u x)⟫_ℂ =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) +
        (∑ a : Fin (2 * n), ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ) +
        ⟪Ccut x (u x), Acut x (u x)⟫_ℂ := fun x ↦ by
    by_cases hx : x ∈ tsupport u
    · have h1 : χb x = 1 := hχ_one x (Metric.ball_subset_closedBall (hu_sub hx))
      have hAeq : Acut x (u x) = A x (u x) := by simp [Acut, h1]
      have hBeq : ∀ a, Bcut a x (eucPartial a u x) = L.B a x (eucPartial a u x) := fun a ↦ by
        simp [Bcut, h1]
      have hCeq : Ccut x (u x) = L.C x (u x) := by simp [Ccut, h1]
      rw [hAeq, hCeq]
      simp_rw [hBeq]
      dsimp only [ScalarEllipticData.apply]
      rw [inner_add_left, inner_add_left, inner_neg_left, sum_inner, sum_inner,
        ← Finset.sum_neg_distrib]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [neg_smul, inner_neg_left]
    · have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hu0 : u x = 0 := hev.eq_of_nhds
      simp [hu0]
  have hint_p : ∀ a b : Fin (2 * n), Integrable
      (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) volume :=
    fun a b ↦ by
      have hfun : (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) =
          fun x ↦ -⟪eucSecondPartial a b u x, Qcut a b x (u x)⟫_ℂ := by
        ext x
        rw [neg_smul, inner_neg_left, inner_smul_left, Complex.conj_ofReal]
        congr 1
        dsimp only [Qcut, Q, Acut]
        simp only [smul_apply, ← Complex.coe_smul (χb x), inner_smul_right]
        ring
      rw [hfun]
      have hcont : Continuous (fun x ↦ -⟪eucSecondPartial a b u x, Qcut a b x (u x)⟫_ℂ) :=
        ((eucPartial_contDiff a (hdu_cd b)).continuous.inner
          (contDiff_clm_apply_complex (hQcut_cd a b) hu_cd).continuous).neg
      exact hcont.integrable_of_hasCompactSupport (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_B : ∀ a : Fin (2 * n),
      Integrable (fun x ↦ ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ) volume := fun a ↦
    ((contDiff_clm_apply_complex (hBcut_cd a) (hdu_cd a)).continuous.inner
      (contDiff_clm_apply_complex hAcut_cd hu_cd).continuous).integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_C : Integrable (fun x ↦ ⟪Ccut x (u x), Acut x (u x)⟫_ℂ) volume :=
    ((contDiff_clm_apply_complex hCcut_cd hu_cd).continuous.inner
      (contDiff_clm_apply_complex hAcut_cd hu_cd).continuous).integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hL_split :
      (∫ x, ⟪L.apply u x, A x (u x)⟫_ℂ) =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) +
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ) +
        (∑ a : Fin (2 * n), ∫ x, ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ) +
        (∫ x, ⟪Ccut x (u x), Acut x (u x)⟫_ℂ) := by
    have hint_P : Integrable (fun x ↦ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) volume :=
      integrable_finset_sum_local Finset.univ fun a _ ↦
        integrable_finset_sum_local Finset.univ fun b _ ↦ hint_p a b
    have hint_Bs : Integrable (fun x ↦ ∑ a : Fin (2 * n),
        ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ) volume :=
      integrable_finset_sum_local Finset.univ fun a _ ↦ hint_B a
    have hint_PB : Integrable (fun x ↦
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) +
        (∑ a : Fin (2 * n), ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ)) volume :=
      hint_P.add hint_Bs
    rw [show (fun x ↦ ⟪L.apply u x, A x (u x)⟫_ℂ) = _ from funext hpt_eq,
      integral_add hint_PB hint_C, integral_add hint_P hint_Bs,
      integral_finset_sum_local Finset.univ (fun a _ ↦
        integrable_finset_sum_local Finset.univ fun b _ ↦ hint_p a b),
      integral_finset_sum_local Finset.univ (fun a _ ↦ hint_B a)]
    have hsum_p :
        (∑ a : Fin (2 * n), ∫ x, ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) +
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ) := by
      have hinner : ∀ a : Fin (2 * n),
          (∫ x, ∑ b : Fin (2 * n),
            ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x, Acut x (u x)⟫_ℂ) =
          (∑ b : Fin (2 * n), ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) +
          (∑ b : Fin (2 * n), ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ) :=
        fun a ↦ by
          rw [integral_finset_sum_local Finset.univ (fun b _ ↦ hint_p a b)]
          simp_rw [hibp_ab a, Finset.sum_add_distrib]
      simp_rw [hinner, Finset.sum_add_distrib]
    rw [hsum_p]
  -- `L²` and `H¹` norm formulas for `u`:
  have hnorm_u0 : ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    have h1 : (‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 : ℝ) =
        (⟪ccInfToSobolevH 0 1 u hu_cd hu_supp, ccInfToSobolevH 0 1 u hu_cd hu_supp⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, inner_ccInfToSobolevH_zero]
    have hint : Integrable (fun x ↦ ⟪u x, u x⟫_ℂ) volume :=
      (hu_cd.continuous.inner hu_cd.continuous).integrable_of_hasCompactSupport
        (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [show (∫ x, ⟪u x, u x⟫_ℂ).re = Complex.reCLM (∫ x, ⟪u x, u x⟫_ℂ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (⟪u x, u x⟫_ℂ).re = ‖u x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖u x‖ : ℂ) ^ 2).re = ‖u x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_du : ∀ a : Fin (2 * n),
      ‖sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 u hu_cd hu_supp)‖ ^ 2 =
        ∫ x, ‖eucPartial a u x‖ ^ 2 := fun a ↦ by
    rw [sobolevDeriv_ccInfToSobolevH a 1 1 u hu_cd hu_supp (hdu_cd a) (hdu_supp a)]
    have h1 : (‖ccInfToSobolevH (1 - 1) 1 (eucPartial a u) (hdu_cd a) (hdu_supp a)‖ ^ 2 : ℝ) =
        (⟪ccInfToSobolevH 0 1 (eucPartial a u) (hdu_cd a) (hdu_supp a),
          ccInfToSobolevH 0 1 (eucPartial a u) (hdu_cd a) (hdu_supp a)⟫_ℂ).re := by
      rw [show (1 - 1 : ℤ) = 0 by ring, inner_self_eq_norm_sq_to_K]
      change _ = ((‖ccInfToSobolevH 0 1 (eucPartial a u) (hdu_cd a) (hdu_supp a)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, inner_ccInfToSobolevH_zero]
    have hint : Integrable (fun x ↦ ⟪eucPartial a u x, eucPartial a u x⟫_ℂ) volume :=
      ((hdu_cd a).continuous.inner (hdu_cd a).continuous).integrable_of_hasCompactSupport
        ((hdu_supp a).mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [show (∫ x, ⟪eucPartial a u x, eucPartial a u x⟫_ℂ).re =
      Complex.reCLM (∫ x, ⟪eucPartial a u x, eucPartial a u x⟫_ℂ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (⟪eucPartial a u x, eucPartial a u x⟫_ℂ).re = ‖eucPartial a u x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖eucPartial a u x‖ : ℂ) ^ 2).re = ‖eucPartial a u x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hH1_sq : ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 =
      (∫ x, ‖u x‖ ^ 2) + ∑ a : Fin (2 * n), ∫ x, ‖eucPartial a u x‖ ^ 2 := by
    have hsucc := sobolevH_norm_sq_succ (V := AltFiber n k) 0 1
      (ccInfToSobolevH 1 1 u hu_cd hu_supp)
    change ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 =
        max 1 1 * ‖sobolevEmbed 1 0 (by omega) (ccInfToSobolevH 1 1 u hu_cd hu_supp)‖ ^ 2 +
        ∑ a : Fin (2 * n), ‖sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 u hu_cd hu_supp)‖ ^ 2 at hsucc
    rw [max_self, one_mul, sobolevEmbed_ccInfToSobolevH] at hsucc
    rw [hsucc, hnorm_u0]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ hnorm_du a
  have hint_du_sq : ∀ a : Fin (2 * n), Integrable (fun x ↦ ‖eucPartial a u x‖ ^ 2) volume :=
    fun a ↦ ((hdu_cd a).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hdu_supp a).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_u_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
    (hu_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_Q : ∀ a b : Fin (2 * n),
      Integrable (fun x ↦ ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ) volume :=
    fun a b ↦ ((hdu_cd b).continuous.inner
      (contDiff_clm_apply_complex (hQcut_cd a b) (hdu_cd a)).continuous
    ).integrable_of_hasCompactSupport
      ((hdu_supp b).mono fun x hx h0 ↦ hx (by simp [h0]))
  -- Principal coercivity:
  have hprinc_ge :
      (c₀ / 2) * ∑ a : Fin (2 * n), ∫ x, ‖eucPartial a u x‖ ^ 2 ≤
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ).re := by
    have hsum_eq :
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ =
        ∫ x, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ := by
      rw [integral_finset_sum_local Finset.univ fun a _ ↦
        integrable_finset_sum_local Finset.univ fun b _ ↦ hint_Q a b]
      exact Finset.sum_congr rfl fun a _ ↦
        (integral_finset_sum_local Finset.univ fun b _ ↦ hint_Q a b).symm
    rw [hsum_eq, show (∫ x, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ).re = Complex.reCLM _ from rfl,
      ← Complex.reCLM.integral_comp_comm
        (integrable_finset_sum_local Finset.univ fun a _ ↦
          integrable_finset_sum_local Finset.univ fun b _ ↦ hint_Q a b),
      ← integral_finset_sum_local Finset.univ fun a _ ↦ hint_du_sq a, ← integral_const_mul]
    refine integral_mono_ae
      ((integrable_finset_sum_local Finset.univ fun a _ ↦ hint_du_sq a).const_mul _)
      (Complex.reCLM.integrable_comp
        (integrable_finset_sum_local Finset.univ fun a _ ↦
          integrable_finset_sum_local Finset.univ fun b _ ↦ hint_Q a b))
      (ae_of_all _ fun x ↦ ?_)
    change (c₀ / 2) * ∑ a : Fin (2 * n), ‖eucPartial a u x‖ ^ 2 ≤
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ).re
    by_cases hx : x ∈ tsupport u
    · have hball : x ∈ Metric.ball x₀ r := hu_sub hx
      have h1 : χb x = 1 := hχ_one x (Metric.ball_subset_closedBall hball)
      simp only [Qcut, h1, one_smul]
      exact hQ_coerc x hball (fun a ↦ eucPartial a u x)
    · have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hdu0 : ∀ a : Fin (2 * n), eucPartial a u x = 0 := fun a ↦ by
        simp [eucPartial, hev.fderiv_eq]
      simp [hdu0]
  -- Lower-order bounds via Peter–Paul `a * b ≤ t * a² + t⁻¹ * b²`:
  have hyoung : ∀ (K a b : ℝ), 0 ≤ K → 0 ≤ a → 0 ≤ b →
      K * (a * b) ≤ K * (t * a ^ 2 + t⁻¹ * b ^ 2) := fun K a b hK _ _ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hsq : 0 ≤ (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
    have hsq1 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hsq2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
    have hexp : (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 =
        (Real.sqrt t) ^ 2 * a ^ 2 - 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (a * b) +
        ((Real.sqrt t)⁻¹) ^ 2 * b ^ 2 := by ring
    rw [hst, hsq1, hsq2] at hexp
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hlow_dQ : ∀ a b : Fin (2 * n),
      |(∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ).re| ≤
        dQSup a b * (t * (∫ x, ‖eucPartial b u x‖ ^ 2) + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := fun a b ↦ by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hint_lhs : Integrable
        (fun x ↦ ‖⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ‖) volume :=
      ((hdu_cd b).continuous.inner
        (contDiff_clm_apply_complex (eucPartial_contDiff a (hQcut_cd a b)) hu_cd).continuous
      ).norm.integrable_of_hasCompactSupport
        (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint_rhs : Integrable
        (fun x ↦ dQSup a b * (t * ‖eucPartial b u x‖ ^ 2 + t⁻¹ * ‖u x‖ ^ 2)) volume :=
      (((hint_du_sq b).const_mul t).add (hint_u_sq.const_mul t⁻¹)).const_mul (dQSup a b)
    have hle := integral_mono_ae hint_lhs hint_rhs (ae_of_all _ fun x ↦ by
      have h1 : ‖⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ‖ ≤
          dQSup a b * (‖eucPartial b u x‖ * ‖u x‖) := by
        calc ‖⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ‖
            ≤ ‖eucPartial b u x‖ * ‖eucPartial a (Qcut a b) x (u x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖eucPartial b u x‖ * (dQSup a b * ‖u x‖) :=
              mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hdQSup_ge a b x) (norm_nonneg _)))
                (norm_nonneg _)
          _ = dQSup a b * (‖eucPartial b u x‖ * ‖u x‖) := by ring
      exact h1.trans (hyoung (dQSup a b) ‖eucPartial b u x‖ ‖u x‖ (hdQSup_nn a b)
        (norm_nonneg _) (norm_nonneg _)))
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_add ((hint_du_sq b).const_mul t) (hint_u_sq.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]
  have hlow_B : ∀ a : Fin (2 * n),
      |(∫ x, ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ).re| ≤
        (supNormOp (Bcut a) * MA) *
          (t * (∫ x, ‖eucPartial a u x‖ ^ 2) + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := fun a ↦ by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hint_rhs : Integrable
        (fun x ↦ (supNormOp (Bcut a) * MA) *
          (t * ‖eucPartial a u x‖ ^ 2 + t⁻¹ * ‖u x‖ ^ 2)) volume :=
      (((hint_du_sq a).const_mul t).add (hint_u_sq.const_mul t⁻¹)).const_mul _
    have hle := integral_mono_ae (hint_B a).norm hint_rhs (ae_of_all _ fun x ↦ by
      have h1 : ‖⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ‖ ≤
          (supNormOp (Bcut a) * MA) * (‖eucPartial a u x‖ * ‖u x‖) := by
        have hb1 : ‖Bcut a x (eucPartial a u x)‖ ≤ supNormOp (Bcut a) * ‖eucPartial a u x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hBcut_ge a x) (norm_nonneg _))
        have ha1 : ‖Acut x (u x)‖ ≤ MA * ‖u x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hAcut_ge x) (norm_nonneg _))
        calc ‖⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ‖
            ≤ ‖Bcut a x (eucPartial a u x)‖ * ‖Acut x (u x)‖ := norm_inner_le_norm _ _
          _ ≤ (supNormOp (Bcut a) * ‖eucPartial a u x‖) * (MA * ‖u x‖) :=
              mul_le_mul hb1 ha1 (norm_nonneg _)
                (mul_nonneg (supNormOp_nonneg _) (norm_nonneg _))
          _ = (supNormOp (Bcut a) * MA) * (‖eucPartial a u x‖ * ‖u x‖) := by ring
      exact h1.trans (hyoung _ ‖eucPartial a u x‖ ‖u x‖
        (mul_nonneg (supNormOp_nonneg _) hMA_nn) (norm_nonneg _) (norm_nonneg _)))
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_add ((hint_du_sq a).const_mul t) (hint_u_sq.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]
  have hlow_C : |(∫ x, ⟪Ccut x (u x), Acut x (u x)⟫_ℂ).re| ≤ MC * (∫ x, ‖u x‖ ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hle := integral_mono_ae hint_C.norm (hint_u_sq.const_mul MC) (ae_of_all _ fun x ↦ by
      have hc1 : ‖Ccut x (u x)‖ ≤ supNormOp Ccut * ‖u x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hCcut_ge x) (norm_nonneg _))
      have ha1 : ‖Acut x (u x)‖ ≤ MA * ‖u x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hAcut_ge x) (norm_nonneg _))
      calc ‖⟪Ccut x (u x), Acut x (u x)⟫_ℂ‖
          ≤ ‖Ccut x (u x)‖ * ‖Acut x (u x)‖ := norm_inner_le_norm _ _
        _ ≤ (supNormOp Ccut * ‖u x‖) * (MA * ‖u x‖) :=
            mul_le_mul hc1 ha1 (norm_nonneg _) (mul_nonneg (supNormOp_nonneg _) (norm_nonneg _))
        _ = MC * ‖u x‖ ^ 2 := by dsimp only [MC]; ring)
    exact hle.trans_eq (integral_const_mul MC _)
  -- Combine all bounds:
  set S_du : ℝ := ∑ a : Fin (2 * n), ∫ x, ‖eucPartial a u x‖ ^ 2
  have hSdu_nn : 0 ≤ S_du := Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdu_le_S : ∀ a : Fin (2 * n), (∫ x, ‖eucPartial a u x‖ ^ 2) ≤ S_du := fun a ↦
    Finset.single_le_sum (f := fun j ↦ ∫ x, ‖eucPartial j u x‖ ^ 2)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hsum_dQ :
      |(∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ).re| ≤
      (∑ b : Fin (2 * n), ∑ a : Fin (2 * n), dQSup a b) *
        (t * S_du + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ a : Fin (2 * n), |(∑ b : Fin (2 * n),
          ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ).re| ≤
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          dQSup a b * (t * S_du + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Complex.re_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      exact (hlow_dQ a b).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hdu_le_S b) ht_pos.le) le_rfl) (hdQSup_nn a b))
    refine h1.trans_eq ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  have hsum_B :
      |(∑ a : Fin (2 * n), ∫ x, ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ).re| ≤
      (∑ a : Fin (2 * n), supNormOp (Bcut a) * MA) *
        (t * S_du + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ a : Fin (2 * n), |(∫ x, ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ).re| ≤
        ∑ a : Fin (2 * n), (supNormOp (Bcut a) * MA) *
          (t * S_du + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) :=
      Finset.sum_le_sum fun a _ ↦ (hlow_B a).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hdu_le_S a) ht_pos.le) le_rfl)
        (mul_nonneg (supNormOp_nonneg _) hMA_nn))
    exact h1.trans_eq (Finset.sum_mul ..).symm
  have hM1_eq : (∑ a : Fin (2 * n), supNormOp (Bcut a) * MA) +
      (∑ b : Fin (2 * n), ∑ a : Fin (2 * n), dQSup a b) = M₁ := by
    dsimp only [M₁]; rw [Finset.sum_add_distrib]
  have hM1t : M₁ * t ≤ c₀ / 4 := by
    dsimp only [t]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [hL_split, Complex.add_re, Complex.add_re, Complex.add_re, hH1_sq, hnorm_u0]
  have hneg_dQ := neg_le_of_abs_le hsum_dQ
  have hneg_B := neg_le_of_abs_le hsum_B
  have hneg_C := neg_le_of_abs_le hlow_C
  have hM1t_S : M₁ * (t * S_du) ≤ (c₀ / 4) * S_du := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM1t hSdu_nn
  have hneg_dQB : -(M₁ * (t * S_du + t⁻¹ * ∫ x, ‖u x‖ ^ 2)) ≤
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ∫ x, ⟪eucPartial b u x, eucPartial a (Qcut a b) x (u x)⟫_ℂ).re +
      (∑ a : Fin (2 * n), ∫ x, ⟪Bcut a x (eucPartial a u x), Acut x (u x)⟫_ℂ).re := by
    rw [← hM1_eq, add_mul, neg_add]
    linarith [hneg_dQ, hneg_B]
  change c * ((∫ x, ‖u x‖ ^ 2) + S_du) ≤ _
  have hprinc_ge' : (c₀ / 2) * S_du ≤ (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      ∫ x, ⟪eucPartial b u x, Qcut a b x (eucPartial a u x)⟫_ℂ).re := hprinc_ge
  dsimp only [c, C₀]
  have hmul_M1 : M₁ * (t * S_du + t⁻¹ * ∫ x, ‖u x‖ ^ 2) =
      M₁ * (t * S_du) + (M₁ * t⁻¹) * ∫ x, ‖u x‖ ^ 2 := by ring
  rw [hmul_M1] at hneg_dQB
  linarith [hprinc_ge', hneg_dQB, hneg_C, hM1t_S]

/-- Partition-based nonnegativity of oriented manifold integration: if
`Re(α_i(w)(stdRealBasis)) ≥ 0` on `tsupport (P.func i)` for each piece `i` of a finite chart
partition `P`, then `0 ≤ (manifoldIntegral n M α).re`. -/
private lemma manifoldIntegral_nonneg_of_partition [CompactSpace M] [T2Space M]
    (P : FiniteChartPartitionOfUnity n M) (α : CInfDifferentialForm n M (2 * n))
    (hnonneg : ∀ (i : Fin P.count) (w : Fin n → ℂ),
      w ∈ (P.chart i).target → (P.chart i).symm w ∈ tsupport (P.func i) →
      0 ≤ (α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis n)).re) :
    0 ≤ (manifoldIntegral n M α).re := by
  rw [manifoldIntegral_eq_sum_of_partition P α]
  dsimp only [partitionIntegral]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  dsimp only [chartIntegral]
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrableOn_chart_cinfSmulFun (P.chart_mem i) (P.contDiffOn_chart i)
      (P.tsupport_subset i) α)
  change 0 ≤ Complex.reCLM (∫ w in (P.chart i).target, _)
  rw [← hcomm]
  refine setIntegral_nonneg (P.chart i).open_target.measurableSet fun w hw ↦ ?_
  change 0 ≤ ((cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).inChart (P.chart i)
    (P.chart_mem i) w (stdRealBasis n)).re
  rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
  change 0 ≤ ((P.func i ((P.chart i).symm w) : ℂ) *
    α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis n)).re
  rw [Complex.re_ofReal_mul]
  by_cases h0 : P.func i ((P.chart i).symm w) = 0
  · rw [h0, zero_mul]
  · exact mul_nonneg (P.nonneg i _) (hnonneg i w hw (subset_closure h0))

omit [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] in
/-- Smoothness in charts implies global continuity of a real function on `M`. -/
private lemma continuous_of_contDiffOn_charts {ρ : M → ℝ}
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt (Fin n → ℂ) x
  have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hx : x ∈ e.source := mem_chart_source _ _
  have h1 : ContinuousAt (ρ ∘ e.symm) (e x) :=
    (hρ e he).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
  have h2 : ContinuousAt e x := e.continuousAt hx
  have hev : (ρ ∘ e.symm) ∘ e =ᶠ[𝓝 x] ρ := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change ρ (e.symm (e y)) = ρ y
    rw [e.left_inv hy]
  exact (h1.comp h2).congr hev

/-- `L²` boundedness of pointwise multiplication `cinfSmulFun ρ hρ` on a compact Kähler manifold. -/
lemma cinfFormL2Inner_cinfSmulFun_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    ∃ C ≥ 0, ∀ α : CInfDifferentialForm n M k,
      (cinfFormL2Inner g k (cinfSmulFun ρ hρ α) (cinfSmulFun ρ hρ α)).re ≤
        C * (cinfFormL2Inner g k α α).re := by
  have hρ_cont : Continuous ρ := continuous_of_contDiffOn_charts hρ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hρ_cont.continuousOn
  set B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right _ _
  have hB'_ge : ∀ x : M, |ρ x| ≤ B' := fun x ↦
    le_trans (by simpa [Real.norm_eq_abs] using hB x (Set.mem_univ x)) (le_max_left _ _)
  refine ⟨B' ^ 2, sq_nonneg B', fun α ↦ ?_⟩
  by_cases hk : k ≤ 2 * n
  · obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity n M
    let Ω₁ : CInfDifferentialForm n M (2 * n) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k α)))
    let Ω₂ : CInfDifferentialForm n M (2 * n) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (cinfWedge n M k (2 * n - k) (cinfSmulFun ρ hρ α)
          (cinfHodgeStar g k (cinfConjForm n M k (cinfSmulFun ρ hρ α))))
    have hdiff : 0 ≤ (manifoldIntegral n M (((B' ^ 2 : ℝ) : ℂ) • Ω₁ - Ω₂)).re := by
      refine manifoldIntegral_nonneg_of_partition P _ fun i w hw _ ↦ ?_
      let e := P.chart i
      have he := P.chart_mem i
      have hΩ₁ : (Ω₁.inChart e he w (stdRealBasis n)).re =
          (altInner (g.kahlerForm.inChart e he w) k (α.inChart e he w)
            (conjAltForm (α.inChart e he w))).re *
          volVal (g.kahlerForm.inChart e he w) := by
        dsimp only [Ω₁]
        rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
          cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
          altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.mul_re,
          (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).1,
          zero_mul, sub_zero]
        rfl
      have hΩ₂ : (Ω₂.inChart e he w (stdRealBasis n)).re =
          (ρ (e.symm w)) ^ 2 * (Ω₁.inChart e he w (stdRealBasis n)).re := by
        dsimp only [Ω₂]
        rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
          cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
          cinfSmulFun_inChart_of_mem _ _ _ _ hw, conjAltForm_smul_complex,
          map_smul, altWedge_smul_left, altWedge_smul_right,
          altDomCast_smul_complex, altDomCast_smul_complex, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, Complex.star_def,
          Complex.conj_ofReal]
        have hΩ₁_raw : Ω₁.inChart e he w (stdRealBasis n) =
            (altDomCast (by omega : k + (2 * n - k) = 2 * n)
              (altWedge (α.inChart e he w)
                (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w)))))
              (stdRealBasis n) := by
          dsimp only [Ω₁]
          rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
            cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart]
        rw [← hΩ₁_raw]
        have hmul : (ρ (e.symm w) : ℂ) * ((ρ (e.symm w) : ℂ) *
            Ω₁.inChart e he w (stdRealBasis n)) =
            (((ρ (e.symm w)) ^ 2 : ℝ) : ℂ) * Ω₁.inChart e he w (stdRealBasis n) := by
          push_cast; ring
        rw [hmul, Complex.re_ofReal_mul]
      have hΩ₁_nn : 0 ≤ (Ω₁.inChart e he w (stdRealBasis n)).re := by
        rw [hΩ₁]
        exact mul_nonneg
          (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).2.1
          (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).2.le
      change (((B' ^ 2 : ℝ) : ℂ) * Ω₁.inChart e he w (stdRealBasis n) -
        Ω₂.inChart e he w (stdRealBasis n)).re ≥ 0
      rw [Complex.sub_re, Complex.re_ofReal_mul, hΩ₂]
      have hρ_sq : (ρ (e.symm w)) ^ 2 ≤ B' ^ 2 := by
        rw [← sq_abs (ρ (e.symm w))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB'_ge _) 2
      nlinarith
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff
    rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk]
    linarith
  · simp [cinfFormL2Inner, hk]

/-- Single-chart compact-subset pointwise operator bound for wedging with a smooth `1`-form `γ`. -/
private lemma exists_wedge_one_bound_on_compact (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (γ : CInfDifferentialForm n M 1) (K' : Set (EucSpace (2 * n)))
    (hK'_cpt : IsCompact K') (hK'_sub : K' ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    ∃ C_i ≥ 0, ∀ x ∈ K', ∀ v : AltFiber n k,
      let wv : AltFiber n (k + 1) :=
        altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (γ.inChart e he (eucRealCoordEquiv n x)) ((altCoordEquiv n k).symm v)))
      (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re ≤
        C_i * (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re := by
  by_cases hK'_empty : K' = ∅
  · exact ⟨0, le_rfl, fun x hx _ ↦ (hK'_empty ▸ hx).elim⟩
  · have hK'_ne : K'.Nonempty := Set.ne_empty_iff_nonempty.mp hK'_empty
    -- Step 1: Uniform upper bound `M₁ ≥ ‖cinfChartMetricOp ... (k + 1) x‖` on `K'`:
    have hAk1_cont : ContinuousOn (cinfChartMetricOp g e he (k + 1)) K' :=
      (contDiffOn_cinfChartMetricOp g e he).continuousOn.mono hK'_sub
    obtain ⟨x₁, _, hx₁⟩ := hK'_cpt.exists_isMaxOn hK'_ne hAk1_cont.norm
    set M₁ : ℝ := max 1 ‖cinfChartMetricOp g e he (k + 1) x₁‖
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM₁_ge : ∀ x ∈ K', ‖cinfChartMetricOp g e he (k + 1) x‖ ≤ M₁ := fun x hx ↦
      (hx₁ hx).trans (le_max_right _ _)
    -- Step 2: Uniform upper bound `M_γ ≥ ‖γ.inChart e he (eucRealCoordEquiv n x)‖` on `K'`:
    have hγ_cont : ContinuousOn (fun x ↦ γ.inChart e he (eucRealCoordEquiv n x)) K' :=
      (γ.contDiffOn e he).continuousOn.comp (eucRealCoordEquiv n).continuous.continuousOn
        fun _ hx ↦ hK'_sub hx
    obtain ⟨x_γ, _, hx_γ⟩ := hK'_cpt.exists_isMaxOn hK'_ne hγ_cont.norm
    set M_γ : ℝ := max 1 ‖γ.inChart e he (eucRealCoordEquiv n x_γ)‖
    have hMγ_pos : 0 < M_γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hMγ_ge : ∀ x ∈ K', ‖γ.inChart e he (eucRealCoordEquiv n x)‖ ≤ M_γ := fun x hx ↦
      (hx_γ hx).trans (le_max_right _ _)
    -- Step 3: Uniform norm bound `‖wv‖ ≤ L * ‖v‖`:
    let castCLM : ((Fin n → ℂ) [⋀^Fin (1 + k)]→L[ℝ] ℂ) →L[ℝ]
        ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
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
          congr 1
          exact Fintype.prod_equiv (finCongr (by omega : 1 + k = k + 1)) _ _ fun _ ↦ rfl
    set L : ℝ := ‖(altCoordEquiv n (k + 1)).toContinuousLinearMap‖ * ‖castCLM‖ *
        ‖altWedgeCLM n 1 k‖ * M_γ * ‖(altCoordEquiv n k).symm.toContinuousLinearMap‖
    have hL_nn : 0 ≤ L := by positivity
    have hwv_le : ∀ x ∈ K', ∀ v : AltFiber n k,
        ‖altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (γ.inChart e he (eucRealCoordEquiv n x)) ((altCoordEquiv n k).symm v)))‖ ≤
          L * ‖v‖ := fun x hx v ↦ by
      have h1 := ((altCoordEquiv n (k + 1)).toContinuousLinearMap).le_opNorm
        (castCLM (altWedgeCLM n 1 k (γ.inChart e he (eucRealCoordEquiv n x))
          ((altCoordEquiv n k).symm v)))
      have h2 := castCLM.le_opNorm (altWedgeCLM n 1 k (γ.inChart e he (eucRealCoordEquiv n x))
        ((altCoordEquiv n k).symm v))
      have h3 := (altWedgeCLM n 1 k).le_opNorm₂ (γ.inChart e he (eucRealCoordEquiv n x))
        ((altCoordEquiv n k).symm v)
      have h4 := ((altCoordEquiv n k).symm.toContinuousLinearMap).le_opNorm v
      have h5 := hMγ_ge x hx
      dsimp only [L]
      calc ‖altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
              (altWedge (γ.inChart e he (eucRealCoordEquiv n x)) ((altCoordEquiv n k).symm v)))‖
          ≤ ‖(altCoordEquiv n (k + 1)).toContinuousLinearMap‖ *
              ‖castCLM (altWedgeCLM n 1 k (γ.inChart e he (eucRealCoordEquiv n x))
                ((altCoordEquiv n k).symm v))‖ := h1
        _ ≤ ‖(altCoordEquiv n (k + 1)).toContinuousLinearMap‖ *
              (‖castCLM‖ * ‖altWedgeCLM n 1 k (γ.inChart e he (eucRealCoordEquiv n x))
                ((altCoordEquiv n k).symm v)‖) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ ‖(altCoordEquiv n (k + 1)).toContinuousLinearMap‖ *
              (‖castCLM‖ * (‖altWedgeCLM n 1 k‖ *
                ‖γ.inChart e he (eucRealCoordEquiv n x)‖ *
                ‖(altCoordEquiv n k).symm v‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
                (norm_nonneg _)
        _ ≤ ‖(altCoordEquiv n (k + 1)).toContinuousLinearMap‖ *
              (‖castCLM‖ * (‖altWedgeCLM n 1 k‖ * M_γ *
                (‖(altCoordEquiv n k).symm.toContinuousLinearMap‖ * ‖v‖))) := by
              gcongr
              exact h4
        _ = _ := by ring
    -- Step 4: Uniform lower bound `m₀ * ‖v‖² ≤ (⟪v, cinfChartMetricOp ... k x v⟫).re` on `K'`:
    by_cases hsub0 : Subsingleton (AltFiber n k)
    · refine ⟨0, le_rfl, fun x _ v ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0; simp [altWedge_zero_right_form]
    · rw [not_subsingleton_iff_nontrivial] at hsub0
      obtain ⟨v_ne, hv_ne⟩ := exists_ne (0 : AltFiber n k)
      let S : Set (AltFiber n k) := Metric.sphere 0 1
      have hS_cpt : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := ⟨((‖v_ne‖⁻¹ : ℝ) : ℂ) • v_ne, by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩
      have hAk_cont : ContinuousOn (cinfChartMetricOp g e he k) K' :=
        (contDiffOn_cinfChartMetricOp g e he).continuousOn.mono hK'_sub
      let F_den : EucSpace (2 * n) × AltFiber n k → ℝ :=
        fun p ↦ (⟪p.2, cinfChartMetricOp g e he k p.1 p.2⟫_ℂ).re
      have hFden_cont : ContinuousOn F_den (K' ×ˢ S) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_snd.inner
          (ContinuousOn.clm_apply (hAk_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
            continuousOn_snd))
      obtain ⟨p_min, hp_min, hmin⟩ :=
        (hK'_cpt.prod hS_cpt).exists_isMinOn (hK'_ne.prod hS_ne) hFden_cont
      have hp_min_ne : p_min.2 ≠ 0 := by
        intro h0
        have h1 : ‖p_min.2‖ = 1 := by simpa [S] using hp_min.2
        rw [h0, norm_zero] at h1; exact zero_ne_one h1
      set m₀ : ℝ := F_den p_min
      have hm₀_pos : 0 < m₀ :=
        ((cinfChartMetricOp_hermitian_and_pos g e he (hK'_sub hp_min.1)).2 p_min.2 hp_min_ne).1
      have hm₀_le : ∀ x ∈ K', ∀ v : AltFiber n k,
          m₀ * ‖v‖ ^ 2 ≤ (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re := fun x hx v ↦ by
        by_cases hv0 : v = 0
        · subst hv0; simp
        · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : AltFiber n k := ((‖v‖⁻¹ : ℝ) : ℂ) • v
          have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hnv.ne']
          have h1 : m₀ ≤ F_den (x, u) := hmin ⟨hx, huS⟩
          have hFu : F_den (x, u) = (‖v‖ ^ 2)⁻¹ * (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re := by
            dsimp only [F_den, u]
            rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
              Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            ring
          rw [hFu] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnv.ne'), one_mul, mul_comm] at hmul
          exact hmul
      refine ⟨M₁ * L ^ 2 / m₀, by positivity, fun x hx v ↦ ?_⟩
      dsimp only
      set wv := altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
        (altWedge (γ.inChart e he (eucRealCoordEquiv n x)) ((altCoordEquiv n k).symm v)))
      have hnum : (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re ≤ M₁ * (L * ‖v‖) ^ 2 := by
        calc (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re
            ≤ ‖⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖wv‖ * ‖cinfChartMetricOp g e he (k + 1) x wv‖ := norm_inner_le_norm _ _
          _ ≤ ‖wv‖ * (M₁ * ‖wv‖) := mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hM₁_ge x hx) (norm_nonneg _))) (norm_nonneg _)
          _ = M₁ * ‖wv‖ ^ 2 := by ring
          _ ≤ M₁ * (L * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hwv_le x hx v) 2) hM₁_pos.le
      have hden := hm₀_le x hx v
      have hdiv : M₁ * L ^ 2 / m₀ * (m₀ * ‖v‖ ^ 2) = M₁ * (L * ‖v‖) ^ 2 := by
        field_simp [hm₀_pos.ne']
      calc (⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ).re
          ≤ M₁ * (L * ‖v‖) ^ 2 := hnum
        _ = M₁ * L ^ 2 / m₀ * (m₀ * ‖v‖ ^ 2) := hdiv.symm
        _ ≤ M₁ * L ^ 2 / m₀ * (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re :=
            mul_le_mul_of_nonneg_left hden (by positivity)

/-- `L²` boundedness of wedging by a fixed smooth `1`-form `γ` on a compact Kähler manifold. -/
private lemma cinfFormL2Inner_wedge_one_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (γ : CInfDifferentialForm n M 1) :
    ∃ C ≥ 0, ∀ α : CInfDifferentialForm n M k,
      (cinfFormL2Inner g (k + 1)
        (CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge n M 1 k γ α))
        (CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge n M 1 k γ α))).re ≤
      C * (cinfFormL2Inner g k α α).re := by
  by_cases hk1 : k + 1 ≤ 2 * n
  · have hk : k ≤ 2 * n := by omega
    obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity n M
    have hpiece : ∀ i : Fin P.count, ∃ C_i ≥ 0,
        ∀ (w : Fin n → ℂ), w ∈ (P.chart i).target →
        (P.chart i).symm w ∈ tsupport (P.func i) →
        ∀ v : AltFiber n k,
          let x := (eucRealCoordEquiv n).symm w
          let wv : AltFiber n (k + 1) :=
            altCoordEquiv n (k + 1)
              (altDomCast (by omega : 1 + k = k + 1)
                (altWedge (γ.inChart (P.chart i) (P.chart_mem i) w) ((altCoordEquiv n k).symm v)))
          (⟪wv, cinfChartMetricOp g (P.chart i) (P.chart_mem i) (k + 1) x wv⟫_ℂ).re ≤
            C_i * (⟪v, cinfChartMetricOp g (P.chart i) (P.chart_mem i) k x v⟫_ℂ).re := by
      intro i
      let e := P.chart i
      have he := P.chart_mem i
      let K : Set M := tsupport (P.func i)
      have hK_cpt : IsCompact K :=
        isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
      have hK_sub : K ⊆ e.source := P.tsupport_subset i
      let K' : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n).symm '' (e '' K)
      have hK'_cpt : IsCompact K' :=
        (hK_cpt.image_of_continuousOn (e.continuousOn.mono hK_sub)).image
          (eucRealCoordEquiv n).symm.continuous
      have hK'_sub : K' ⊆ (eucRealCoordEquiv n) ⁻¹' e.target := by
        rintro _ ⟨w, ⟨y, hyK, rfl⟩, rfl⟩
        change eucRealCoordEquiv n ((eucRealCoordEquiv n).symm (e y)) ∈ e.target
        rw [(eucRealCoordEquiv n).apply_symm_apply]
        exact e.map_source (hK_sub hyK)
      obtain ⟨C_i, hCi_nn, hCi⟩ :=
        exists_wedge_one_bound_on_compact g e he k γ K' hK'_cpt hK'_sub
      refine ⟨C_i, hCi_nn, fun w hw hyK v ↦ ?_⟩
      have hxK' : (eucRealCoordEquiv n).symm w ∈ K' :=
        ⟨w, ⟨e.symm w, hyK, e.right_inv hw⟩, rfl⟩
      simpa only [(eucRealCoordEquiv n).apply_symm_apply] using hCi _ hxK' v
    choose C_i hCi_nn hCi using hpiece
    set C : ℝ := ∑ i : Fin P.count, C_i i
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hCi_nn i
    refine ⟨C, hC_nn, fun α ↦ ?_⟩
    let β : CInfDifferentialForm n M (k + 1) :=
      CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1) (cinfWedge n M 1 k γ α)
    let Ω₁ : CInfDifferentialForm n M (2 * n) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k α)))
    let Ω₂ : CInfDifferentialForm n M (2 * n) :=
      CInfDifferentialForm.castDeg (by omega : (k + 1) + (2 * n - (k + 1)) = 2 * n)
        (cinfWedge n M (k + 1) (2 * n - (k + 1)) β
          (cinfHodgeStar g (k + 1) (cinfConjForm n M (k + 1) β)))
    have hdiff : 0 ≤ (manifoldIntegral n M (((C : ℝ) : ℂ) • Ω₁ - Ω₂)).re := by
      refine manifoldIntegral_nonneg_of_partition P _ fun i w hw hyK ↦ ?_
      let e := P.chart i
      have he := P.chart_mem i
      let x := (eucRealCoordEquiv n).symm w
      let v : AltFiber n k := altCoordEquiv n k (α.inChart e he w)
      let wv : AltFiber n (k + 1) := altCoordEquiv n (k + 1) (β.inChart e he w)
      have hΩ₁_eq : Ω₁.inChart e he w (stdRealBasis n) =
          ⟪v, cinfChartMetricOp g e he k x v⟫_ℂ := by
        rw [cinfChartMetricOp_inner_eq_altInner]
        dsimp only [Ω₁, x, v]
        rw [(eucRealCoordEquiv n).apply_symm_apply, (altCoordEquiv n k).symm_apply_apply,
          CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
          cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
          altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm]
        have hvol_eq : ((volVal (g.kahlerForm.inChart e he w) : ℝ) : ℂ) =
            volForm (g.kahlerForm.inChart e he w) (stdRealBasis n) :=
          Complex.ext rfl (by
            simp [volForm, (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
              (g.pos e he hw)).1])
        rw [hvol_eq]
      have hΩ₂_eq : Ω₂.inChart e he w (stdRealBasis n) =
          ⟪wv, cinfChartMetricOp g e he (k + 1) x wv⟫_ℂ := by
        rw [cinfChartMetricOp_inner_eq_altInner]
        dsimp only [Ω₂, x, wv]
        rw [(eucRealCoordEquiv n).apply_symm_apply, (altCoordEquiv n (k + 1)).symm_apply_apply,
          CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
          cinfHodgeStar_inChart_of_mem hk1 g _ e he hw, cinfConjForm_inChart,
          altWedge_hodgeStar hk1 _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm]
        have hvol_eq : ((volVal (g.kahlerForm.inChart e he w) : ℝ) : ℂ) =
            volForm (g.kahlerForm.inChart e he w) (stdRealBasis n) :=
          Complex.ext rfl (by
            simp [volForm, (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w)
              (g.pos e he hw)).1])
        rw [hvol_eq]
      have hle_i := hCi i w hw hyK v
      have hwv_eq : wv = altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (γ.inChart e he w) ((altCoordEquiv n k).symm v))) := by
        dsimp only [wv, β, v]
        rw [(altCoordEquiv n k).symm_apply_apply]; rfl
      rw [← hwv_eq] at hle_i
      have hCi_le : C_i i ≤ C := Finset.single_le_sum (fun j _ ↦ hCi_nn j) (Finset.mem_univ i)
      have hv_nn : 0 ≤ (⟪v, cinfChartMetricOp g e he k x v⟫_ℂ).re := by
        by_cases hv0 : v = 0
        · rw [hv0]; simp
        · exact ((cinfChartMetricOp_hermitian_and_pos g e he (by
            simpa [x] using hw)).2 v hv0).1.le
      change 0 ≤ (((C : ℝ) : ℂ) * Ω₁.inChart e he w (stdRealBasis n) -
        Ω₂.inChart e he w (stdRealBasis n)).re
      rw [Complex.sub_re, Complex.re_ofReal_mul, hΩ₁_eq, hΩ₂_eq]
      nlinarith
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff
    rw [cinfFormL2Inner_of_le hk1, cinfFormL2Inner_of_le hk]
    linarith
  · refine ⟨0, le_rfl, fun α ↦ ?_⟩
    simp [cinfFormL2Inner, hk1]

private lemma altWedge_cast_right_comm {N a b b' : ℕ} (hb : b = b') (hab : a + b' = 2 * N)
    (x : (Fin N → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (y : (Fin N → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :
    altDomCast hab (altWedge x (altDomCast hb y)) =
      ((-1 : ℂ) ^ (a * b)) • altDomCast (by omega : b + a = 2 * N) (altWedge y x) := by
  subst hb
  rw [altDomCast_rfl]
  have hcomm := altWedge_comm x y
  ext u
  have hcu := congrArg (fun f ↦ f (u ∘ finCongr (by omega : a + b = 2 * N))) hcomm
  rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply] at hcu
  have hsign : ((-1 : ℂ) ^ (a * b)) * ((-1 : ℂ) ^ (a * b)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hinv := congrArg (((-1 : ℂ) ^ (a * b)) • ·) hcu
  simp only [smul_smul, hsign, one_smul] at hinv
  rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply, altDomCast_apply]
  refine hinv.symm.trans ?_
  congr 1

/-- `L²` isometry of the `C^∞` Hodge star: `Re ⟨⋆α, ⋆α⟩_{L²} = Re ⟨α, α⟩_{L²}` for `k ≤ 2n`. -/
private lemma cinfFormL2Inner_hodgeStar_self [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {k : ℕ} (hk : k ≤ 2 * n)
    (α : CInfDifferentialForm n M k) :
    (cinfFormL2Inner g (2 * n - k) (cinfHodgeStar g k α) (cinfHodgeStar g k α)).re =
      (cinfFormL2Inner g k α α).re := by
  have hk' : 2 * n - k ≤ 2 * n := Nat.sub_le _ _
  have hstar_eq : cinfFormL2Inner g (2 * n - k) (cinfHodgeStar g k α) (cinfHodgeStar g k α) =
      star (cinfFormL2Inner g k α α) := by
    rw [cinfFormL2Inner_of_le hk', cinfFormL2Inner_of_le hk, ← manifoldIntegral_conj]
    congr 1
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk' g _ e he hw, cinfConjForm_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw,
        cinfConjForm_inChart, CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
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
          ((-1 : ℂ) ^ k) • altDomCast (by omega : k = 2 * n - (2 * n - k))
            (conjAltForm (α.inChart e he w)) := by
        have hinv := congrArg (altDomCast (by omega : k = 2 * n - (2 * n - k))) hss
        rw [altDomCast_smul_complex] at hinv
        refine Eq.trans ?_ hinv
        ext u; rfl
      rw [hss', altWedge_smul_right, altDomCast_smul_complex,
        altWedge_cast_right_comm (by omega : k = 2 * n - (2 * n - k))
          (by omega : (2 * n - k) + (2 * n - (2 * n - k)) = 2 * n),
        smul_smul, ← pow_add]
      have heven : Even (k + (2 * n - k) * k) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m + (2 * n - (m + m)) * m, by ring⟩
        · have hodd : Odd (2 * n - (2 * m + 1)) := ⟨n - m - 1, by omega⟩
          rcases hodd with ⟨r, hr⟩
          rw [hr]
          exact ⟨m + 1 + 2 * r * m + r + m, by ring⟩
      rw [heven.neg_one_pow, one_smul]
      change (altDomCast (by omega : k + (2 * n - k) = 2 * n)
          (altWedge (conjAltForm (α.inChart e he w))
            (altHodgeStar hk (g.kahlerForm.inChart e he w) (α.inChart e he w)))) v =
        conjAltForm (altDomCast (by omega : k + (2 * n - k) = 2 * n)
          (altWedge (α.inChart e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w))))) v
      rw [conjAltForm_apply, altDomCast_apply, altDomCast_apply, ← conjAltForm_apply,
        conjAltForm_altWedge, ← altHodgeStar_conj hk _ (g.real e he w), conjAltForm_involutive]
    · rw [(CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
        (cinfConjForm n M (2 * n) _).zero_outside e he w hw]
  rw [hstar_eq, Complex.star_def, Complex.conj_re]

open Classical in
/-- Smooth real function viewed as a `C^∞` `0`-form on `M`. -/
private def cinfZeroForm (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    CInfDifferentialForm n M 0 where
  inChart := fun e _ w ↦
    if w ∈ e.target then
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (ρ (e.symm w) : ℂ)
    else 0
  zero_outside := fun _ _ _ hw ↦ by simp [hw]
  contDiffOn := fun e he ↦ by
    let constCLM : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) c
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
    ext _
    simp [h1, h2, hpt]

private lemma cinfSmulFun_eq_wedge_zeroForm {k : ℕ} (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : CInfDifferentialForm n M k) :
    cinfSmulFun ρ hρ α =
      CInfDifferentialForm.castDeg (Nat.zero_add k)
        (cinfWedge n M 0 k (cinfZeroForm ρ hρ) α) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw, CInfDifferentialForm.inChart_castDeg,
      cinfWedge_inChart, altWedge_zero_deg_left, altDomCast_smul_complex]
    have hcast_id :
        altDomCast (Nat.zero_add k) (altDomCast (Nat.zero_add k).symm (α.inChart e he w)) =
          α.inChart e he w := by ext u; rfl
    rw [hcast_id]
    simp [cinfZeroForm, hw]
  · rw [(cinfSmulFun ρ hρ α).zero_outside e he w hw,
      (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]

private lemma cinfExtDeriv_cinfSmulFun {k : ℕ} (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : CInfDifferentialForm n M k) :
    cinfExtDeriv n M k (cinfSmulFun ρ hρ α) =
      CInfDifferentialForm.castDeg (by omega : 1 + k = k + 1)
        (cinfWedge n M 1 k (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ)) α) +
      cinfSmulFun ρ hρ (cinfExtDeriv n M k α) := by
  rw [cinfSmulFun_eq_wedge_zeroForm ρ hρ α, cinfExtDeriv_castDeg, cinfExtDeriv_wedge]
  simp only [pow_zero, one_smul, map_add, cinfCastDeg_castDeg]
  congr 1
  rw [cinfSmulFun_eq_wedge_zeroForm ρ hρ (cinfExtDeriv n M k α)]

private lemma cinfHodgeStar_cinfSmulFun (g : KahlerManifoldMetric n M) (k : ℕ) (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : CInfDifferentialForm n M k) :
    cinfHodgeStar g k (cinfSmulFun ρ hρ α) = cinfSmulFun ρ hρ (cinfHodgeStar g k α) := by
  by_cases hk : k ≤ 2 * n
  · ext e he w v
    by_cases hw : w ∈ e.target
    · rw [cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfSmulFun_inChart_of_mem _ _ _ _ hw,
        cinfSmulFun_inChart_of_mem _ _ _ _ hw, cinfHodgeStar_inChart_of_mem hk g _ e he hw,
        map_smul]
    · rw [(cinfHodgeStar g k _).zero_outside e he w hw,
        (cinfSmulFun ρ hρ _).zero_outside e he w hw]
  · simp [cinfHodgeStar, hk]

private lemma cinfDStar_cinfSmulFun (g : KahlerManifoldMetric n M) (k : ℕ) (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : CInfDifferentialForm n M (k + 1)) :
    cinfDStar g k (cinfSmulFun ρ hρ α) =
      cinfSmulFun ρ hρ (cinfDStar g k α) -
      (if hk : k + 1 ≤ 2 * n then
        CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
          (cinfHodgeStar g (2 * n - (k + 1) + 1)
            (CInfDifferentialForm.castDeg (by omega : 1 + (2 * n - (k + 1)) = 2 * n - (k + 1) + 1)
              (cinfWedge n M 1 (2 * n - (k + 1))
                (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ)) (cinfHodgeStar g (k + 1) α))))
      else 0) := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [cinfDStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [cinfHodgeStar_cinfSmulFun, cinfExtDeriv_cinfSmulFun, map_add, map_add,
      cinfHodgeStar_cinfSmulFun, neg_add, map_neg, add_comm]
    have hcast_smul : ∀ {a b : ℕ} (h : a = b) (β : CInfDifferentialForm n M a),
        CInfDifferentialForm.castDeg h (cinfSmulFun ρ hρ β) =
          cinfSmulFun ρ hρ (CInfDifferentialForm.castDeg h β) := fun {_ _} h β ↦ by
      ext e he w v
      by_cases hw : w ∈ e.target
      · rw [CInfDifferentialForm.inChart_castDeg, cinfSmulFun_inChart_of_mem _ _ _ _ hw,
          cinfSmulFun_inChart_of_mem _ _ _ _ hw, CInfDifferentialForm.inChart_castDeg,
          altDomCast_smul_complex]
      · rw [(CInfDifferentialForm.castDeg h _).zero_outside e he w hw,
          (cinfSmulFun ρ hρ _).zero_outside e he w hw]
    rw [hcast_smul]
    abel
  · simp [cinfDStar, hk]

private lemma cinfFormL2Inner_add_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (m : ℕ) (α β : CInfDifferentialForm n M m) :
    (cinfFormL2Inner g m (α + β) (α + β)).re ≤
      2 * (cinfFormL2Inner g m α α).re + 2 * (cinfFormL2Inner g m β β).re := by
  let a : L2PreForm g m := ⟨α⟩
  let b : L2PreForm g m := ⟨β⟩
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  simpa only [L2PreForm.norm_sq_eq, L2PreForm.form_add] using hsq

private lemma cinfFormL2Inner_sub_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (m : ℕ) (α β : CInfDifferentialForm n M m) :
    (cinfFormL2Inner g m (α - β) (α - β)).re ≤
      2 * (cinfFormL2Inner g m α α).re + 2 * (cinfFormL2Inner g m β β).re := by
  rw [sub_eq_add_neg]
  refine (cinfFormL2Inner_add_le g m α (-β)).trans_eq ?_
  have hneg : cinfFormL2Inner g m (-β) (-β) = cinfFormL2Inner g m β β := by
    have h1 : (-β : CInfDifferentialForm n M m) = (-1 : ℂ) • β := (neg_one_smul ℂ β).symm
    rw [h1, cinfFormL2Inner_smul_left, cinfFormL2Inner_smul_right]; simp
  rw [hneg]

/-- **Dirichlet `H¹` Boundedness of Smooth Cutoffs (`dirichletInner_cinfSmulFun_le`)**:
for any smooth real cutoff `ρ : M → ℝ`, `‖ρ α‖_{H¹}² ≤ C * ‖α‖_{H¹}²` uniformly over all
`α : CInfDifferentialForm n M k`! -/
theorem dirichletInner_cinfSmulFun_le [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    ∃ C ≥ 0, ∀ α : CInfDifferentialForm n M k,
      (dirichletInner g k (cinfSmulFun ρ hρ α) (cinfSmulFun ρ hρ α)).re ≤
        C * (dirichletInner g k α α).re := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := cinfFormL2Inner_cinfSmulFun_le g k ρ hρ
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := cinfFormL2Inner_cinfSmulFun_le g (k + 1) ρ hρ
  obtain ⟨Cw₁, hCw₁_nn, hCw₁⟩ :=
    cinfFormL2Inner_wedge_one_le g k (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ))
  cases k with
  | zero =>
    refine ⟨max (2 * C₁) (C₀ + 2 * Cw₁), by positivity, fun α ↦ ?_⟩
    dsimp only [dirichletInner]
    rw [Complex.add_re, Complex.add_re, cinfExtDeriv_cinfSmulFun]
    have hd_le := (cinfFormL2Inner_add_le g 1 _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hCw₁ α) zero_le_two)
        (mul_le_mul_of_nonneg_left (hC₁ (cinfExtDeriv n M 0 α)) zero_le_two))
    have h0_le := hC₀ α
    have hnn1 := cinfFormL2Inner_self_nonneg g (cinfExtDeriv n M 0 α)
    have hnn0 := cinfFormL2Inner_self_nonneg g α
    nlinarith [le_max_left (2 * C₁) (C₀ + 2 * Cw₁), le_max_right (2 * C₁) (C₀ + 2 * Cw₁)]
  | succ k' =>
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := cinfFormL2Inner_cinfSmulFun_le g (k' + 2) ρ hρ
    obtain ⟨Cd, hCd_nn, hCd⟩ := cinfFormL2Inner_cinfSmulFun_le g k' ρ hρ
    obtain ⟨Cw₂, hCw₂_nn, hCw₂⟩ := cinfFormL2Inner_wedge_one_le g (2 * n - (k' + 1))
      (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ))
    refine ⟨max (max (2 * C₂) (2 * Cd)) (C₀ + 2 * Cw₁ + 2 * Cw₂), by positivity, fun α ↦ ?_⟩
    dsimp only [dirichletInner]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
      cinfExtDeriv_cinfSmulFun, cinfDStar_cinfSmulFun]
    have hd_le := (cinfFormL2Inner_add_le g (k' + 2) _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hCw₁ α) zero_le_two)
        (mul_le_mul_of_nonneg_left (hC₂ (cinfExtDeriv n M (k' + 1) α)) zero_le_two))
    have hdstar_err :
        (cinfFormL2Inner g k'
          (if hk : k' + 1 ≤ 2 * n then
            CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')
              (cinfHodgeStar g (2 * n - (k' + 1) + 1)
                (CInfDifferentialForm.castDeg
                  (by omega : 1 + (2 * n - (k' + 1)) = 2 * n - (k' + 1) + 1)
                  (cinfWedge n M 1 (2 * n - (k' + 1))
                    (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ)) (cinfHodgeStar g (k' + 1) α))))
          else 0)
          (if hk : k' + 1 ≤ 2 * n then
            CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k' + 1) + 1) = k')
              (cinfHodgeStar g (2 * n - (k' + 1) + 1)
                (CInfDifferentialForm.castDeg
                  (by omega : 1 + (2 * n - (k' + 1)) = 2 * n - (k' + 1) + 1)
                  (cinfWedge n M 1 (2 * n - (k' + 1))
                    (cinfExtDeriv n M 0 (cinfZeroForm ρ hρ)) (cinfHodgeStar g (k' + 1) α))))
          else 0)).re ≤
        Cw₂ * (cinfFormL2Inner g (k' + 1) α α).re := by
      split_ifs with hk
      · have hcast_in : ∀ {a b : ℕ} (h : a = b) (β : CInfDifferentialForm n M a),
            (cinfFormL2Inner g b (CInfDifferentialForm.castDeg h β)
              (CInfDifferentialForm.castDeg h β)).re = (cinfFormL2Inner g a β β).re := by
          rintro a b rfl β; simp [cinfCastDeg_rfl]
        rw [hcast_in, cinfFormL2Inner_hodgeStar_self g (by omega : 2 * n - (k' + 1) + 1 ≤ 2 * n)]
        exact (hCw₂ (cinfHodgeStar g (k' + 1) α)).trans_eq
          (congrArg (Cw₂ * ·) (cinfFormL2Inner_hodgeStar_self g hk α))
      · rw [cinfFormL2Inner_zero_left, Complex.zero_re]
        exact mul_nonneg hCw₂_nn (cinfFormL2Inner_self_nonneg g α)
    have hds_le := (cinfFormL2Inner_sub_le g k' _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hCd (cinfDStar g k' α)) zero_le_two)
        (mul_le_mul_of_nonneg_left hdstar_err zero_le_two))
    have h0_le := hC₀ α
    have hnn1 := cinfFormL2Inner_self_nonneg g (cinfExtDeriv n M (k' + 1) α)
    have hnn2 := cinfFormL2Inner_self_nonneg g (cinfDStar g k' α)
    have hnn0 := cinfFormL2Inner_self_nonneg g α
    set C := max (max (2 * C₂) (2 * Cd)) (C₀ + 2 * Cw₁ + 2 * Cw₂)
    have hC1 : 2 * C₂ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : 2 * Cd ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC3 : C₀ + 2 * Cw₁ + 2 * Cw₂ ≤ C := le_max_right _ _
    nlinarith

/-- Support preservation for `cinfExtDeriv`, `cinfHodgeStar`, `cinfDStar`, and
`cinfLaplacianDeRham` on closed subsets `K ⊆ M`. -/
private lemma cinfExtDeriv_support_subset {k : ℕ} (α : CInfDifferentialForm n M k)
    {K : Set M} (hK : IsClosed K)
    (hsupp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) :
    ∀ e he w, w ∈ e.target → e.symm w ∉ K → (cinfExtDeriv n M k α).inChart e he w = 0 := by
  intro e he w hw hnotK
  rw [cinfExtDeriv_inChart_of_mem α e he hw]
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Kᶜ) := e.isOpen_inter_preimage_symm hK.isOpen_compl
  have hev : α.inChart e he =ᶠ[𝓝 w] 0 := by
    filter_upwards [hopen.mem_nhds ⟨hw, hnotK⟩] with y ⟨hy1, hy2⟩
    exact hsupp e he y hy1 hy2
  rw [hev.extDeriv_eq]
  ext v
  change extDeriv (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) w v = 0
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

private lemma cinfHodgeStar_support_subset (g : KahlerManifoldMetric n M) {k : ℕ}
    (α : CInfDifferentialForm n M k) {K : Set M}
    (hsupp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) :
    ∀ e he w, w ∈ e.target → e.symm w ∉ K → (cinfHodgeStar g k α).inChart e he w = 0 := by
  intro e he w hw hnotK
  by_cases hk : k ≤ 2 * n
  · rw [cinfHodgeStar_inChart_of_mem hk g α e he hw, hsupp e he w hw hnotK]
    exact map_zero _
  · simp [cinfHodgeStar, hk]

private lemma cinfDStar_support_subset (g : KahlerManifoldMetric n M) {k : ℕ}
    (α : CInfDifferentialForm n M (k + 1)) {K : Set M} (hK : IsClosed K)
    (hsupp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) :
    ∀ e he w, w ∈ e.target → e.symm w ∉ K → (cinfDStar g k α).inChart e he w = 0 := by
  intro e he w hw hnotK
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [cinfDStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    change -(altDomCast _ ((cinfHodgeStar g _ (cinfExtDeriv n M _
      (cinfHodgeStar g (k + 1) α))).inChart e he w)) = 0
    have h1 := cinfHodgeStar_support_subset g α hsupp
    have h2 := cinfExtDeriv_support_subset _ hK h1
    have h3 := cinfHodgeStar_support_subset g _ h2 e he w hw hnotK
    rw [h3, map_zero, neg_zero]
  · simp [cinfDStar, hk]

lemma cinfLaplacianDeRham_support_subset (g : KahlerManifoldMetric n M) {k : ℕ}
    (α : CInfDifferentialForm n M k) {K : Set M} (hK : IsClosed K)
    (hsupp : ∀ e he w, w ∈ e.target → e.symm w ∉ K → α.inChart e he w = 0) :
    ∀ e he w, w ∈ e.target → e.symm w ∉ K →
      (cinfLaplacianDeRham g k α).inChart e he w = 0 := by
  intro e he w hw hnotK
  cases k with
  | zero =>
    exact cinfDStar_support_subset g _ hK (cinfExtDeriv_support_subset α hK hsupp) e he w hw hnotK
  | succ k' =>
    dsimp only [cinfLaplacianDeRham]
    rw [LinearMap.add_apply, CInfDifferentialForm.inChart_add, LinearMap.comp_apply,
      LinearMap.comp_apply,
      cinfExtDeriv_support_subset _ hK (cinfDStar_support_subset g α hK hsupp) e he w hw hnotK,
      cinfDStar_support_subset g _ hK (cinfExtDeriv_support_subset α hK hsupp) e he w hw hnotK,
      add_zero]

/-- Smoothness and compact support of `cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)` when `ρ`
is supported inside a compact subset of a chart `e`. -/
lemma cinfFormInEucChart_cinfSmulFun_smooth_supp [CompactSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r : ℝ}
    (hcb_sub : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r))
    (α : CInfDifferentialForm n M k) :
    ContDiff ℝ ∞ (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)) ∧
    HasCompactSupport (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)) ∧
    tsupport (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)) ⊆ Metric.ball x₀ r := by
  let u := cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)
  let K : Set M := tsupport ρ
  have hK_cpt : IsCompact K :=
    isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
  have hK_sub_src : K ⊆ e.source := hρ_sub.trans (by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact e.map_target (hcb_sub (Metric.ball_subset_closedBall hx)))
  let K_euc : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n).symm '' (e '' K)
  have hK_euc_cpt : IsCompact K_euc :=
    (hK_cpt.image_of_continuousOn (e.continuousOn.mono hK_sub_src)).image
      (eucRealCoordEquiv n).symm.continuous
  have hK_euc_sub : K_euc ⊆ Metric.ball x₀ r := by
    rintro _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
    rcases hρ_sub hyK with ⟨w, ⟨x, hx, rfl⟩, hy⟩
    have hw : eucRealCoordEquiv n x ∈ e.target := hcb_sub (Metric.ball_subset_closedBall hx)
    rw [← hy, e.right_inv hw, (eucRealCoordEquiv n).symm_apply_apply]
    exact hx
  have hsupp_u : Function.support u ⊆ K_euc := by
    intro x hx
    have hu_ne : u x ≠ 0 := hx
    have hxt : eucRealCoordEquiv n x ∈ e.target := by
      by_contra hnot
      apply hu_ne
      dsimp only [u, cinfFormInEucChart]
      rw [(cinfSmulFun ρ hρ α).zero_outside e he _ hnot, map_zero]
    have hρ_ne : ρ (e.symm (eucRealCoordEquiv n x)) ≠ 0 := by
      intro h0
      apply hu_ne
      dsimp only [u, cinfFormInEucChart]
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hxt, h0]
      simp
    refine ⟨eucRealCoordEquiv n x, ⟨e.symm (eucRealCoordEquiv n x), subset_closure hρ_ne,
      e.right_inv hxt⟩, (eucRealCoordEquiv n).symm_apply_apply x⟩
  have htsupp_sub : tsupport u ⊆ K_euc := closure_minimal hsupp_u hK_euc_cpt.isClosed
  refine ⟨?_, IsCompact.of_isClosed_subset hK_euc_cpt isClosed_closure htsupp_sub,
    htsupp_sub.trans hK_euc_sub⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (eucRealCoordEquiv n) ⁻¹' e.target
  · have hcd_on : ContDiffOn ℝ ∞ u ((eucRealCoordEquiv n) ⁻¹' e.target) := by
      let coordR := (altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ
      exact (coordR.contDiff.comp_contDiffOn ((cinfSmulFun ρ hρ α).contDiffOn e he)).comp
        (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hy ↦ hy
    exact hcd_on.contDiffAt ((e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hx)
  · have hnot : x ∉ tsupport u := fun h ↦
      hx (hcb_sub (Metric.ball_subset_closedBall (hK_euc_sub (htsupp_sub h))))
    exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hnot)

/-- **Chart-Local `H¹` Restriction Operator (`chartLocH1`)**:
for any smooth cutoff `ρ` supported in a Gårding ball `Metric.ball x₀ r` of a chart `e`,
maps `ManifoldH1 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 1 1` continuously! -/
def chartLocH1 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r c C₀ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hcb_sub : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (hgard : ∀ (u : EucSpace (2 * n) → AltFiber n k)
      (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
      tsupport u ⊆ Metric.ball x₀ r →
      c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
        (∫ x, ⟪(chartEllipticData g e he k).apply u x,
          cinfChartMetricOp g e he k x (u x)⟫_ℂ).re +
        C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r)) :
    ManifoldH1 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 1 1 :=
  have hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_sub
  let hmA_ex := exists_metricOp_bounds_on_closedBall g e he k hr hcb_r
  let m_A := Classical.choose hmA_ex
  let hmA_pos : 0 < m_A := (Classical.choose_spec hmA_ex).1
  let hA_bnd := (Classical.choose_spec (Classical.choose_spec hmA_ex).2).2
  let hdir_ex := dirichletInner_cinfSmulFun_le g k ρ hρ
  let C_ρ := Classical.choose hdir_ex
  let hCρ_nn : 0 ≤ C_ρ := (Classical.choose_spec hdir_ex).1
  let hCρ := (Classical.choose_spec hdir_ex).2
  let C_tot : ℝ := Real.sqrt (((1 + C₀ / m_A) * C_ρ) / c)
  let pre : H1PreForm g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 1 1 :=
    LinearMap.mkContinuous
      { toFun := fun x : H1PreForm g k ↦
          let hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub x.form
          ccInfToSobolevH 1 1 (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ x.form))
            hsm.1 hsm.2.1
        map_add' := fun x y ↦ by
          dsimp only [ccInfToSobolevH]
          rw [← map_add]
          congr 1; ext z
          simp only [add_apply, HasCompactSupport.toSchwartzMap_toFun]
          dsimp only [cinfFormInEucChart]
          rw [H1PreForm.form_add, map_add, CInfDifferentialForm.inChart_add, map_add]
        map_smul' := fun z x ↦ by
          dsimp only [ccInfToSobolevH, RingHom.id_apply]
          rw [← map_smul]
          congr 1; ext w
          simp only [smul_apply, HasCompactSupport.toSchwartzMap_toFun]
          dsimp only [cinfFormInEucChart]
          rw [H1PreForm.form_smul, map_smul, CInfDifferentialForm.inChart_smul, map_smul] }
      C_tot fun x ↦ by
        let α := cinfSmulFun ρ hρ x.form
        let u := cinfFormInEucChart n k e he α
        have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub x.form
        have hu_cd : ContDiff ℝ ∞ u := hsm.1
        have hu_supp : HasCompactSupport u := hsm.2.1
        have hu_sub : tsupport u ⊆ Metric.ball x₀ r := hsm.2.2
        let K : Set M := tsupport ρ
        have hK_cpt : IsCompact K :=
          isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
        have hK_sub : K ⊆ e.source := hρ_sub.trans (by
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact e.map_target (hcb_r (Metric.ball_subset_closedBall hy)))
        have hα_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K → α.inChart e' he' w = 0 :=
          fun e' he' w hw hnotK ↦ by
            rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw,
              image_eq_zero_of_notMem_tsupport hnotK]; simp
        have hΔα_supp := cinfLaplacianDeRham_support_subset g α hK_cpt.isClosed hα_supp
        -- Relate `∫ ⟪L u, A u⟫.re` to `(cinfFormL2Inner g k (Δ_d α) α).re`:
        have hL_eq : (∫ y, ⟪(chartEllipticData g e he k).apply u y,
              cinfChartMetricOp g e he k y (u y)⟫_ℂ).re =
            (cinfFormL2Inner g k (cinfLaplacianDeRham g k α) α).re := by
          rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g he (cinfLaplacianDeRham g k α) α
            K hK_cpt hK_sub hΔα_supp]
          have hconj_int : (∫ y, ⟪(chartEllipticData g e he k).apply u y,
                cinfChartMetricOp g e he k y (u y)⟫_ℂ) =
              star (∫ y, ⟪u y, cinfChartMetricOp g e he k y
                (cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) y)⟫_ℂ) := by
            have hint_r : Integrable (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y
                (cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) y)⟫_ℂ) volume := by
              have hΔu_cd : ContDiff ℝ ∞
                  (cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α)) := by
                rw [contDiff_iff_contDiffAt]; intro y
                by_cases hy : y ∈ (eucRealCoordEquiv n) ⁻¹' e.target
                · let coordR := (altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ
                  exact ((coordR.contDiff.comp_contDiffOn
                    ((cinfLaplacianDeRham g k α).contDiffOn e he)).comp
                    (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hz ↦ hz).contDiffAt
                    ((e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hy)
                · have hnot : y ∉ tsupport u := fun h ↦
                    hy (hcb_r (Metric.ball_subset_closedBall (hu_sub h)))
                  have hnot2 : ∀ᶠ z in 𝓝 y, cinfFormInEucChart n k e he
                      (cinfLaplacianDeRham g k α) z = 0 := by
                    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
                      (fun hmem ↦ hy (hcb_r hmem))] with z hz
                    by_cases hzt : eucRealCoordEquiv n z ∈ e.target
                    · dsimp only [cinfFormInEucChart]
                      have hnotK : e.symm (eucRealCoordEquiv n z) ∉ K := by
                        intro hmemK
                        rcases hρ_sub hmemK with ⟨w, ⟨q, hq, rfl⟩, hq_eq⟩
                        have hqt : eucRealCoordEquiv n q ∈ e.target :=
                          hcb_r (Metric.ball_subset_closedBall hq)
                        have hzeq : z = q := (eucRealCoordEquiv n).injective
                          (by rw [← e.right_inv hzt, ← hq_eq, e.right_inv hqt])
                        exact hz (hzeq ▸ Metric.ball_subset_closedBall hq)
                      rw [hΔα_supp e he _ hzt hnotK, map_zero]
                    · dsimp only [cinfFormInEucChart]
                      rw [(cinfLaplacianDeRham g k α).zero_outside e he _ hzt, map_zero]
                  exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hnot2
              have hcont : Continuous (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y
                  (cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) y)⟫_ℂ) := by
                rw [continuous_iff_continuousAt]; intro y
                by_cases hy : y ∈ (eucRealCoordEquiv n) ⁻¹' e.target
                · have hnhds :=
                    (e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hy
                  exact hu_cd.continuous.continuousAt.inner
                    (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
                      hnhds).clm_apply hΔu_cd.continuous.continuousAt)
                · have hev : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp
                    (fun h ↦ hy (hcb_r (Metric.ball_subset_closedBall (hu_sub h))))
                  have hev0 : (fun z ↦ ⟪u z, cinfChartMetricOp g e he k z
                      (cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) z)⟫_ℂ) =ᶠ[𝓝 y]
                      0 := by
                    filter_upwards [hev] with z hz; simp [hz]
                  exact continuousAt_const.congr hev0.symm
              exact hcont.integrable_of_hasCompactSupport
                (hu_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
            change _ = Complex.conjCLE.toContinuousLinearMap _
            rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_r]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            by_cases hy : y ∈ tsupport u
            · have hyU : y ∈ (eucRealCoordEquiv n) ⁻¹' e.target :=
                hcb_r (Metric.ball_subset_closedBall (hu_sub hy))
              rw [← cinfLaplacianDeRham_inEucChart_eq_apply g e he k α hyU]
              change ⟪_, _⟫_ℂ = (starRingEnd ℂ) ⟪_, _⟫_ℂ
              rw [inner_conj_symm]
              exact ((cinfChartMetricOp_hermitian_and_pos g e he hyU).1 _ _).symm
            · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hu0]
          rw [hconj_int, Complex.star_def, Complex.conj_re]
        -- Relate `m_A * ‖u‖²_{H^0}` to `(cinfFormL2Inner g k α α).re`:
        have hL2_ge : m_A * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 ≤
            (cinfFormL2Inner g k α α).re := by
          rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g he α α K hK_cpt hK_sub hα_supp]
          have hnorm0 : ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 := by
            have h1 : (‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 : ℝ) =
                (⟪ccInfToSobolevH 0 1 u hu_cd hu_supp,
                  ccInfToSobolevH 0 1 u hu_cd hu_supp⟫_ℂ).re := by
              rw [inner_self_eq_norm_sq_to_K]
              change _ = ((‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ : ℂ) ^ 2).re
              rw [← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h1, inner_ccInfToSobolevH_zero]
            have hint : Integrable (fun y ↦ ⟪u y, u y⟫_ℂ) volume :=
              (hu_cd.continuous.inner hu_cd.continuous).integrable_of_hasCompactSupport
                (hu_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
            rw [show (∫ y, ⟪u y, u y⟫_ℂ).re = Complex.reCLM _ from rfl,
              ← Complex.reCLM.integral_comp_comm hint]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            change (⟪u y, u y⟫_ℂ).re = ‖u y‖ ^ 2
            rw [inner_self_eq_norm_sq_to_K]
            change ((‖u y‖ : ℂ) ^ 2).re = ‖u y‖ ^ 2
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          have hint_A :
              Integrable (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ) volume := by
            have hcont : Continuous (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ) := by
              rw [continuous_iff_continuousAt]; intro y
              by_cases hy : y ∈ (eucRealCoordEquiv n) ⁻¹' e.target
              · have hnhds :=
                  (e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hy
                exact hu_cd.continuous.continuousAt.inner
                  (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
                    hnhds).clm_apply hu_cd.continuous.continuousAt)
              · have hev : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp
                  (fun h ↦ hy (hcb_r (Metric.ball_subset_closedBall (hu_sub h))))
                have hev0 : (fun z ↦ ⟪u z, cinfChartMetricOp g e he k z (u z)⟫_ℂ) =ᶠ[𝓝 y] 0 := by
                  filter_upwards [hev] with z hz; simp [hz]
                exact continuousAt_const.congr hev0.symm
            exact hcont.integrable_of_hasCompactSupport
              (hu_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
          have hint_u2 : Integrable (fun y ↦ ‖u y‖ ^ 2) volume :=
            (hu_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (hu_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
          rw [hnorm0, ← integral_const_mul,
            show (∫ y, ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ).re = Complex.reCLM _ from rfl,
            ← Complex.reCLM.integral_comp_comm hint_A]
          refine integral_mono_ae (hint_u2.const_mul m_A) (Complex.reCLM.integrable_comp hint_A)
            (ae_of_all _ fun y ↦ ?_)
          change m_A * ‖u y‖ ^ 2 ≤ (⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ).re
          by_cases hy : y ∈ tsupport u
          · exact (hA_bnd y (Metric.ball_subset_closedBall (hu_sub hy)) (u y)).1
          · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [hu0]
        have hgard_u := hgard u hu_cd hu_supp hu_sub
        rw [hL_eq] at hgard_u
        have hdir_α : (dirichletInner g k α α).re =
            (cinfFormL2Inner g k (cinfLaplacianDeRham g k α) α).re +
              (cinfFormL2Inner g k α α).re := by
          rw [dirichletInner_eq_laplacian, cinfFormL2Inner_add_left, Complex.add_re]
        have hL2_nn := cinfFormL2Inner_self_nonneg g α
        have hdir_ge_L2 := dirichletInner_self_ge_l2 g k α
        have hstep1 : c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
            (1 + C₀ / m_A) * (dirichletInner g k α α).re := by
          have hC0m : C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 ≤
              (C₀ / m_A) * (cinfFormL2Inner g k α α).re := by
            have hdiv := mul_le_mul_of_nonneg_left hL2_ge (div_nonneg hC₀ hmA_pos.le)
            have heq : (C₀ / m_A) * (m_A * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2) =
                C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 := by
              field_simp [hmA_pos.ne']
            linarith
          have hdiv_nn : 0 ≤ C₀ / m_A := div_nonneg hC₀ hmA_pos.le
          nlinarith
        have hstep2 : ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
            ((((1 + C₀ / m_A) * C_ρ) / c)) * ‖x‖ ^ 2 := by
          rw [H1PreForm.norm_sq_eq]
          have h1 : c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
              ((1 + C₀ / m_A) * C_ρ) * (dirichletInner g k x.form x.form).re := by
            have := mul_le_mul_of_nonneg_left (hCρ x.form) (show 0 ≤ 1 + C₀ / m_A by positivity)
            linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith
        have hCtot_sq : C_tot ^ 2 = ((1 + C₀ / m_A) * C_ρ) / c :=
          Real.sq_sqrt (by positivity)
        have hsq : ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤ (C_tot * ‖x‖) ^ 2 := by
          rw [mul_pow, hCtot_sq]; exact hstep2
        change ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ≤ C_tot * ‖x‖
        have hCtot_nn : 0 ≤ C_tot := Real.sqrt_nonneg _
        nlinarith [norm_nonneg (ccInfToSobolevH 1 1 u hu_cd hu_supp),
          mul_nonneg hCtot_nn (norm_nonneg x)]
  pre.fromCompletion

lemma chartLocH1_smoothToH1 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r c C₀ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hcb_sub : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (hgard : ∀ (u : EucSpace (2 * n) → AltFiber n k)
      (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
      tsupport u ⊆ Metric.ball x₀ r →
      c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
        (∫ x, ⟪(chartEllipticData g e he k).apply u x,
          cinfChartMetricOp g e he k x (u x)⟫_ℂ).re +
        C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r))
    (α : CInfDifferentialForm n M k) :
    let hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_sub
    let hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub α
    chartLocH1 g e he k hr hc hC₀ hcb_sub hgard ρ hρ hρ_sub (smoothToH1 g k α) =
      ccInfToSobolevH 1 1 (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)) hsm.1 hsm.2.1 := by
  dsimp only [chartLocH1, smoothToH1, LinearMap.coe_mk, AddHom.coe_mk]
  exact ContinuousLinearMap.fromCompletion_apply_coe _ (⟨α⟩ : H1PreForm g k)

/-- **Chart-Local `L²` Restriction Operator (`chartLocL2`)**:
for any smooth cutoff `ρ` supported in a chart ball `Metric.ball x₀ r`,
maps `ManifoldL2 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 0 1` continuously! -/
def chartLocL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r : ℝ} (hr : 0 < r)
    (hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r)) :
    ManifoldL2 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 0 1 :=
  let hmA_ex := exists_metricOp_bounds_on_closedBall g e he k hr hcb_r
  let m_A := Classical.choose hmA_ex
  let hmA_pos : 0 < m_A := (Classical.choose_spec hmA_ex).1
  let hA_bnd := (Classical.choose_spec (Classical.choose_spec hmA_ex).2).2
  let hsmul_ex := cinfFormL2Inner_cinfSmulFun_le g k ρ hρ
  let C_ρ := Classical.choose hsmul_ex
  let hCρ_nn : 0 ≤ C_ρ := (Classical.choose_spec hsmul_ex).1
  let hCρ := (Classical.choose_spec hsmul_ex).2
  let C_tot : ℝ := Real.sqrt (C_ρ / m_A)
  let pre : L2PreForm g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 0 1 :=
    LinearMap.mkContinuous
      { toFun := fun x : L2PreForm g k ↦
          let hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub x.form
          ccInfToSobolevH 0 1 (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ x.form))
            hsm.1 hsm.2.1
        map_add' := fun x y ↦ by
          dsimp only [ccInfToSobolevH]
          rw [← map_add]
          congr 1; ext z
          simp only [add_apply, HasCompactSupport.toSchwartzMap_toFun]
          dsimp only [cinfFormInEucChart]
          rw [L2PreForm.form_add, map_add, CInfDifferentialForm.inChart_add, map_add]
        map_smul' := fun z x ↦ by
          dsimp only [ccInfToSobolevH, RingHom.id_apply]
          rw [← map_smul]
          congr 1; ext w
          simp only [smul_apply, HasCompactSupport.toSchwartzMap_toFun]
          dsimp only [cinfFormInEucChart]
          rw [L2PreForm.form_smul, map_smul, CInfDifferentialForm.inChart_smul, map_smul] }
      C_tot fun x ↦ by
        let α := cinfSmulFun ρ hρ x.form
        let u := cinfFormInEucChart n k e he α
        have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub x.form
        have hu_cd := hsm.1
        have hu_supp := hsm.2.1
        have hu_sub := hsm.2.2
        let K : Set M := tsupport ρ
        have hK_cpt : IsCompact K :=
          isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
        have hK_sub : K ⊆ e.source := hρ_sub.trans (by
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact e.map_target (hcb_r (Metric.ball_subset_closedBall hy)))
        have hα_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K → α.inChart e' he' w = 0 :=
          fun e' he' w hw hnotK ↦ by
            rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw,
              image_eq_zero_of_notMem_tsupport hnotK]; simp
        have hL2_ge : m_A * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 ≤
            (cinfFormL2Inner g k α α).re := by
          rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g he α α K hK_cpt hK_sub hα_supp]
          have hnorm0 : ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 := by
            have h1 : (‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 : ℝ) =
                (⟪ccInfToSobolevH 0 1 u hu_cd hu_supp,
                  ccInfToSobolevH 0 1 u hu_cd hu_supp⟫_ℂ).re := by
              rw [inner_self_eq_norm_sq_to_K]
              change _ = ((‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ : ℂ) ^ 2).re
              rw [← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h1, inner_ccInfToSobolevH_zero]
            have hint : Integrable (fun y ↦ ⟪u y, u y⟫_ℂ) volume :=
              (hu_cd.continuous.inner hu_cd.continuous).integrable_of_hasCompactSupport
                (hu_supp.mono fun y hy h0 ↦ hy (by have hu0 : u y = 0 := h0; simp [hu0]))
            rw [show (∫ y, ⟪u y, u y⟫_ℂ).re = Complex.reCLM _ from rfl,
              ← Complex.reCLM.integral_comp_comm hint]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            change (⟪u y, u y⟫_ℂ).re = ‖u y‖ ^ 2
            rw [inner_self_eq_norm_sq_to_K]
            change ((‖u y‖ : ℂ) ^ 2).re = ‖u y‖ ^ 2
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          have hint_A :
              Integrable (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ) volume := by
            have hcont : Continuous (fun y ↦ ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ) := by
              rw [continuous_iff_continuousAt]; intro y
              by_cases hy : y ∈ (eucRealCoordEquiv n) ⁻¹' e.target
              · have hnhds :=
                  (e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hy
                exact hu_cd.continuous.continuousAt.inner
                  (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
                    hnhds).clm_apply hu_cd.continuous.continuousAt)
              · have hev : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp
                  (fun h ↦ hy (hcb_r (Metric.ball_subset_closedBall (hu_sub h))))
                have hev0 : (fun z ↦ ⟪u z, cinfChartMetricOp g e he k z (u z)⟫_ℂ) =ᶠ[𝓝 y] 0 := by
                  filter_upwards [hev] with z hz; simp [hz]
                exact continuousAt_const.congr hev0.symm
            exact hcont.integrable_of_hasCompactSupport
              (hu_supp.mono fun y hy h0 ↦ hy (by have hu0 : u y = 0 := h0; simp [hu0]))
          have hint_u2 : Integrable (fun y ↦ ‖u y‖ ^ 2) volume :=
            (hu_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (hu_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
          rw [hnorm0, ← integral_const_mul,
            show (∫ y, ⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ).re = Complex.reCLM _ from rfl,
            ← Complex.reCLM.integral_comp_comm hint_A]
          refine integral_mono_ae (hint_u2.const_mul m_A) (Complex.reCLM.integrable_comp hint_A)
            (ae_of_all _ fun y ↦ ?_)
          change m_A * ‖u y‖ ^ 2 ≤ (⟪u y, cinfChartMetricOp g e he k y (u y)⟫_ℂ).re
          by_cases hy : y ∈ tsupport u
          · exact (hA_bnd y (Metric.ball_subset_closedBall (hu_sub hy)) (u y)).1
          · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [hu0]
        have hstep : ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 ≤ (C_ρ / m_A) * ‖x‖ ^ 2 := by
          rw [L2PreForm.norm_sq_eq, div_mul_eq_mul_div, le_div_iff₀ hmA_pos]
          linarith [hCρ x.form]
        have hsq : ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 ≤ (C_tot * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hstep
        change ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ≤ C_tot * ‖x‖
        have hCtot_nn : 0 ≤ C_tot := Real.sqrt_nonneg _
        nlinarith [norm_nonneg (ccInfToSobolevH 0 1 u hu_cd hu_supp),
          mul_nonneg hCtot_nn (norm_nonneg x)]
  pre.fromCompletion

lemma chartLocL2_smoothToL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r : ℝ} (hr : 0 < r)
    (hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r))
    (α : CInfDifferentialForm n M k) :
    let hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub α
    chartLocL2 g e he k hr hcb_r ρ hρ hρ_sub (smoothToL2 g k α) =
      ccInfToSobolevH 0 1 (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)) hsm.1 hsm.2.1 := by
  dsimp only [chartLocL2, smoothToL2, LinearMap.coe_mk, AddHom.coe_mk]
  exact ContinuousLinearMap.fromCompletion_apply_coe _ (⟨α⟩ : L2PreForm g k)

/-- **Global Rellich–Kondrachov Compactness Theorem (`isCompactOperator_manifoldH1ToL2`)**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` and EVERY degree `k : ℕ`, the canonical
embedding `manifoldH1ToL2 g k : ManifoldH1 g k →L[ℂ] ManifoldL2 g k` is a **compact operator**! -/
theorem isCompactOperator_manifoldH1ToL2 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    IsCompactOperator (manifoldH1ToL2 g k) := by
  classical
  have : IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M := isManifold_real_infty n M
  -- Step 1: Cover `M` by finitely many weighted-Gårding balls `U_i = e_i⁻¹(ball x_i r_i)`:
  have hcov_pt : ∀ p : M, ∃ (e : OpenPartialHomeomorph M (Fin n → ℂ))
      (he : e ∈ atlas (Fin n → ℂ) M) (x₀ : EucSpace (2 * n)) (r c C₀ : ℝ),
      0 < r ∧ 0 < c ∧ 0 ≤ C₀ ∧
      Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target ∧
      p ∈ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r) ∧
      (∀ (u : EucSpace (2 * n) → AltFiber n k)
        (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
        tsupport u ⊆ Metric.ball x₀ r →
        c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
          (∫ x, ⟪(chartEllipticData g e he k).apply u x,
            cinfChartMetricOp g e he k x (u x)⟫_ℂ).re +
          C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2) := fun p ↦ by
    let e := chartAt (Fin n → ℂ) p
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    let x₀ : EucSpace (2 * n) := (eucRealCoordEquiv n).symm (e p)
    have hx₀ : x₀ ∈ (eucRealCoordEquiv n) ⁻¹' e.target := by
      change eucRealCoordEquiv n ((eucRealCoordEquiv n).symm (e p)) ∈ e.target
      rw [(eucRealCoordEquiv n).apply_symm_apply]
      exact e.map_source (mem_chart_source _ _)
    obtain ⟨r, hr, c, hc, C₀, hC₀, hcb, hgard⟩ :=
      weighted_local_garding_inequality g e he k hx₀
    refine ⟨e, he, x₀, r, c, C₀, hr, hc, hC₀, hcb, ?_, hgard⟩
    refine ⟨e p, ⟨x₀, Metric.mem_ball_self hr, (eucRealCoordEquiv n).apply_symm_apply _⟩,
      e.left_inv (mem_chart_source _ _)⟩
  choose ePt hePt xPt rPt cPt C0Pt hrPt hcPt hC0Pt hcbPt hpIn hgardPt using hcov_pt
  let U_pt : M → Set M := fun p ↦
    (ePt p).symm '' (eucRealCoordEquiv n '' Metric.ball (xPt p) (rPt p))
  have hU_open : ∀ p : M, IsOpen (U_pt p) := fun p ↦ by
    have hball_sub : eucRealCoordEquiv n '' Metric.ball (xPt p) (rPt p) ⊆ (ePt p).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact hcbPt p (Metric.closedBall_subset_closedBall (by linarith [hrPt p])
        (Metric.ball_subset_closedBall hx))
    have hball_open : IsOpen (eucRealCoordEquiv n '' Metric.ball (xPt p) (rPt p)) :=
      (eucRealCoordEquiv n).toHomeomorph.isOpenMap _ Metric.isOpen_ball
    have hEq : U_pt p = (ePt p).source ∩ (ePt p) ⁻¹'
        (eucRealCoordEquiv n '' Metric.ball (xPt p) (rPt p)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(ePt p).map_target (hball_sub hw),
          by simpa [(ePt p).right_inv (hball_sub hw)] using hw⟩
      · rintro ⟨hy, hwy⟩
        exact ⟨ePt p y, hwy, (ePt p).left_inv hy⟩
    rw [hEq]
    exact (ePt p).continuousOn.isOpen_inter_preimage (ePt p).open_source hball_open
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U_pt hU_open
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpIn p⟩)
  let N := F.card
  let idx : Fin N ≃ {p : M // p ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let U_fin : Fin N → Set M := fun i ↦ U_pt (idx i).val
  have hU_fin_open : ∀ i, IsOpen (U_fin i) := fun i ↦ hU_open _
  have hU_fin_cov : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U_fin i := fun y hy ↦ by
    have h1 := hF_cov hy
    rw [Set.mem_iUnion₂] at h1
    obtain ⟨p, hpF, hyp⟩ := h1
    exact Set.mem_iUnion.mpr ⟨idx.symm ⟨p, hpF⟩, by simpa [U_fin] using hyp⟩
  -- Step 2: Subordinate smooth partition of unity indexed by `Fin N`:
  obtain ⟨fP, hfP_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Fin n → ℂ))
    isClosed_univ U_fin hU_fin_open hU_fin_cov
  have hρ_cd : ∀ (i : Fin N) (e : OpenPartialHomeomorph M (Fin n → ℂ)),
      e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ ((fP i) ∘ e.symm) e.target := fun i e he w hw ↦ by
    let y : M := e.symm w
    let c := chartAt (Fin n → ℂ) y
    have hc : c ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hfx : ContDiffOn ℝ ∞ ((fP i) ∘ c.symm) c.target := by
      have h0 := (contMDiff_iff.mp (fP i).contMDiff).2 y (fP i y)
      simpa [c, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id,
        Set.inter_univ, Set.univ_inter] using h0
    have htr : ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source :=
      (chartTransition_contDiffOn_real he hc).of_le (by simp)
    have hmem_tr : w ∈ (e.symm.trans c).source := ⟨hw, mem_chart_source _ _⟩
    have hev : ((fP i) ∘ e.symm) =ᶠ[𝓝 w] ((fP i) ∘ c.symm) ∘ (e.symm.trans c) := by
      filter_upwards [(e.symm.trans c).open_source.mem_nhds hmem_tr] with z hz
      have hzc : e.symm z ∈ c.source := hz.2
      change fP i (e.symm z) = fP i (c.symm (c (e.symm z)))
      rw [c.left_inv hzc]
    exact (((hfx.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))).comp w
      (htr.contDiffAt ((e.symm.trans c).open_source.mem_nhds hmem_tr))).congr_of_eventuallyEq
      hev).contDiffWithinAt
  -- Step 3: Build `locH1 i`, `locL2 i`, and prove compactness of `locL2 i ∘ ι` via Rellich:
  let hcb_r : ∀ i : Fin N, Metric.closedBall (xPt (idx i).val) (rPt (idx i).val) ⊆
      (eucRealCoordEquiv n) ⁻¹' (ePt (idx i).val).target := fun i ↦
    (Metric.closedBall_subset_closedBall (by linarith [hrPt (idx i).val])).trans (hcbPt _)
  let locH1 : Fin N → (ManifoldH1 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 1 1) := fun i ↦
    chartLocH1 g (ePt (idx i).val) (hePt _) k (hrPt _) (hcPt _) (hC0Pt _) (hcbPt _) (hgardPt _)
      (fP i) (hρ_cd i) (hfP_sub i)
  let locL2 : Fin N → (ManifoldL2 g k →L[ℂ] SobolevH (2 * n) (AltFiber n k) 0 1) := fun i ↦
    chartLocL2 g (ePt (idx i).val) (hePt _) k (hrPt _) (hcb_r i) (fP i) (hρ_cd i) (hfP_sub i)
  have hcomp_i : ∀ i : Fin N, IsCompactOperator ((locL2 i).comp (manifoldH1ToL2 g k)) := fun i ↦ by
    let p := (idx i).val
    let χb : ContDiffBump (xPt p) := ⟨rPt p, 3 * rPt p / 2, hrPt p, by linarith [hrPt p]⟩
    let χC : EucSpace (2 * n) → ℂ := fun x ↦ (χb x : ℂ)
    have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp χb.contDiff
    have hχC_supp : HasCompactSupport χC :=
      χb.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [χC, h0])
    let T_rel : SobolevH (2 * n) (AltFiber n k) 1 1 →L[ℂ] SobolevH (2 * n) (AltFiber n k) 0 1 :=
      (sobolevEmbed (m := 2 * n) (V := AltFiber n k) (lam := 1) 1 0 (by omega)).comp
        (sobolevMul (scalarMulOp (AltFiber n k) χC) (scalarMulOp_contDiff hχC_cd)
          (scalarMulOp_hasCompactSupport hχC_supp) 1 1)
    have hT_cpt : IsCompactOperator T_rel :=
      rellich_kondrachov_compact (m := 2 * n) (V := AltFiber n k) χC hχC_cd hχC_supp 0 le_rfl 1
    have hfactor : (locL2 i).comp (manifoldH1ToL2 g k) = T_rel.comp (locH1 i) := by
      apply ContinuousLinearMap.ext
      intro u
      refine DenseRange.induction_on (smoothToH1_denseRange g k) u
        (isClosed_eq ((locL2 i).comp (manifoldH1ToL2 g k)).continuous
          (T_rel.comp (locH1 i)).continuous)
        fun α ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, manifoldH1ToL2_smoothToH1]
      rw [chartLocL2_smoothToL2, chartLocH1_smoothToH1]
      dsimp only [T_rel, ContinuousLinearMap.comp_apply]
      let hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp (ePt p) (hePt p) k (hcb_r i)
        (fP i) (hρ_cd i) (hfP_sub i) α
      let v := cinfFormInEucChart n k (ePt p) (hePt p) (cinfSmulFun (fP i) (hρ_cd i) α)
      have hmul_eq : sobolevMul (scalarMulOp (AltFiber n k) χC) (scalarMulOp_contDiff hχC_cd)
          (scalarMulOp_hasCompactSupport hχC_supp) 1 1 (ccInfToSobolevH 1 1 v hsm.1 hsm.2.1) =
          ccInfToSobolevH 1 1 v hsm.1 hsm.2.1 := by
        have hv_eq : (fun x ↦ scalarMulOp (AltFiber n k) χC x (v x)) = v := by
          funext x
          by_cases hx : x ∈ tsupport v
          · have h1 : χb x = 1 :=
              χb.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsm.2.2 hx))
            simp [scalarMulOp, χC, h1]
          · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp [hv0]
        change sobolevMul _ _ _ 1 1 (schwartzFourierToSobolevH 1 1 (hsm.2.1.toSchwartzMap hsm.1)) =
          schwartzFourierToSobolevH 1 1 (hsm.2.1.toSchwartzMap hsm.1)
        rw [sobolevMul_schwartzFourier]
        congr 1
        apply SchwartzMap.ext
        intro x
        simp only [mulSchwartz_apply, HasCompactSupport.toSchwartzMap_toFun]
        exact congrFun hv_eq x
      rw [hmul_eq, sobolevEmbed_ccInfToSobolevH]
    rw [hfactor]
    exact hT_cpt.comp_clm (locH1 i)
  -- Step 4: Uniform upper bound `‖smoothToL2 α‖ ≤ C_inv * ∑ i, ‖locL2 i (smoothToL2 α)‖`:
  have hM_ex : ∀ i : Fin N, ∃ M_i > 0, ∀ α : CInfDifferentialForm n M k,
      ‖smoothToL2 g k (cinfSmulFun (fP i) (hρ_cd i) α)‖ ≤
        M_i * ‖locL2 i (smoothToL2 g k α)‖ := fun i ↦ by
    let p := (idx i).val
    obtain ⟨_, _, M_A, hMA_pos, hA_bnd⟩ :=
      exists_metricOp_bounds_on_closedBall g (ePt p) (hePt p) k (hrPt p) (hcb_r i)
    refine ⟨Real.sqrt M_A, Real.sqrt_pos.mpr hMA_pos, fun α ↦ ?_⟩
    rw [chartLocL2_smoothToL2]
    let β := cinfSmulFun (fP i) (hρ_cd i) α
    let u := cinfFormInEucChart n k (ePt p) (hePt p) β
    have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp (ePt p) (hePt p) k (hcb_r i)
      (fP i) (hρ_cd i) (hfP_sub i) α
    let K : Set M := tsupport (fP i)
    have hK_cpt : IsCompact K :=
      isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
    have hK_sub : K ⊆ (ePt p).source := (hfP_sub i).trans (by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (ePt p).map_target (hcb_r i (Metric.ball_subset_closedBall hy)))
    have hβ_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K → β.inChart e' he' w = 0 :=
      fun e' he' w hw hnotK ↦ by
        rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw, image_eq_zero_of_notMem_tsupport hnotK]; simp
    have hsq : ‖smoothToL2 g k β‖ ^ 2 ≤ M_A * ‖ccInfToSobolevH 0 1 u hsm.1 hsm.2.1‖ ^ 2 := by
      rw [norm_smoothToL2_sq, cinfFormL2Inner_eq_eucIntegral_of_support_subset g (hePt p) β β
        K hK_cpt hK_sub hβ_supp]
      have hnorm0 : ‖ccInfToSobolevH 0 1 u hsm.1 hsm.2.1‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 := by
        have h1 : (‖ccInfToSobolevH 0 1 u hsm.1 hsm.2.1‖ ^ 2 : ℝ) =
            (⟪ccInfToSobolevH 0 1 u hsm.1 hsm.2.1, ccInfToSobolevH 0 1 u hsm.1 hsm.2.1⟫_ℂ).re := by
          rw [inner_self_eq_norm_sq_to_K]
          change _ = ((‖ccInfToSobolevH 0 1 u hsm.1 hsm.2.1‖ : ℂ) ^ 2).re
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h1, inner_ccInfToSobolevH_zero]
        have hint : Integrable (fun y ↦ ⟪u y, u y⟫_ℂ) volume :=
          (hsm.1.continuous.inner hsm.1.continuous).integrable_of_hasCompactSupport
            (hsm.2.1.mono fun y hy h0 ↦ hy (by change u y = 0 at h0; simp [h0]))
        rw [show (∫ y, ⟪u y, u y⟫_ℂ).re = Complex.reCLM _ from rfl,
          ← Complex.reCLM.integral_comp_comm hint]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        change (⟪u y, u y⟫_ℂ).re = ‖u y‖ ^ 2
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖u y‖ : ℂ) ^ 2).re = ‖u y‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hint_A : Integrable (fun y ↦ ⟪u y, cinfChartMetricOp g (ePt p) (hePt p) k y (u y)⟫_ℂ)
          volume := by
        have hcont :
            Continuous (fun y ↦ ⟪u y, cinfChartMetricOp g (ePt p) (hePt p) k y (u y)⟫_ℂ) := by
          rw [continuous_iff_continuousAt]; intro y
          by_cases hy : y ∈ (eucRealCoordEquiv n) ⁻¹' (ePt p).target
          · have hnhds :=
              ((ePt p).open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds hy
            exact hsm.1.continuous.continuousAt.inner
              (((contDiffOn_cinfChartMetricOp g (ePt p) (hePt p)).continuousOn.continuousAt
                hnhds).clm_apply hsm.1.continuous.continuousAt)
          · have hev : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp
              (fun h ↦ hy (hcb_r i (Metric.ball_subset_closedBall (hsm.2.2 h))))
            have hev0 :
                (fun z ↦ ⟪u z, cinfChartMetricOp g (ePt p) (hePt p) k z (u z)⟫_ℂ) =ᶠ[𝓝 y] 0 := by
              filter_upwards [hev] with z hz; simp [hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont.integrable_of_hasCompactSupport
          (hsm.2.1.mono fun y hy h0 ↦ hy (by have hu0 : u y = 0 := h0; simp [hu0]))
      have hint_u2 : Integrable (fun y ↦ ‖u y‖ ^ 2) volume :=
        (hsm.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (hsm.2.1.mono fun y hy h0 ↦ hy (by simp [h0]))
      rw [hnorm0, ← integral_const_mul,
        show (∫ y, ⟪u y, cinfChartMetricOp g (ePt p) (hePt p) k y (u y)⟫_ℂ).re =
          Complex.reCLM _ from rfl, ← Complex.reCLM.integral_comp_comm hint_A]
      refine integral_mono_ae (Complex.reCLM.integrable_comp hint_A) (hint_u2.const_mul M_A)
        (ae_of_all _ fun y ↦ ?_)
      change (⟪u y, cinfChartMetricOp g (ePt p) (hePt p) k y (u y)⟫_ℂ).re ≤ M_A * ‖u y‖ ^ 2
      by_cases hy : y ∈ tsupport u
      · exact (hA_bnd y (Metric.ball_subset_closedBall (hsm.2.2 hy)) (u y)).2.1
      · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hu0]
    have hsq' : ‖smoothToL2 g k β‖ ^ 2 ≤
        (Real.sqrt M_A * ‖ccInfToSobolevH 0 1 u hsm.1 hsm.2.1‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hMA_pos.le]; exact hsq
    nlinarith [norm_nonneg (smoothToL2 g k β),
      mul_nonneg (Real.sqrt_nonneg M_A) (norm_nonneg (ccInfToSobolevH 0 1 u hsm.1 hsm.2.1))]
  choose M_i hMi_pos hMi using hM_ex
  set C_inv : ℝ := 1 + ∑ i : Fin N, M_i i
  have hCinv_pos : 0 < C_inv := by
    have : 0 ≤ ∑ i : Fin N, M_i i := Finset.sum_nonneg fun i _ ↦ (hMi_pos i).le
    linarith
  have hL2_anti : ∀ v : ManifoldL2 g k, ‖v‖ ≤ ∑ i : Fin N, M_i i * ‖locL2 i v‖ := fun v ↦ by
    refine DenseRange.induction_on (smoothToL2_denseRange g k) v
      (isClosed_le continuous_norm (by fun_prop)) fun α ↦ ?_
    have hsum_α : ∑ i : Fin N, cinfSmulFun (fP i) (hρ_cd i) α = α := by
      ext e he w v'
      by_cases hw : w ∈ e.target
      · rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
        have hterm : ∀ i : Fin N, (cinfSmulFun (fP i) (hρ_cd i) α).inChart e he w v' =
            (fP i (e.symm w) : ℂ) * α.inChart e he w v' := fun i ↦ by
          rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]; rfl
        simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
        have h1 : ∑ i : Fin N, fP i (e.symm w) = 1 := by
          have := fP.sum_eq_one (Set.mem_univ (e.symm w))
          rwa [finsum_eq_sum_of_fintype] at this
        rw [h1, Complex.ofReal_one, one_mul]
      · rw [CInfDifferentialForm.inChart_sum, α.zero_outside e he w hw]
        simp [fun i ↦ (cinfSmulFun (fP i) (hρ_cd i) α).zero_outside e he w hw]
    have h1 : smoothToL2 g k α = ∑ i : Fin N, smoothToL2 g k (cinfSmulFun (fP i) (hρ_cd i) α) := by
      rw [← map_sum, hsum_α]
    conv_lhs => rw [h1]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hMi i α)
  -- Step 5: Conclude `IsCompactOperator (manifoldH1ToL2 g k)` via total boundedness!
  change IsCompactOperator ⇑(manifoldH1ToL2 g k : ManifoldH1 g k →ₗ[ℂ] ManifoldL2 g k)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (manifoldH1ToL2 g k : ManifoldH1 g k →ₗ[ℂ] ManifoldL2 g k) zero_lt_one]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ : ℝ := ε / (2 * C_inv)
  have hδ_pos : 0 < δ := by positivity
  -- Cover each compact image `(locL2 i ∘ ι) '' closedBall 0 1` by a finite `δ`-net:
  have hnet_i : ∀ i : Fin N, ∃ s : Finset (SobolevH (2 * n) (AltFiber n k) 0 1),
      ((locL2 i).comp (manifoldH1ToL2 g k)) '' Metric.closedBall 0 1 ⊆
        ⋃ y ∈ s, Metric.ball y δ := fun i ↦ by
    have hcpt := (hcomp_i i).isCompact_closure_image_closedBall 1
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
      (hcpt.totallyBounded.subset subset_closure) δ hδ_pos
    exact ⟨ht_fin.toFinset, ht_cov.trans (by
      intro z hz; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset] at hz ⊢; exact hz)⟩
  choose s_i hs_i using hnet_i
  -- Product of the finite nets `s_i` is finite; snap each tuple back to `closedBall 0 1`:
  let S_prod : Finset (∀ i : Fin N, SobolevH (2 * n) (AltFiber n k) 0 1) :=
    Fintype.piFinset s_i
  let snap : (∀ i : Fin N, SobolevH (2 * n) (AltFiber n k) 0 1) → ManifoldH1 g k := fun y ↦
    if h : ∃ u ∈ Metric.closedBall (0 : ManifoldH1 g k) 1,
        ∀ i : Fin N, dist (locL2 i (manifoldH1ToL2 g k u)) (y i) < δ then
      Classical.choose h
    else 0
  refine ⟨(fun y ↦ manifoldH1ToL2 g k (snap y)) '' (S_prod : Set _),
    S_prod.finite_toSet.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hex_y : ∀ i : Fin N, ∃ y ∈ s_i i, dist (locL2 i (manifoldH1ToL2 g k u)) y < δ := fun i ↦ by
    have hmem := hs_i i ⟨u, hu, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    simpa [ContinuousLinearMap.comp_apply] using hmem
  choose y hy_mem hy_dist using hex_y
  have hy_prod : y ∈ (S_prod : Set _) := by
    simp only [S_prod, Finset.mem_coe, Fintype.mem_piFinset]; exact hy_mem
  refine Set.mem_iUnion₂.mpr ⟨manifoldH1ToL2 g k (snap y),
    Set.mem_image_of_mem _ hy_prod, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖manifoldH1ToL2 g k u - manifoldH1ToL2 g k (snap y)‖ < ε
  rw [← map_sub]
  have hex_u : ∃ v ∈ Metric.closedBall (0 : ManifoldH1 g k) 1,
      ∀ i : Fin N, dist (locL2 i (manifoldH1ToL2 g k v)) (y i) < δ := ⟨u, hu, hy_dist⟩
  have hsnap_dist : ∀ i : Fin N,
      dist (locL2 i (manifoldH1ToL2 g k (snap y))) (y i) < δ := fun i ↦ by
    dsimp only [snap]; simp only [hex_u, ↓reduceDIte]
    exact (Classical.choose_spec hex_u).2 i
  have hdiff_i : ∀ i : Fin N, ‖locL2 i (manifoldH1ToL2 g k (u - snap y))‖ < 2 * δ := fun i ↦ by
    rw [map_sub, map_sub, ← dist_eq_norm]
    calc dist (locL2 i (manifoldH1ToL2 g k u)) (locL2 i (manifoldH1ToL2 g k (snap y)))
        ≤ dist (locL2 i (manifoldH1ToL2 g k u)) (y i) +
            dist (y i) (locL2 i (manifoldH1ToL2 g k (snap y))) := dist_triangle _ _ _
      _ = dist (locL2 i (manifoldH1ToL2 g k u)) (y i) +
            dist (locL2 i (manifoldH1ToL2 g k (snap y))) (y i) := by rw [dist_comm (y i)]
      _ < δ + δ := add_lt_add (hy_dist i) (hsnap_dist i)
      _ = 2 * δ := by ring
  calc ‖manifoldH1ToL2 g k (u - snap y)‖
      ≤ ∑ i : Fin N, M_i i * ‖locL2 i (manifoldH1ToL2 g k (u - snap y))‖ := hL2_anti _
    _ ≤ ∑ i : Fin N, M_i i * (2 * δ) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hdiff_i i).le (hMi_pos i).le
    _ = (∑ i : Fin N, M_i i) * (2 * δ) := (Finset.sum_mul ..).symm
    _ < C_inv * (2 * δ) := by
        dsimp only [C_inv]
        nlinarith [hδ_pos]
    _ = ε := by dsimp only [δ]; field_simp [hCinv_pos.ne']

end LocalGardingAndRellich

-- === BÖLÜM 3: Riesz Çözücüsü R = (Δ_d + 1)⁻¹, Kompakt K ve Fredholm Alternatifi ===

section ResolventAndFredholm

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
  [CompactSpace M] [T2Space M]

/-- Riesz resolvent `R = (Δ_d + 1)⁻¹ : ManifoldL2 g k →L[ℂ] ManifoldH1 g k` characterized by
`⟪resolventH1 g k f, v⟫_{H¹} = ⟪f, manifoldH1ToL2 g k v⟫_{L²}` for all `f ∈ L²` and `v ∈ H¹`. -/
def resolventH1 (g : KahlerManifoldMetric n M) (k : ℕ) :
    ManifoldL2 g k →L[ℂ] ManifoldH1 g k :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (InnerProductSpace.toDual ℂ (ManifoldH1 g k)).symm
          ((InnerProductSpace.toDual ℂ (ManifoldL2 g k) f).comp (manifoldH1ToL2 g k))
      map_add' := fun f₁ f₂ ↦ by
        have hcomp :
            (InnerProductSpace.toDual ℂ (ManifoldL2 g k) (f₁ + f₂)).comp (manifoldH1ToL2 g k) =
            (InnerProductSpace.toDual ℂ (ManifoldL2 g k) f₁).comp (manifoldH1ToL2 g k) +
            (InnerProductSpace.toDual ℂ (ManifoldL2 g k) f₂).comp (manifoldH1ToL2 g k) := by
          ext v; simp [InnerProductSpace.toDual_apply_apply]
        rw [hcomp, map_add]
      map_smul' := fun c f ↦ by
        have hcomp :
            (InnerProductSpace.toDual ℂ (ManifoldL2 g k) (c • f)).comp (manifoldH1ToL2 g k) =
            star c • ((InnerProductSpace.toDual ℂ (ManifoldL2 g k) f).comp
              (manifoldH1ToL2 g k)) := by
          ext v; simp [InnerProductSpace.toDual_apply_apply, inner_smul_left]
        rw [hcomp, map_smulₛₗ]
        simp }
    1 fun f ↦ by
      rw [one_mul]
      change ‖(InnerProductSpace.toDual ℂ (ManifoldH1 g k)).symm
        ((InnerProductSpace.toDual ℂ (ManifoldL2 g k) f).comp (manifoldH1ToL2 g k))‖ ≤ ‖f‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
      change ‖⟪f, manifoldH1ToL2 g k v⟫_ℂ‖ ≤ ‖f‖ * ‖v‖
      exact (norm_inner_le_norm f (manifoldH1ToL2 g k v)).trans
        (mul_le_mul_of_nonneg_left (norm_manifoldH1ToL2_le g k v) (norm_nonneg f))

lemma inner_resolventH1_left (g : KahlerManifoldMetric n M) (k : ℕ)
    (f : ManifoldL2 g k) (v : ManifoldH1 g k) :
    ⟪resolventH1 g k f, v⟫_ℂ = ⟪f, manifoldH1ToL2 g k v⟫_ℂ :=
  InnerProductSpace.toDual_symm_apply

lemma inner_resolventH1_right (g : KahlerManifoldMetric n M) (k : ℕ)
    (v : ManifoldH1 g k) (f : ManifoldL2 g k) :
    ⟪v, resolventH1 g k f⟫_ℂ = ⟪manifoldH1ToL2 g k v, f⟫_ℂ := by
  rw [← inner_conj_symm v (resolventH1 g k f), inner_resolventH1_left, inner_conj_symm]

/-- Compact self-adjoint resolvent `K = ι ∘ (Δ_d + 1)⁻¹ : ManifoldL2 g k →L[ℂ] ManifoldL2 g k`. -/
def compactResolvent (g : KahlerManifoldMetric n M) (k : ℕ) :
    ManifoldL2 g k →L[ℂ] ManifoldL2 g k :=
  (manifoldH1ToL2 g k).comp (resolventH1 g k)

theorem isCompactOperator_compactResolvent (g : KahlerManifoldMetric n M) (k : ℕ) :
    IsCompactOperator (compactResolvent g k) :=
  (isCompactOperator_manifoldH1ToL2 g k).comp_clm (resolventH1 g k)

theorem compactResolvent_symmetric (g : KahlerManifoldMetric n M) (k : ℕ)
    (f₁ f₂ : ManifoldL2 g k) :
    ⟪compactResolvent g k f₁, f₂⟫_ℂ = ⟪f₁, compactResolvent g k f₂⟫_ℂ := by
  dsimp only [compactResolvent, ContinuousLinearMap.comp_apply]
  rw [← inner_resolventH1_right, inner_resolventH1_left]

/-- Closed subspace of weak harmonic `L²` forms: `ker(K - 1) ⊆ ManifoldL2 g k`. -/
def weakHarmonicSubspace (g : KahlerManifoldMetric n M) (k : ℕ) :
    Submodule ℂ (ManifoldL2 g k) :=
  LinearMap.ker (compactResolvent g k - ContinuousLinearMap.id ℂ (ManifoldL2 g k)).toLinearMap

lemma mem_weakHarmonicSubspace_iff (g : KahlerManifoldMetric n M) (k : ℕ)
    (h : ManifoldL2 g k) :
    h ∈ weakHarmonicSubspace g k ↔ compactResolvent g k h = h := by
  change (compactResolvent g k - ContinuousLinearMap.id ℂ (ManifoldL2 g k)) h = 0 ↔ _
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]

lemma isClosed_weakHarmonicSubspace (g : KahlerManifoldMetric n M) (k : ℕ) :
    IsClosed (weakHarmonicSubspace g k : Set (ManifoldL2 g k)) := by
  have hEq : (weakHarmonicSubspace g k : Set (ManifoldL2 g k)) =
      (compactResolvent g k - ContinuousLinearMap.id ℂ (ManifoldL2 g k)) ⁻¹' {0} := by
    ext h; rfl
  rw [hEq]
  exact isClosed_singleton.preimage
    (compactResolvent g k - ContinuousLinearMap.id ℂ (ManifoldL2 g k)).continuous

instance completeSpace_weakHarmonicSubspace (g : KahlerManifoldMetric n M) (k : ℕ) :
    CompleteSpace (weakHarmonicSubspace g k) :=
  (isClosed_weakHarmonicSubspace g k).completeSpace_coe

/-- Every weak harmonic `L²` form `h ∈ ker(K - 1)` lifts to `u = R h ∈ ManifoldH1 g k` solving
`Δ_d u = 0` weakly against all smooth test forms `φ`. -/
lemma weakHarmonic_weak_laplacian_zero (g : KahlerManifoldMetric n M) (k : ℕ)
    {h : ManifoldL2 g k} (hh : h ∈ weakHarmonicSubspace g k) :
    manifoldH1ToL2 g k (resolventH1 g k h) = h ∧
    ∀ φ : CInfDifferentialForm n M k,
      ⟪manifoldH1ToL2 g k (resolventH1 g k h),
        smoothToL2 g k (cinfLaplacianDeRham g k φ)⟫_ℂ = 0 := by
  have hKh : manifoldH1ToL2 g k (resolventH1 g k h) = h :=
    (mem_weakHarmonicSubspace_iff g k h).mp hh
  refine ⟨hKh, fun φ ↦ ?_⟩
  have h1 : ⟪manifoldH1ToL2 g k (resolventH1 g k h),
      smoothToL2 g k (cinfLaplacianDeRham g k φ + φ)⟫_ℂ =
      ⟪h, smoothToL2 g k φ⟫_ℂ := by
    rw [← inner_conj_symm (manifoldH1ToL2 g k _) (smoothToL2 g k _),
      ← inner_smoothToH1_eq_laplacian, inner_conj_symm, inner_resolventH1_left,
      manifoldH1ToL2_smoothToH1]
  rw [map_add, inner_add_right, hKh] at h1
  rw [hKh]
  exact add_right_cancel (h1.trans (zero_add _).symm)

lemma compactResolvent_maps_orthogonal (g : KahlerManifoldMetric n M) (k : ℕ)
    {w : ManifoldL2 g k} (hw : w ∈ (weakHarmonicSubspace g k)ᗮ) :
    compactResolvent g k w ∈ (weakHarmonicSubspace g k)ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro h hh
  rw [← compactResolvent_symmetric, (mem_weakHarmonicSubspace_iff g k h).mp hh]
  exact hw h hh

/-- Restriction of the compact self-adjoint resolvent `K` to `(weakHarmonicSubspace g k)ᗮ`. -/
def compactResolventOrth (g : KahlerManifoldMetric n M) (k : ℕ) :
    (weakHarmonicSubspace g k)ᗮ →L[ℂ] (weakHarmonicSubspace g k)ᗮ :=
  ((compactResolvent g k).comp (weakHarmonicSubspace g k)ᗮ.subtypeL).codRestrict
    (weakHarmonicSubspace g k)ᗮ fun w ↦ compactResolvent_maps_orthogonal g k w.property

theorem isCompactOperator_compactResolventOrth (g : KahlerManifoldMetric n M) (k : ℕ) :
    IsCompactOperator (compactResolventOrth g k) :=
  ((isCompactOperator_compactResolvent g k).comp_clm
    (weakHarmonicSubspace g k)ᗮ.subtypeL).codRestrict
      (fun w ↦ compactResolvent_maps_orthogonal g k w.property)
      (Submodule.isClosed_orthogonal _)

/-- `1` is NOT an eigenvalue of `compactResolventOrth g k` on `(weakHarmonicSubspace g k)ᗮ`. -/
lemma not_hasEigenvalue_one_compactResolventOrth (g : KahlerManifoldMetric n M) (k : ℕ) :
    ¬ Module.End.HasEigenvalue (compactResolventOrth g k :
        Module.End ℂ (weakHarmonicSubspace g k)ᗮ) 1 := by
  intro hEig
  rw [Module.End.hasEigenvalue_iff] at hEig
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEig
  rw [Module.End.mem_eigenspace_iff, one_smul] at hw_mem
  have hKw : compactResolvent g k w.val = w.val := congrArg Subtype.val hw_mem
  have hw_harm : w.val ∈ weakHarmonicSubspace g k :=
    (mem_weakHarmonicSubspace_iff g k w.val).mpr hKw
  have hw0 : w.val = 0 := by
    have hinner : ⟪w.val, w.val⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp w.property w.val hw_harm
    exact inner_self_eq_zero.mp hinner
  exact hw_ne (Subtype.ext hw0)

/-- **Fredholm Alternative Weak Green's Operator Solution (`exists_weak_green_sol`)**:
For EVERY `β ∈ (weakHarmonicSubspace g k)ᗮ`, there exists `u ∈ ManifoldH1 g k` whose `L²` image
lies in `(weakHarmonicSubspace g k)ᗮ` and satisfies the exact weak Hodge–Laplace equation
`⟪manifoldH1ToL2 g k u, smoothToL2 g k (Δ_d φ)⟫_{L²} = ⟪β, smoothToL2 g k φ⟫_{L²}` for all
smooth test forms `φ`! -/
theorem exists_weak_green_sol (g : KahlerManifoldMetric n M) (k : ℕ)
    {β : ManifoldL2 g k} (hβ : β ∈ (weakHarmonicSubspace g k)ᗮ) :
    ∃ u : ManifoldH1 g k,
      manifoldH1ToL2 g k u ∈ (weakHarmonicSubspace g k)ᗮ ∧
      ∀ φ : CInfDifferentialForm n M k,
        ⟪manifoldH1ToL2 g k u, smoothToL2 g k (cinfLaplacianDeRham g k φ)⟫_ℂ =
          ⟪β, smoothToL2 g k φ⟫_ℂ := by
  have hfred := (isCompactOperator_compactResolventOrth g k).hasEigenvalue_or_mem_resolventSet
    (μ := (1 : ℂ)) one_ne_zero
  have hres : (1 : ℂ) ∈ resolventSet ℂ (compactResolventOrth g k) :=
    hfred.resolve_left (not_hasEigenvalue_one_compactResolventOrth g k)
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
  have hsurj : Function.Surjective
      (algebraMap ℂ ((weakHarmonicSubspace g k)ᗮ →L[ℂ] (weakHarmonicSubspace g k)ᗮ) 1 -
        compactResolventOrth g k) := hres.2
  obtain ⟨w, hw⟩ := hsurj (compactResolventOrth g k ⟨β, hβ⟩)
  have hw_val : w.val - compactResolvent g k w.val = compactResolvent g k β := by
    have h1 := congrArg Subtype.val hw
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, one_smul, one_apply_eq_self] at h1
    exact h1
  have hw_eq : compactResolvent g k (β + w.val) = w.val := by
    rw [map_add]
    exact eq_of_sub_eq_zero (by rw [← hw_val]; abel)
  refine ⟨resolventH1 g k (β + w.val), ?_, fun φ ↦ ?_⟩
  · change compactResolvent g k (β + w.val) ∈ _
    rw [hw_eq]; exact w.property
  · have hιu : manifoldH1ToL2 g k (resolventH1 g k (β + w.val)) = w.val := hw_eq
    have h1 : ⟪manifoldH1ToL2 g k (resolventH1 g k (β + w.val)),
        smoothToL2 g k (cinfLaplacianDeRham g k φ + φ)⟫_ℂ =
        ⟪β + w.val, smoothToL2 g k φ⟫_ℂ := by
      rw [← inner_conj_symm (manifoldH1ToL2 g k _) (smoothToL2 g k _),
        ← inner_smoothToH1_eq_laplacian, inner_conj_symm, inner_resolventH1_left,
        manifoldH1ToL2_smoothToH1]
    rw [hιu, map_add, inner_add_right, inner_add_left] at h1
    rw [hιu]
    exact add_right_cancel h1

end ResolventAndFredholm

-- === BÖLÜM 4: Global Eliptik Düzenlilik, Hodge Ayrışımı ve Kanonik Saf ℚ-Hodge Yapısı ===

section GlobalRegularityAndHodge

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]

/-- Smooth pointwise inverse of the chart metric operator `cinfChartMetricOp g e he k`. -/
def cinfChartMetricOpInv (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (x : EucSpace (2 * n)) : AltFiber n k →L[ℂ] AltFiber n k :=
  Ring.inverse (cinfChartMetricOp g e he k x)

lemma cinfChartMetricOp_isUnit (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x : EucSpace (2 * n)} (hx : eucRealCoordEquiv n x ∈ e.target) :
    IsUnit (cinfChartMetricOp g e he k x) := by
  have hinj : Function.Injective (cinfChartMetricOp g e he k x) := by
    intro u v huv
    by_contra hne
    have hdiff : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos := ((cinfChartMetricOp_hermitian_and_pos g e he hx).2 (u - v) hdiff).1
    have h0 : cinfChartMetricOp g e he k x (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    rw [h0, inner_zero_right, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hsurj : Function.Surjective (cinfChartMetricOp g e he k x) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

lemma cinfChartMetricOp_apply_inv (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x : EucSpace (2 * n)} (hx : eucRealCoordEquiv n x ∈ e.target) (v : AltFiber n k) :
    cinfChartMetricOp g e he k x (cinfChartMetricOpInv g e he k x v) = v := by
  have hmul : cinfChartMetricOp g e he k x * cinfChartMetricOpInv g e he k x = 1 :=
    Ring.mul_inverse_cancel _ (cinfChartMetricOp_isUnit g e he k hx)
  exact congrArg (fun T : AltFiber n k →L[ℂ] AltFiber n k ↦ T v) hmul

lemma cinfChartMetricOpInv_apply_op (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x : EucSpace (2 * n)} (hx : eucRealCoordEquiv n x ∈ e.target) (v : AltFiber n k) :
    cinfChartMetricOpInv g e he k x (cinfChartMetricOp g e he k x v) = v := by
  have hmul : cinfChartMetricOpInv g e he k x * cinfChartMetricOp g e he k x = 1 :=
    Ring.inverse_mul_cancel _ (cinfChartMetricOp_isUnit g e he k hx)
  exact congrArg (fun T : AltFiber n k →L[ℂ] AltFiber n k ↦ T v) hmul

lemma contDiffOn_cinfChartMetricOpInv (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ) :
    ContDiffOn ℝ ∞ (cinfChartMetricOpInv g e he k) ((eucRealCoordEquiv n) ⁻¹' e.target) := by
  let : CompleteSpace (AltFiber n k) := FiniteDimensional.completeSpace ℂ (AltFiber n k)
  have hU : IsOpen ((eucRealCoordEquiv n) ⁻¹' e.target) :=
    e.open_target.preimage (eucRealCoordEquiv n).continuous
  intro x hx
  let u := (cinfChartMetricOp_isUnit g e he k hx).unit
  have hinv : ContDiffAt ℝ ∞
      (Ring.inverse : (AltFiber n k →L[ℂ] AltFiber n k) → (AltFiber n k →L[ℂ] AltFiber n k))
      (cinfChartMetricOp g e he k x) :=
    (contDiffAt_ringInverse (𝕜 := ℂ) (n := ∞) u).restrict_scalars ℝ
  have hA : ContDiffAt ℝ ∞ (cinfChartMetricOp g e he k) x :=
    (contDiffOn_cinfChartMetricOp g e he).contDiffAt (hU.mem_nhds hx)
  exact (hinv.comp x hA).contDiffWithinAt

private lemma contDiffAt_clm_apply_complex {E V : Type*}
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
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
        exact T.le_opNorm v
  exact (R.contDiff.contDiffAt.comp x hA).clm_apply hu

open Classical in
/-- Extension of a compactly supported smooth Euclidean function `φ : ℝ^{2n} → AltFiber n k`
(with `tsupport φ ⊆ U_e`) to a global `C^∞` `k`-form on `M`! -/
def cinfFormOfChartCompactSupport [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * n) → AltFiber n k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    CInfDifferentialForm n M k where
  inChart e' _ w :=
    if w ∈ (e'.symm.trans e).source then
      ((altCoordEquiv n k).symm
        (φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) w)))).compContinuousLinearMap
        (fderiv ℝ (e'.symm.trans e) w)
    else 0
  zero_outside e' _ w hw := by
    have hnot : w ∉ (e'.symm.trans e).source := fun h ↦ hw h.1
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  contDiffOn e' he' w hw := by
    by_cases hmem : w ∈ (e'.symm.trans e).source
    · have htr : ContDiffOn ℝ ∞ (e'.symm.trans e) (e'.symm.trans e).source :=
        (chartTransition_contDiffOn_real he' he).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
      let symmR := (altCoordEquiv n k).symm.toContinuousLinearMap.restrictScalars ℝ
      have hη : ContDiffOn ℝ ∞
          (fun z ↦ (altCoordEquiv n k).symm
            (φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z))))
          (e'.symm.trans e).source :=
        symmR.contDiff.comp_contDiffOn
          (hφ_cd.comp_contDiffOn
            ((eucRealCoordEquiv n).symm.contDiff.comp_contDiffOn htr))
      have hpull := contDiffOn_compCLM_fderiv (e'.symm.trans e).open_source htr hη
      have hev : (fun z ↦ if z ∈ (e'.symm.trans e).source then
            ((altCoordEquiv n k).symm
              (φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z)))).compContinuousLinearMap
              (fderiv ℝ (e'.symm.trans e) z) else 0) =ᶠ[𝓝 w]
          (fun z ↦ ((altCoordEquiv n k).symm
            (φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z)))).compContinuousLinearMap
            (fderiv ℝ (e'.symm.trans e) z)) := by
        filter_upwards [(e'.symm.trans e).open_source.mem_nhds hmem] with z hz
        exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
      exact ((hpull.contDiffAt ((e'.symm.trans e).open_source.mem_nhds hmem)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · let K_M : Set M := e.symm '' (eucRealCoordEquiv n '' tsupport φ)
      have hK_euc : IsCompact (eucRealCoordEquiv n '' tsupport φ) :=
        hφ_supp.isCompact.image (eucRealCoordEquiv n).continuous
      have hK_sub_tgt : eucRealCoordEquiv n '' tsupport φ ⊆ e.target := by
        rintro _ ⟨x, hx, rfl⟩; exact hφ_sub hx
      have hK_cpt : IsCompact K_M :=
        hK_euc.image_of_continuousOn (e.continuousOn_symm.mono hK_sub_tgt)
      have hK_sub_src : K_M ⊆ e.source := by
        rintro _ ⟨w', hw', rfl⟩; exact e.map_target (hK_sub_tgt hw')
      have hw_notK : e'.symm w ∉ K_M := fun hK ↦ hmem ⟨hw, hK_sub_src hK⟩
      let U_w : Set (Fin n → ℂ) := e'.target ∩ e'.symm ⁻¹' K_Mᶜ
      have hUw_open : IsOpen U_w :=
        e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hK_cpt.isClosed.isOpen_compl
      have hw_Uw : w ∈ U_w := ⟨hw, hw_notK⟩
      have hev0 : (fun z ↦ if z ∈ (e'.symm.trans e).source then
            ((altCoordEquiv n k).symm
              (φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z)))).compContinuousLinearMap
              (fderiv ℝ (e'.symm.trans e) z) else 0) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hUw_open.mem_nhds hw_Uw] with z hz
        by_cases hzt : z ∈ (e'.symm.trans e).source
        · have hnot_supp : (eucRealCoordEquiv n).symm ((e'.symm.trans e) z) ∉ tsupport φ := by
            intro hts
            apply hz.2
            refine ⟨(e'.symm.trans e) z, ⟨_, hts, (eucRealCoordEquiv n).apply_symm_apply _⟩, ?_⟩
            have hzes : e'.symm z ∈ e.source := hzt.2
            exact e.left_inv hzes
          have hφ0 : φ ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z)) = 0 :=
            image_eq_zero_of_notMem_tsupport hnot_supp
          rw [ite_eq_left_iff.mpr fun h ↦ (h hzt).elim, hφ0, map_zero]
          ext v; rfl
        · exact ite_eq_right_iff.mpr fun h ↦ (hzt h).elim
      exact ((contDiffAt_const (c := (0 : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
        hev0).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have heq_iff : (e₁.symm.trans e₂) w ∈ (e₂.symm.trans e).source ↔
        w ∈ (e₁.symm.trans e).source := by
      have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
      have hsymm : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
      constructor
      · intro h
        have hs : e₂.symm ((e₁.symm.trans e₂) w) ∈ e.source := h.2
        rw [hsymm] at hs
        exact ⟨hw.1, hs⟩
      · intro h
        have hs : e₁.symm w ∈ e.source := h.2
        rw [← hsymm] at hs
        exact ⟨hw2, hs⟩
    by_cases hmem : w ∈ (e₁.symm.trans e).source
    · have hmem2 : (e₁.symm.trans e₂) w ∈ (e₂.symm.trans e).source := heq_iff.mpr hmem
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem2).elim, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
      have hval : (e₂.symm.trans e) ((e₁.symm.trans e₂) w) = (e₁.symm.trans e) w := by
        have hw_s : e₁.symm w ∈ e₂.source := hw.2
        change e (e₂.symm (e₂ (e₁.symm w))) = e (e₁.symm w)
        rw [e₂.left_inv hw_s]
      have hev_comp : (e₁.symm.trans e) =ᶠ[𝓝 w] (e₂.symm.trans e) ∘ (e₁.symm.trans e₂) := by
        let V := (e₁.symm.trans e₂).source ∩ (e₁.symm.trans e).source
        have hV_open : IsOpen V :=
          (e₁.symm.trans e₂).open_source.inter (e₁.symm.trans e).open_source
        filter_upwards [hV_open.mem_nhds ⟨hw, hmem⟩] with z hz
        have hz_s : e₁.symm z ∈ e₂.source := hz.1.2
        change e (e₁.symm z) = e (e₂.symm (e₂ (e₁.symm z)))
        rw [e₂.left_inv hz_s]
      have hd12 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
        (((chartTransition_contDiffOn_real he₁ he₂).of_le
          (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
          ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
      have hd2e : DifferentiableAt ℝ (e₂.symm.trans e) ((e₁.symm.trans e₂) w) :=
        (((chartTransition_contDiffOn_real he₂ he).of_le
          (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
          ((e₂.symm.trans e).open_source.mem_nhds hmem2)).differentiableAt (by simp)
      have hfd : fderiv ℝ (e₁.symm.trans e) w =
          (fderiv ℝ (e₂.symm.trans e) ((e₁.symm.trans e₂) w)).comp
            (fderiv ℝ (e₁.symm.trans e₂) w) := by
        rw [hev_comp.fderiv_eq, fderiv_comp w hd2e hd12]
      rw [hval, hfd]
      ext v
      rfl
    · have hmem2 : (e₁.symm.trans e₂) w ∉ (e₂.symm.trans e).source := mt heq_iff.mp hmem
      rw [ite_eq_right_iff.mpr fun h ↦ (hmem2 h).elim, ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      ext v; rfl

lemma cinfFormInEucChart_ofChartCompactSupport [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * n) → AltFiber n k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    cinfFormInEucChart n k e he
      (cinfFormOfChartCompactSupport e he k φ hφ_cd hφ_supp hφ_sub) = φ := by
  funext x
  dsimp only [cinfFormInEucChart, cinfFormOfChartCompactSupport]
  by_cases hx : eucRealCoordEquiv n x ∈ e.target
  · have hmem : eucRealCoordEquiv n x ∈ (e.symm.trans e).source := ⟨hx, e.map_target hx⟩
    simp only [hmem, ↓reduceIte]
    have hval : (e.symm.trans e) (eucRealCoordEquiv n x) = eucRealCoordEquiv n x :=
      e.right_inv hx
    have hev : (e.symm.trans e) =ᶠ[𝓝 (eucRealCoordEquiv n x)] id := by
      filter_upwards [e.open_target.mem_nhds hx] with z hz
      exact e.right_inv hz
    have hfd : fderiv ℝ (e.symm.trans e) (eucRealCoordEquiv n x) =
        ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [hval, hfd, (eucRealCoordEquiv n).symm_apply_apply]
    have hcomp_id : ∀ η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
        η.compContinuousLinearMap (ContinuousLinearMap.id ℝ (Fin n → ℂ)) = η := fun η ↦ by
      ext v; rfl
    rw [hcomp_id, (altCoordEquiv n k).apply_symm_apply]
  · have hnot : eucRealCoordEquiv n x ∉ (e.symm.trans e).source := fun h ↦ hx h.1
    simp only [hnot, ↓reduceIte, map_zero]
    exact (image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hφ_sub hts)).symm

lemma cinfFormOfChartCompactSupport_vanish_outside [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (φ : EucSpace (2 * n) → AltFiber n k) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    {e' : OpenPartialHomeomorph M (Fin n → ℂ)} {he' : e' ∈ atlas (Fin n → ℂ) M}
    {w : Fin n → ℂ} (_hw : w ∈ e'.target)
    (hnotK : e'.symm w ∉ e.symm '' (eucRealCoordEquiv n '' tsupport φ)) :
    (cinfFormOfChartCompactSupport e he k φ hφ_cd hφ_supp hφ_sub).inChart e' he' w = 0 := by
  classical
  dsimp only [cinfFormOfChartCompactSupport]
  by_cases hmem : w ∈ (e'.symm.trans e).source
  · simp only [hmem, ↓reduceIte]
    have hnot_supp : (eucRealCoordEquiv n).symm ((e'.symm.trans e) w) ∉ tsupport φ := by
      intro hts
      apply hnotK
      refine ⟨(e'.symm.trans e) w, ⟨_, hts, (eucRealCoordEquiv n).apply_symm_apply _⟩, ?_⟩
      exact e.left_inv hmem.2
    rw [image_eq_zero_of_notMem_tsupport hnot_supp, map_zero]
    ext v; rfl
  · exact ite_eq_right_iff.mpr fun h ↦ (hmem h).elim

open Classical in
/-- Lift a Euclidean `ContDiffBump` inside a holomorphic chart `(e, he)` to a global smooth
function `ρ : M → ℝ` supported inside `e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r_out)`
and identically `1` on `e.symm '' (eucRealCoordEquiv n '' Metric.closedBall x₀ r_in)`. -/
def chartBumpToManifold [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ))
    (x₀ : EucSpace (2 * n)) {r_in r_out : ℝ} (hr_in : 0 < r_in) (hr_lt : r_in < r_out) :
    M → ℝ :=
  fun y ↦ if y ∈ e.source then
    (⟨r_in, r_out, hr_in, hr_lt⟩ : ContDiffBump x₀) ((eucRealCoordEquiv n).symm (e y))
  else 0

lemma chartBumpToManifold_props [T2Space M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (x₀ : EucSpace (2 * n)) {r_in r_out r_big : ℝ}
    (hr_in : 0 < r_in) (hr_lt : r_in < r_out) (hr_big : r_out < r_big)
    (hcb : Metric.closedBall x₀ r_out ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    (∀ e', e' ∈ atlas (Fin n → ℂ) M →
      ContDiffOn ℝ ∞ (chartBumpToManifold e x₀ hr_in hr_lt ∘ e'.symm) e'.target) ∧
    (tsupport (chartBumpToManifold e x₀ hr_in hr_lt) ⊆
      e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r_big)) ∧
    (∀ y ∈ e.symm '' (eucRealCoordEquiv n '' Metric.closedBall x₀ r_in),
      chartBumpToManifold e x₀ hr_in hr_lt y = 1) := by
  let χb : ContDiffBump x₀ := ⟨r_in, r_out, hr_in, hr_lt⟩
  let K_M : Set M := e.symm '' (eucRealCoordEquiv n '' Metric.closedBall x₀ r_out)
  have hK_tgt : eucRealCoordEquiv n '' Metric.closedBall x₀ r_out ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact hcb hx
  have hK_cpt : IsCompact K_M :=
    ((isCompact_closedBall x₀ r_out).image (eucRealCoordEquiv n).continuous).image_of_continuousOn
      (e.continuousOn_symm.mono hK_tgt)
  have hK_sub_src : K_M ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hK_tgt hw)
  have hsupp_sub : Function.support (chartBumpToManifold e x₀ hr_in hr_lt) ⊆ K_M := by
    intro y hy
    rw [Function.mem_support] at hy
    by_cases hys : y ∈ e.source
    · dsimp only [chartBumpToManifold] at hy
      simp only [hys, ↓reduceIte] at hy
      have hmem : (eucRealCoordEquiv n).symm (e y) ∈ Metric.closedBall x₀ r_out := by
        have hts : (eucRealCoordEquiv n).symm (e y) ∈ tsupport (χb : EucSpace (2 * n) → ℝ) :=
          subset_closure hy
        simpa [χb, ContDiffBump.tsupport_eq] using hts
      exact ⟨e y, ⟨_, hmem, (eucRealCoordEquiv n).apply_symm_apply _⟩, e.left_inv hys⟩
    · dsimp only [chartBumpToManifold] at hy; simp [hys] at hy
  refine ⟨?_, ?_, ?_⟩
  · intro e' he' w hw
    by_cases hmem : w ∈ (e'.symm.trans e).source
    · have htr : ContDiffOn ℝ ∞ (e'.symm.trans e) (e'.symm.trans e).source :=
        (chartTransition_contDiffOn_real he' he).of_le (by simp)
      have hcd := χb.contDiff.comp_contDiffOn
        ((eucRealCoordEquiv n).symm.contDiff.comp_contDiffOn htr)
      have hev : (chartBumpToManifold e x₀ hr_in hr_lt ∘ e'.symm) =ᶠ[𝓝 w]
          (fun z ↦ χb ((eucRealCoordEquiv n).symm ((e'.symm.trans e) z))) := by
        classical
        filter_upwards [(e'.symm.trans e).open_source.mem_nhds hmem] with z hz
        have hzs : e'.symm z ∈ e.source := hz.2
        change (if e'.symm z ∈ e.source then χb _ else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ (h hzs).elim]; rfl
      exact ((hcd.contDiffAt ((e'.symm.trans e).open_source.mem_nhds hmem)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hw_notK : e'.symm w ∉ K_M := fun hK ↦ hmem ⟨hw, hK_sub_src hK⟩
      let U_w : Set (Fin n → ℂ) := e'.target ∩ e'.symm ⁻¹' K_Mᶜ
      have hUw_open : IsOpen U_w :=
        e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hK_cpt.isClosed.isOpen_compl
      have hev0 : (chartBumpToManifold e x₀ hr_in hr_lt ∘ e'.symm) =ᶠ[𝓝 w] 0 := by
        filter_upwards [hUw_open.mem_nhds ⟨hw, hw_notK⟩] with z hz
        by_contra hne
        exact hz.2 (hsupp_sub hne)
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0).contDiffWithinAt
  · exact (closure_minimal hsupp_sub hK_cpt.isClosed).trans (by
      rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨eucRealCoordEquiv n x, ⟨x, ?_, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)
  · rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    have hxt : eucRealCoordEquiv n x ∈ e.target :=
      hcb (Metric.closedBall_subset_closedBall hr_lt.le hx)
    have hys : e.symm (eucRealCoordEquiv n x) ∈ e.source := e.map_target hxt
    dsimp only [chartBumpToManifold]
    simp only [hys, ↓reduceIte, e.right_inv hxt, (eucRealCoordEquiv n).symm_apply_apply]
    exact χb.one_of_mem_closedBall hx

/-- Self-adjointness of `cinfLaplacianDeRham g k` with respect to `cinfFormL2Inner g k`. -/
lemma cinfFormL2Inner_laplacianDeRham_left [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (α β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k (cinfLaplacianDeRham g k α) β =
      cinfFormL2Inner g k α (cinfLaplacianDeRham g k β) := by
  have h1 : dirichletInner g k α β =
      cinfFormL2Inner g k (cinfLaplacianDeRham g k α) β + cinfFormL2Inner g k α β := by
    rw [dirichletInner_eq_laplacian, cinfFormL2Inner_add_left]
  have h2 : dirichletInner g k α β =
      cinfFormL2Inner g k α (cinfLaplacianDeRham g k β) + cinfFormL2Inner g k α β := by
    have hsym : star (dirichletInner g k β α) = dirichletInner g k α β := by
      cases k with
      | zero =>
        simp only [dirichletInner, star_add]
        rw [cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm]
      | succ k' =>
        simp only [dirichletInner, star_add]
        rw [cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm]
    rw [← hsym, dirichletInner_eq_laplacian, cinfFormL2Inner_add_left, star_add,
      cinfFormL2Inner_conj_symm, cinfFormL2Inner_conj_symm]
  exact add_right_cancel (h1.symm.trans h2)

/-- Restrict `chartEllipticData g e he k` to an open subset
`V ⊆ (eucRealCoordEquiv n) ⁻¹' e.target`. -/
def chartEllipticDataOn (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    (V : Set (EucSpace (2 * n))) (hV_sub : V ⊆ (eucRealCoordEquiv n) ⁻¹' e.target) :
    ScalarEllipticData (2 * n) (AltFiber n k) V where
  Ginv := (chartEllipticData g e he k).Ginv
  Ginv_smooth a b := ((chartEllipticData g e he k).Ginv_smooth a b).mono hV_sub
  Ginv_symm x hx := (chartEllipticData g e he k).Ginv_symm x (hV_sub hx)
  Ginv_pos x hx := (chartEllipticData g e he k).Ginv_pos x (hV_sub hx)
  B := (chartEllipticData g e he k).B
  B_smooth a := ((chartEllipticData g e he k).B_smooth a).mono hV_sub
  C := (chartEllipticData g e he k).C
  C_smooth := (chartEllipticData g e he k).C_smooth.mono hV_sub

/-- **Localization of a Global Weak Hodge–Laplace Solution**:
If `u ∈ ManifoldH1 g k` solves `⟪ι u, Δ_d ψ⟫_{L²} = ⟪f, ψ⟫_{L²}` for all smooth `ψ`, then on any
Gårding ball `V = Metric.ball x₀ (r / 2)` where `ρ ≡ 1`, `chartLocH1 ... ρ u` is a weak elliptic
`H^1` solution (`IsWeakEllipticSol`) of `(chartEllipticDataOn ... V) u_loc = f_e`! -/
theorem isWeakEllipticSol_chartLocH1 [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {x₀ : EucSpace (2 * n)} {r c C₀ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hcb_sub : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    (hgard : ∀ (u : EucSpace (2 * n) → AltFiber n k) (hu_cd : ContDiff ℝ ∞ u)
      (hu_supp : HasCompactSupport u), tsupport u ⊆ Metric.ball x₀ r →
      c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
        (∫ x, ⟪(chartEllipticData g e he k).apply u x,
          cinfChartMetricOp g e he k x (u x)⟫_ℂ).re +
        C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2)
    (ρ : M → ℝ) (hρ : ∀ e', e' ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hρ_sub : tsupport ρ ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ r))
    (hρ_one : ∀ y ∈ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ (r / 2)), ρ y = 1)
    {u : ManifoldH1 g k} {f : CInfDifferentialForm n M k}
    (hweak : ∀ ψ : CInfDifferentialForm n M k,
      ⟪manifoldH1ToL2 g k u, smoothToL2 g k (cinfLaplacianDeRham g k ψ)⟫_ℂ =
        ⟪smoothToL2 g k f, smoothToL2 g k ψ⟫_ℂ) :
    let V : Set (EucSpace (2 * n)) := Metric.ball x₀ (r / 2)
    have hV_sub : V ⊆ (eucRealCoordEquiv n) ⁻¹' e.target := fun x hx ↦
      hcb_sub (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
    IsWeakEllipticSol (chartEllipticDataOn g e he k V hV_sub)
      (chartLocH1 g e he k hr hc hC₀ hcb_sub hgard ρ hρ hρ_sub u)
      (cinfFormInEucChart n k e he f) := by
  intro V hV_sub φ hφ_cd hφ_supp hφ_sub
  classical
  let L := chartEllipticDataOn g e he k V hV_sub
  let U_e : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n) ⁻¹' e.target
  have hUe_open : IsOpen U_e := e.open_target.preimage (eucRealCoordEquiv n).continuous
  have hV_open : IsOpen V := Metric.isOpen_ball
  -- Build `φ_inv x = A(x)⁻¹ (φ x)` and lift it to a global smooth test form `ψ`:
  let φ_inv : EucSpace (2 * n) → AltFiber n k := fun x ↦
    if x ∈ U_e then cinfChartMetricOpInv g e he k x (φ x) else 0
  have hφinv_cd : ContDiff ℝ ∞ φ_inv := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U_e
    · have hAinv := (contDiffOn_cinfChartMetricOpInv g e he k).contDiffAt (hUe_open.mem_nhds hx)
      have hev : φ_inv =ᶠ[𝓝 x] fun z ↦ cinfChartMetricOpInv g e he k z (φ z) := by
        filter_upwards [hUe_open.mem_nhds hx] with z hz
        exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
      exact (contDiffAt_clm_apply_complex hAinv hφ_cd.contDiffAt).congr_of_eventuallyEq hev
    · have hnot : x ∉ tsupport φ := fun hts ↦ hx (hV_sub (hφ_sub hts))
      have hev0 : φ_inv =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        by_cases hzu : z ∈ U_e
        · simp [φ_inv, hzu, hz]
        · simp [φ_inv, hzu]
      exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hev0
  have hφinv_supp : HasCompactSupport φ_inv :=
    hφ_supp.mono fun x hx h0 ↦ hx (by
      dsimp only [φ_inv]
      by_cases hxu : x ∈ U_e <;> simp [hxu, h0])
  have hφinv_sub : tsupport φ_inv ⊆ U_e :=
    (closure_minimal (fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_cases hxu : x ∈ U_e
      · exact subset_closure fun h0 ↦ hx (by simp [φ_inv, hxu, h0])
      · simp [φ_inv, hxu] at hx) isClosed_closure).trans (hφ_sub.trans hV_sub)
  let ψ : CInfDifferentialForm n M k :=
    cinfFormOfChartCompactSupport e he k φ_inv hφinv_cd hφinv_supp hφinv_sub
  have hψ_euc : cinfFormInEucChart n k e he ψ = φ_inv :=
    cinfFormInEucChart_ofChartCompactSupport e he k φ_inv hφinv_cd hφinv_supp hφinv_sub
  let K_ψ : Set M := e.symm '' (eucRealCoordEquiv n '' tsupport φ_inv)
  have hKψ_tgt : eucRealCoordEquiv n '' tsupport φ_inv ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact hφinv_sub hx
  have hKψ_cpt : IsCompact K_ψ :=
    (hφinv_supp.isCompact.image (eucRealCoordEquiv n).continuous).image_of_continuousOn
      (e.continuousOn_symm.mono hKψ_tgt)
  have hKψ_sub : K_ψ ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hKψ_tgt hw)
  have hψ_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K_ψ → ψ.inChart e' he' w = 0 :=
    fun _ _ _ hw hnotK ↦
      cinfFormOfChartCompactSupport_vanish_outside e he k φ_inv hφinv_cd hφinv_supp hφinv_sub
        hw hnotK
  have hAψ : ∀ x, cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x) = φ x := fun x ↦ by
    rw [hψ_euc]
    by_cases hx : x ∈ U_e
    · simp only [φ_inv, hx, ↓reduceIte]
      exact cinfChartMetricOp_apply_inv g e he k hx (φ x)
    · simp only [φ_inv, hx, ↓reduceIte, map_zero]
      exact (image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hV_sub (hφ_sub hts))).symm
  -- Step 1: Identify RHS `∫ x, ⟪f_e x, φ x⟫_ℂ = ⟪smoothToL2 f, smoothToL2 ψ⟫_ℂ`:
  have hRHS : ⟪smoothToL2 g k f, smoothToL2 g k ψ⟫_ℂ =
      ∫ x, ⟪cinfFormInEucChart n k e he f x, φ x⟫_ℂ := by
    rw [inner_smoothToL2, cinfFormL2Inner_eq_eucIntegral_of_support_subset g he ψ f
      K_ψ hKψ_cpt hKψ_sub hψ_supp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hAψ x]
  -- Step 2: Identify LHS for ANY `v : ManifoldH1 g k` with `⟪ι v, smoothToL2 (Δ_d ψ)⟫_ℂ`:
  rw [← hRHS, ← hweak ψ]
  -- Prepare `Lp` test functions for continuity of the LHS in `v : ManifoldH1 g k`:
  have hGφ_cd : ∀ a b : Fin (2 * n), ContDiff ℝ ∞ (fun x ↦
      ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
        ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x) := fun a b ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · have hG := (L.Ginv_smooth a b).contDiffAt (hV_open.mem_nhds hx)
      have hdG : ContDiffAt ℝ ∞ (eucPartial a (fun y ↦ L.Ginv y a b)) x := by
        have hd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ L.Ginv z a b) y) V :=
          ((L.Ginv_smooth a b).fderivWithin hV_open.uniqueDiffOn (by simp)).congr fun y hy ↦
            (fderivWithin_of_isOpen hV_open hy).symm
        exact ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hd).contDiffAt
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
        filter_upwards [hevφ, hevdφ] with z hz1 hz2
        simp [hz1, hz2]
      exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hev0
  have hGφ_supp : ∀ a b : Fin (2 * n), HasCompactSupport (fun x ↦
      ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
        ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x) := fun a b ↦ by
    refine HasCompactSupport.add ?_ ?_
    · exact (eucPartial_hasCompactSupport a hφ_supp).mono fun x hx h0 ↦ hx (by simp [h0])
    · exact hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  let adjR : (AltFiber n k →L[ℂ] AltFiber n k) →L[ℝ] (AltFiber n k →L[ℂ] AltFiber n k) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
      map_smul' := fun r T ↦ by
        change ContinuousLinearMap.adjoint ((r : ℂ) • T) = r • ContinuousLinearMap.adjoint T
        rw [map_smulₛₗ, Complex.conj_ofReal]
        rfl
      cont := ContinuousLinearMap.adjoint.continuous }
  have hBφ_cd : ∀ a : Fin (2 * n),
      ContDiff ℝ ∞ (fun x ↦ ContinuousLinearMap.adjoint (L.B a x) (φ x)) := fun a ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · have hBa : ContDiffAt ℝ ∞ (L.B a) x := (L.B_smooth a).contDiffAt (hV_open.mem_nhds hx)
      have hadj : ContDiffAt ℝ ∞ (fun z ↦ ContinuousLinearMap.adjoint (L.B a z)) x :=
        adjR.contDiff.contDiffAt.comp x hBa
      exact contDiffAt_clm_apply_complex hadj hφ_cd.contDiffAt
    · have hnot : x ∉ tsupport φ := fun hts ↦ hx (hφ_sub hts)
      have hev0 : (fun z ↦ ContinuousLinearMap.adjoint (L.B a z) (φ z)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz; simp [hz]
      exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hev0
  have hBφ_supp : ∀ a : Fin (2 * n),
      HasCompactSupport (fun x ↦ ContinuousLinearMap.adjoint (L.B a x) (φ x)) := fun a ↦
    hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  have hCφ_cd : ContDiff ℝ ∞ (fun x ↦ ContinuousLinearMap.adjoint (L.C x) (φ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ V
    · have hCa : ContDiffAt ℝ ∞ L.C x := L.C_smooth.contDiffAt (hV_open.mem_nhds hx)
      have hadj : ContDiffAt ℝ ∞ (fun z ↦ ContinuousLinearMap.adjoint (L.C z)) x :=
        adjR.contDiff.contDiffAt.comp x hCa
      exact contDiffAt_clm_apply_complex hadj hφ_cd.contDiffAt
    · have hnot : x ∉ tsupport φ := fun hts ↦ hx (hφ_sub hts)
      have hev0 : (fun z ↦ ContinuousLinearMap.adjoint (L.C z) (φ z)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz; simp [hz]
      exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hev0
  have hCφ_supp : HasCompactSupport (fun x ↦ ContinuousLinearMap.adjoint (L.C x) (φ x)) :=
    hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  let wG : Fin (2 * n) → Fin (2 * n) → Lp (AltFiber n k) 2 (volume : Measure (EucSpace (2 * n))) :=
    fun a b ↦ ((hGφ_supp a b).toSchwartzMap (hGφ_cd a b)).toLp 2 volume
  let wB : Fin (2 * n) → Lp (AltFiber n k) 2 (volume : Measure (EucSpace (2 * n))) :=
    fun a ↦ ((hBφ_supp a).toSchwartzMap (hBφ_cd a)).toLp 2 volume
  let wC : Lp (AltFiber n k) 2 (volume : Measure (EucSpace (2 * n))) :=
    (hCφ_supp.toSchwartzMap hCφ_cd).toLp 2 volume
  let locH := chartLocH1 g e he k hr hc hC₀ hcb_sub hgard ρ hρ hρ_sub
  have hLHS_eq_L2 : ∀ v : ManifoldH1 g k,
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv b 1 1 (locH v)) x,
            ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
              ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) +
        (∑ a : Fin (2 * n),
          ∫ x, ⟪L.B a x (sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv a 1 1 (locH v)) x),
            φ x⟫_ℂ) +
        (∫ x, ⟪L.C x (sobolevToL2 (2 * n) (AltFiber n k) 1
          (sobolevEmbed 1 0 (by omega) (lam := 1) (locH v)) x), φ x⟫_ℂ) =
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv b 1 1 (locH v)), wG a b⟫_ℂ) +
        (∑ a : Fin (2 * n),
          ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv a 1 1 (locH v)), wB a⟫_ℂ) +
        ⟪sobolevToL2 (2 * n) (AltFiber n k) 1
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
  rw [hLHS_eq_L2 u]
  have hcont_L : Continuous (fun v : ManifoldH1 g k ↦
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv b 1 1 (locH v)), wG a b⟫_ℂ) +
        (∑ a : Fin (2 * n),
          ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (sobolevDeriv a 1 1 (locH v)), wB a⟫_ℂ) +
        ⟪sobolevToL2 (2 * n) (AltFiber n k) 1
          (sobolevEmbed 1 0 (by omega) (lam := 1) (locH v)), wC⟫_ℂ) := by
    have hsum : ∀ (s : Finset (Fin (2 * n))) (F : Fin (2 * n) → ManifoldH1 g k → ℂ),
        (∀ i ∈ s, Continuous (F i)) → Continuous (fun v ↦ ∑ i ∈ s, F i v) := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hF i (Finset.mem_insert_self i s)).add
          (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    refine ((hsum Finset.univ _ fun a _ ↦ hsum Finset.univ _ fun b _ ↦
      (((sobolevToL2 (2 * n) (AltFiber n k) 1).continuous.comp
        ((sobolevDeriv b 1 1).continuous.comp locH.continuous)).inner continuous_const)).add
      (hsum Finset.univ _ fun a _ ↦
        (((sobolevToL2 (2 * n) (AltFiber n k) 1).continuous.comp
          ((sobolevDeriv a 1 1).continuous.comp locH.continuous)).inner continuous_const))).add
      (((sobolevToL2 (2 * n) (AltFiber n k) 1).continuous.comp
        ((sobolevEmbed 1 0 (by omega) (lam := 1)).continuous.comp locH.continuous)).inner
        continuous_const)
  have hcont_R : Continuous (fun v : ManifoldH1 g k ↦
      ⟪manifoldH1ToL2 g k v, smoothToL2 g k (cinfLaplacianDeRham g k ψ)⟫_ℂ) :=
    (manifoldH1ToL2 g k).continuous.inner continuous_const
  refine DenseRange.induction_on (smoothToH1_denseRange g k) u (isClosed_eq hcont_L hcont_R)
    fun α ↦ ?_
  rw [← hLHS_eq_L2 (smoothToH1 g k α), manifoldH1ToL2_smoothToH1]
  have hcb_r : Metric.closedBall x₀ r ⊆ U_e :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_sub
  have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ hρ_sub α
  let w : EucSpace (2 * n) → AltFiber n k :=
    cinfFormInEucChart n k e he (cinfSmulFun ρ hρ α)
  have hloc_α : locH (smoothToH1 g k α) = ccInfToSobolevH 1 1 w hsm.1 hsm.2.1 :=
    chartLocH1_smoothToH1 g e he k hr hc hC₀ hcb_sub hgard ρ hρ hρ_sub α
  rw [hloc_α]
  -- Evaluate each Sobolev `L²` representative on the smooth compactly supported function `w`:
  have hw_ae : sobolevToL2 (2 * n) (AltFiber n k) 1
      (sobolevEmbed 1 0 (by omega) (lam := 1)
        (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) =ᵐ[volume] w := by
    rw [sobolevEmbed_ccInfToSobolevH]
    change sobolevToL2 (2 * n) (AltFiber n k) 1
      (schwartzFourierToSobolevH 0 1 (hsm.2.1.toSchwartzMap hsm.1)) =ᵐ[volume] w
    rw [sobolevToL2_schwartzFourierToSobolevH]
    exact (hsm.2.1.toSchwartzMap hsm.1).coeFn_toLp 2 volume
  have hdw_ae : ∀ a : Fin (2 * n),
      sobolevToL2 (2 * n) (AltFiber n k) 1
        (sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) =ᵐ[volume]
      eucPartial a w := fun a ↦ by
    rw [sobolevDeriv_ccInfToSobolevH]
    change sobolevToL2 (2 * n) (AltFiber n k) 1
      (schwartzFourierToSobolevH 0 1
        ((eucPartial_hasCompactSupport a hsm.2.1).toSchwartzMap (eucPartial_contDiff a hsm.1)))
      =ᵐ[volume] eucPartial a w
    rw [sobolevToL2_schwartzFourierToSobolevH]
    exact ((eucPartial_hasCompactSupport a hsm.2.1).toSchwartzMap
      (eucPartial_contDiff a hsm.1)).coeFn_toLp 2 volume
  have hG_ibp : ∀ a b : Fin (2 * n),
      (∫ x, ⟪sobolevToL2 (2 * n) (AltFiber n k) 1
          (sobolevDeriv b 1 1 (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) x,
        ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
          ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) =
      ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ := fun a b ↦ by
    have h1 : (∫ x, ⟪sobolevToL2 (2 * n) (AltFiber n k) 1
          (sobolevDeriv b 1 1 (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) x,
        ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
          ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) =
        ∫ x, ⟪eucPartial b w x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
            ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [hdw_ae b] with x hx; rw [hx]
    rw [h1]
    -- Smooth cutoff `Gcut x = Ginv x a b` on `tsupport φ`:
    let χb : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
    have hχb_sub : tsupport (χb : EucSpace (2 * n) → ℝ) ⊆ U_e := fun x hx ↦ by
      have hx1 : x ∈ Metric.closedBall x₀ (3 * r / 4) := by
        simpa [χb, ContDiffBump.tsupport_eq] using hx
      exact hcb_sub (by rw [Metric.mem_closedBall] at hx1 ⊢; linarith)
    let Gcut : EucSpace (2 * n) → ℝ := fun x ↦ χb x * L.Ginv x a b
    have hGcut_cd : ContDiff ℝ ∞ Gcut :=
      contDiff_smul_of_tsupport_subset_open hUe_open χb.contDiff hχb_sub
        ((chartEllipticData g e he k).Ginv_smooth a b)
    have hGcut_supp : HasCompactSupport Gcut := hasCompactSupport_smul_right χb.hasCompactSupport _
    let fS : 𝓢(EucSpace (2 * n), AltFiber n k) :=
      LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) (hsm.2.1.toSchwartzMap hsm.1)
    let gS : 𝓢(EucSpace (2 * n), AltFiber n k) :=
      mulSchwartz (scalarMulOp (AltFiber n k) (fun x ↦ (Gcut x : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hGcut_cd))
        (scalarMulOp_hasCompactSupport (hGcut_supp.mono fun x hx h0 ↦ hx (by simp [h0])))
        (hφ_supp.toSchwartzMap hφ_cd)
    have hGcut_on_V : ∀ x ∈ V, Gcut x = L.Ginv x a b := fun x hx ↦ by
      have h1' : χb x = 1 := χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [Gcut, h1']
    have hdGcut_on_V : ∀ x ∈ V, eucPartial a Gcut x = eucPartial a (fun y ↦ L.Ginv y a b) x :=
      fun x hx ↦ by
        have hev : Gcut =ᶠ[𝓝 x] fun y ↦ L.Ginv y a b := by
          filter_upwards [hV_open.mem_nhds hx] with y hy; exact hGcut_on_V y hy
        dsimp only [eucPartial]; rw [hev.fderiv_eq]
    have hfg_ibp := integral_inner_lineDerivOp_left a fS gS
    have hlhs_eq : (∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ) =
        - ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfS_eq : (fS : EucSpace (2 * n) → AltFiber n k) = eucPartial b w := by
        funext z
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hu : ((hsm.2.1.toSchwartzMap hsm.1 : 𝓢(EucSpace (2 * n), AltFiber n k)) :
            EucSpace (2 * n) → AltFiber n k) = w := funext fun _ ↦ rfl
        rw [hu]; rfl
      have hdfS : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x =
          eucSecondPartial a b w x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfS_eq]; rfl
      have hgS : gS x = (Gcut x : ℂ) • φ x := by
        simp [gS, mulSchwartz_apply, scalarMulOp]
      dsimp only
      rw [hdfS, hgS]
      by_cases hx : x ∈ tsupport φ
      · rw [hGcut_on_V x (hφ_sub hx), neg_smul, inner_neg_left, neg_neg,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφ0]
    have hrhs_eq : (∫ x, ⟪fS x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x⟫_ℂ) =
        ∫ x, ⟪eucPartial b w x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
            ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfS_x : fS x = eucPartial b w x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hu : ((hsm.2.1.toSchwartzMap hsm.1 : 𝓢(EucSpace (2 * n), AltFiber n k)) :
            EucSpace (2 * n) → AltFiber n k) = w := funext fun _ ↦ rfl
        rw [hu]; rfl
      have hdgS : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x =
          (Gcut x : ℂ) • eucPartial a φ x + ((eucPartial a Gcut x : ℝ) : ℂ) • φ x := by
        dsimp only [gS]
        rw [lineDerivOp_mulSchwartz, add_apply, mulSchwartz_apply, mulSchwartz_apply]
        have hφ_ld : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (hφ_supp.toSchwartzMap hφ_cd) x = eucPartial a φ x := by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
          have h0 : ((hφ_supp.toSchwartzMap hφ_cd : 𝓢(EucSpace (2 * n), AltFiber n k)) :
              EucSpace (2 * n) → AltFiber n k) = φ := funext fun _ ↦ rfl
          rw [h0]; rfl
        rw [hφ_ld]
        congr 1
        have hdop : eucPartial a (scalarMulOp (AltFiber n k) (fun z ↦ (Gcut z : ℂ))) x =
            scalarMulOp (AltFiber n k) (fun z ↦ ((eucPartial a Gcut z : ℝ) : ℂ)) x := by
          let Lsm : ℝ →L[ℝ] (AltFiber n k →L[ℂ] AltFiber n k) :=
            { toFun := fun t ↦ (t : ℂ) • ContinuousLinearMap.id ℂ (AltFiber n k)
              map_add' := fun t₁ t₂ ↦ by ext v; simp [add_smul]
              map_smul' := fun c t ↦ by
                ext v; simp [Complex.real_smul, mul_smul]
              cont := (Complex.ofRealCLM.continuous.smul continuous_const) }
          have hfun : scalarMulOp (AltFiber n k) (fun z ↦ (Gcut z : ℂ)) = Lsm ∘ Gcut := by
            funext z; ext v; simp [scalarMulOp, Lsm]
          have hdG : DifferentiableAt ℝ Gcut x := hGcut_cd.contDiffAt.differentiableAt (by simp)
          dsimp only [eucPartial]
          rw [hfun, fderiv_comp x Lsm.differentiableAt hdG, Lsm.fderiv]
          rfl
        rw [hdop]; rfl
      dsimp only
      rw [hfS_x, hdgS]
      by_cases hx : x ∈ tsupport φ
      · rw [hGcut_on_V x (hφ_sub hx), hdGcut_on_V x (hφ_sub hx)]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hevφ : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have hdφ0 : eucPartial a φ x = 0 := by
          dsimp only [eucPartial]; rw [hevφ.fderiv_eq]; simp
        simp [hφ0, hdφ0]
    have hfg' : (∫ x, ⟪fS x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x⟫_ℂ) =
        - ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ := by
      rw [hfg_ibp, neg_neg]
    rw [← hrhs_eq, hfg', hlhs_eq, neg_neg]
  have hB_eq : ∀ a : Fin (2 * n),
      (∫ x, ⟪L.B a x (sobolevToL2 (2 * n) (AltFiber n k) 1
          (sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) x), φ x⟫_ℂ) =
      ∫ x, ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ := fun a ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hdw_ae a] with x hx; rw [hx]
  have hC_eq : (∫ x, ⟪L.C x (sobolevToL2 (2 * n) (AltFiber n k) 1
        (sobolevEmbed 1 0 (by omega) (lam := 1) (ccInfToSobolevH 1 1 w hsm.1 hsm.2.1)) x),
      φ x⟫_ℂ) = ∫ x, ⟪L.C x (w x), φ x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with x hx; rw [hx]
  simp_rw [hG_ibp, hB_eq, hC_eq]
  -- Combine into `∫ x, ⟪L.apply w x, φ x⟫_ℂ`:
  have hint_G : ∀ a b : Fin (2 * n),
      Integrable (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) volume :=
    fun a b ↦ by
      have hcont : Continuous
          (fun x ↦ ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ V
        · exact ((((Complex.ofRealCLM.continuous.continuousAt.comp
            ((L.Ginv_smooth a b).continuousOn.continuousAt (hV_open.mem_nhds hx))).neg).smul
            (eucPartial_contDiff a (eucPartial_contDiff b hsm.1)).continuous.continuousAt).inner
            hφ_cd.continuous.continuousAt)
        · have hev0 : (fun z ↦
              ⟪-((L.Ginv z a b : ℝ) : ℂ) • eucSecondPartial a b w z, φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
            simp [hz]
          exact continuousAt_const.congr hev0.symm
      exact hcont.integrable_of_hasCompactSupport
        (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_B : ∀ a : Fin (2 * n),
      Integrable (fun x ↦ ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ) volume := fun a ↦ by
    have hcont : Continuous (fun x ↦ ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact (((L.B_smooth a).continuousOn.continuousAt (hV_open.mem_nhds hx)).clm_apply
          (eucPartial_contDiff a hsm.1).continuous.continuousAt).inner hφ_cd.continuous.continuousAt
      · have hev0 : (fun z ↦ ⟪L.B a z (eucPartial a w z), φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_C : Integrable (fun x ↦ ⟪L.C x (w x), φ x⟫_ℂ) volume := by
    have hcont : Continuous (fun x ↦ ⟪L.C x (w x), φ x⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact ((L.C_smooth.continuousOn.continuousAt (hV_open.mem_nhds hx)).clm_apply
          hsm.1.continuous.continuousAt).inner hφ_cd.continuous.continuousAt
      · have hev0 : (fun z ↦ ⟪L.C z (w z), φ z⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hsum_int :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) +
        (∑ a : Fin (2 * n), ∫ x, ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ) +
        (∫ x, ⟪L.C x (w x), φ x⟫_ℂ) =
      ∫ x, ⟪L.apply w x, φ x⟫_ℂ := by
    have h1 : ∀ a : Fin (2 * n),
        (∑ b : Fin (2 * n), ∫ x, ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) =
        ∫ x, ∑ b : Fin (2 * n), ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ :=
      fun a ↦ (integral_finset_sum_local _ fun b _ ↦ hint_G a b).symm
    simp_rw [h1]
    have h2 : (∑ a : Fin (2 * n), ∫ x, ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) =
        ∫ x, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ :=
      (integral_finset_sum_local _ fun a _ ↦
        integrable_finset_sum_local _ fun b _ ↦ hint_G a b).symm
    have h3 : (∑ a : Fin (2 * n), ∫ x, ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ) =
        ∫ x, ∑ a : Fin (2 * n), ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ :=
      (integral_finset_sum_local _ fun a _ ↦ hint_B a).symm
    have hint_GG : Integrable (fun x ↦ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) volume :=
      integrable_finset_sum_local _ fun a _ ↦ integrable_finset_sum_local _ fun b _ ↦ hint_G a b
    have hint_BB : Integrable (fun x ↦ ∑ a : Fin (2 * n),
        ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ) volume :=
      integrable_finset_sum_local _ fun a _ ↦ hint_B a
    have hint_GB : Integrable (fun x ↦
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ⟪-((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b w x, φ x⟫_ℂ) +
        (∑ a : Fin (2 * n), ⟪L.B a x (eucPartial a w x), φ x⟫_ℂ)) volume :=
      hint_GG.add hint_BB
    rw [h2, h3, ← integral_add hint_GG hint_BB, ← integral_add hint_GB hint_C]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ScalarEllipticData.apply]
    simp only [inner_add_left, inner_neg_left, sum_inner, neg_smul, Finset.sum_neg_distrib]
  rw [hsum_int]
  -- On `V`, `ρ ≡ 1`, so `w = α_e` on `V`, hence `L.apply w = (Δ_d α)_e` on `V`!
  have hw_eq_α : ∀ x ∈ V, L.apply w x =
      cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) x := fun x hx ↦ by
    have hev_w : w =ᶠ[𝓝 x] cinfFormInEucChart n k e he α := by
      filter_upwards [hV_open.mem_nhds hx] with z hz
      have hzt : eucRealCoordEquiv n z ∈ e.target := hV_sub hz
      have hρ1 : ρ (e.symm (eucRealCoordEquiv n z)) = 1 :=
        hρ_one _ ⟨eucRealCoordEquiv n z, ⟨z, hz, rfl⟩, rfl⟩
      dsimp only [w, cinfFormInEucChart]
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hzt, hρ1]
      simp
    have hd1 : ∀ a, eucPartial a w x = eucPartial a (cinfFormInEucChart n k e he α) x := fun a ↦ by
      dsimp only [eucPartial]; rw [hev_w.fderiv_eq]
    have hd2 : ∀ a b, eucSecondPartial a b w x =
        eucSecondPartial a b (cinfFormInEucChart n k e he α) x := fun a b ↦ by
      have hev_b : eucPartial b w =ᶠ[𝓝 x] eucPartial b (cinfFormInEucChart n k e he α) := by
        filter_upwards [hev_w.eventuallyEq_nhds] with z hz
        dsimp only [eucPartial]; rw [hz.fderiv_eq]
      dsimp only [eucSecondPartial, eucPartial]; rw [hev_b.fderiv_eq]
    have hL_eq : L.apply w x =
        (chartEllipticData g e he k).apply (cinfFormInEucChart n k e he α) x := by
      dsimp only [L, chartEllipticDataOn, ScalarEllipticData.apply]
      simp_rw [hd2, hd1, hev_w.eq_of_nhds]
    rw [hL_eq, cinfLaplacianDeRham_inEucChart_eq_apply g e he k α (hV_sub hx)]
  have hfinal_int : (∫ x, ⟪L.apply w x, φ x⟫_ℂ) =
      ∫ x, ⟪cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) x,
        cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x)⟫_ℂ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hAψ x]
    by_cases hx : x ∈ tsupport φ
    · rw [hw_eq_α x (hφ_sub hx)]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hφ0]
  rw [hfinal_int, inner_smoothToL2, cinfFormL2Inner_laplacianDeRham_left,
    cinfFormL2Inner_eq_eucIntegral_of_support_subset g he ψ (cinfLaplacianDeRham g k α)
      K_ψ hKψ_cpt hKψ_sub hψ_supp]

/-- Helper: if a continuous function `η : EucSpace (2 * n) → AltFiber n k` on an open set `V`
satisfies `∫ x, ⟪η x, A x (ψ_e x)⟫_ℂ = 0` for all `C_c^∞` functions `ψ_e` supported in `V`, then
`η x = 0` on `V`! -/
private lemma eq_zero_of_integral_inner_metricOp_eq_zero (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (k : ℕ)
    {V : Set (EucSpace (2 * n))} (hV : IsOpen V)
    (hV_sub : V ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
    {η : EucSpace (2 * n) → AltFiber n k} (hη_cd : ContDiffOn ℝ ∞ η V)
    (hzero : ∀ (φ : EucSpace (2 * n) → AltFiber n k),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x, ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) = 0) :
    ∀ x ∈ V, η x = 0 := by
  intro x₀ hx₀
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let χb : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hχ_sub : tsupport (χb : EucSpace (2 * n) → ℝ) ⊆ V := fun x hx ↦ by
    apply hδ_sub
    have h1 : x ∈ Metric.closedBall x₀ (δ / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball]; linarith
  let φ : EucSpace (2 * n) → AltFiber n k := fun x ↦ χb x • η x
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_smul_of_tsupport_subset_open hV χb.contDiff hχ_sub hη_cd
  have hφ_supp : HasCompactSupport φ := hasCompactSupport_smul_right χb.hasCompactSupport _
  have hφ_sub : tsupport φ ⊆ V :=
    (closure_minimal (fun x hx ↦ by
      rw [Function.mem_support] at hx
      exact subset_closure fun h0 ↦ hx (by simp [φ, h0])) isClosed_closure).trans hχ_sub
  have hint0 : (∫ x, ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) = 0 :=
    hzero φ hφ_cd hφ_supp hφ_sub
  let fR : EucSpace (2 * n) → ℝ := fun x ↦
    (⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ).re
  have hf_cont : Continuous fR := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ V
    · exact Complex.continuous_re.continuousAt.comp
        ((hη_cd.continuousOn.continuousAt (hV.mem_nhds hx)).inner
          (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
            ((e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds
              (hV_sub hx))).clm_apply hφ_cd.continuous.continuousAt))
    · have hev0 : fR =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
        simp [fR, hz]
      exact continuousAt_const.congr hev0.symm
  have hf_nn : ∀ x, 0 ≤ fR x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hxu : eucRealCoordEquiv n x ∈ e.target := hV_sub (hφ_sub hx)
      have hχnn : 0 ≤ χb x := χb.nonneg
      dsimp only [fR, φ]
      rw [← Complex.coe_smul (χb x), map_smul, inner_smul_right, Complex.re_ofReal_mul]
      refine mul_nonneg hχnn ?_
      by_cases hη0 : η x = 0
      · simp [hη0]
      · exact ((cinfChartMetricOp_hermitian_and_pos g e he hxu).2 (η x) hη0).1.le
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [fR, hφ0]
  have hf_pos : 0 < fR x₀ := by
    have h1 : χb x₀ = 1 := χb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    dsimp only [fR, φ]
    rw [h1, one_smul]
    exact ((cinfChartMetricOp_hermitian_and_pos g e he (hV_sub hx₀)).2 (η x₀) hne).1
  have hf_int_C : Integrable (fun x ↦ ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) volume := by
    have hcontC : Continuous (fun x ↦ ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ) := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ V
      · exact (hη_cd.continuousOn.continuousAt (hV.mem_nhds hx)).inner
          (((contDiffOn_cinfChartMetricOp g e he).continuousOn.continuousAt
            ((e.open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds
              (hV_sub hx))).clm_apply hφ_cd.continuous.continuousAt)
      · have hev0 : (fun z ↦ ⟪η z, cinfChartMetricOp g e he k z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)] with z hz
          simp [hz]
        exact continuousAt_const.congr hev0.symm
    exact hcontC.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hf_int : Integrable fR volume := Complex.reCLM.integrable_comp hf_int_C
  have hintR0 : (∫ x, fR x) = 0 := by
    have h1 : (∫ x, fR x) = (∫ x, ⟪η x, cinfChartMetricOp g e he k x (φ x)⟫_ℂ).re :=
      Complex.reCLM.integral_comp_comm hf_int_C
    rw [h1, hint0, Complex.zero_re]
  have hf_ae0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hintR0
  have hW_open : IsOpen {x | 0 < fR x} := isOpen_lt continuous_const hf_cont
  have hW_pos : 0 < volume {x | 0 < fR x} := hW_open.measure_pos volume ⟨x₀, hf_pos⟩
  have hW_zero : volume {x | 0 < fR x} = 0 := by
    refine measure_mono_null (t := {x | fR x ≠ 0}) (fun x hx ↦ ne_of_gt hx) ?_
    exact ae_iff.mp hf_ae0
  exact hW_pos.ne' hW_zero

/-- **Global `C^∞` Elliptic Regularity Theorem on Compact Kähler Manifolds**:
Every weak `H^1` solution `u ∈ ManifoldH1 g k` of `Δ_d u = f` (with smooth RHS `f`) is
represented by a global smooth differential form `u_sm ∈ CInfDifferentialForm n M k` satisfying
`manifoldH1ToL2 g k u = smoothToL2 g k u_sm` and `cinfLaplacianDeRham g k u_sm = f`! -/
theorem global_elliptic_regularity [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    {u : ManifoldH1 g k} {f : CInfDifferentialForm n M k}
    (hweak : ∀ ψ : CInfDifferentialForm n M k,
      ⟪manifoldH1ToL2 g k u, smoothToL2 g k (cinfLaplacianDeRham g k ψ)⟫_ℂ =
        ⟪smoothToL2 g k f, smoothToL2 g k ψ⟫_ℂ) :
    ∃ u_sm : CInfDifferentialForm n M k,
      manifoldH1ToL2 g k u = smoothToL2 g k u_sm ∧
      cinfLaplacianDeRham g k u_sm = f := by
  classical
  let := isManifold_real_infty n M
  -- Step 1: At every `p : M`, obtain a Gårding ball `V_p` and a smooth local solution `gLoc p`
  -- representing `u` weakly on `W_p = e_p⁻¹(eucRealCoordEquiv '' V_p)`:
  have hloc_pt : ∀ p : M,
      ∃ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
        (x₀ : EucSpace (2 * n)) (r : ℝ) (_hr : 0 < r)
        (_hcb : Metric.closedBall x₀ (2 * r) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target)
        (gLoc : EucSpace (2 * n) → AltFiber n k),
        p ∈ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ (r / 2)) ∧
        ContDiffOn ℝ ∞ gLoc (Metric.ball x₀ (r / 2)) ∧
        (∀ ψ : CInfDifferentialForm n M k,
          ∀ K : Set M, IsCompact K →
            K ⊆ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ (r / 2)) →
          (∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K → ψ.inChart e' he' w = 0) →
          ⟪manifoldH1ToL2 g k u, smoothToL2 g k ψ⟫_ℂ =
            ∫ x, ⟪gLoc x,
              cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x)⟫_ℂ) := fun p ↦ by
    let e := chartAt (Fin n → ℂ) p
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    let x₀ : EucSpace (2 * n) := (eucRealCoordEquiv n).symm (e p)
    have hx₀ : x₀ ∈ (eucRealCoordEquiv n) ⁻¹' e.target := by
      change eucRealCoordEquiv n ((eucRealCoordEquiv n).symm (e p)) ∈ e.target
      rw [(eucRealCoordEquiv n).apply_symm_apply]
      exact e.map_source (mem_chart_source _ _)
    obtain ⟨r, hr, c, hc, C₀, hC₀, hcb, hgard⟩ :=
      weighted_local_garding_inequality g e he k hx₀
    have hcb_34 : Metric.closedBall x₀ (3 * r / 4) ⊆ (eucRealCoordEquiv n) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
    have hcb_r : Metric.closedBall x₀ r ⊆ (eucRealCoordEquiv n) ⁻¹' e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
    let ρ := chartBumpToManifold e x₀ (r_in := r / 2) (r_out := 3 * r / 4)
      (by positivity) (by linarith)
    obtain ⟨hρ_cd, hρ_sub, hρ_one_cb⟩ :=
      chartBumpToManifold_props e he x₀ (r_in := r / 2) (r_out := 3 * r / 4) (r_big := r)
        (by positivity) (by linarith) (by linarith) hcb_34
    have hρ_one : ∀ y ∈ e.symm '' (eucRealCoordEquiv n '' Metric.ball x₀ (r / 2)), ρ y = 1 := by
      rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hρ_one_cb _ ⟨eucRealCoordEquiv n x, ⟨x, Metric.ball_subset_closedBall hx, rfl⟩, rfl⟩
    let V : Set (EucSpace (2 * n)) := Metric.ball x₀ (r / 2)
    have hV_sub : V ⊆ (eucRealCoordEquiv n) ⁻¹' e.target := fun x hx ↦
      hcb (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith)
    have hf_cd : ContDiffOn ℝ ∞ (cinfFormInEucChart n k e he f) V := by
      let coordR := (altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ
      exact (coordR.contDiff.comp_contDiffOn (f.contDiffOn e he)).comp
        (eucRealCoordEquiv n).contDiff.contDiffOn fun x hx ↦ hV_sub hx
    have hsol := isWeakEllipticSol_chartLocH1 g e he k hr hc hC₀ hcb hgard ρ hρ_cd hρ_sub hρ_one
      hweak
    obtain ⟨gLoc, hgLoc_cd, hgLoc_ae⟩ :=
      interior_elliptic_regularity_infty Metric.isOpen_ball
        (chartEllipticDataOn g e he k V hV_sub) hf_cd hsol
    refine ⟨e, he, x₀, r, hr, hcb, gLoc, ?_, hgLoc_cd, ?_⟩
    · refine ⟨e p, ⟨x₀, Metric.mem_ball_self (by positivity),
        (eucRealCoordEquiv n).apply_symm_apply _⟩, e.left_inv (mem_chart_source _ _)⟩
    · intro ψ K hK_cpt hK_sub hψ_supp
      -- Identify `⟪v, smoothToL2 ψ⟫` with `⟪sobolevToL2 (chartLocL2 v), (A ψ_e)_Lp⟫`:
      let locL := chartLocL2 g e he k hr hcb_r ρ hρ_cd hρ_sub
      let locH := chartLocH1 g e he k hr hc hC₀ hcb hgard ρ hρ_cd hρ_sub
      have hloc_compat : locL (manifoldH1ToL2 g k u) =
          sobolevEmbed 1 0 (by omega) (lam := 1) (locH u) := by
        refine DenseRange.induction_on (smoothToH1_denseRange g k) u
          (isClosed_eq (locL.comp (manifoldH1ToL2 g k)).continuous
            ((sobolevEmbed 1 0 (by omega) (lam := 1)).comp locH).continuous) fun α ↦ ?_
        simp only [manifoldH1ToL2_smoothToH1]
        rw [chartLocL2_smoothToL2, chartLocH1_smoothToH1, sobolevEmbed_ccInfToSobolevH]
      -- Build the smooth compactly supported function `Aψ x = A x (ψ_e x)` supported in `V`:
      let K_euc : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n).symm '' (e '' K)
      have hK_sub_src : K ⊆ e.source := hK_sub.trans (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact e.map_target (hV_sub hx))
      have hKeuc_cpt : IsCompact K_euc :=
        (hK_cpt.image_of_continuousOn (e.continuousOn.mono hK_sub_src)).image
          (eucRealCoordEquiv n).symm.continuous
      have hKeuc_sub : K_euc ⊆ V := by
        rintro _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
        rcases hK_sub hyK with ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        rw [e.right_inv (hV_sub hx), (eucRealCoordEquiv n).symm_apply_apply]
        exact hx
      have hψe_zero : ∀ x ∉ K_euc, cinfFormInEucChart n k e he ψ x = 0 := fun x hx ↦ by
        by_cases hxt : eucRealCoordEquiv n x ∈ e.target
        · dsimp only [cinfFormInEucChart]
          have hnotK : e.symm (eucRealCoordEquiv n x) ∉ K := fun hmem ↦ hx
            ⟨eucRealCoordEquiv n x, ⟨e.symm (eucRealCoordEquiv n x), hmem, e.right_inv hxt⟩,
              (eucRealCoordEquiv n).symm_apply_apply x⟩
          rw [hψ_supp e he _ hxt hnotK, map_zero]
        · dsimp only [cinfFormInEucChart]; rw [ψ.zero_outside e he _ hxt, map_zero]
      let Aψ : EucSpace (2 * n) → AltFiber n k := fun x ↦
        if x ∈ (eucRealCoordEquiv n) ⁻¹' e.target then
          cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x)
        else 0
      have hAψ_eq : ∀ x, Aψ x =
          cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x) := fun x ↦ by
        by_cases hx : x ∈ (eucRealCoordEquiv n) ⁻¹' e.target
        · exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
        · have hnotK : x ∉ K_euc := fun h ↦ hx (hV_sub (hKeuc_sub h))
          dsimp only [Aψ]
          rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hψe_zero x hnotK, map_zero]
      have hAψ_cd : ContDiff ℝ ∞ Aψ := by
        rw [contDiff_iff_contDiffAt]; intro x
        by_cases hx : x ∈ (eucRealCoordEquiv n) ⁻¹' e.target
        · have hU_open : IsOpen ((eucRealCoordEquiv n) ⁻¹' e.target) :=
            e.open_target.preimage (eucRealCoordEquiv n).continuous
          let coordR := (altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ
          have hψ_cd : ContDiffAt ℝ ∞ (cinfFormInEucChart n k e he ψ) x :=
            ((coordR.contDiff.comp_contDiffOn (ψ.contDiffOn e he)).comp
              (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hz ↦ hz).contDiffAt
              (hU_open.mem_nhds hx)
          have hA_cd : ContDiffAt ℝ ∞ (cinfChartMetricOp g e he k) x :=
            (contDiffOn_cinfChartMetricOp g e he).contDiffAt (hU_open.mem_nhds hx)
          have hev : Aψ =ᶠ[𝓝 x] fun z ↦
              cinfChartMetricOp g e he k z (cinfFormInEucChart n k e he ψ z) := by
            filter_upwards [hU_open.mem_nhds hx] with z hz
            exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
          exact (contDiffAt_clm_apply_complex hA_cd hψ_cd).congr_of_eventuallyEq hev
        · have hnotK : x ∉ K_euc := fun h ↦ hx (hV_sub (hKeuc_sub h))
          have hev0 : Aψ =ᶠ[𝓝 x] 0 := by
            filter_upwards [hKeuc_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with z hz
            rw [hAψ_eq z, hψe_zero z hz, map_zero]; rfl
          exact (contDiffAt_const (c := (0 : AltFiber n k))).congr_of_eventuallyEq hev0
      have hAψ_supp : HasCompactSupport Aψ :=
        HasCompactSupport.of_support_subset_isCompact hKeuc_cpt fun x hx ↦ by
          by_contra hnotK
          rw [Function.mem_support, hAψ_eq x, hψe_zero x hnotK, map_zero] at hx
          exact hx rfl
      let wAψ : Lp (AltFiber n k) 2 (volume : Measure (EucSpace (2 * n))) :=
        (hAψ_supp.toSchwartzMap hAψ_cd).toLp 2 volume
      have hpair_L2 : ∀ v : ManifoldL2 g k,
          ⟪v, smoothToL2 g k ψ⟫_ℂ = ⟪sobolevToL2 (2 * n) (AltFiber n k) 1 (locL v), wAψ⟫_ℂ := by
        intro v
        refine DenseRange.induction_on (smoothToL2_denseRange g k) v
          (isClosed_eq (continuous_id.inner continuous_const)
            (((sobolevToL2 (2 * n) (AltFiber n k) 1).continuous.comp locL.continuous).inner
              continuous_const)) fun α ↦ ?_
        rw [inner_smoothToL2, chartLocL2_smoothToL2,
          cinfFormL2Inner_eq_eucIntegral_of_support_subset g he ψ α K hK_cpt hK_sub_src hψ_supp,
          L2.inner_def]
        have hsm := cinfFormInEucChart_cinfSmulFun_smooth_supp e he k hcb_r ρ hρ_cd hρ_sub α
        have hloc_ae : sobolevToL2 (2 * n) (AltFiber n k) 1
            (ccInfToSobolevH 0 1 (cinfFormInEucChart n k e he (cinfSmulFun ρ hρ_cd α))
              hsm.1 hsm.2.1) =ᵐ[volume]
            cinfFormInEucChart n k e he (cinfSmulFun ρ hρ_cd α) := by
          change sobolevToL2 (2 * n) (AltFiber n k) 1
            (schwartzFourierToSobolevH 0 1 (hsm.2.1.toSchwartzMap hsm.1)) =ᵐ[volume] _
          rw [sobolevToL2_schwartzFourierToSobolevH]
          exact (hsm.2.1.toSchwartzMap hsm.1).coeFn_toLp 2 volume
        refine integral_congr_ae ?_
        filter_upwards [hloc_ae,
          (hAψ_supp.toSchwartzMap hAψ_cd).coeFn_toLp 2 volume] with x hx1 hx2
        rw [hx1, hx2]
        change ⟪_, cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x)⟫_ℂ =
          ⟪_, Aψ x⟫_ℂ
        rw [hAψ_eq x]
        by_cases hxK : x ∈ K_euc
        · have hxV : x ∈ V := hKeuc_sub hxK
          have hxt : eucRealCoordEquiv n x ∈ e.target := hV_sub hxV
          have hρ1 : ρ (e.symm (eucRealCoordEquiv n x)) = 1 :=
            hρ_one _ ⟨eucRealCoordEquiv n x, ⟨x, hxV, rfl⟩, rfl⟩
          dsimp only [cinfFormInEucChart]
          rw [cinfSmulFun_inChart_of_mem _ _ _ _ hxt, hρ1]
          simp
        · rw [hψe_zero x hxK, map_zero, inner_zero_right, inner_zero_right]
      rw [hpair_L2 (manifoldH1ToL2 g k u), hloc_compat, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgLoc_ae, (hAψ_supp.toSchwartzMap hAψ_cd).coeFn_toLp 2 volume] with x hxg hxw
      rw [hxw]
      change ⟪_, Aψ x⟫_ℂ =
        ⟪gLoc x, cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he ψ x)⟫_ℂ
      rw [hAψ_eq x]
      by_cases hxK : x ∈ K_euc
      · rw [hxg (hKeuc_sub hxK)]
      · rw [hψe_zero x hxK, map_zero, inner_zero_right, inner_zero_right]
  choose ePt hePt xPt rPt hrPt hcbPt gLoc hpIn hgLoc_cd hpairPt using hloc_pt
  let VPt : M → Set (EucSpace (2 * n)) := fun p ↦ Metric.ball (xPt p) (rPt p / 2)
  have hVPt_sub : ∀ p, VPt p ⊆ (eucRealCoordEquiv n) ⁻¹' (ePt p).target := fun p x hx ↦
    hcbPt p (by rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith [hrPt p])
  let WPt : M → Set M := fun p ↦ (ePt p).symm '' (eucRealCoordEquiv n '' VPt p)
  have hWPt_open : ∀ p, IsOpen (WPt p) := fun p ↦ by
    have hball_sub : eucRealCoordEquiv n '' VPt p ⊆ (ePt p).target := by
      rintro _ ⟨x, hx, rfl⟩; exact hVPt_sub p hx
    have hEq : WPt p = (ePt p).source ∩ (ePt p) ⁻¹' (eucRealCoordEquiv n '' VPt p) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(ePt p).map_target (hball_sub hw),
          by simpa [(ePt p).right_inv (hball_sub hw)] using hw⟩
      · rintro ⟨hy, hwy⟩; exact ⟨ePt p y, hwy, (ePt p).left_inv hy⟩
    rw [hEq]
    exact (ePt p).continuousOn.isOpen_inter_preimage (ePt p).open_source
      ((eucRealCoordEquiv n).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  have hWPt_sub_src : ∀ p, WPt p ⊆ (ePt p).source := fun p ↦ by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (ePt p).map_target (hVPt_sub p hx)
  -- Step 2: Overlap compatibility — on every `WPt p ∩ WPt q`, `gLoc p` and `gLoc q` transform
  -- identically under `pullback_compat`!
  have hoverlap : ∀ (p q : M) (y : M), y ∈ WPt p → y ∈ WPt q →
      ((altCoordEquiv n k).symm
          (gLoc q ((eucRealCoordEquiv n).symm (ePt q y)))).compContinuousLinearMap
        (fderiv ℝ ((ePt p).symm.trans (ePt q)) (ePt p y)) =
      (altCoordEquiv n k).symm (gLoc p ((eucRealCoordEquiv n).symm (ePt p y))) := by
    intro p q y hyp hyq
    let O_euc : Set (EucSpace (2 * n)) :=
      VPt p ∩ (fun x ↦ (ePt p).symm (eucRealCoordEquiv n x)) ⁻¹' WPt q
    have hO_open : IsOpen O_euc := by
      have h1 : IsOpen (eucRealCoordEquiv n '' VPt p ∩ (ePt p).symm ⁻¹' WPt q) :=
        ((ePt p).continuousOn_symm.mono (by
          rintro _ ⟨x, hx, rfl⟩; exact hVPt_sub p hx)).isOpen_inter_preimage
          ((eucRealCoordEquiv n).toHomeomorph.isOpenMap _ Metric.isOpen_ball) (hWPt_open q)
      have h2 := h1.preimage (eucRealCoordEquiv n).continuous
      have hEq : O_euc = (eucRealCoordEquiv n) ⁻¹'
          (eucRealCoordEquiv n '' VPt p ∩ (ePt p).symm ⁻¹' WPt q) := by
        ext x; simp [O_euc, (eucRealCoordEquiv n).injective.mem_set_image]
      rw [hEq]; exact h2
    have hx_p_O : (eucRealCoordEquiv n).symm (ePt p y) ∈ O_euc := by
      rcases hyp with ⟨w, ⟨x, hx, rfl⟩, hy_eq⟩
      have hwx : ePt p y = eucRealCoordEquiv n x := by
        rw [← hy_eq, (ePt p).right_inv (hVPt_sub p hx)]
      rw [hwx, (eucRealCoordEquiv n).symm_apply_apply]
      exact ⟨hx, by change (ePt p).symm (eucRealCoordEquiv n x) ∈ WPt q; rw [hy_eq]; exact hyq⟩
    let η_q : EucSpace (2 * n) → AltFiber n k := fun x ↦
      altCoordEquiv n k
        (((altCoordEquiv n k).symm
          (gLoc q ((eucRealCoordEquiv n).symm
            (((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x))))).compContinuousLinearMap
          (fderiv ℝ ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x)))
    have hO_sub_tr : eucRealCoordEquiv n '' O_euc ⊆ ((ePt p).symm.trans (ePt q)).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hVPt_sub p hx.1, hWPt_sub_src q hx.2⟩
    have hηq_cd : ContDiffOn ℝ ∞ η_q O_euc := by
      have htr : ContDiffOn ℝ ∞ ((ePt p).symm.trans (ePt q))
          (((ePt p).symm.trans (ePt q)).source) :=
        (chartTransition_contDiffOn_real (hePt p) (hePt q)).of_le (by simp)
      let W_tr : Set (Fin n → ℂ) := eucRealCoordEquiv n '' O_euc
      have hWtr_open : IsOpen W_tr := (eucRealCoordEquiv n).toHomeomorph.isOpenMap _ hO_open
      let symmR := (altCoordEquiv n k).symm.toContinuousLinearMap.restrictScalars ℝ
      have hinner : ContDiffOn ℝ ∞
          (fun w ↦ (altCoordEquiv n k).symm
            (gLoc q ((eucRealCoordEquiv n).symm (((ePt p).symm.trans (ePt q)) w)))) W_tr := by
        refine symmR.contDiff.comp_contDiffOn
          ((hgLoc_cd q).comp ((eucRealCoordEquiv n).symm.contDiff.comp_contDiffOn
            (htr.mono hO_sub_tr)) ?_)
        rintro _ ⟨x, hx, rfl⟩
        rcases hx.2 with ⟨w', ⟨z, hz, rfl⟩, hy'⟩
        have h1 : ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x) =
            eucRealCoordEquiv n z := by
          calc ((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x)
              = ePt q ((ePt p).symm (eucRealCoordEquiv n x)) := rfl
            _ = ePt q ((ePt q).symm (eucRealCoordEquiv n z)) := congrArg (ePt q) hy'.symm
            _ = eucRealCoordEquiv n z := (ePt q).right_inv (hVPt_sub q hz)
        dsimp only
        rw [h1, (eucRealCoordEquiv n).symm_apply_apply]; exact hz
      have hpull := contDiffOn_compCLM_fderiv hWtr_open (htr.mono hO_sub_tr) hinner
      let coordR := (altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ
      exact (coordR.contDiff.comp_contDiffOn hpull).comp
        (eucRealCoordEquiv n).contDiff.contDiffOn fun x hx ↦ ⟨x, hx, rfl⟩
    have hdiff_zero : ∀ x ∈ O_euc, gLoc p x - η_q x = 0 := by
      have hgp_O : ContDiffOn ℝ ∞ (gLoc p) O_euc := (hgLoc_cd p).mono fun _ hx ↦ hx.1
      refine eq_zero_of_integral_inner_metricOp_eq_zero g (ePt p) (hePt p) k hO_open
        (fun x hx ↦ hVPt_sub p hx.1) (hgp_O.sub hηq_cd) ?_
      intro φ hφ_cd hφ_supp hφ_sub
      have hφ_sub_U : tsupport φ ⊆ (eucRealCoordEquiv n) ⁻¹' (ePt p).target :=
        hφ_sub.trans fun _ hx ↦ hVPt_sub p hx.1
      let ψ := cinfFormOfChartCompactSupport (ePt p) (hePt p) k φ hφ_cd hφ_supp hφ_sub_U
      have hψ_euc := cinfFormInEucChart_ofChartCompactSupport (ePt p) (hePt p) k φ hφ_cd hφ_supp
        hφ_sub_U
      let K_ψ : Set M := (ePt p).symm '' (eucRealCoordEquiv n '' tsupport φ)
      have hKψ_tgt : eucRealCoordEquiv n '' tsupport φ ⊆ (ePt p).target := by
        rintro _ ⟨x, hx, rfl⟩; exact hφ_sub_U hx
      have hKψ_cpt : IsCompact K_ψ :=
        (hφ_supp.isCompact.image (eucRealCoordEquiv n).continuous).image_of_continuousOn
          ((ePt p).continuousOn_symm.mono hKψ_tgt)
      have hKψ_sub_Wp : K_ψ ⊆ WPt p := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, (hφ_sub hx).1, rfl⟩, rfl⟩
      have hKψ_sub_Wq : K_ψ ⊆ WPt q := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hφ_sub hx).2
      have hψ_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K_ψ → ψ.inChart e' he' w = 0 :=
        fun _ _ _ hw hnotK ↦
          cinfFormOfChartCompactSupport_vanish_outside (ePt p) (hePt p) k φ hφ_cd hφ_supp hφ_sub_U
            hw hnotK
      -- Build a smooth global form `β_q` agreeing with `gLoc q` on `K_ψ`:
      let K_q_euc : Set (EucSpace (2 * n)) := (eucRealCoordEquiv n).symm '' (ePt q '' K_ψ)
      have hKq_cpt : IsCompact K_q_euc :=
        (hKψ_cpt.image_of_continuousOn ((ePt q).continuousOn.mono
          (hKψ_sub_Wq.trans (hWPt_sub_src q)))).image (eucRealCoordEquiv n).symm.continuous
      have hKq_sub : K_q_euc ⊆ VPt q := by
        rintro _ ⟨_, ⟨z, hzK, rfl⟩, rfl⟩
        rcases hKψ_sub_Wq hzK with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [(ePt q).right_inv (hVPt_sub q hx), (eucRealCoordEquiv n).symm_apply_apply]; exact hx
      -- Smooth cutoff `χ_q` equal to `1` on `K_q_euc` and supported in `VPt q`:
      have hχq_ex : ∃ χ_q : EucSpace (2 * n) → ℝ, ContDiff ℝ ∞ χ_q ∧ HasCompactSupport χ_q ∧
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
            rw [Metric.mem_closedBall] at h1
            exact Metric.mem_ball.mpr (by linarith)
          · exact χb.one_of_mem_closedBall (Metric.mem_closedBall.mpr
              ((hmax hz).trans (le_max_left _ _)))
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun z hz ↦ by
            rw [hne] at hz; exact hz.elim⟩
      obtain ⟨χ_q, hχq_cd, hχq_supp, hχq_sub, hχq_one⟩ := hχq_ex
      let gq_cut : EucSpace (2 * n) → AltFiber n k := fun z ↦ χ_q z • gLoc q z
      have hgqc_cd : ContDiff ℝ ∞ gq_cut :=
        contDiff_smul_of_tsupport_subset_open Metric.isOpen_ball hχq_cd hχq_sub (hgLoc_cd q)
      have hgqc_supp : HasCompactSupport gq_cut := hasCompactSupport_smul_right hχq_supp _
      have hgqc_sub : tsupport gq_cut ⊆ (eucRealCoordEquiv n) ⁻¹' (ePt q).target :=
        (closure_minimal (fun z hz ↦ by
          rw [Function.mem_support] at hz
          exact subset_closure fun h0 ↦ hz (by simp [gq_cut, h0])) isClosed_closure).trans
          (hχq_sub.trans (hVPt_sub q))
      let β_q := cinfFormOfChartCompactSupport (ePt q) (hePt q) k gq_cut hgqc_cd hgqc_supp hgqc_sub
      have hβq_eq_q : cinfFormInEucChart n k (ePt q) (hePt q) β_q = gq_cut :=
        cinfFormInEucChart_ofChartCompactSupport (ePt q) (hePt q) k gq_cut
          hgqc_cd hgqc_supp hgqc_sub
      have hβq_on_p : ∀ x ∈ tsupport φ, cinfFormInEucChart n k (ePt p) (hePt p) β_q x = η_q x := by
        intro x hx
        have hxO := hφ_sub hx
        have hmem_tr : eucRealCoordEquiv n x ∈ ((ePt p).symm.trans (ePt q)).source :=
          hO_sub_tr ⟨x, hxO, rfl⟩
        have h1 := β_q.pullback_compat (ePt p) (hePt p) (ePt q) (hePt q)
          (eucRealCoordEquiv n x) hmem_tr
        dsimp only [cinfFormInEucChart, η_q]
        rw [← h1]
        congr 1; congr 1
        have hq_mem : (eucRealCoordEquiv n).symm (((ePt p).symm.trans (ePt q))
            (eucRealCoordEquiv n x)) ∈ K_q_euc := by
          refine ⟨((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x),
            ⟨(ePt p).symm (eucRealCoordEquiv n x),
              ⟨eucRealCoordEquiv n x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have h2 := congrFun hβq_eq_q
          ((eucRealCoordEquiv n).symm (((ePt p).symm.trans (ePt q)) (eucRealCoordEquiv n x)))
        dsimp only [cinfFormInEucChart] at h2
        rw [(eucRealCoordEquiv n).apply_symm_apply] at h2
        have h3 := congrArg (altCoordEquiv n k).symm h2
        rw [(altCoordEquiv n k).symm_apply_apply] at h3
        rw [h3]; dsimp only [gq_cut]; rw [hχq_one _ hq_mem, one_smul]
      -- Compute `∫ x, ⟪gLoc p x, A_p x (φ x)⟫` vs `∫ x, ⟪η_q x, A_p x (φ x)⟫`:
      have hIp : (∫ x, ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) =
          ⟪manifoldH1ToL2 g k u, smoothToL2 g k ψ⟫_ℂ := by
        rw [hpairPt p ψ K_ψ hKψ_cpt hKψ_sub_Wp hψ_supp, hψ_euc]
      have hIq : (∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) =
          ⟪manifoldH1ToL2 g k u, smoothToL2 g k ψ⟫_ℂ := by
        have hL2_p : cinfFormL2Inner g k ψ β_q =
            ∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ := by
          rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g (hePt p) ψ β_q
            K_ψ hKψ_cpt (hKψ_sub_Wp.trans (hWPt_sub_src p)) hψ_supp, hψ_euc]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          by_cases hx : x ∈ tsupport φ
          · rw [hβq_on_p x hx]
          · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp [hφ0]
        have hL2_q : cinfFormL2Inner g k ψ β_q =
            ⟪manifoldH1ToL2 g k u, smoothToL2 g k ψ⟫_ℂ := by
          rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g (hePt q) ψ β_q
            K_ψ hKψ_cpt (hKψ_sub_Wq.trans (hWPt_sub_src q)) hψ_supp,
            hpairPt q ψ K_ψ hKψ_cpt hKψ_sub_Wq hψ_supp]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          by_cases hz : z ∈ K_q_euc
          · rw [hβq_eq_q]; dsimp only [gq_cut]; rw [hχq_one z hz, one_smul]
          · by_cases hzt : eucRealCoordEquiv n z ∈ (ePt q).target
            · have hnotK : (ePt q).symm (eucRealCoordEquiv n z) ∉ K_ψ := fun hmem ↦ hz
                ⟨eucRealCoordEquiv n z,
                  ⟨(ePt q).symm (eucRealCoordEquiv n z), hmem, (ePt q).right_inv hzt⟩,
                  (eucRealCoordEquiv n).symm_apply_apply z⟩
              dsimp only [cinfFormInEucChart]
              rw [hψ_supp (ePt q) (hePt q) _ hzt hnotK, map_zero, map_zero,
                inner_zero_right, inner_zero_right]
            · dsimp only [cinfFormInEucChart]
              rw [ψ.zero_outside (ePt q) (hePt q) _ hzt, map_zero, map_zero,
                inner_zero_right, inner_zero_right]
        exact hL2_p.symm.trans hL2_q
      have hint_p : Integrable
          (fun x ↦ ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) volume := by
        have hcont : Continuous
            (fun x ↦ ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) := by
          rw [continuous_iff_continuousAt]; intro x
          by_cases hx : x ∈ O_euc
          · exact ((hgLoc_cd p).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hx.1)).inner
              (((contDiffOn_cinfChartMetricOp g (ePt p) (hePt p)).continuousOn.continuousAt
                (((ePt p).open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds
                  (hVPt_sub p hx.1))).clm_apply hφ_cd.continuous.continuousAt)
          · have hev0 : (fun z ↦
                ⟪gLoc p z, cinfChartMetricOp g (ePt p) (hePt p) k z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)]
                with z hz; simp [hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hint_q : Integrable
          (fun x ↦ ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) volume := by
        have hcont : Continuous
            (fun x ↦ ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) := by
          rw [continuous_iff_continuousAt]; intro x
          by_cases hx : x ∈ O_euc
          · exact (hηq_cd.continuousOn.continuousAt (hO_open.mem_nhds hx)).inner
              (((contDiffOn_cinfChartMetricOp g (ePt p) (hePt p)).continuousOn.continuousAt
                (((ePt p).open_target.preimage (eucRealCoordEquiv n).continuous).mem_nhds
                  (hVPt_sub p hx.1))).clm_apply hφ_cd.continuous.continuousAt)
          · have hev0 : (fun z ↦
                ⟪η_q z, cinfChartMetricOp g (ePt p) (hePt p) k z (φ z)⟫_ℂ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx (hφ_sub hts)]
                with z hz; simp [hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hsub : (∫ x, ⟪gLoc p x - η_q x,
            cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) =
          (∫ x, ⟪gLoc p x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) -
          (∫ x, ⟪η_q x, cinfChartMetricOp g (ePt p) (hePt p) k x (φ x)⟫_ℂ) := by
        simp_rw [inner_sub_left]
        exact integral_sub hint_p hint_q
      rw [hsub, hIp, hIq, sub_self]
    have h0 := sub_eq_zero.mp (hdiff_zero _ hx_p_O)
    have h1 := congrArg (altCoordEquiv n k).symm h0
    dsimp only [η_q] at h1
    rw [(altCoordEquiv n k).symm_apply_apply, (eucRealCoordEquiv n).apply_symm_apply] at h1
    have htr_val : ((ePt p).symm.trans (ePt q)) (ePt p y) = ePt q y := by
      change ePt q ((ePt p).symm (ePt p y)) = ePt q y
      rw [(ePt p).left_inv (hWPt_sub_src p hyp)]
    rw [htr_val] at h1
    exact h1.symm
  -- Step 3: Glue `{gLoc p}` into a global smooth form `u_sm : CInfDifferentialForm n M k`!
  let u_sm : CInfDifferentialForm n M k :=
    { inChart := fun e _ w ↦
        if w ∈ e.target then
          let p := e.symm w
          ((altCoordEquiv n k).symm
            (gLoc p ((eucRealCoordEquiv n).symm (ePt p p)))).compContinuousLinearMap
            (fderiv ℝ (e.symm.trans (ePt p)) w)
        else 0
      zero_outside := fun _ _ _ hw ↦ ite_eq_right_iff.mpr fun h ↦ (hw h).elim
      contDiffOn := fun e he w₀ hw₀ ↦ by
        let p₀ := e.symm w₀
        let U_loc : Set (Fin n → ℂ) := e.target ∩ e.symm ⁻¹' WPt p₀
        have hUloc_open : IsOpen U_loc :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target (hWPt_open p₀)
        have hw₀_U : w₀ ∈ U_loc := ⟨hw₀, hpIn p₀⟩
        have hUloc_sub_tr : U_loc ⊆ (e.symm.trans (ePt p₀)).source := fun w hw ↦
          ⟨hw.1, hWPt_sub_src p₀ hw.2⟩
        have htr : ContDiffOn ℝ ∞ (e.symm.trans (ePt p₀)) U_loc :=
          ((chartTransition_contDiffOn_real he (hePt p₀)).of_le
            (le_top : (∞ : WithTop ℕ∞) ≤ ω)).mono hUloc_sub_tr
        let symmR := (altCoordEquiv n k).symm.toContinuousLinearMap.restrictScalars ℝ
        have hinner : ContDiffOn ℝ ∞
            (fun w ↦ (altCoordEquiv n k).symm
              (gLoc p₀ ((eucRealCoordEquiv n).symm ((e.symm.trans (ePt p₀)) w)))) U_loc := by
          refine symmR.contDiff.comp_contDiffOn
            ((hgLoc_cd p₀).comp ((eucRealCoordEquiv n).symm.contDiff.comp_contDiffOn htr) ?_)
          intro w hw
          rcases hw.2 with ⟨_, ⟨x, hx, rfl⟩, hy'⟩
          have hval : (e.symm.trans (ePt p₀)) w = eucRealCoordEquiv n x := by
            calc (e.symm.trans (ePt p₀)) w = ePt p₀ (e.symm w) := rfl
              _ = ePt p₀ ((ePt p₀).symm (eucRealCoordEquiv n x)) := congrArg (ePt p₀) hy'.symm
              _ = eucRealCoordEquiv n x := (ePt p₀).right_inv (hVPt_sub p₀ hx)
          dsimp only
          rw [hval, (eucRealCoordEquiv n).symm_apply_apply]; exact hx
        have hpull := contDiffOn_compCLM_fderiv hUloc_open htr hinner
        have hev : (fun w ↦ if w ∈ e.target then
              ((altCoordEquiv n k).symm
                (gLoc (e.symm w) ((eucRealCoordEquiv n).symm
                  (ePt (e.symm w) (e.symm w))))).compContinuousLinearMap
                (fderiv ℝ (e.symm.trans (ePt (e.symm w))) w) else 0) =ᶠ[𝓝 w₀]
            (fun w ↦ ((altCoordEquiv n k).symm
              (gLoc p₀ ((eucRealCoordEquiv n).symm
                ((e.symm.trans (ePt p₀)) w)))).compContinuousLinearMap
              (fderiv ℝ (e.symm.trans (ePt p₀)) w)) := by
          filter_upwards [hUloc_open.mem_nhds hw₀_U] with w hw
          rw [ite_eq_left_iff.mpr fun h ↦ (h hw.1).elim]
          let p := e.symm w
          have hov := hoverlap p p₀ p (hpIn p) hw.2
          have hfd_comp : fderiv ℝ (e.symm.trans (ePt p₀)) w =
              (fderiv ℝ ((ePt p).symm.trans (ePt p₀)) (ePt p p)).comp
                (fderiv ℝ (e.symm.trans (ePt p)) w) := by
            have hev_t : (e.symm.trans (ePt p₀)) =ᶠ[𝓝 w]
                ((ePt p).symm.trans (ePt p₀)) ∘ (e.symm.trans (ePt p)) := by
              let V_t := U_loc ∩ (e.symm.trans (ePt p)).source
              have hVt_open : IsOpen V_t := hUloc_open.inter (e.symm.trans (ePt p)).open_source
              filter_upwards [hVt_open.mem_nhds ⟨hw, ⟨hw.1, hWPt_sub_src p (hpIn p)⟩⟩] with z hz
              have hzp : e.symm z ∈ (ePt p).source := hz.2.2
              change ePt p₀ (e.symm z) = ePt p₀ ((ePt p).symm (ePt p (e.symm z)))
              rw [(ePt p).left_inv hzp]
            have hd1 : DifferentiableAt ℝ (e.symm.trans (ePt p)) w :=
              (((chartTransition_contDiffOn_real he (hePt p)).of_le
                (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
                ((e.symm.trans (ePt p)).open_source.mem_nhds
                  ⟨hw.1, hWPt_sub_src p (hpIn p)⟩)).differentiableAt (by simp)
            have hd2 : DifferentiableAt ℝ ((ePt p).symm.trans (ePt p₀)) (ePt p p) :=
              (((chartTransition_contDiffOn_real (hePt p) (hePt p₀)).of_le
                (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
                (((ePt p).symm.trans (ePt p₀)).open_source.mem_nhds
                  ⟨(ePt p).map_source (hWPt_sub_src p (hpIn p)), by
                    change (ePt p).symm (ePt p p) ∈ (ePt p₀).source
                    rw [(ePt p).left_inv (hWPt_sub_src p (hpIn p))]
                    exact hWPt_sub_src p₀ hw.2⟩)).differentiableAt (by simp)
            rw [hev_t.fderiv_eq, fderiv_comp w hd2 hd1]; rfl
          rw [hfd_comp, ← hov]
          ext v; rfl
        exact ((hpull.contDiffAt (hUloc_open.mem_nhds hw₀_U)).congr_of_eventuallyEq
          hev).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        rw [ite_eq_left_iff.mpr fun h ↦ (h hw2).elim, ite_eq_left_iff.mpr fun h ↦ (h hw1).elim]
        have hsymm : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        rw [hsymm]
        let p := e₁.symm w
        have hfd : fderiv ℝ (e₁.symm.trans (ePt p)) w =
            (fderiv ℝ (e₂.symm.trans (ePt p)) ((e₁.symm.trans e₂) w)).comp
              (fderiv ℝ (e₁.symm.trans e₂) w) := by
          have hev : (e₁.symm.trans (ePt p)) =ᶠ[𝓝 w]
              (e₂.symm.trans (ePt p)) ∘ (e₁.symm.trans e₂) := by
            let V := (e₁.symm.trans e₂).source ∩ (e₁.symm.trans (ePt p)).source
            have hV_open : IsOpen V :=
              (e₁.symm.trans e₂).open_source.inter (e₁.symm.trans (ePt p)).open_source
            filter_upwards [hV_open.mem_nhds ⟨hw, ⟨hw.1, hWPt_sub_src p (hpIn p)⟩⟩] with z hz
            have hz2 : e₁.symm z ∈ e₂.source := hz.1.2
            change ePt p (e₁.symm z) = ePt p (e₂.symm (e₂ (e₁.symm z)))
            rw [e₂.left_inv hz2]
          have hd1 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
            (((chartTransition_contDiffOn_real he₁ he₂).of_le
              (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
              ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (e₂.symm.trans (ePt p)) ((e₁.symm.trans e₂) w) :=
            (((chartTransition_contDiffOn_real he₂ (hePt p)).of_le
              (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
              ((e₂.symm.trans (ePt p)).open_source.mem_nhds
                ⟨hw2, by
                  change e₂.symm ((e₁.symm.trans e₂) w) ∈ (ePt p).source
                  rw [hsymm]; exact hWPt_sub_src p (hpIn p)⟩)).differentiableAt (by simp)
          rw [hev.fderiv_eq, fderiv_comp w hd2 hd1]
        dsimp only
        rw [hfd]
        ext v; rfl }
  -- Verify `u_sm` agrees with `gLoc p` on `VPt p`:
  have husm_on_VPt : ∀ p x, x ∈ VPt p →
      cinfFormInEucChart n k (ePt p) (hePt p) u_sm x = gLoc p x := fun p x hx ↦ by
    have hxt : eucRealCoordEquiv n x ∈ (ePt p).target := hVPt_sub p hx
    let y := (ePt p).symm (eucRealCoordEquiv n x)
    have hyp : y ∈ WPt p := ⟨eucRealCoordEquiv n x, ⟨x, hx, rfl⟩, rfl⟩
    have hov := hoverlap p y y hyp (hpIn y)
    have hepy : ePt p y = eucRealCoordEquiv n x := (ePt p).right_inv hxt
    rw [hepy, (eucRealCoordEquiv n).symm_apply_apply] at hov
    dsimp only [cinfFormInEucChart, u_sm]
    simp only [hxt, ↓reduceIte]
    rw [hov, (altCoordEquiv n k).apply_symm_apply]
  -- Step 4: Prove `manifoldH1ToL2 g k u = smoothToL2 g k u_sm` via finite partition of unity!
  have hu_eq_usm : manifoldH1ToL2 g k u = smoothToL2 g k u_sm := by
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover WPt hWPt_open
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpIn p⟩)
    let N := F.card
    let idx : Fin N ≃ {p : M // p ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let W_fin : Fin N → Set M := fun i ↦ WPt (idx i).val
    have hWfin_open : ∀ i, IsOpen (W_fin i) := fun i ↦ hWPt_open _
    have hWfin_cov : (Set.univ : Set M) ⊆ ⋃ i : Fin N, W_fin i := fun y hy ↦ by
      have h1 := hF_cov hy
      rw [Set.mem_iUnion₂] at h1
      obtain ⟨p, hpF, hyp⟩ := h1
      exact Set.mem_iUnion.mpr ⟨idx.symm ⟨p, hpF⟩, by simpa [W_fin] using hyp⟩
    obtain ⟨fP, hfP_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Fin n → ℂ))
      isClosed_univ W_fin hWfin_open hWfin_cov
    have hfP_cd : ∀ (i : Fin N) (e : OpenPartialHomeomorph M (Fin n → ℂ)),
        e ∈ atlas (Fin n → ℂ) M → ContDiffOn ℝ ∞ ((fP i) ∘ e.symm) e.target :=
      fun i e he w hw ↦ by
        let y : M := e.symm w
        let c := chartAt (Fin n → ℂ) y
        have hc : c ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
        have hfx : ContDiffOn ℝ ∞ ((fP i) ∘ c.symm) c.target := by
          have h0 := (contMDiff_iff.mp (fP i).contMDiff).2 y (fP i y)
          simpa [c, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id,
            Set.inter_univ, Set.univ_inter] using h0
        have htr : ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source :=
          (chartTransition_contDiffOn_real he hc).of_le (by simp)
        have hmem_tr : w ∈ (e.symm.trans c).source := ⟨hw, mem_chart_source _ _⟩
        have hev : ((fP i) ∘ e.symm) =ᶠ[𝓝 w] ((fP i) ∘ c.symm) ∘ (e.symm.trans c) := by
          filter_upwards [(e.symm.trans c).open_source.mem_nhds hmem_tr] with z hz
          have hzc : e.symm z ∈ c.source := hz.2
          change fP i (e.symm z) = fP i (c.symm (c (e.symm z)))
          rw [c.left_inv hzc]
        exact (((hfx.contDiffAt (c.open_target.mem_nhds
          (c.map_source (mem_chart_source _ _)))).comp w
          (htr.contDiffAt ((e.symm.trans c).open_source.mem_nhds hmem_tr))).congr_of_eventuallyEq
          hev).contDiffWithinAt
    have hinner_eq : ∀ ψ : CInfDifferentialForm n M k,
        ⟪manifoldH1ToL2 g k u, smoothToL2 g k ψ⟫_ℂ =
          ⟪smoothToL2 g k u_sm, smoothToL2 g k ψ⟫_ℂ := fun ψ ↦ by
      have hsum_ψ : ∑ i : Fin N, cinfSmulFun (fP i) (hfP_cd i) ψ = ψ := by
        ext e he w v'
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
          have hterm : ∀ i : Fin N, (cinfSmulFun (fP i) (hfP_cd i) ψ).inChart e he w v' =
              (fP i (e.symm w) : ℂ) * ψ.inChart e he w v' := fun i ↦ by
            rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]; rfl
          simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
          have h1 : ∑ i : Fin N, fP i (e.symm w) = 1 := by
            have := fP.sum_eq_one (Set.mem_univ (e.symm w))
            rwa [finsum_eq_sum_of_fintype] at this
          rw [h1, Complex.ofReal_one, one_mul]
        · rw [CInfDifferentialForm.inChart_sum, ψ.zero_outside e he w hw]
          simp [fun i ↦ (cinfSmulFun (fP i) (hfP_cd i) ψ).zero_outside e he w hw]
      rw [← hsum_ψ, map_sum, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let p := (idx i).val
      let ψ_i := cinfSmulFun (fP i) (hfP_cd i) ψ
      let K_i : Set M := tsupport (fP i)
      have hKi_cpt : IsCompact K_i :=
        isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
      have hKi_sub : K_i ⊆ WPt p := hfP_sub i
      have hψi_supp : ∀ e' he' w, w ∈ e'.target → e'.symm w ∉ K_i → ψ_i.inChart e' he' w = 0 :=
        fun _ _ _ hw hnotK ↦ by
          rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw, image_eq_zero_of_notMem_tsupport hnotK]; simp
      rw [hpairPt p ψ_i K_i hKi_cpt hKi_sub hψi_supp, inner_smoothToL2,
        cinfFormL2Inner_eq_eucIntegral_of_support_subset g (hePt p) ψ_i u_sm
          K_i hKi_cpt (hKi_sub.trans (hWPt_sub_src p)) hψi_supp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ VPt p
      · rw [husm_on_VPt p x hx]
      · by_cases hxt : eucRealCoordEquiv n x ∈ (ePt p).target
        · have hnotK : (ePt p).symm (eucRealCoordEquiv n x) ∉ K_i := fun hmem ↦ by
            rcases hKi_sub hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
            have hxz : x = z := (eucRealCoordEquiv n).injective (by
              rw [← (ePt p).right_inv hxt, ← hEq, (ePt p).right_inv (hVPt_sub p hz)])
            exact hx (hxz ▸ hz)
          dsimp only [cinfFormInEucChart]
          rw [hψi_supp (ePt p) (hePt p) _ hxt hnotK, map_zero, map_zero,
            inner_zero_right, inner_zero_right]
        · dsimp only [cinfFormInEucChart]
          rw [ψ_i.zero_outside (ePt p) (hePt p) _ hxt, map_zero, map_zero,
            inner_zero_right, inner_zero_right]
    have hall : ∀ v : ManifoldL2 g k,
        ⟪manifoldH1ToL2 g k u - smoothToL2 g k u_sm, v⟫_ℂ = 0 := fun v ↦ by
      refine DenseRange.induction_on (smoothToL2_denseRange g k) v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun ψ ↦ ?_
      rw [inner_sub_left, hinner_eq ψ, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  -- Step 5: Deduce `cinfLaplacianDeRham g k u_sm = f` by testing against `Δ_d u_sm - f`!
  refine ⟨u_sm, hu_eq_usm, ?_⟩
  have hL2_eq : ∀ ψ : CInfDifferentialForm n M k,
      cinfFormL2Inner g k ψ (cinfLaplacianDeRham g k u_sm - f) = 0 := fun ψ ↦ by
    rw [← inner_smoothToL2, map_sub, inner_sub_left, inner_smoothToL2,
      ← cinfFormL2Inner_laplacianDeRham_left, ← inner_smoothToL2, ← hu_eq_usm, hweak ψ, sub_self]
  exact sub_eq_zero.mp ((cinfFormL2Inner_self_eq_zero_iff g _).mp (hL2_eq _))

/-- Every weak harmonic `L²` form `h ∈ weakHarmonicSubspace g k` is represented by a global
`C^∞` harmonic form `α ∈ CInfHarmonicForms g k`! -/
theorem weakHarmonic_eq_smoothHarmonic [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    {h : ManifoldL2 g k} (hh : h ∈ weakHarmonicSubspace g k) :
    ∃ α : CInfHarmonicForms g k, h = smoothToL2 g k α.val := by
  obtain ⟨hKh, hweak⟩ := weakHarmonic_weak_laplacian_zero g k hh
  have hweak0 : ∀ ψ : CInfDifferentialForm n M k,
      ⟪manifoldH1ToL2 g k (resolventH1 g k h), smoothToL2 g k (cinfLaplacianDeRham g k ψ)⟫_ℂ =
        ⟪smoothToL2 g k 0, smoothToL2 g k ψ⟫_ℂ := fun ψ ↦ by
    rw [hweak ψ, map_zero, inner_zero_left]
  obtain ⟨α, hα_eq, hΔα⟩ := global_elliptic_regularity g k hweak0
  exact ⟨⟨α, hΔα⟩, hKh.symm.trans hα_eq⟩

/-- **Elliptic Hodge–Laplacian Decomposition (`cinfHodge_laplacian_decomposition`)**:
On EVERY compact Hausdorff Kähler manifold `(M, g)` and in EVERY degree `k : ℕ`, every global
`C^∞` `k`-form `α` decomposes as `α = h + Δ_d η` with `h ∈ ℋ^k_{C^∞}(M, g)` harmonic and
`η ∈ Ω^k_{C^∞}(M)` smooth! -/
theorem cinfHodge_laplacian_decomposition [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (α : CInfDifferentialForm n M k) :
    ∃ (h : CInfHarmonicForms g k) (η : CInfDifferentialForm n M k),
      α = h.val + cinfLaplacianDeRham g k η := by
  obtain ⟨hL2, hhL2, hβ_orth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := weakHarmonicSubspace g k)
      (smoothToL2 g k α)
  obtain ⟨h, rfl⟩ := weakHarmonic_eq_smoothHarmonic g k hhL2
  have hβ_eq : smoothToL2 g k α - smoothToL2 g k h.val = smoothToL2 g k (α - h.val) :=
    (map_sub (smoothToL2 g k) α h.val).symm
  rw [hβ_eq] at hβ_orth
  obtain ⟨u, _, hu_weak⟩ := exists_weak_green_sol g k hβ_orth
  obtain ⟨η, _, hΔη⟩ := global_elliptic_regularity g k hu_weak
  exact ⟨h, η, by rw [hΔη]; abel⟩

/-- **Classical Three-Way `L²`-Orthogonal Hodge Decomposition**
(`cinfHodge_orthogonal_decomposition`): on EVERY compact Hausdorff Kähler manifold `(M, g)`:
- In degree `0`: every `α` equals `h + d* γ` with `h` harmonic and `⟨h, d* γ⟩_{L²} = 0`.
- In degree `k + 1`: every `α` equals `h + d β + d* γ` with `h` harmonic and all three summands
  pairwise `L²`-orthogonal! -/
theorem cinfHodge_orthogonal_decomposition_zero [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 0) :
    ∃ (h : CInfHarmonicForms g 0) (γ : CInfDifferentialForm n M 1),
      α = h.val + cinfDStar g 0 γ ∧
      cinfFormL2Inner g 0 h.val (cinfDStar g 0 γ) = 0 := by
  obtain ⟨h, η, hα⟩ := cinfHodge_laplacian_decomposition g 0 α
  refine ⟨h, cinfExtDeriv n M 0 η, hα, ?_⟩
  rw [← cinfFormL2Inner_conj_symm, cinfFormL2Inner_dStar_left,
    cinfHarmonicDeRham_closed g h.prop, cinfFormL2Inner_zero_right, star_zero]

theorem cinfHodge_orthogonal_decomposition [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (α : CInfDifferentialForm n M (k + 1)) :
    ∃ (h : CInfHarmonicForms g (k + 1)) (β : CInfDifferentialForm n M k)
      (γ : CInfDifferentialForm n M (k + 2)),
      α = h.val + cinfExtDeriv n M k β + cinfDStar g (k + 1) γ ∧
      cinfFormL2Inner g (k + 1) h.val (cinfExtDeriv n M k β) = 0 ∧
      cinfFormL2Inner g (k + 1) h.val (cinfDStar g (k + 1) γ) = 0 ∧
      cinfFormL2Inner g (k + 1) (cinfExtDeriv n M k β) (cinfDStar g (k + 1) γ) = 0 := by
  obtain ⟨h, η, hα⟩ := cinfHodge_laplacian_decomposition g (k + 1) α
  have hcocl : cinfDStar g k h.val = 0 := ((cinfHarmonicDeRham_succ_iff g h.val).mp h.prop).2
  refine ⟨h, cinfDStar g k η, cinfExtDeriv n M (k + 1) η, ?_, ?_, ?_, ?_⟩
  · rw [hα]
    change h.val + (cinfExtDeriv n M k (cinfDStar g k η) +
      cinfDStar g (k + 1) (cinfExtDeriv n M (k + 1) η)) = _
    abel
  · rw [← cinfFormL2Inner_conj_symm, cinfFormL2Inner_extDeriv_left,
      hcocl, cinfFormL2Inner_zero_right, star_zero]
  · rw [← cinfFormL2Inner_conj_symm, cinfFormL2Inner_dStar_left,
      cinfHarmonicDeRham_closed g h.prop, cinfFormL2Inner_zero_right, star_zero]
  · rw [← cinfFormL2Inner_conj_symm, cinfFormL2Inner_dStar_left,
      cinfExtDeriv_sq, cinfFormL2Inner_zero_right, star_zero]

/-- **Surjectivity of Harmonic Representatives onto `C^∞` de Rham Cohomology**
(`cinfHarmonicToCInfDeRham_surjective`): on EVERY compact Hausdorff Kähler manifold `(M, g)` and
in EVERY degree `k : ℕ`, every `C^∞` de Rham cohomology class is represented by a harmonic form! -/
theorem cinfHarmonicToCInfDeRham_surjective [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    Function.Surjective (cinfHarmonicToCInfDeRham g k) := by
  intro c
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  cases k with
  | zero =>
    obtain ⟨h, γ, hdec, _⟩ := cinfHodge_orthogonal_decomposition_zero g α
    have hd_coex : cinfExtDeriv n M 0 (cinfDStar g 0 γ) = 0 := by
      have h1 := congrArg (cinfExtDeriv n M 0) hdec
      rw [hα, map_add, cinfHarmonicDeRham_closed g h.prop] at h1
      exact (zero_add _).symm.trans h1.symm
    have hcoex0 : cinfDStar g 0 γ = 0 := by
      apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
      rw [cinfFormL2Inner_dStar_left, hd_coex, cinfFormL2Inner_zero_right]
    refine ⟨h, ?_⟩
    rw [hcoex0, add_zero] at hdec
    change (Submodule.Quotient.mk ⟨h.val, cinfHarmonicDeRham_closed g h.prop⟩ :
        CInfDeRhamCohomology n M 0) = Submodule.Quotient.mk ⟨α, hα⟩
    congr 1; exact Subtype.ext hdec.symm
  | succ k' =>
    obtain ⟨h, β, γ, hdec, _, _, _⟩ := cinfHodge_orthogonal_decomposition g k' α
    have hd_coex : cinfExtDeriv n M (k' + 1) (cinfDStar g (k' + 1) γ) = 0 := by
      have h1 := congrArg (cinfExtDeriv n M (k' + 1)) hdec
      rw [hα, map_add, map_add, cinfHarmonicDeRham_closed g h.prop,
        cinfExtDeriv_sq, zero_add, zero_add] at h1
      exact h1.symm
    have hcoex0 : cinfDStar g (k' + 1) γ = 0 := by
      apply (cinfFormL2Inner_self_eq_zero_iff g _).mp
      rw [cinfFormL2Inner_dStar_left, hd_coex, cinfFormL2Inner_zero_right]
    refine ⟨h, ?_⟩
    rw [hcoex0, add_zero] at hdec
    change (Submodule.Quotient.mk ⟨h.val, cinfHarmonicDeRham_closed g h.prop⟩ :
        CInfDeRhamCohomology n M (k' + 1)) = Submodule.Quotient.mk ⟨α, hα⟩
    rw [Submodule.Quotient.eq]
    refine ⟨-β, ?_⟩
    change cinfExtDeriv n M k' (-β) = h.val - α
    rw [map_neg, hdec]
    abel

/-- **Bijectivity of `ℋ^k_{C^∞}(M, g) ≃ₗ[ℂ] H^k_{dR,C^∞}(M, ℂ)`** on EVERY compact Hausdorff
Kähler manifold `(M, g)` and EVERY degree `k : ℕ`! -/
theorem cinfHarmonicToCInfDeRham_bijective [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    Function.Bijective (cinfHarmonicToCInfDeRham g k) :=
  ⟨cinfHarmonicToCInfDeRham_injective g, cinfHarmonicToCInfDeRham_surjective g k⟩

/-- Canonical `ℂ`-linear isomorphism `ℋ^k_{C^∞}(M, g) ≃ₗ[ℂ] H^k_{dR,C^∞}(M, ℂ)`. -/
def cinfHarmonicDeRhamEquiv [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfHarmonicForms g k ≃ₗ[ℂ] CInfDeRhamCohomology n M k :=
  LinearEquiv.ofBijective (cinfHarmonicToCInfDeRham g k)
    (cinfHarmonicToCInfDeRham_bijective g k)

end GlobalRegularityAndHodge

-- === BÖLÜM 5: Her Düzgün Projektif Varyete İçin Koşulsuz Kanonik Saf ℚ-Hodge Yapısı ===

section SmoothProjectivePureHodge

open AlgebraicGeometry

/-- Induced Fubini–Study Kähler metric on ANY smooth projective variety `X / Spec ℂ` via its
projective embedding witness `[IsProjectiveOverSpecC toSpecC]`. -/
def smoothProjective_kahlerMetric
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [hproj : IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    KahlerManifoldMetric d (ComplexPoints toSpecC) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  ((Classical.choice hproj.exists_closedImmersion).holomorphicImmersion
    (d := d)).inducedKahlerMetric

/-- **Unconditional Elliptic Harmonic-to-de Rham Bijectivity on EVERY Smooth Projective Variety
`X / Spec ℂ`** in EVERY degree `k : ℕ`! -/
theorem smoothProjective_cinfHarmonicToCInfDeRham_bijective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Function.Bijective
      (cinfHarmonicToCInfDeRham
        (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  exact cinfHarmonicToCInfDeRham_bijective
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k

/-- **UNCONDITIONAL CANONICAL PURE `ℚ`-HODGE STRUCTURE FOR EVERY SMOOTH PROJECTIVE VARIETY**
(`smoothProjective_canonicalPureHodgeStructure`):
For **EVERY** smooth projective variety `X / Spec ℂ` of relative dimension `d` and **EVERY**
cohomological degree `k : ℕ`, constructs a genuine `PureHodgeStructure (k : ℤ)` whose underlying
`ℚ`-vector space is definitionally
`RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k`, with ZERO free fields, ZERO
extra hypotheses, ZERO axioms, and ZERO `sorry`! -/
def smoothProjective_canonicalPureHodgeStructure
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    PureHodgeStructure (k : ℤ) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  haveI := smoothProjective_rationalSingularCohomology_finite (d := d) (toSpecC := toSpecC) k
  canonicalPureHodgeStructureOfCInfHarmonics
    (smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)) k
    (smoothProjective_cinfHarmonicToCInfDeRham_bijective (d := d) (toSpecC := toSpecC) k).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)
    (smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) k)

@[simp]
lemma smoothProjective_canonicalPureHodgeStructure_carrier
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    (smoothProjective_canonicalPureHodgeStructure (d := d) (toSpecC := toSpecC) k).carrier =
      RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k :=
  rfl

/-- **Lefschetz `(1, 1)`-Bidegree Compatibility on Canonical Hodge Pieces**:
On EVERY compact Hausdorff Kähler manifold `(M, g)`, the `C^∞` Lefschetz operator `L = (- ∧ ω)`
maps every harmonic `(p, k - p)`-form to a harmonic `(p + 1, k + 1 - p)`-form, shifting the
canonical Hodge piece index from `p` to `p + 1`! -/
theorem canonicalHodgePiece_lefschetz_compat {n k p : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (hp : p ≤ k)
    (hDR_k : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing_k : Function.Bijective (singularToSmoothSingular n M k))
    (hDR_k2 : Function.Bijective (cinfDeRhamToSmoothSingular n M (k + 2)))
    (hSing_k2 : Function.Bijective (singularToSmoothSingular n M (k + 2)))
    (α : CInfHarmonicForms g k) (hα : α ∈ CInfHarmonicBidegree g k p) :
    ∃ β : CInfHarmonicForms g (k + 2),
      β.val = cinfLefschetz g k α.val ∧
      cinfHarmonicToComplexSingularEquiv g (k + 2)
        (cinfHarmonicToCInfDeRham_surjective g (k + 2)) hDR_k2 hSing_k2 β ∈
        canonicalHodgePieceOfCInfHarmonics g (k + 2)
          (cinfHarmonicToCInfDeRham_surjective g (k + 2)) hDR_k2 hSing_k2 ((p : ℤ) + 1) := by
  have _ := hDR_k
  have _ := hSing_k
  have hharm_L : cinfLefschetz g k α.val ∈ CInfHarmonicForms g (k + 2) := by
    change cinfLaplacianDeRham g (k + 2) (cinfLefschetz g k α.val) = 0
    rw [← cinfLaplacianDeRham_comm_lefschetz]
    have hα0 : cinfLaplacianDeRham g k α.val = 0 := α.prop
    rw [hα0, map_zero]
  let β : CInfHarmonicForms g (k + 2) := ⟨cinfLefschetz g k α.val, hharm_L⟩
  have hβ_bi : β ∈ CInfHarmonicBidegree g (k + 2) (p + 1) := by
    change cinfLefschetz g k α.val ∈ CInfBidegreeForms n M (k + 2) (p + 1)
    have hω_bi : SmoothDifferentialForm.toCInf 2 g.kahlerForm ∈ CInfBidegreeForms n M 2 1 := by
      rw [mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
      intro e he w z v
      change (g.kahlerForm.inChart e he w) (fun i ↦ z • v i) = _
      let hω := g.kahlerForm.inChart e he w
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      have hzv : (fun i : Fin 2 ↦ z • v i) = ![z • v 0, z • v 1] := by
        funext i; fin_cases i <;> rfl
      change hω (fun i ↦ z • v i) = z ^ 1 * star z ^ (2 - 1) * hω v
      rw [hzv]
      conv_rhs => rw [hv]
      have h11 := g.oneOne e he w
      have hre : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      have hsplit : ∀ u : Fin n → ℂ, z • u = z.re • u + z.im • (Complex.I • u) := fun u ↦ by
        ext j
        change z * u j = (z.re : ℂ) * u j + (z.im : ℂ) * (Complex.I * u j)
        conv_lhs => rw [hre]
        ring
      -- Expand bilinearity of `hω` on `(z • v 0, z • v 1)` using `J`-invariance `h11`:
      have hI0 : ∀ u₀ u₁ : Fin n → ℂ,
          hω ![Complex.I • u₀, Complex.I • u₁] = hω ![u₀, u₁] := fun u₀ u₁ ↦ h11 u₀ u₁
      have hI1 : ∀ u₀ u₁ : Fin n → ℂ,
          hω ![Complex.I • u₀, u₁] = -hω ![u₀, Complex.I • u₁] := fun u₀ u₁ ↦ by
        have h := h11 (Complex.I • u₀) u₁
        have hI2 : Complex.I • (Complex.I • u₀) = (-1 : ℝ) • u₀ := by
          ext j
          change Complex.I * (Complex.I * u₀ j) = ((-1 : ℝ) : ℂ) * u₀ j
          rw [← mul_assoc, Complex.I_mul_I]
          simp
        rw [hI2] at h
        have hneg : hω ![(-1 : ℝ) • u₀, Complex.I • u₁] = -hω ![u₀, Complex.I • u₁] := by
          have := hω.map_update_smul ![u₀, Complex.I • u₁] 0 (-1 : ℝ) u₀
          have hu : Function.update (![u₀, Complex.I • u₁]) 0 ((-1 : ℝ) • u₀) =
              ![(-1 : ℝ) • u₀, Complex.I • u₁] := by funext i; fin_cases i <;> rfl
          have hu0 : Function.update (![u₀, Complex.I • u₁]) 0 u₀ =
              ![u₀, Complex.I • u₁] := by funext i; fin_cases i <;> rfl
          rw [hu, hu0] at this; simpa using this
        rw [hneg] at h; exact h.symm
      have hexp : ∀ a b : ℝ, ∀ u₀ u₁ : Fin n → ℂ,
          hω ![a • u₀ + b • (Complex.I • u₀), a • u₁ + b • (Complex.I • u₁)] =
            ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * hω ![u₀, u₁] := fun a b u₀ u₁ ↦ by
        have hadd1 : hω ![a • u₀ + b • (Complex.I • u₀), a • u₁ + b • (Complex.I • u₁)] =
            hω ![a • u₀, a • u₁ + b • (Complex.I • u₁)] +
            hω ![b • (Complex.I • u₀), a • u₁ + b • (Complex.I • u₁)] := by
          have := hω.map_update_add ![u₀, a • u₁ + b • (Complex.I • u₁)] 0
            (a • u₀) (b • (Complex.I • u₀))
          have h1 : Function.update ![u₀, a • u₁ + b • (Complex.I • u₁)] 0
              (a • u₀ + b • (Complex.I • u₀)) =
              ![a • u₀ + b • (Complex.I • u₀), a • u₁ + b • (Complex.I • u₁)] := by
            funext i; fin_cases i <;> rfl
          have h2 : Function.update ![u₀, a • u₁ + b • (Complex.I • u₁)] 0 (a • u₀) =
              ![a • u₀, a • u₁ + b • (Complex.I • u₁)] := by funext i; fin_cases i <;> rfl
          have h3 : Function.update ![u₀, a • u₁ + b • (Complex.I • u₁)] 0
              (b • (Complex.I • u₀)) =
              ![b • (Complex.I • u₀), a • u₁ + b • (Complex.I • u₁)] := by
            funext i; fin_cases i <;> rfl
          rw [h1, h2, h3] at this; exact this
        have hadd2 : ∀ x₀ : Fin n → ℂ,
            hω ![x₀, a • u₁ + b • (Complex.I • u₁)] =
              a • hω ![x₀, u₁] + b • hω ![x₀, Complex.I • u₁] := fun x₀ ↦ by
          have h1 := hω.map_update_add ![x₀, u₁] 1 (a • u₁) (b • (Complex.I • u₁))
          have h2 := hω.map_update_smul ![x₀, u₁] 1 a u₁
          have h3 := hω.map_update_smul ![x₀, u₁] 1 b (Complex.I • u₁)
          have heq1 : Function.update ![x₀, u₁] 1 (a • u₁ + b • (Complex.I • u₁)) =
              ![x₀, a • u₁ + b • (Complex.I • u₁)] := by funext i; fin_cases i <;> rfl
          have heq2 : Function.update ![x₀, u₁] 1 (a • u₁) = ![x₀, a • u₁] := by
            funext i; fin_cases i <;> rfl
          have heq3 : Function.update ![x₀, u₁] 1 (b • (Complex.I • u₁)) =
              ![x₀, b • (Complex.I • u₁)] := by funext i; fin_cases i <;> rfl
          have heq4 : Function.update ![x₀, u₁] 1 u₁ = ![x₀, u₁] := by
            funext i; fin_cases i <;> rfl
          have heq5 : Function.update ![x₀, u₁] 1 (Complex.I • u₁) =
              ![x₀, Complex.I • u₁] := by funext i; fin_cases i <;> rfl
          rw [heq1, heq2, heq3] at h1
          rw [heq2, heq4] at h2
          rw [heq3, heq5] at h3
          rw [h1, h2, h3]
        have hsm0 : ∀ (r : ℝ) (x₀ x₁ : Fin n → ℂ), hω ![r • x₀, x₁] = r • hω ![x₀, x₁] :=
          fun r x₀ x₁ ↦ by
            have := hω.map_update_smul ![x₀, x₁] 0 r x₀
            have heq1 : Function.update ![x₀, x₁] 0 (r • x₀) = ![r • x₀, x₁] := by
              funext i; fin_cases i <;> rfl
            have heq2 : Function.update ![x₀, x₁] 0 x₀ = ![x₀, x₁] := by
              funext i; fin_cases i <;> rfl
            rw [heq1, heq2] at this; exact this
        rw [hadd1, hadd2, hadd2, hsm0, hsm0, hsm0, hsm0, hI0, hI1]
        simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_pow]
        ring
      rw [hsplit (v 0), hsplit (v 1), hexp z.re z.im (v 0) (v 1)]
      have hmulz : z ^ 1 * star z ^ (2 - 1) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        simp only [pow_one, Nat.reduceSub, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
        push_cast; ring
      rw [hmulz]
    have hw := cinfWedge_mem_bidegreeForms (by omega : 1 ≤ 2) hp hω_bi hα
    -- Cast degree `2 + k = k + 2` preserves bidegree `1 + p = p + 1`:
    rw [mem_cinfBidegreeForms_iff_z_smul (by omega : p + 1 ≤ k + 2)]
    have hw' := (mem_cinfBidegreeForms_iff_z_smul (by omega : 1 + p ≤ 2 + k)).mp hw
    intro e he w z v
    have h1 := hw' e he w z (v ∘ finCongr (by omega : 2 + k = k + 2))
    change (cinfWedge n M 2 k (SmoothDifferentialForm.toCInf 2 g.kahlerForm)
        ((CInfHarmonicForms g k).subtype α)).inChart e he w
        ((fun i ↦ z • v i) ∘ finCongr (by omega : 2 + k = k + 2)) = _
    have hcomp : (fun i ↦ z • v i) ∘ finCongr (by omega : 2 + k = k + 2) =
        fun i ↦ z • (v ∘ finCongr (by omega : 2 + k = k + 2)) i := rfl
    rw [hcomp, h1]
    have he1 : 1 + p = p + 1 := by omega
    have he2 : 2 + k - (p + 1) = k + 2 - (p + 1) := by omega
    rw [he1, he2]; rfl
  refine ⟨β, rfl, ?_⟩
  have hcast : ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  exact cinfHarmonicBidegree_mem_canonicalHodgePiece g
    (cinfHarmonicToCInfDeRham_surjective g (k + 2)) hDR_k2 hSing_k2 hβ_bi

end SmoothProjectivePureHodge

end HodgeConjecture.Cohomology

-- === BÖLÜM 6: SmoothProjectiveHodgePackage İçin Kanonik Saf ℚ-Hodge Yapısı ===

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- **Unconditional Elliptic Harmonic-to-de Rham Bijectivity** on EVERY
`SmoothProjectiveHodgePackage` (`∀ k : ℕ`) using its canonical `X.kahlerMetric`! -/
theorem cinfHarmonicToCInfDeRham_bijective (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    letI := X.chartedSpace
    letI := X.isManifold
    Function.Bijective (cinfHarmonicToCInfDeRham X.kahlerMetric k) := by
  let := X.chartedSpace
  let := X.isManifold
  exact HodgeConjecture.Cohomology.cinfHarmonicToCInfDeRham_bijective X.kahlerMetric k

/-- **UNCONDITIONAL CANONICAL PURE `ℚ`-HODGE STRUCTURE** `X.canonicalPureHodgeStructure k`
on `H^k_{sing}(X(ℂ), ℚ)` for EVERY `X : SmoothProjectiveHodgePackage` and EVERY degree `k : ℕ`
(built directly from `X.kahlerMetric`, `cinfHarmonicToCInfDeRham_bijective`, the Phase 21 good-cover
de Rham comparison bijections, and universal finite-dimensionality — ZERO free Hodge fields)! -/
def canonicalPureHodgeStructure (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    PureHodgeStructure (k : ℤ) :=
  letI := X.chartedSpace
  letI := X.isManifold
  haveI := X.rationalSingularCohomology_finite k
  canonicalPureHodgeStructureOfCInfHarmonics X.kahlerMetric k
    (X.cinfHarmonicToCInfDeRham_bijective k).2
    (smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := X.dim) (toSpecC := X.toSpecC) k)
    (smoothProjective_singularToSmoothSingular_bijective (d := X.dim) (toSpecC := X.toSpecC) k)

@[simp]
lemma canonicalPureHodgeStructure_carrier (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    (X.canonicalPureHodgeStructure k).carrier =
      RationalSingularCohomology X.analyticSpace k :=
  rfl

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
