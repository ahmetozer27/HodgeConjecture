/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.SmoothProjectiveManifold
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Phase 20, Module 2: Star-Shaped Poincaré Lemma, Barycentric Subdivision,
# Mayer–Vietoris Long Exact Sequences, Good-Cover de Rham Isomorphism, & Unconditional `ℙ^N_ℂ(ℂ)`

This module proves the **de Rham and Smooth-Singular Comparison Isomorphisms** on star-shaped open
sets, manifolds with finite good covers, punctured Euclidean spaces `ℝ^m \ {0}` (`m ≥ 1`), and
complex projective spaces `ℙ^N_ℂ(ℂ)` for **EVERY `N, k : ℕ`**, yielding unconditional
`HarmonicSingularComparisonIso (fubiniStudyKahlerMetric N) k`, canonical `PureHodgeStructure k`,
and canonical nonzero orientation trace `projSpace_canonicalTraceTopC N`:

1. **`C^∞` Real-Manifold Differential Forms, Smooth Singular Simplices, Homotopy Invariance, &
   Star-Shaped Poincaré Lemma**:
   - Defines `RealCInfForm E M k`, `RealCInfDeRhamCohomology E M k`, `RealSmoothMap E₁ E₂ M₁ M₂`,
     `RealSmoothSingularSet E M`, `RealSmoothSingularCohomology E M k`, and canonical comparison
     maps `realCInfDeRhamToSmoothSingular` and `realSingularToSmoothSingular` on arbitrary real
     `C^∞` manifolds modelled on any finite-dimensional real normed space `E` (specializing
     definitionally to `SmoothSingularCohomology n M k` and `singularToSmoothSingular n M k` when
     `E = Fin n → ℂ`).
   - Defines `CInfDeRhamCohomology n M k`, `cinfDeRhamToSmoothSingular n M k`,
     `deRhamToCInfDeRham n M k`, and proves **`harmonicToCInfDeRham_injective`** via Stokes'
     theorem (`manifoldIntegral_cinfExtDeriv_eq_zero`).
   - Proves smooth homotopy invariance for all three cohomology theories (`C^∞` de Rham via the
     Cartan homotopy integral operator, smooth singular via explicit `SimplicialObject.Homotopy`,
     and rational singular via Mathlib's `TopCat.Homotopy` invariance),
     yielding the unified **Star-Shaped Poincaré Lemma** in all three theories.
2. **Affine Barycentric Subdivision (`affSd`, `affT`) & Small-Simplices Excision Theorem**:
   - Constructs universal affine barycentric subdivision and chain homotopy on `Δ^m`, proves the
     `k / (k + 1)` diameter bound and Hatcher's `ρ`–`D` subdivision homotopy, proving small-chains
     restriction isomorphisms for both smooth singular and rational singular cohomology.
3. **Mayer–Vietoris Long Exact Sequences & Five-Lemma Comparison Theorems**:
   - Constructs the snake lemma long exact sequence, naturality, and algebraic Five Lemma for
     cochain complexes, establishes the 2-element smooth partition of unity on `U ∪ V = univ`, and
     proves `mayerVietoris_fiveLemma_cinfDeRham` and `mayerVietoris_fiveLemma_singular`.
4. **Good-Cover de Rham Isomorphism (`deRhamIsomorphism_of_goodCover`)**:
   - Proves by induction on finite cover size that every manifold with a finite good cover admits
     bijective `cinfDeRhamToSmoothSingular` and `singularToSmoothSingular` in all degrees.
5. **Unconditional `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**:
   - Computes `ℝ^m \ {0}` (`m ≥ 1`) and `ℙ^N_ℂ(ℂ)` (`∀ N : ℕ`) via 2-set Mayer–Vietoris induction,
     proving `projSpace_cinfDeRhamToSmoothSingular_bijective`,
     `projSpace_singularToSmoothSingular_bijective`, `projSpace_smoothSingularCohomology_finrank`,
     unconditional **`projSpace_harmonicSingularComparisonIso`**,
     `projSpace_rationalSingularCohomology_finite`, `projSpace_canonicalPureHodgeStructure`, and
     `projSpace_canonicalTraceTopC` with `projSpace_canonicalTraceTopC_ne_zero`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum Simplicial TensorProduct
open MeasureTheory Set HodgeConjecture.Cycles CategoryTheory Convexity Opposite TopologicalSpace

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1A: Real C^∞ Manifold Forms, Smooth Maps & Complex Bridge ===

/-- Any chart transition on a real `C^∞` manifold is `ContDiffOn ℝ ∞` on its open source. -/
lemma realChartTransition_contDiffOn {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M E}
    (he₁ : e₁ ∈ atlas E M) (he₂ : e₂ ∈ atlas E M) :
    ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
  have hmem := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, E))) he₁ he₂).1
  simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
    Set.inter_univ, Function.id_comp, Function.comp_id] using hmem

/-- Complex-valued `C^∞` differential `k`-form on a real `C^∞` manifold `M` modelled on a real
normed space `E`. When `E = Fin n → ℂ` on a complex manifold, this agrees canonically with
`CInfDifferentialForm n M k`. -/
structure RealCInfForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) where
  /-- Chart representative `ω_e : E → Λ^k_ℝ(E, ℂ)`. -/
  inChart : (e : OpenPartialHomeomorph M E) → e ∈ atlas E M → E → (E [⋀^Fin k]→L[ℝ] ℂ)
  /-- Zero outside `e.target`. -/
  zero_outside : ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E),
    w ∉ e.target → inChart e he w = 0
  /-- `C^∞` smoothness on `e.target`. -/
  contDiffOn : ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M),
    ContDiffOn ℝ ∞ (inChart e he) e.target
  /-- Pullback compatibility across overlapping real `C^∞` charts. -/
  pullback_compat :
    ∀ (e₁ : OpenPartialHomeomorph M E) (he₁ : e₁ ∈ atlas E M)
      (e₂ : OpenPartialHomeomorph M E) (he₂ : e₂ ∈ atlas E M)
      (w : E), w ∈ (e₁.symm.trans e₂).source →
      (inChart e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
        (fderiv ℝ (e₁.symm.trans e₂) w) = inChart e₁ he₁ w

namespace RealCInfForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {k : ℕ}

@[ext]
lemma ext {α β : RealCInfForm E M k}
    (h : ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E),
      α.inChart e he w = β.inChart e he w) : α = β := by
  cases α; cases β
  congr
  funext e he w
  exact h e he w

instance : Zero (RealCInfForm E M k) where
  zero :=
    { inChart := fun _ _ _ ↦ 0
      zero_outside := fun _ _ _ _ ↦ rfl
      contDiffOn := fun _ _ ↦ contDiffOn_const
      pullback_compat := fun _ _ _ _ _ _ ↦ by ext v; rfl }

instance : Add (RealCInfForm E M k) where
  add α β :=
    { inChart := fun e he w ↦ α.inChart e he w + β.inChart e he w
      zero_outside := fun e he w hw ↦ by
        rw [α.zero_outside e he w hw, β.zero_outside e he w hw, add_zero]
      contDiffOn := fun e he ↦ (α.contDiffOn e he).add (β.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        have hα := congrArg (fun f ↦ f v) (α.pullback_compat e₁ he₁ e₂ he₂ w hw)
        have hβ := congrArg (fun f ↦ f v) (β.pullback_compat e₁ he₁ e₂ he₂ w hw)
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.add_apply] at hα hβ ⊢
        rw [hα, hβ] }

instance : Neg (RealCInfForm E M k) where
  neg α :=
    { inChart := fun e he w ↦ -α.inChart e he w
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, neg_zero]
      contDiffOn := fun e he ↦ (α.contDiffOn e he).neg
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        change -(α.inChart e₂ he₂ ((e₁.symm.trans e₂) w)
            (fderiv ℝ (e₁.symm.trans e₂) w ∘ v)) = -(α.inChart e₁ he₁ w v)
        rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
          α.pullback_compat e₁ he₁ e₂ he₂ w hw] }

instance : Sub (RealCInfForm E M k) where
  sub α β := α + -β

instance : SMul ℂ (RealCInfForm E M k) where
  smul c α :=
    { inChart := fun e he w ↦ c • α.inChart e he w
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, smul_zero]
      contDiffOn := fun e he ↦
        (c • ContinuousLinearMap.id ℝ (E [⋀^Fin k]→L[ℝ] ℂ)).contDiff.comp_contDiffOn
          (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        change c * (α.inChart e₂ he₂ ((e₁.symm.trans e₂) w)
            (fderiv ℝ (e₁.symm.trans e₂) w ∘ v)) = c * (α.inChart e₁ he₁ w v)
        rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
          α.pullback_compat e₁ he₁ e₂ he₂ w hw] }

instance : AddCommGroup (RealCInfForm E M k) where
  add_assoc a b c := RealCInfForm.ext fun e he w ↦ add_assoc (a.inChart e he w) _ _
  zero_add a := RealCInfForm.ext fun e he w ↦ zero_add (a.inChart e he w)
  add_zero a := RealCInfForm.ext fun e he w ↦ add_zero (a.inChart e he w)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := RealCInfForm.ext fun e he w ↦ neg_add_cancel (a.inChart e he w)
  add_comm a b := RealCInfForm.ext fun e he w ↦ add_comm (a.inChart e he w) _
  sub_eq_add_neg _ _ := rfl

instance : Module ℂ (RealCInfForm E M k) where
  one_smul a := RealCInfForm.ext fun e he w ↦ one_smul ℂ (a.inChart e he w)
  mul_smul c d a := RealCInfForm.ext fun e he w ↦ mul_smul c d (a.inChart e he w)
  smul_zero c := RealCInfForm.ext fun _ _ _ ↦ smul_zero c
  smul_add c a _b := RealCInfForm.ext fun e he w ↦ smul_add c (a.inChart e he w) _
  add_smul c d a := RealCInfForm.ext fun e he w ↦ add_smul c d (a.inChart e he w)
  zero_smul a := RealCInfForm.ext fun e he w ↦ zero_smul ℂ (a.inChart e he w)

@[simp]
lemma inChart_zero (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E) :
    (0 : RealCInfForm E M k).inChart e he w = 0 := rfl

@[simp]
lemma inChart_add (α β : RealCInfForm E M k)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E) :
    (α + β).inChart e he w = α.inChart e he w + β.inChart e he w := rfl

@[simp]
lemma inChart_neg (α : RealCInfForm E M k)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E) :
    (-α).inChart e he w = -α.inChart e he w := rfl

@[simp]
lemma inChart_sub (α β : RealCInfForm E M k)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E) :
    (α - β).inChart e he w = α.inChart e he w - β.inChart e he w := by
  change α.inChart e he w + -β.inChart e he w = _
  rw [sub_eq_add_neg]

@[simp]
lemma inChart_smul (c : ℂ) (α : RealCInfForm E M k)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (w : E) :
    (c • α).inChart e he w = c • α.inChart e he w := rfl

end RealCInfForm

open Classical in
/-- Global exterior derivative `d : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{k+1}_{C^∞}(M)` on any real `C^∞`
manifold `M`. -/
def realCInfExtDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) :
    RealCInfForm E M k →ₗ[ℂ] RealCInfForm E M (k + 1) where
  toFun α :=
    { inChart := fun e he w ↦ if w ∈ e.target then extDeriv (α.inChart e he) w else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he ↦ by
        have hcd : ContDiffOn ℝ ∞ (extDeriv (α.inChart e he)) e.target := by
          have hfderiv : ContDiffOn ℝ ∞ (fderivWithin ℝ (α.inChart e he) e.target) e.target :=
            (α.contDiffOn e he).fderivWithin e.open_target.uniqueDiffOn (by simp)
          have hclm : ContDiffOn ℝ ∞
              (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
                (fderivWithin ℝ (α.inChart e he) e.target x)) e.target :=
            (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn
              hfderiv
          refine hclm.congr fun x hx ↦ ?_
          change extDeriv (α.inChart e he) x =
            ContinuousAlternatingMap.alternatizeUncurryFin
              (fderivWithin ℝ (α.inChart e he) e.target x)
          rw [extDeriv, fderivWithin_of_isOpen e.open_target hx]
        exact hcd.congr fun _ hw ↦ by simp [hw]
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have h1 : w ∈ e₁.target := hw.1
        have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [h1, h2, ↓reduceIte]
        have htr_open : IsOpen (e₁.symm.trans e₂).source := (e₁.symm.trans e₂).open_source
        have hev : α.inChart e₁ he₁ =ᶠ[𝓝 w]
            fun x ↦ (α.inChart e₂ he₂ ((e₁.symm.trans e₂) x)).compContinuousLinearMap
              (fderiv ℝ (e₁.symm.trans e₂) x) := by
          filter_upwards [htr_open.mem_nhds hw] with x hx
          exact (α.pullback_compat e₁ he₁ e₂ he₂ x hx).symm
        have hα_diff : DifferentiableAt ℝ (α.inChart e₂ he₂) ((e₁.symm.trans e₂) w) :=
          ((α.contDiffOn e₂ he₂).contDiffAt
            (e₂.open_target.mem_nhds h2)).differentiableAt (by simp)
        have htr_cd : ContDiffAt ℝ 2 (e₁.symm.trans e₂) w :=
          (((realChartTransition_contDiffOn he₁ he₂).of_le (by simp)).contDiffAt
            (htr_open.mem_nhds hw))
        rw [hev.extDeriv_eq, extDeriv_pullback hα_diff htr_cd (by simp)] }
  map_add' α β := RealCInfForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target
    · simp only [RealCInfForm.inChart_add, hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
        ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      exact extDeriv_fun_add hα hβ
    · simp [hw]
  map_smul' c α := RealCInfForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target
    · simp only [RealCInfForm.inChart_smul, RingHom.id_apply, hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      exact extDeriv_smul_complex c hα
    · simp [hw]

lemma realCInfExtDeriv_inChart_of_mem {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k : ℕ} (α : RealCInfForm E M k)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) {w : E} (hw : w ∈ e.target) :
    (realCInfExtDeriv E M k α).inChart e he w = extDeriv (α.inChart e he) w := by
  dsimp only [realCInfExtDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, ↓reduceIte]

/-- Nilpotency `d² = 0` for `realCInfExtDeriv` on any real `C^∞` manifold `M`. -/
theorem realCInfExtDeriv_sq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k : ℕ} (α : RealCInfForm E M k) :
    realCInfExtDeriv E M (k + 1) (realCInfExtDeriv E M k α) = 0 := by
  apply RealCInfForm.ext
  intro e he w
  by_cases hw : w ∈ e.target
  · rw [realCInfExtDeriv_inChart_of_mem _ e he hw]
    have hev : (realCInfExtDeriv E M k α).inChart e he =ᶠ[𝓝 w] extDeriv (α.inChart e he) := by
      filter_upwards [e.open_target.mem_nhds hw] with x hx
      exact realCInfExtDeriv_inChart_of_mem α e he hx
    rw [hev.extDeriv_eq,
      extDeriv_extDeriv_apply ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw))
        (by simp)]
    rfl
  · rw [(realCInfExtDeriv E M (k + 1) _).zero_outside e he w hw, RealCInfForm.inChart_zero]

/-- Closed real `C^∞` `k`-forms `Z^k_{dR,C^∞}(M) = ker(d_k)`. -/
def RealCInfClosedForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Submodule ℂ (RealCInfForm E M k) :=
  LinearMap.ker (realCInfExtDeriv E M k)

/-- Exact real `C^∞` `k`-forms `B^k_{dR,C^∞}(M) ≤ Z^k_{dR,C^∞}(M)`. -/
def RealCInfExactForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Submodule ℂ (RealCInfClosedForms E M k) :=
  match k with
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (realCInfExtDeriv E M k)).comap (RealCInfClosedForms E M (k + 1)).subtype

/-- Real `C^∞` de Rham cohomology `H^k_{dR,C^∞}(M, ℂ) = Z^k ⧸ B^k` on a real `C^∞` manifold `M`. -/
abbrev RealCInfDeRhamCohomology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Type _ :=
  RealCInfClosedForms E M k ⧸ RealCInfExactForms E M k

/-- Cohomology class `[α] ∈ H^k_{dR,C^∞}(M, ℂ)` of a closed `C^∞` `k`-form `α`. -/
def realCInfDeRhamClass {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k : ℕ} (α : RealCInfForm E M k) (hα : realCInfExtDeriv E M k α = 0) :
    RealCInfDeRhamCohomology E M k :=
  Submodule.Quotient.mk ⟨α, hα⟩

/-- A real `C^∞` smooth map between real `C^∞` manifolds `M₁ → M₂` (allowing different dimensions
`E₁, E₂`). -/
structure RealSmoothMap (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂] where
  /-- Underlying map `M₁ → M₂`. -/
  toFun : M₁ → M₂
  /-- Continuity of `toFun`. -/
  continuous : Continuous toFun
  /-- `C^∞` smoothness in every pair of atlas charts. -/
  contDiffOn_inCharts :
    ∀ {e₁ : OpenPartialHomeomorph M₁ E₁}, e₁ ∈ atlas E₁ M₁ →
    ∀ {e₂ : OpenPartialHomeomorph M₂ E₂}, e₂ ∈ atlas E₂ M₂ →
      ContDiffOn ℝ ∞ (e₂ ∘ toFun ∘ e₁.symm)
        (e₁.target ∩ e₁.symm ⁻¹' (toFun ⁻¹' e₂.source))

namespace RealSmoothMap

/-- Identity `RealSmoothMap`. -/
def id (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    RealSmoothMap E E M M where
  toFun := _root_.id
  continuous := continuous_id
  contDiffOn_inCharts {_} he₁ {_} he₂ := realChartTransition_contDiffOn he₁ he₂

/-- Composition of `RealSmoothMap`s. -/
def comp {E₁ E₂ E₃ M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold (𝓘(ℝ, E₃)) ∞ M₃]
    (g : RealSmoothMap E₂ E₃ M₂ M₃) (f : RealSmoothMap E₁ E₂ M₁ M₂) :
    RealSmoothMap E₁ E₃ M₁ M₃ where
  toFun := g.toFun ∘ f.toFun
  continuous := g.continuous.comp f.continuous
  contDiffOn_inCharts {e₁} he₁ {e₃} he₃ x hx := by
    let e₂ := chartAt E₂ (f.toFun (e₁.symm x))
    have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
    have hx2 : f.toFun (e₁.symm x) ∈ e₂.source := mem_chart_source _ _
    have hopen_f : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hopen_g : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (g.toFun ⁻¹' e₃.source)) :=
      e₂.isOpen_inter_preimage_symm (e₃.open_source.preimage g.continuous)
    have hcd_f : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) x :=
      (f.contDiffOn_inCharts he₁ he₂).contDiffAt (hopen_f.mem_nhds ⟨hx.1, hx2⟩)
    have hcd_g : ContDiffAt ℝ ∞ (e₃ ∘ g.toFun ∘ e₂.symm) (e₂ (f.toFun (e₁.symm x))) :=
      (g.contDiffOn_inCharts he₂ he₃).contDiffAt
        (hopen_g.mem_nhds ⟨e₂.map_source hx2, by simpa [e₂.left_inv hx2] using hx.2⟩)
    have hev : (e₃ ∘ (g.toFun ∘ f.toFun) ∘ e₁.symm) =ᶠ[𝓝 x]
        ((e₃ ∘ g.toFun ∘ e₂.symm) ∘ (e₂ ∘ f.toFun ∘ e₁.symm)) := by
      filter_upwards [hopen_f.mem_nhds ⟨hx.1, hx2⟩] with y hy
      change e₃ (g.toFun (f.toFun (e₁.symm y))) =
        e₃ (g.toFun (e₂.symm (e₂ (f.toFun (e₁.symm y)))))
      rw [e₂.left_inv hy.2]
    exact ((hcd_g.comp x hcd_f).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Local-chart constructor for `RealSmoothMap`: a continuous map that is `C^∞` in at least one
pair of atlas charts near each point is globally a `RealSmoothMap`. -/
def ofLocalChart {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : M₁ → M₂) (hf_cont : Continuous f)
    (hlocal : ∀ x : M₁, ∃ c₁ ∈ atlas E₁ M₁, ∃ c₂ ∈ atlas E₂ M₂,
      x ∈ c₁.source ∧ f x ∈ c₂.source ∧ ContDiffAt ℝ ∞ (c₂ ∘ f ∘ c₁.symm) (c₁ x)) :
    RealSmoothMap E₁ E₂ M₁ M₂ where
  toFun := f
  continuous := hf_cont
  contDiffOn_inCharts {e₁} he₁ {e₂} he₂ w hw := by
    let x := e₁.symm w
    obtain ⟨c₁, hc₁, c₂, hc₂, hx1, hx2, hcd⟩ := hlocal x
    have htr1_open : IsOpen (e₁.symm.trans c₁).source := (e₁.symm.trans c₁).open_source
    have htr1_mem : w ∈ (e₁.symm.trans c₁).source := ⟨hw.1, hx1⟩
    have htr1_cd : ContDiffAt ℝ ∞ (e₁.symm.trans c₁) w :=
      (realChartTransition_contDiffOn he₁ hc₁).contDiffAt (htr1_open.mem_nhds htr1_mem)
    have htr2_open : IsOpen (c₂.symm.trans e₂).source := (c₂.symm.trans e₂).open_source
    have htr2_mem : c₂ (f x) ∈ (c₂.symm.trans e₂).source :=
      ⟨c₂.map_source hx2, by simpa [c₂.left_inv hx2] using hw.2⟩
    have htr2_cd : ContDiffAt ℝ ∞ (c₂.symm.trans e₂) (c₂ (f x)) :=
      (realChartTransition_contDiffOn hc₂ he₂).contDiffAt (htr2_open.mem_nhds htr2_mem)
    have hcomp1 : ContDiffAt ℝ ∞ ((c₂ ∘ f ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) w :=
      hcd.comp w htr1_cd
    have hpt1 : ((c₂ ∘ f ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) w = c₂ (f x) := by
      change c₂ (f (c₁.symm (c₁ x))) = c₂ (f x)
      rw [c₁.left_inv hx1]
    have htr2_cd' :
        ContDiffAt ℝ ∞ (c₂.symm.trans e₂) (((c₂ ∘ f ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) w) :=
      hpt1.symm ▸ htr2_cd
    have hcomp2 : ContDiffAt ℝ ∞
        ((c₂.symm.trans e₂) ∘ (c₂ ∘ f ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) w :=
      htr2_cd'.comp w hcomp1
    have hopen_c2 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f ⁻¹' c₂.source)) :=
      e₁.isOpen_inter_preimage_symm (c₂.open_source.preimage hf_cont)
    have hev : (e₂ ∘ f ∘ e₁.symm) =ᶠ[𝓝 w]
        ((c₂.symm.trans e₂) ∘ (c₂ ∘ f ∘ c₁.symm) ∘ (e₁.symm.trans c₁)) := by
      filter_upwards [(htr1_open.inter hopen_c2).mem_nhds ⟨htr1_mem, ⟨hw.1, hx2⟩⟩] with z hz
      change e₂ (f (e₁.symm z)) = e₂ (c₂.symm (c₂ (f (c₁.symm (c₁ (e₁.symm z))))))
      have h1z : e₁.symm z ∈ c₁.source := hz.1.2
      rw [c₁.left_inv h1z, c₂.left_inv hz.2.2]
    exact (hcomp2.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Constant `RealSmoothMap`. -/
def const {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (y₀ : M₂) : RealSmoothMap E₁ E₂ M₁ M₂ where
  toFun _ := y₀
  continuous := continuous_const
  contDiffOn_inCharts {_} _ {e₂} _ := contDiffOn_const (c := e₂ y₀)

/-- Open-submanifold inclusion `U ↪ M` as a `RealSmoothMap`. -/
def opensSubtypeVal {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U : Opens M) : RealSmoothMap E E U M :=
  ofLocalChart Subtype.val continuous_subtypeVal fun x ↦ by
    let e := chartAt E x.val
    refine ⟨e.subtypeRestr ⟨x⟩, chart_mem_atlas E x, e, chart_mem_atlas E x.val,
      mem_chart_source E x, mem_chart_source E x.val, ?_⟩
    have hev : (e ∘ Subtype.val ∘ (e.subtypeRestr ⟨x⟩).symm) =ᶠ[
        𝓝 ((e.subtypeRestr ⟨x⟩) x)] _root_.id := by
      filter_upwards [(e.subtypeRestr ⟨x⟩).open_target.mem_nhds
        ((e.subtypeRestr ⟨x⟩).map_source (mem_chart_source E x))] with z hz
      exact (e.subtypeRestr ⟨x⟩).right_inv hz
    exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Inclusion `U ↪ V` between open subsets `U ≤ V` as a `RealSmoothMap`. -/
def opensInclusion {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ≤ V) : RealSmoothMap E E U V :=
  ofLocalChart (Set.inclusion hUV) (continuous_inclusion hUV) fun x ↦ by
    let e := chartAt E x.val
    let y : V := Set.inclusion hUV x
    refine ⟨e.subtypeRestr ⟨x⟩, chart_mem_atlas E x, e.subtypeRestr ⟨y⟩, chart_mem_atlas E y,
      mem_chart_source E x, mem_chart_source E y, ?_⟩
    have hev : ((e.subtypeRestr ⟨y⟩) ∘ Set.inclusion hUV ∘ (e.subtypeRestr ⟨x⟩).symm) =ᶠ[
        𝓝 ((e.subtypeRestr ⟨x⟩) x)] _root_.id := by
      filter_upwards [(e.subtypeRestr ⟨x⟩).open_target.mem_nhds
        ((e.subtypeRestr ⟨x⟩).map_source (mem_chart_source E x))] with z hz
      exact (e.subtypeRestr ⟨x⟩).right_inv hz
    exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Factor a `RealSmoothMap` into an open subset `U ⊆ M₂` when its image lands in `U`. -/
def codRestrictOpens {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (U : Opens M₂) (hU : ∀ x, f.toFun x ∈ U) :
    RealSmoothMap E₁ E₂ M₁ U :=
  ofLocalChart (fun x ↦ ⟨f.toFun x, hU x⟩) (f.continuous.subtype_mk hU) fun x ↦ by
    let e₁ := chartAt E₁ x
    let y : U := ⟨f.toFun x, hU x⟩
    let e₂ := chartAt E₂ y.val
    refine ⟨e₁, chart_mem_atlas E₁ x, e₂.subtypeRestr ⟨y⟩, chart_mem_atlas E₂ y,
      mem_chart_source E₁ x, mem_chart_source E₂ y, ?_⟩
    have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source) :=
      ⟨e₁.map_source (mem_chart_source E₁ x), by
        change f.toFun (e₁.symm (e₁ x)) ∈ e₂.source
        rw [e₁.left_inv (mem_chart_source E₁ x)]
        exact mem_chart_source E₂ y.val⟩
    exact (f.contDiffOn_inCharts (chart_mem_atlas E₁ x) (chart_mem_atlas E₂ y.val)).contDiffAt
      (hopen.mem_nhds hmem)

/-- Promote a `ContDiff ℝ ∞` map between Euclidean spaces `E₁ → E₂` to a `RealSmoothMap`. -/
def ofContDiff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ → E₂) (hf : ContDiff ℝ ∞ f) : RealSmoothMap E₁ E₂ E₁ E₂ where
  toFun := f
  continuous := hf.continuous
  contDiffOn_inCharts {e₁} he₁ {e₂} he₂ := by
    simp only [chartedSpaceSelf_atlas] at he₁ he₂
    subst he₁; subst he₂
    exact hf.contDiffOn

/-- Promote a `HolomorphicMap` between complex manifolds to a `RealSmoothMap`. -/
def ofHolomorphicMap {n₁ n₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) :
    letI := isManifold_real_infty n₁ M₁
    letI := isManifold_real_infty n₂ M₂
    RealSmoothMap (Fin n₁ → ℂ) (Fin n₂ → ℂ) M₁ M₂ :=
  letI := isManifold_real_infty n₁ M₁
  letI := isManifold_real_infty n₂ M₂
  { toFun := f.toFun
    continuous := f.contMDiff.continuous
    contDiffOn_inCharts := fun {_} he₁ {_} he₂ ↦
      ((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).of_le (by simp) }

end RealSmoothMap

/-- Helper: `ContDiffOn ℝ ∞` for pullback of a `C^∞` form along a `C^∞` map between finite-dim
real normed spaces. -/
lemma contDiffOn_compCLM_fderiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {d : ℕ} {V : Set E₁} (hV : IsOpen V)
    {φ : E₁ → E₂} (hφ : ContDiffOn ℝ ∞ φ V)
    {η : E₁ → (E₂ [⋀^Fin d]→L[ℝ] ℂ)} (hη : ContDiffOn ℝ ∞ η V) :
    ContDiffOn ℝ ∞ (fun y ↦ (η y).compContinuousLinearMap (fderiv ℝ φ y)) V := by
  have hdφ : ContDiffOn ℝ ∞ (fderiv ℝ φ) V :=
    (hφ.fderivWithin hV.uniqueDiffOn (by simp)).congr fun y hy ↦
      (fderivWithin_of_isOpen hV hy).symm
  let b₂ := Module.finBasis ℝ E₂
  let m₂ := Module.finrank ℝ E₂
  have hbasis₂ : ∀ (ξ : E₂ [⋀^Fin d]→L[ℝ] ℂ) (u : Fin d → E₂),
      ξ u = ∑ t : Fin d → Fin m₂, (∏ j : Fin d, b₂.repr (u j) (t j)) • ξ (b₂ ∘ t) := by
    intro ξ u
    have hu : u = fun j ↦ ∑ i : Fin m₂, b₂.repr (u j) i • b₂ i :=
      funext fun j ↦ (b₂.sum_repr (u j)).symm
    conv_lhs => rw [hu]
    change ξ.toAlternatingMap.toMultilinearMap
        (fun j ↦ ∑ i ∈ (Finset.univ : Finset (Fin m₂)), b₂.repr (u j) i • b₂ i) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ξ (fun j ↦ b₂.repr (u j) (t j) • b₂ (t j)) = _
    rw [ξ.map_smul_univ]; rfl
  have hsmooth_eval : ∀ (v : Fin d → E₁),
      ContDiffOn ℝ ∞ (fun y ↦ (η y) (fderiv ℝ φ y ∘ v)) V := by
    intro v
    have hEq : (fun y ↦ (η y) (fderiv ℝ φ y ∘ v)) =
        fun y ↦ ∑ t : Fin d → Fin m₂,
          Complex.ofRealCLM (∏ j : Fin d, b₂.repr (fderiv ℝ φ y (v j)) (t j)) *
            (η y) (b₂ ∘ t) := by
      funext y
      simpa [Complex.real_smul] using hbasis₂ (η y) (fderiv ℝ φ y ∘ v)
    rw [hEq]
    refine ContDiffOn.sum fun t _ ↦ ContDiffOn.mul ?_ ?_
    · refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
      refine contDiffOn_prod fun j _ ↦ ?_
      have hcoord : ContDiff ℝ ∞ (fun z : E₂ ↦ b₂.repr z (t j)) :=
        (LinearMap.toContinuousLinearMap (b₂.coord (t j))).contDiff
      exact hcoord.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ E₂ (v j)).contDiff.comp_contDiffOn hdφ)
    · exact (ContinuousAlternatingMap.apply ℝ E₂ ℂ (b₂ ∘ t)).contDiff.comp_contDiffOn hη
  let b₁ := Module.finBasis ℝ E₁
  let m₁ := Module.finrank ℝ E₁
  let coords : (E₁ [⋀^Fin d]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin d → Fin m₁) → ℂ) :=
    { toFun := fun ξ t ↦ ξ (b₁ ∘ t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoords_inj : Function.Injective coords := by
    intro ξ₁ ξ₂ hEq
    ext v
    have hbasis₁ : ∀ (ξ : E₁ [⋀^Fin d]→L[ℝ] ℂ) (u : Fin d → E₁),
        ξ u = ∑ t : Fin d → Fin m₁, (∏ j : Fin d, b₁.repr (u j) (t j)) • ξ (b₁ ∘ t) := by
      intro ξ u
      have hu : u = fun j ↦ ∑ i : Fin m₁, b₁.repr (u j) i • b₁ i :=
        funext fun j ↦ (b₁.sum_repr (u j)).symm
      conv_lhs => rw [hu]
      change ξ.toAlternatingMap.toMultilinearMap
          (fun j ↦ ∑ i ∈ (Finset.univ : Finset (Fin m₁)), b₁.repr (u j) i • b₁ i) = _
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ξ (fun j ↦ b₁.repr (u j) (t j) • b₁ (t j)) = _
      rw [ξ.map_smul_univ]; rfl
    rw [hbasis₁ ξ₁ v, hbasis₁ ξ₂ v]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg _ (congrFun hEq t)
  have : Module.Finite ℝ (E₁ [⋀^Fin d]→L[ℝ] ℂ) := Module.Finite.of_injective coords hcoords_inj
  obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hcoords_inj)
  let recCLM : ((Fin d → Fin m₁) → ℂ) →L[ℝ] (E₁ [⋀^Fin d]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap recLin
  have hcoords_cd : ContDiffOn ℝ ∞
      (fun y ↦ coords ((η y).compContinuousLinearMap (fderiv ℝ φ y))) V := by
    rw [contDiffOn_pi]
    intro t
    exact hsmooth_eval (b₁ ∘ t)
  exact (recCLM.contDiff.comp_contDiffOn hcoords_cd).congr fun y _ ↦
    (LinearMap.congr_fun hrec _).symm

open Classical in
/-- Chart-independent pullback of a `RealCInfForm` along a `RealSmoothMap`. -/
def realCInfPullbackForm {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    RealCInfForm E₂ M₂ k →ₗ[ℂ] RealCInfForm E₁ M₁ k :=
  have hchart_indep : ∀ (α : RealCInfForm E₂ M₂ k)
      {e₁ : OpenPartialHomeomorph M₁ E₁} (he₁ : e₁ ∈ atlas E₁ M₁)
      {e₂ c₂ : OpenPartialHomeomorph M₂ E₂} (he₂ : e₂ ∈ atlas E₂ M₂) (hc₂ : c₂ ∈ atlas E₂ M₂)
      {w : E₁} (hw : w ∈ e₁.target) (hf2 : f.toFun (e₁.symm w) ∈ e₂.source)
      (hfc2 : f.toFun (e₁.symm w) ∈ c₂.source),
      (α.inChart e₂ he₂ (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
          (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) =
        (α.inChart c₂ hc₂ (c₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
          (fderiv ℝ (c₂ ∘ f.toFun ∘ e₁.symm) w) := by
    intro α e₁ he₁ e₂ c₂ he₂ hc₂ w hw hf2 hfc2
    have htr : e₂ (f.toFun (e₁.symm w)) ∈ (e₂.symm.trans c₂).source :=
      ⟨e₂.map_source hf2, by simpa [e₂.left_inv hf2] using hfc2⟩
    have hcompat := α.pullback_compat e₂ he₂ c₂ hc₂ (e₂ (f.toFun (e₁.symm w))) htr
    have hopen2 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hd1 : DifferentiableAt ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
      ((f.contDiffOn_inCharts he₁ he₂).contDiffAt (hopen2.mem_nhds ⟨hw, hf2⟩)).differentiableAt
        (by simp)
    have hdtr : DifferentiableAt ℝ (e₂.symm.trans c₂) (e₂ (f.toFun (e₁.symm w))) :=
      ((realChartTransition_contDiffOn he₂ hc₂).contDiffAt
        ((e₂.symm.trans c₂).open_source.mem_nhds htr)).differentiableAt (by simp)
    have hev : (c₂ ∘ f.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
        (e₂.symm.trans c₂) ∘ (e₂ ∘ f.toFun ∘ e₁.symm) := by
      filter_upwards [hopen2.mem_nhds ⟨hw, hf2⟩] with y hy
      change c₂ (f.toFun (e₁.symm y)) = c₂ (e₂.symm (e₂ (f.toFun (e₁.symm y))))
      rw [e₂.left_inv hy.2]
    have hfd : fderiv ℝ (c₂ ∘ f.toFun ∘ e₁.symm) w =
        (fderiv ℝ (e₂.symm.trans c₂) (e₂ (f.toFun (e₁.symm w)))).comp
          (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) := by
      rw [hev.fderiv_eq, fderiv_comp w hdtr hd1]; rfl
    have hpt : (e₂.symm.trans c₂) (e₂ (f.toFun (e₁.symm w))) = c₂ (f.toFun (e₁.symm w)) := by
      simp [e₂.left_inv hf2]
    rw [← hcompat, hpt, hfd]
    ext v; rfl
  { toFun := fun α ↦
      { inChart := fun e₁ _ w ↦
          if w ∈ e₁.target then
            let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
            (α.inChart e₂ (chart_mem_atlas _ _) (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
              (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w)
          else 0
        zero_outside := fun _ _ _ hw ↦ by simp [hw]
        contDiffOn := fun e₁ he₁ w hw ↦ by
          let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
          have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
          have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
          let V := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
          have hV_open : IsOpen V :=
            e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
          have hφ_cd : ContDiffOn ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) V :=
            f.contDiffOn_inCharts he₁ he₂
          have hη_cd : ContDiffOn ℝ ∞ (fun y ↦ α.inChart e₂ he₂ ((e₂ ∘ f.toFun ∘ e₁.symm) y)) V :=
            (α.contDiffOn e₂ he₂).comp hφ_cd fun y hy ↦ e₂.map_source hy.2
          have hcd : ContDiffOn ℝ ∞
              (fun y ↦ (α.inChart e₂ he₂ ((e₂ ∘ f.toFun ∘ e₁.symm) y)).compContinuousLinearMap
                (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) y)) V :=
            contDiffOn_compCLM_fderiv hV_open hφ_cd hη_cd
          have hev : (fun y ↦ if y ∈ e₁.target then
                let c₂ := chartAt E₂ (f.toFun (e₁.symm y))
                (α.inChart c₂ (chart_mem_atlas _ _)
                  (c₂ (f.toFun (e₁.symm y)))).compContinuousLinearMap
                  (fderiv ℝ (c₂ ∘ f.toFun ∘ e₁.symm) y)
              else 0) =ᶠ[𝓝 w]
              fun y ↦ (α.inChart e₂ he₂ ((e₂ ∘ f.toFun ∘ e₁.symm) y)).compContinuousLinearMap
                (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) y) := by
            filter_upwards [hV_open.mem_nhds ⟨hw, hf2⟩] with y hy
            simp only [hy.1, ↓reduceIte]
            exact hchart_indep α he₁ (chart_mem_atlas _ _) he₂ hy.1 (mem_chart_source _ _) hy.2
          exact ((hcd.contDiffAt (hV_open.mem_nhds ⟨hw, hf2⟩)).congr_of_eventuallyEq
            hev).contDiffWithinAt
        pullback_compat := fun e₁ he₁ e₁' he₁' w hw ↦ by
          have hw1 : w ∈ e₁.target := hw.1
          have hw1' : (e₁.symm.trans e₁') w ∈ e₁'.target := e₁'.map_source hw.2
          simp only [hw1, hw1', ↓reduceIte]
          have hpt : e₁'.symm ((e₁.symm.trans e₁') w) = e₁.symm w := e₁'.left_inv hw.2
          let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
          have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
          have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
          have hf2' : f.toFun (e₁'.symm ((e₁.symm.trans e₁') w)) ∈ e₂.source := by
            rw [hpt]; exact hf2
          rw [hchart_indep α he₁' (chart_mem_atlas _ _) he₂ hw1' (mem_chart_source _ _) hf2', hpt]
          have hopen1' : IsOpen (e₁'.target ∩ e₁'.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
            e₁'.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
          have hd1 : DifferentiableAt ℝ (e₂ ∘ f.toFun ∘ e₁'.symm) ((e₁.symm.trans e₁') w) :=
            ((f.contDiffOn_inCharts he₁' he₂).contDiffAt
              (hopen1'.mem_nhds ⟨hw1', hf2'⟩)).differentiableAt (by simp)
          have hdtr : DifferentiableAt ℝ (e₁.symm.trans e₁') w :=
            ((realChartTransition_contDiffOn he₁ he₁').contDiffAt
              ((e₁.symm.trans e₁').open_source.mem_nhds hw)).differentiableAt (by simp)
          have hev : (e₂ ∘ f.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
              (e₂ ∘ f.toFun ∘ e₁'.symm) ∘ (e₁.symm.trans e₁') := by
            filter_upwards [(e₁.symm.trans e₁').open_source.mem_nhds hw] with y hy
            change e₂ (f.toFun (e₁.symm y)) = e₂ (f.toFun (e₁'.symm (e₁' (e₁.symm y))))
            rw [e₁'.left_inv (show e₁.symm y ∈ e₁'.source from hy.2)]
          have hfd : fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w =
              (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁'.symm) ((e₁.symm.trans e₁') w)).comp
                (fderiv ℝ (e₁.symm.trans e₁') w) := by
            rw [hev.fderiv_eq, fderiv_comp w hd1 hdtr]
          rw [hfd]; ext v; rfl }
    map_add' := fun α β ↦ RealCInfForm.ext fun e₁ _ w ↦ by
      by_cases hw : w ∈ e₁.target
      · simp only [RealCInfForm.inChart_add, hw, ↓reduceIte]; ext v; rfl
      · simp only [RealCInfForm.inChart_add, hw, ↓reduceIte, add_zero]
    map_smul' := fun c α ↦ RealCInfForm.ext fun e₁ _ w ↦ by
      by_cases hw : w ∈ e₁.target
      · simp only [RealCInfForm.inChart_smul, RingHom.id_apply, hw, ↓reduceIte]; ext v; rfl
      · simp only [RealCInfForm.inChart_smul, RingHom.id_apply, hw, ↓reduceIte, smul_zero] }

lemma realCInfPullbackForm_inChart_of_mem {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) {k : ℕ} (α : RealCInfForm E₂ M₂ k)
    {e₁ : OpenPartialHomeomorph M₁ E₁} (he₁ : e₁ ∈ atlas E₁ M₁)
    {e₂ : OpenPartialHomeomorph M₂ E₂} (he₂ : e₂ ∈ atlas E₂ M₂)
    {w : E₁} (hw : w ∈ e₁.target) (hf2 : f.toFun (e₁.symm w) ∈ e₂.source) :
    (realCInfPullbackForm f k α).inChart e₁ he₁ w =
      (α.inChart e₂ he₂ (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
        (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) := by
  dsimp only [realCInfPullbackForm, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, ↓reduceIte]
  let c₂ := chartAt E₂ (f.toFun (e₁.symm w))
  have hc₂ : c₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
  have hfc2 : f.toFun (e₁.symm w) ∈ c₂.source := mem_chart_source _ _
  have htr : c₂ (f.toFun (e₁.symm w)) ∈ (c₂.symm.trans e₂).source :=
    ⟨c₂.map_source hfc2, by simpa [c₂.left_inv hfc2] using hf2⟩
  have hcompat := α.pullback_compat c₂ hc₂ e₂ he₂ (c₂ (f.toFun (e₁.symm w))) htr
  have hopen2 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' c₂.source)) :=
    e₁.isOpen_inter_preimage_symm (c₂.open_source.preimage f.continuous)
  have hd1 : DifferentiableAt ℝ (c₂ ∘ f.toFun ∘ e₁.symm) w :=
    ((f.contDiffOn_inCharts he₁ hc₂).contDiffAt (hopen2.mem_nhds ⟨hw, hfc2⟩)).differentiableAt
      (by simp)
  have hdtr : DifferentiableAt ℝ (c₂.symm.trans e₂) (c₂ (f.toFun (e₁.symm w))) :=
    ((realChartTransition_contDiffOn hc₂ he₂).contDiffAt
      ((c₂.symm.trans e₂).open_source.mem_nhds htr)).differentiableAt (by simp)
  have hev : (e₂ ∘ f.toFun ∘ e₁.symm) =ᶠ[𝓝 w] (c₂.symm.trans e₂) ∘ (c₂ ∘ f.toFun ∘ e₁.symm) := by
    filter_upwards [hopen2.mem_nhds ⟨hw, hfc2⟩] with y hy
    change e₂ (f.toFun (e₁.symm y)) = e₂ (c₂.symm (c₂ (f.toFun (e₁.symm y))))
    rw [c₂.left_inv hy.2]
  have hfd : fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w =
      (fderiv ℝ (c₂.symm.trans e₂) (c₂ (f.toFun (e₁.symm w)))).comp
        (fderiv ℝ (c₂ ∘ f.toFun ∘ e₁.symm) w) := by
    rw [hev.fderiv_eq, fderiv_comp w hdtr hd1]; rfl
  have hpt : (c₂.symm.trans e₂) (c₂ (f.toFun (e₁.symm w))) = e₂ (f.toFun (e₁.symm w)) := by
    simp [c₂.left_inv hfc2]
  rw [← hcompat, hpt, hfd]; ext v; rfl

lemma realCInfPullbackForm_id {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (α : RealCInfForm E M k) :
    realCInfPullbackForm (RealSmoothMap.id E M) k α = α := by
  apply RealCInfForm.ext
  intro e he w
  by_cases hw : w ∈ e.target
  · rw [realCInfPullbackForm_inChart_of_mem _ α he he hw
      (show (RealSmoothMap.id E M).toFun (e.symm w) ∈ e.source from e.map_target hw)]
    have hev : (e ∘ (RealSmoothMap.id E M).toFun ∘ e.symm) =ᶠ[𝓝 w] _root_.id := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      exact e.right_inv hy
    rw [hev.fderiv_eq, fderiv_id, show (RealSmoothMap.id E M).toFun (e.symm w) = e.symm w from rfl,
      e.right_inv hw]
    ext v; rfl
  · rw [(realCInfPullbackForm _ k α).zero_outside e he w hw, α.zero_outside e he w hw]

lemma realCInfPullbackForm_comp {E₁ E₂ E₃ M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold (𝓘(ℝ, E₃)) ∞ M₃]
    (g : RealSmoothMap E₂ E₃ M₂ M₃) (f : RealSmoothMap E₁ E₂ M₁ M₂)
    (k : ℕ) (α : RealCInfForm E₃ M₃ k) :
    realCInfPullbackForm (g.comp f) k α =
      realCInfPullbackForm f k (realCInfPullbackForm g k α) := by
  apply RealCInfForm.ext
  intro e₁ he₁ w
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
    let e₃ := chartAt E₃ (g.toFun (f.toFun (e₁.symm w)))
    have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
    have he₃ : e₃ ∈ atlas E₃ M₃ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    have hg3 : g.toFun (f.toFun (e₁.symm w)) ∈ e₃.source := mem_chart_source _ _
    have hg3' : g.toFun (e₂.symm (e₂ (f.toFun (e₁.symm w)))) ∈ e₃.source := by
      rw [e₂.left_inv hf2]; exact hg3
    rw [realCInfPullbackForm_inChart_of_mem (g.comp f) α he₁ he₃ hw hg3,
      realCInfPullbackForm_inChart_of_mem f _ he₁ he₂ hw hf2,
      realCInfPullbackForm_inChart_of_mem g α he₂ he₃ (e₂.map_source hf2) hg3', e₂.left_inv hf2]
    have hopen_f : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hopen_g : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (g.toFun ⁻¹' e₃.source)) :=
      e₂.isOpen_inter_preimage_symm (e₃.open_source.preimage g.continuous)
    have hdf : DifferentiableAt ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
      ((f.contDiffOn_inCharts he₁ he₂).contDiffAt (hopen_f.mem_nhds ⟨hw, hf2⟩)).differentiableAt
        (by simp)
    have hdg : DifferentiableAt ℝ (e₃ ∘ g.toFun ∘ e₂.symm) (e₂ (f.toFun (e₁.symm w))) :=
      ((g.contDiffOn_inCharts he₂ he₃).contDiffAt
        (hopen_g.mem_nhds ⟨e₂.map_source hf2, hg3'⟩)).differentiableAt (by simp)
    have hev : (e₃ ∘ (g.comp f).toFun ∘ e₁.symm) =ᶠ[𝓝 w]
        (e₃ ∘ g.toFun ∘ e₂.symm) ∘ (e₂ ∘ f.toFun ∘ e₁.symm) := by
      filter_upwards [hopen_f.mem_nhds ⟨hw, hf2⟩] with y hy
      change e₃ (g.toFun (f.toFun (e₁.symm y))) =
        e₃ (g.toFun (e₂.symm (e₂ (f.toFun (e₁.symm y)))))
      rw [e₂.left_inv hy.2]
    have hfd : fderiv ℝ (e₃ ∘ (g.comp f).toFun ∘ e₁.symm) w =
        (fderiv ℝ (e₃ ∘ g.toFun ∘ e₂.symm) (e₂ (f.toFun (e₁.symm w)))).comp
          (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) := by
      rw [hev.fderiv_eq, fderiv_comp w hdg hdf]; rfl
    rw [hfd]; ext v; rfl
  · rw [(realCInfPullbackForm _ k _).zero_outside e₁ he₁ w hw,
      (realCInfPullbackForm _ k _).zero_outside e₁ he₁ w hw]

/-- `realCInfPullbackForm` commutes strictly with `realCInfExtDeriv`: `d(f^* α) = f^*(d α)`. -/
theorem realCInfExtDeriv_pullbackForm {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) (α : RealCInfForm E₂ M₂ k) :
    realCInfExtDeriv E₁ M₁ k (realCInfPullbackForm f k α) =
      realCInfPullbackForm f (k + 1) (realCInfExtDeriv E₂ M₂ k α) := by
  apply RealCInfForm.ext
  intro e₁ he₁ w
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    let V := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
    have hV_open : IsOpen V := e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    rw [realCInfExtDeriv_inChart_of_mem _ e₁ he₁ hw,
      realCInfPullbackForm_inChart_of_mem f _ he₁ he₂ hw hf2,
      realCInfExtDeriv_inChart_of_mem α e₂ he₂ (e₂.map_source hf2)]
    have hev : (realCInfPullbackForm f k α).inChart e₁ he₁ =ᶠ[𝓝 w]
        fun y ↦ (α.inChart e₂ he₂ ((e₂ ∘ f.toFun ∘ e₁.symm) y)).compContinuousLinearMap
          (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) y) := by
      filter_upwards [hV_open.mem_nhds ⟨hw, hf2⟩] with y hy
      exact realCInfPullbackForm_inChart_of_mem f α he₁ he₂ hy.1 hy.2
    have hα_diff : DifferentiableAt ℝ (α.inChart e₂ he₂) (e₂ (f.toFun (e₁.symm w))) :=
      ((α.contDiffOn e₂ he₂).contDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hf2))).differentiableAt (by simp)
    have hf_cd : ContDiffAt ℝ 2 (e₂ ∘ f.toFun ∘ e₁.symm) w :=
      ((f.contDiffOn_inCharts he₁ he₂).of_le (by simp)).contDiffAt (hV_open.mem_nhds ⟨hw, hf2⟩)
    rw [hev.extDeriv_eq, extDeriv_pullback (f := e₂ ∘ f.toFun ∘ e₁.symm) hα_diff hf_cd (by simp)]
    rfl
  · rw [(realCInfExtDeriv E₁ M₁ k _).zero_outside e₁ he₁ w hw,
      (realCInfPullbackForm f (k + 1) _).zero_outside e₁ he₁ w hw]

/-- Contravariant pullback `f^* : H^k_{dR,C^∞}(M₂, ℂ) →ₗ[ℂ] H^k_{dR,C^∞}(M₁, ℂ)` along any real
`C^∞` map `f`. -/
def realCInfDeRhamPullback {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    RealCInfDeRhamCohomology E₂ M₂ k →ₗ[ℂ] RealCInfDeRhamCohomology E₁ M₁ k :=
  let onClosed : RealCInfClosedForms E₂ M₂ k →ₗ[ℂ] RealCInfDeRhamCohomology E₁ M₁ k :=
    { toFun := fun α ↦ realCInfDeRhamClass (realCInfPullbackForm f k α.val) (by
        rw [realCInfExtDeriv_pullbackForm, show realCInfExtDeriv E₂ M₂ k α.val = 0 from α.prop,
          map_zero])
      map_add' := fun _ _ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (realCInfPullbackForm f k) _ _
      map_smul' := fun c _ ↦ by
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (realCInfPullbackForm f k) c _ }
  Submodule.liftQ (RealCInfExactForms E₂ M₂ k) onClosed (by
    intro α hα
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [RealCInfExactForms, Submodule.mem_bot] at hα
      subst hα; exact map_zero onClosed
    | succ k =>
      rcases hα with ⟨η, hη⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨realCInfPullbackForm f k η, by rw [realCInfExtDeriv_pullbackForm, hη]; rfl⟩)

lemma realCInfDeRhamPullback_id {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ) :
    realCInfDeRhamPullback (RealSmoothMap.id E M) k = LinearMap.id := by
  apply LinearMap.ext; intro x
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk α
  congr 1; apply Subtype.ext; exact realCInfPullbackForm_id k α.val

lemma realCInfDeRhamPullback_comp {E₁ E₂ E₃ M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold (𝓘(ℝ, E₃)) ∞ M₃]
    (g : RealSmoothMap E₂ E₃ M₂ M₃) (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    realCInfDeRhamPullback (g.comp f) k =
      (realCInfDeRhamPullback f k).comp (realCInfDeRhamPullback g k) := by
  apply LinearMap.ext; intro x
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; exact realCInfPullbackForm_comp g f k α.val

-- === SECTION 1B: Real Smooth Singular Simplices, Stokes & Comparison Bridge ===

/-- A singular `k`-simplex `σ : Δ^k → M` in a real `C^∞` manifold `M` is **smooth** if it extends
to a `C^∞` map `g : U → M` on an open neighborhood `U ⊇ stdEuclideanSimplex k`.
When `E = Fin n → ℂ`, this is **definitionally identical** to `IsSmoothSimplex n M k σ`! -/
def IsRealSmoothSimplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  ∃ (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M),
    IsOpen U ∧ stdEuclideanSimplex k ⊆ U ∧ ContinuousOn g U ∧
    (∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩)) ∧
    (∀ (e : OpenPartialHomeomorph M E), e ∈ atlas E M →
      ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))

theorem isRealSmoothSimplex_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (f : ⦋j⦌ ⟶ ⦋k⦌) {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (hσ : IsRealSmoothSimplex E M k σ) :
    IsRealSmoothSimplex E M j ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := hσ
  refine ⟨simplexAffineMap f ⁻¹' U, g ∘ simplexAffineMap f,
    hU.preimage (contDiff_simplexAffineMap f).continuous,
    fun x hx ↦ hsub (simplexAffineMap_mapsTo f hx),
    hg_cont.comp (contDiff_simplexAffineMap f).continuous.continuousOn (Set.mapsTo_preimage _ U),
    fun x hx ↦ ?_, fun e he ↦ ?_⟩
  · change g (simplexAffineMap f x) =
      (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ)
        (StdSimplex.map f.toOrderHom (simplexEmbedToStd j ⟨x, hx⟩))
    rw [← simplexEmbed_simplexAffineMap f x hx]
    exact hagree (simplexAffineMap f x) (simplexAffineMap_mapsTo f hx)
  · exact (hg_cd e he).comp (contDiff_simplexAffineMap f).contDiffOn fun x hx ↦ ⟨hx.1, hx.2⟩

/-- Real smooth singular simplicial set `RealSmoothSingularSet E M : SSet.{u}`. -/
def RealSmoothSingularSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    SSet.{u} where
  obj m := { σ : (TopCat.toSSet.obj (TopCat.of M)).obj m // IsRealSmoothSimplex E M m.unop.len σ }
  map f := TypeCat.ofHom fun σ ↦
    ⟨(TopCat.toSSet.obj (TopCat.of M)).map f σ.val, isRealSmoothSimplex_map f.unop σ.prop⟩
  map_id _ := by
    ext σ
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_id _) σ.val
  map_comp f g := by
    ext σ
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_comp f g) σ.val

/-- Canonical inclusion `RealSmoothSingularSet E M ⟶ TopCat.toSSet.obj (TopCat.of M)`. -/
def realSmoothToContSSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    RealSmoothSingularSet E M ⟶ TopCat.toSSet.obj (TopCat.of M) where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- Any real `C^∞` map `f : M₁ → M₂` pushes forward smooth singular simplices! -/
theorem isRealSmoothSimplex_pushforward {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂)
    {σ : (TopCat.toSSet.obj (TopCat.of M₁)) _⦋k⦌} (hσ : IsRealSmoothSimplex E₁ M₁ k σ) :
    IsRealSmoothSimplex E₂ M₂ k
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.continuous⟩)).app (op ⦋k⦌) σ) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := hσ
  refine ⟨U, f.toFun ∘ g, hU, hsub, f.continuous.comp_continuousOn hg_cont,
    fun x hx ↦ congrArg f.toFun (hagree x hx), fun e₂ he₂ x hx ↦ ?_⟩
  let e₁ := chartAt E₁ (g x)
  have he₁ : e₁ ∈ atlas E₁ M₁ := chart_mem_atlas _ _
  have hx1 : g x ∈ e₁.source := mem_chart_source _ _
  have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) :=
    hg_cont.isOpen_inter_preimage hU e₁.open_source
  have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
  have hcd_f : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
    (f.contDiffOn_inCharts he₁ he₂).contDiffAt
      (hopen_mid.mem_nhds ⟨e₁.map_source hx1, by simpa [e₁.left_inv hx1] using hx.2⟩)
  have hcd_g : ContDiffAt ℝ ∞ (e₁ ∘ g) x :=
    (hg_cd e₁ he₁).contDiffAt (hopen1.mem_nhds ⟨hx.1, hx1⟩)
  have hev : (e₂ ∘ f.toFun ∘ g) =ᶠ[𝓝 x] ((e₂ ∘ f.toFun ∘ e₁.symm) ∘ (e₁ ∘ g)) := by
    filter_upwards [hopen1.mem_nhds ⟨hx.1, hx1⟩] with y hy
    change e₂ (f.toFun (g y)) = e₂ (f.toFun (e₁.symm (e₁ (g y))))
    rw [e₁.left_inv hy.2]
  exact ((hcd_f.comp x hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Pushforward of `RealSmoothSingularSet` along any `RealSmoothMap`. -/
def realSmoothSingularSetMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) :
    RealSmoothSingularSet E₁ M₁ ⟶ RealSmoothSingularSet E₂ M₂ where
  app m := TypeCat.ofHom fun σ ↦
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.continuous⟩)).app m σ.val,
      isRealSmoothSimplex_pushforward f σ.prop⟩
  naturality _ _ h := by
    ext σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.continuous⟩)).naturality h) σ.val

/-- Complex-valued smooth singular `k`-cochains on a real `C^∞` manifold `M`. -/
abbrev RealSmoothSingularCochain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Type u :=
  (RealSmoothSingularSet E M) _⦋k⦌ → ℂ

/-- Coboundary operator `d^k` on `RealSmoothSingularCochain E M k`. -/
def realSmoothSingularCoboundary (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) :
    RealSmoothSingularCochain E M k →ₗ[ℂ] RealSmoothSingularCochain E M (k + 1) where
  toFun φ σ := ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) * φ ((RealSmoothSingularSet E M).δ i σ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- General nilpotency `d² = 0` for the simplicial cochain coboundary of ANY `S : SSet.{u}` over
any commutative ring `R`. -/
theorem sSetCoboundary_sq {R : Type*} [CommRing R] (S : SSet.{u}) (k : ℕ) (φ : S _⦋k⦌ → R)
    (τ : S _⦋k + 2⦌) :
    ∑ i : Fin (k + 3), ((-1 : R) ^ i.val) *
      (∑ j : Fin (k + 2), ((-1 : R) ^ j.val) * φ (S.δ j (S.δ i τ))) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter (fun p ↦ p.2.val < p.1.val)
  let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val)
  have hpart : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S₁ ∪ S₂ := by
    ext p; simp [S₁, S₂]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hneg :
      ∑ p ∈ S₁, ((-1 : R) ^ p.1.val) * (((-1 : R) ^ p.2.val) * φ (S.δ p.2 (S.δ p.1 τ))) =
      -∑ q ∈ S₂, ((-1 : R) ^ q.1.val) * (((-1 : R) ^ q.2.val) * φ (S.δ q.2 (S.δ q.1 τ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S₁) ↦
        (p.2.castSucc, ⟨p.1.val - 1, by
          have h1 := (Finset.mem_filter.mp hp).2; have h2 := p.1.isLt; omega⟩))
      (fun p hp ↦ by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
        omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        have hv1 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg Fin.val h.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.castSucc_injective _ h.1))
      (fun q hq ↦ by
        have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
        refine ⟨(q.2.succ, ⟨q.1.val, lt_of_le_of_lt hle q.2.isLt⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
        · ext <;> simp)
      (fun p hp ↦ ?_)
    have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
    let j' : Fin (k + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
    have hp1 : p.1 = j'.succ := Fin.ext (by dsimp [j']; omega)
    have hle : p.2 ≤ j' := by change p.2.val ≤ p.1.val - 1; omega
    have hδ_id : S.δ p.2 (S.δ p.1 τ) = S.δ j' (S.δ p.2.castSucc τ) := by
      rw [hp1]
      change S.map (SimplexCategory.δ p.2).op (S.map (SimplexCategory.δ j'.succ).op τ) =
        S.map (SimplexCategory.δ j').op (S.map (SimplexCategory.δ p.2.castSucc).op τ)
      have h1 : S.map (SimplexCategory.δ p.2).op (S.map (SimplexCategory.δ j'.succ).op τ) =
          S.map (SimplexCategory.δ p.2 ≫ SimplexCategory.δ j'.succ).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      have h2 : S.map (SimplexCategory.δ j').op (S.map (SimplexCategory.δ p.2.castSucc).op τ) =
          S.map (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      rw [h1, h2, SimplexCategory.δ_comp_δ hle]
    rw [hδ_id]
    have hval : p.1.val = j'.val + 1 := by simp [hp1]
    change ((-1 : R) ^ p.1.val) * (((-1 : R) ^ p.2.val) * φ (S.δ j' (S.δ p.2.castSucc τ))) =
      -(((-1 : R) ^ p.2.castSucc.val) * (((-1 : R) ^ j'.val) * φ (S.δ j' (S.δ p.2.castSucc τ))))
    rw [hval, Fin.val_castSucc, pow_succ]
    ring
  rw [hneg, neg_add_cancel]

theorem realSmoothSingularCoboundary_sq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (φ : RealSmoothSingularCochain E M k) :
    realSmoothSingularCoboundary E M (k + 1) (realSmoothSingularCoboundary E M k φ) = 0 :=
  funext fun τ ↦ sSetCoboundary_sq (RealSmoothSingularSet E M) k φ τ

/-- Smooth singular `k`-cocycles on a real `C^∞` manifold `M`. -/
def RealSmoothSingularCocycles (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Submodule ℂ (RealSmoothSingularCochain E M k) :=
  LinearMap.ker (realSmoothSingularCoboundary E M k)

/-- Smooth singular `k`-coboundaries on a real `C^∞` manifold `M`. -/
def RealSmoothSingularCoboundaries (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Submodule ℂ (RealSmoothSingularCocycles E M k) :=
  match k with
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (realSmoothSingularCoboundary E M k)).comap
        (RealSmoothSingularCocycles E M (k + 1)).subtype

/-- Smooth singular cohomology `H^k_{sm}(M, ℂ)` on a real `C^∞` manifold `M`. -/
abbrev RealSmoothSingularCohomology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) : Type u :=
  RealSmoothSingularCocycles E M k ⧸ RealSmoothSingularCoboundaries E M k

/-- Pullback of smooth singular cochains along any `RealSmoothMap`. -/
def realSmoothSingularCochainPullback {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    RealSmoothSingularCochain E₂ M₂ k →ₗ[ℂ] RealSmoothSingularCochain E₁ M₁ k where
  toFun φ σ := φ ((realSmoothSingularSetMap f).app (op ⦋k⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma realSmoothSingularCoboundary_pullback {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) (φ : RealSmoothSingularCochain E₂ M₂ k) :
    realSmoothSingularCoboundary E₁ M₁ k (realSmoothSingularCochainPullback f k φ) =
      realSmoothSingularCochainPullback f (k + 1) (realSmoothSingularCoboundary E₂ M₂ k φ) := by
  funext σ
  dsimp [realSmoothSingularCoboundary, realSmoothSingularCochainPullback]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : (realSmoothSingularSetMap f).app (op ⦋k⦌) ((RealSmoothSingularSet E₁ M₁).δ i σ) =
      (RealSmoothSingularSet E₂ M₂).δ i ((realSmoothSingularSetMap f).app (op ⦋k + 1⦌) σ) :=
    ConcreteCategory.congr_hom
      ((realSmoothSingularSetMap f).naturality (SimplexCategory.δ i).op).symm σ
  rw [hnat]

/-- Contravariant pullback on `RealSmoothSingularCohomology` along any `RealSmoothMap`. -/
def realSmoothSingularCohomologyPullback {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    RealSmoothSingularCohomology E₂ M₂ k →ₗ[ℂ] RealSmoothSingularCohomology E₁ M₁ k :=
  let onCyc : RealSmoothSingularCocycles E₂ M₂ k →ₗ[ℂ] RealSmoothSingularCohomology E₁ M₁ k :=
    { toFun := fun φ ↦ Submodule.Quotient.mk ⟨realSmoothSingularCochainPullback f k φ.val, by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker, realSmoothSingularCoboundary_pullback,
          show realSmoothSingularCoboundary E₂ M₂ k φ.val = 0 from φ.prop, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ (RealSmoothSingularCoboundaries E₂ M₂ k) onCyc (by
    intro φ hφ
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [RealSmoothSingularCoboundaries, Submodule.mem_bot] at hφ
      subst hφ; exact map_zero onCyc
    | succ k =>
      rcases hφ with ⟨ψ, hψ⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨realSmoothSingularCochainPullback f k ψ, by
        rw [realSmoothSingularCoboundary_pullback, hψ]; rfl⟩)

lemma realSmoothSingularCohomologyPullback_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ) :
    realSmoothSingularCohomologyPullback (RealSmoothMap.id E M) k = LinearMap.id := by
  apply LinearMap.ext; intro x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma realSmoothSingularCohomologyPullback_comp {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {M₁ M₂ M₃ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold (𝓘(ℝ, E₃)) ∞ M₃]
    (g : RealSmoothMap E₂ E₃ M₂ M₃) (f : RealSmoothMap E₁ E₂ M₁ M₂) (k : ℕ) :
    realSmoothSingularCohomologyPullback (g.comp f) k =
      (realSmoothSingularCohomologyPullback f k).comp
        (realSmoothSingularCohomologyPullback g k) := by
  apply LinearMap.ext; intro x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

open Classical in
/-- Pullback of a `RealCInfForm` along a smooth map `g : U → M` (`U ⊆ ℝ^k` open). -/
def realPullbackAlongSmoothMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k d : ℕ) (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M)
    (α : RealCInfForm E M d) :
    (Fin k → ℝ) → ((Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) :=
  fun x ↦
    if x ∈ U then
      let e := chartAt E (g x)
      (α.inChart e (chart_mem_atlas _ _) (e (g x))).compContinuousLinearMap (fderiv ℝ (e ∘ g) x)
    else 0

theorem realPullbackAlongSmoothMap_chart_indep {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k d : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : RealCInfForm E M d)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {x : Fin k → ℝ} (hxU : x ∈ U) (hxe : g x ∈ e.source) :
    realPullbackAlongSmoothMap E M k d U g α x =
      (α.inChart e he (e (g x))).compContinuousLinearMap (fderiv ℝ (e ∘ g) x) := by
  classical
  change (if x ∈ U then _ else 0) = _
  simp only [hxU, ↓reduceIte]
  let e₀ := chartAt E (g x)
  have he₀ : e₀ ∈ atlas E M := chart_mem_atlas _ _
  have hx0 : g x ∈ e₀.source := mem_chart_source _ _
  have htr_mem : e₀ (g x) ∈ (e₀.symm.trans e).source :=
    ⟨e₀.map_source hx0, by simpa [e₀.left_inv hx0] using hxe⟩
  have hcompat := α.pullback_compat e₀ he₀ e he (e₀ (g x)) htr_mem
  have hopen0 : IsOpen (U ∩ g ⁻¹' e₀.source) := hg_cont.isOpen_inter_preimage hU e₀.open_source
  have hopen1 : IsOpen (U ∩ g ⁻¹' e.source) := hg_cont.isOpen_inter_preimage hU e.open_source
  have hd0 : DifferentiableAt ℝ (e₀ ∘ g) x :=
    ((hg_cd e₀ he₀).contDiffAt (hopen0.mem_nhds ⟨hxU, hx0⟩)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ (e₀.symm.trans e) (e₀ (g x)) :=
    ((realChartTransition_contDiffOn he₀ he).contDiffAt
      ((e₀.symm.trans e).open_source.mem_nhds htr_mem)).differentiableAt (by simp)
  have hev : (e ∘ g) =ᶠ[𝓝 x] (e₀.symm.trans e) ∘ (e₀ ∘ g) := by
    filter_upwards [(hopen0.inter hopen1).mem_nhds ⟨⟨hxU, hx0⟩, ⟨hxU, hxe⟩⟩] with y hy
    change e (g y) = e (e₀.symm (e₀ (g y)))
    rw [e₀.left_inv hy.1.2]
  have hfd : fderiv ℝ (e ∘ g) x =
      (fderiv ℝ (e₀.symm.trans e) (e₀ (g x))).comp (fderiv ℝ (e₀ ∘ g) x) := by
    rw [hev.fderiv_eq, fderiv_comp x hdφ hd0]; rfl
  have hpt : (e₀.symm.trans e) (e₀ (g x)) = e (g x) := by simp [e₀.left_inv hx0]
  rw [← hcompat, hpt, hfd]; ext v; rfl

theorem contDiffOn_realPullbackAlongSmoothMap {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k d : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : RealCInfForm E M d) :
    ContDiffOn ℝ ∞ (realPullbackAlongSmoothMap E M k d U g α) U := by
  intro x hxU
  let e := chartAt E (g x)
  have he : e ∈ atlas E M := chart_mem_atlas _ _
  have hxe : g x ∈ e.source := mem_chart_source _ _
  let V := U ∩ g ⁻¹' e.source
  have hV_open : IsOpen V := hg_cont.isOpen_inter_preimage hU e.open_source
  have hα_cd : ContDiffOn ℝ ∞ (fun y ↦ α.inChart e he (e (g y))) V :=
    (α.contDiffOn e he).comp (hg_cd e he) fun y hy ↦ e.map_source hy.2
  have hcd := contDiffOn_compCLM_fderiv hV_open (hg_cd e he) hα_cd
  have hev : realPullbackAlongSmoothMap E M k d U g α =ᶠ[𝓝 x]
      fun y ↦ (α.inChart e he (e (g y))).compContinuousLinearMap (fderiv ℝ (e ∘ g) y) := by
    filter_upwards [hV_open.mem_nhds ⟨hxU, hxe⟩] with y hy
    exact realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he hy.1 hy.2
  exact ((hcd.contDiffAt (hV_open.mem_nhds ⟨hxU, hxe⟩)).congr_of_eventuallyEq hev).contDiffWithinAt

theorem extDeriv_realPullbackAlongSmoothMap {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {k d : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : RealCInfForm E M d) {x : Fin k → ℝ} (hxU : x ∈ U) :
    extDeriv (realPullbackAlongSmoothMap E M k d U g α) x =
      realPullbackAlongSmoothMap E M k (d + 1) U g (realCInfExtDeriv E M d α) x := by
  let e := chartAt E (g x)
  have he : e ∈ atlas E M := chart_mem_atlas _ _
  have hxe : g x ∈ e.source := mem_chart_source _ _
  let V := U ∩ g ⁻¹' e.source
  have hV_open : IsOpen V := hg_cont.isOpen_inter_preimage hU e.open_source
  have hev : realPullbackAlongSmoothMap E M k d U g α =ᶠ[𝓝 x]
      fun y ↦ (α.inChart e he ((e ∘ g) y)).compContinuousLinearMap (fderiv ℝ (e ∘ g) y) := by
    filter_upwards [hV_open.mem_nhds ⟨hxU, hxe⟩] with y hy
    exact realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he hy.1 hy.2
  have hα_diff : DifferentiableAt ℝ (α.inChart e he) (e (g x)) :=
    ((α.contDiffOn e he).contDiffAt
      (e.open_target.mem_nhds (e.map_source hxe))).differentiableAt (by simp)
  have hg_at : ContDiffAt ℝ ∞ (e ∘ g) x := (hg_cd e he).contDiffAt (hV_open.mem_nhds ⟨hxU, hxe⟩)
  rw [hev.extDeriv_eq, extDeriv_pullback (f := e ∘ g) hα_diff hg_at (by simp),
    realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd (realCInfExtDeriv E M d α) he hxU hxe,
    realCInfExtDeriv_inChart_of_mem α e he (e.map_source hxe)]
  rfl

theorem realPullbackAlongSmoothMap_comp {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {j k d : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    {U' : Set (Fin j → ℝ)} (hU' : IsOpen U') {φ : (Fin j → ℝ) → (Fin k → ℝ)}
    (hφ_cd : ContDiffOn ℝ ∞ φ U') (hφ_maps : Set.MapsTo φ U' U)
    (α : RealCInfForm E M d) {x : Fin j → ℝ} (hxU' : x ∈ U') :
    realPullbackAlongSmoothMap E M j d U' (g ∘ φ) α x =
      (realPullbackAlongSmoothMap E M k d U g α (φ x)).compContinuousLinearMap (fderiv ℝ φ x) := by
  have hgf_cont : ContinuousOn (g ∘ φ) U' := hg_cont.comp hφ_cd.continuousOn hφ_maps
  have hgf_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ (g ∘ φ)) (U' ∩ (g ∘ φ) ⁻¹' e.source) :=
    fun e he ↦ (hg_cd e he).comp (hφ_cd.mono Set.inter_subset_left) fun y hy ↦ ⟨hφ_maps hy.1, hy.2⟩
  let e := chartAt E (g (φ x))
  have he : e ∈ atlas E M := chart_mem_atlas _ _
  have hxe : g (φ x) ∈ e.source := mem_chart_source _ _
  rw [realPullbackAlongSmoothMap_chart_indep hU' hgf_cont hgf_cd α he hxU' hxe,
    realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he (hφ_maps hxU') hxe]
  have hopen_g : IsOpen (U ∩ g ⁻¹' e.source) := hg_cont.isOpen_inter_preimage hU e.open_source
  have hdg : DifferentiableAt ℝ (e ∘ g) (φ x) :=
    ((hg_cd e he).contDiffAt (hopen_g.mem_nhds ⟨hφ_maps hxU', hxe⟩)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ x := (hφ_cd.contDiffAt (hU'.mem_nhds hxU')).differentiableAt
    (by simp)
  have hchain : fderiv ℝ (e ∘ g ∘ φ) x = (fderiv ℝ (e ∘ g) (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x hdg hdφ
  rw [hchain]; ext v; rfl

theorem realPullbackAlongSmoothMap_pullbackForm {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {k d : ℕ} (f : RealSmoothMap E₁ E₂ M₁ M₂)
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M₁}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas E₁ M₁, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : RealCInfForm E₂ M₂ d) {x : Fin k → ℝ} (hxU : x ∈ U) :
    realPullbackAlongSmoothMap E₁ M₁ k d U g (realCInfPullbackForm f d α) x =
      realPullbackAlongSmoothMap E₂ M₂ k d U (f.toFun ∘ g) α x := by
  let e₁ := chartAt E₁ (g x)
  let e₂ := chartAt E₂ (f.toFun (g x))
  have he₁ : e₁ ∈ atlas E₁ M₁ := chart_mem_atlas _ _
  have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
  have hx1 : g x ∈ e₁.source := mem_chart_source _ _
  have hx2 : f.toFun (g x) ∈ e₂.source := mem_chart_source _ _
  have hfg_cont : ContinuousOn (f.toFun ∘ g) U := f.continuous.comp_continuousOn hg_cont
  have hfg_cd : ∀ e' ∈ atlas E₂ M₂, ContDiffOn ℝ ∞ (e' ∘ (f.toFun ∘ g))
      (U ∩ (f.toFun ∘ g) ⁻¹' e'.source) := by
    intro e' he' y hy
    let c₁ := chartAt E₁ (g y)
    have hc₁ : c₁ ∈ atlas E₁ M₁ := chart_mem_atlas _ _
    have hy1 : g y ∈ c₁.source := mem_chart_source _ _
    have hopen1 : IsOpen (U ∩ g ⁻¹' c₁.source) := hg_cont.isOpen_inter_preimage hU c₁.open_source
    have hopen_mid : IsOpen (c₁.target ∩ c₁.symm ⁻¹' (f.toFun ⁻¹' e'.source)) :=
      c₁.isOpen_inter_preimage_symm (e'.open_source.preimage f.continuous)
    have hcd_f : ContDiffAt ℝ ∞ (e' ∘ f.toFun ∘ c₁.symm) (c₁ (g y)) :=
      (f.contDiffOn_inCharts hc₁ he').contDiffAt
        (hopen_mid.mem_nhds ⟨c₁.map_source hy1, by simpa [c₁.left_inv hy1] using hy.2⟩)
    have hcd_g : ContDiffAt ℝ ∞ (c₁ ∘ g) y :=
      (hg_cd c₁ hc₁).contDiffAt (hopen1.mem_nhds ⟨hy.1, hy1⟩)
    have hev : (e' ∘ f.toFun ∘ g) =ᶠ[𝓝 y] ((e' ∘ f.toFun ∘ c₁.symm) ∘ (c₁ ∘ g)) := by
      filter_upwards [hopen1.mem_nhds ⟨hy.1, hy1⟩] with z hz
      change e' (f.toFun (g z)) = e' (f.toFun (c₁.symm (c₁ (g z))))
      rw [c₁.left_inv hz.2]
    exact ((hcd_f.comp y hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt
  rw [realPullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd
      (realCInfPullbackForm f d α) he₁ hxU hx1,
    realPullbackAlongSmoothMap_chart_indep hU hfg_cont hfg_cd α he₂ hxU hx2]
  have hf_mem : f.toFun (e₁.symm (e₁ (g x))) ∈ e₂.source := by rwa [e₁.left_inv hx1]
  rw [realCInfPullbackForm_inChart_of_mem f α he₁ he₂ (e₁.map_source hx1) hf_mem, e₁.left_inv hx1]
  have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) := hg_cont.isOpen_inter_preimage hU e₁.open_source
  have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
  have hdf : DifferentiableAt ℝ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
    ((f.contDiffOn_inCharts he₁ he₂).contDiffAt
      (hopen_mid.mem_nhds ⟨e₁.map_source hx1, hf_mem⟩)).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (e₁ ∘ g) x :=
    ((hg_cd e₁ he₁).contDiffAt (hopen1.mem_nhds ⟨hxU, hx1⟩)).differentiableAt (by simp)
  have hev : (e₂ ∘ f.toFun ∘ g) =ᶠ[𝓝 x] (e₂ ∘ f.toFun ∘ e₁.symm) ∘ (e₁ ∘ g) := by
    filter_upwards [hopen1.mem_nhds ⟨hxU, hx1⟩] with y hy
    change e₂ (f.toFun (g y)) = e₂ (f.toFun (e₁.symm (e₁ (g y))))
    rw [e₁.left_inv hy.2]
  have hfd : fderiv ℝ (e₂ ∘ f.toFun ∘ g) x =
      (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x))).comp (fderiv ℝ (e₁ ∘ g) x) := by
    rw [hev.fderiv_eq, fderiv_comp x hdf hdg]; rfl
  rw [hfd]; ext v; rfl

theorem euclideanSimplexIntegral_realPullback_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    {U₁ U₂ : Set (Fin k → ℝ)} {g₁ g₂ : (Fin k → ℝ) → M}
    (hU₁ : IsOpen U₁) (hsub₁ : stdEuclideanSimplex k ⊆ U₁) (hg₁_cont : ContinuousOn g₁ U₁)
    (hagree₁ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₁ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₁_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g₁) (U₁ ∩ g₁ ⁻¹' e.source))
    (hU₂ : IsOpen U₂) (hsub₂ : stdEuclideanSimplex k ⊆ U₂) (hg₂_cont : ContinuousOn g₂ U₂)
    (hagree₂ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₂ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₂_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g₂) (U₂ ∩ g₂ ⁻¹' e.source))
    (α : RealCInfForm E M k) :
    euclideanSimplexIntegral k (realPullbackAlongSmoothMap E M k k U₁ g₁ α) =
      euclideanSimplexIntegral k (realPullbackAlongSmoothMap E M k k U₂ g₂ α) := by
  cases k with
  | zero =>
    have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
    have hg0 : g₁ 0 = g₂ 0 := (hagree₁ 0 h0).trans (hagree₂ 0 h0).symm
    let e := chartAt E (g₁ 0)
    have he : e ∈ atlas E M := chart_mem_atlas _ _
    have hxe1 : g₁ 0 ∈ e.source := mem_chart_source _ _
    have hxe2 : g₂ 0 ∈ e.source := hg0 ▸ hxe1
    dsimp only [euclideanSimplexIntegral]
    rw [realPullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ h0) hxe1,
      realPullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ h0) hxe2, hg0]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; exact Subsingleton.elim _ _
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    have hnull : volume (stdEuclideanSimplex (m + 1) \ stdEuclideanSimplexInterior (m + 1)) = 0 :=
      volume_stdEuclideanSimplex_diff_interior (Nat.succ_pos m)
    have hset : stdEuclideanSimplexInterior (m + 1) =ᵐ[volume] stdEuclideanSimplex (m + 1) :=
      ae_eq_set.mpr ⟨by
        rw [Set.sdiff_eq_empty.mpr (stdEuclideanSimplexInterior_subset (m + 1)), measure_empty],
        hnull⟩
    rw [← setIntegral_congr_set hset, ← setIntegral_congr_set hset]
    refine setIntegral_congr_fun (isOpen_stdEuclideanSimplexInterior (m + 1)).measurableSet
      fun x hx ↦ ?_
    have hxΔ : x ∈ stdEuclideanSimplex (m + 1) := stdEuclideanSimplexInterior_subset (m + 1) hx
    have hgx : g₁ x = g₂ x := (hagree₁ x hxΔ).trans (hagree₂ x hxΔ).symm
    let e := chartAt E (g₁ x)
    have he : e ∈ atlas E M := chart_mem_atlas _ _
    have hxe1 : g₁ x ∈ e.source := mem_chart_source _ _
    have hxe2 : g₂ x ∈ e.source := hgx ▸ hxe1
    rw [realPullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ hxΔ) hxe1,
      realPullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ hxΔ) hxe2, hgx]
    have hev : (e ∘ g₁) =ᶠ[𝓝 x] (e ∘ g₂) := by
      filter_upwards [(isOpen_stdEuclideanSimplexInterior (m + 1)).mem_nhds hx] with y hy
      have hyΔ : y ∈ stdEuclideanSimplex (m + 1) := stdEuclideanSimplexInterior_subset (m + 1) hy
      exact congrArg e ((hagree₁ y hyΔ).trans (hagree₂ y hyΔ).symm)
    rw [hev.fderiv_eq]

/-- Integration `∫_σ α` of a `RealCInfForm` over a smooth singular `k`-simplex `σ`. -/
def realCInfSimplexIntegral (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (σ : (RealSmoothSingularSet E M) _⦋k⦌) :
    RealCInfForm E M k →ₗ[ℂ] ℂ where
  toFun α :=
    let U := Classical.choose (Subtype.property σ)
    let g := Classical.choose (Classical.choose_spec (Subtype.property σ))
    euclideanSimplexIntegral k (realPullbackAlongSmoothMap E M k k U g α)
  map_add' α β := by
    let U := Classical.choose (Subtype.property σ)
    have hU_spec := Classical.choose_spec (Subtype.property σ)
    let g := Classical.choose hU_spec
    have hg_spec := Classical.choose_spec hU_spec
    have hadd : ∀ x, realPullbackAlongSmoothMap E M k k U g (α + β) x =
        realPullbackAlongSmoothMap E M k k U g α x +
          realPullbackAlongSmoothMap E M k k U g β x := fun x ↦ by
      classical
      dsimp [realPullbackAlongSmoothMap]
      by_cases hx : x ∈ U
      · simp only [hx, ↓reduceIte]; ext v; rfl
      · simp [hx]
    cases k with
    | zero => dsimp only [euclideanSimplexIntegral]; rw [hadd 0]; rfl
    | succ m =>
      dsimp only [euclideanSimplexIntegral]
      have hint : ∀ γ : RealCInfForm E M (m + 1), IntegrableOn
          (fun x ↦ realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g γ x
            (fun j ↦ Pi.single j (1 : ℝ)))
          (stdEuclideanSimplex (m + 1)) volume := fun γ ↦
        (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
          (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (contDiffOn_realPullbackAlongSmoothMap hg_spec.1 hg_spec.2.2.1 hg_spec.2.2.2.2
            γ)).continuousOn.mono hg_spec.2.1).integrableOn_compact
          (isCompact_stdEuclideanSimplex (m + 1))
      have hfun : (fun x ↦ realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g (α + β) x
            (fun j ↦ Pi.single j (1 : ℝ))) =
          fun x ↦ realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g α x
              (fun j ↦ Pi.single j (1 : ℝ)) +
            realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g β x
              (fun j ↦ Pi.single j (1 : ℝ)) :=
        funext fun x ↦ by rw [hadd x]; rfl
      rw [hfun, MeasureTheory.integral_add (hint α) (hint β)]
  map_smul' c α := by
    let U := Classical.choose (Subtype.property σ)
    have hU_spec := Classical.choose_spec (Subtype.property σ)
    let g := Classical.choose hU_spec
    have hsm : ∀ x, realPullbackAlongSmoothMap E M k k U g (c • α) x =
        c • realPullbackAlongSmoothMap E M k k U g α x := fun x ↦ by
      classical
      dsimp [realPullbackAlongSmoothMap]
      by_cases hx : x ∈ U
      · simp only [hx, ↓reduceIte]; ext v; rfl
      · simp [hx]
    cases k with
    | zero => dsimp only [euclideanSimplexIntegral, RingHom.id_apply]; rw [hsm 0]; rfl
    | succ m =>
      dsimp only [euclideanSimplexIntegral, RingHom.id_apply]
      have hfun : (fun x ↦ realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g (c • α) x
            (fun j ↦ Pi.single j (1 : ℝ))) =
          fun x ↦ c • realPullbackAlongSmoothMap E M (m + 1) (m + 1) U g α x
            (fun j ↦ Pi.single j (1 : ℝ)) :=
        funext fun x ↦ by rw [hsm x]; rfl
      rw [hfun, MeasureTheory.integral_smul]

theorem realCInfSimplexIntegral_eq_of_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (σ : (RealSmoothSingularSet E M) _⦋k⦌)
    {U : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → M}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex k ⊆ U) (hg_cont : ContinuousOn g U)
    (hagree : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (Subtype.val σ))
        (simplexEmbedToStd k ⟨x, hx⟩))
    (hg_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : RealCInfForm E M k) :
    realCInfSimplexIntegral E M k σ α =
      euclideanSimplexIntegral k (realPullbackAlongSmoothMap E M k k U g α) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Subtype.property σ))
  exact euclideanSimplexIntegral_realPullback_eq (Subtype.val σ) hspec.1 hspec.2.1 hspec.2.2.1
    hspec.2.2.2.1 hspec.2.2.2.2 hU hsub hg_cont hagree hg_cd α

/-- **Global Real `C^∞` Manifold Simplicial Stokes' Theorem**:
`∑ i, (-1)^i * ∫_{δ_i σ} α = ∫_σ dα`. -/
theorem realCInfSimplexIntegral_extDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (σ : (RealSmoothSingularSet E M) _⦋k + 1⦌) (α : RealCInfForm E M k) :
    ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
        realCInfSimplexIntegral E M k ((RealSmoothSingularSet E M).δ i σ) α =
      realCInfSimplexIntegral E M (k + 1) σ (realCInfExtDeriv E M k α) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
  let η := realPullbackAlongSmoothMap E M (k + 1) k U g α
  have hη_cd : ContDiffOn ℝ ∞ η U := contDiffOn_realPullbackAlongSmoothMap hU hg_cont hg_cd α
  have hLHS_term : ∀ i : Fin (k + 2),
      realCInfSimplexIntegral E M k ((RealSmoothSingularSet E M).δ i σ) α =
        euclideanSimplexIntegral k
          (fun x ↦ (η (faceEmbed k i x)).compContinuousLinearMap (fderiv ℝ (faceEmbed k i) x)) := by
    intro i
    let Ui : Set (Fin k → ℝ) := faceEmbed k i ⁻¹' U
    have hUi_open : IsOpen Ui := hU.preimage (contDiff_faceEmbed k i).continuous
    have hUi_sub : stdEuclideanSimplex k ⊆ Ui := fun x hx ↦ hsub (faceEmbed_mapsTo k i hx)
    have hgi_cont : ContinuousOn (g ∘ faceEmbed k i) Ui :=
      hg_cont.comp (contDiff_faceEmbed k i).continuous.continuousOn (Set.mapsTo_preimage _ U)
    have hgi_agree : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
        (g ∘ faceEmbed k i) x =
          (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
            (Subtype.val ((RealSmoothSingularSet E M).δ i σ))) (simplexEmbedToStd k ⟨x, hx⟩) := by
      intro x hx
      change g (faceEmbed k i x) =
        (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌) (Subtype.val σ))
          (StdSimplex.map (SimplexCategory.δ i).toOrderHom (simplexEmbedToStd k ⟨x, hx⟩))
      rw [← simplexEmbed_simplexAffineMap (SimplexCategory.δ i) x hx]
      exact hagree (faceEmbed k i x) (faceEmbed_mapsTo k i hx)
    have hgi_cd : ∀ e ∈ atlas E M,
        ContDiffOn ℝ ∞ (e ∘ (g ∘ faceEmbed k i)) (Ui ∩ (g ∘ faceEmbed k i) ⁻¹' e.source) :=
      fun e he ↦ (hg_cd e he).comp (contDiff_faceEmbed k i).contDiffOn fun x hx ↦ ⟨hx.1, hx.2⟩
    rw [realCInfSimplexIntegral_eq_of_ext ((RealSmoothSingularSet E M).δ i σ) hUi_open hUi_sub
      hgi_cont hgi_agree hgi_cd α]
    cases k with
    | zero =>
      dsimp only [euclideanSimplexIntegral]
      have h0 : (0 : Fin 0 → ℝ) ∈ Ui := hUi_sub ⟨fun j ↦ j.elim0, by simp⟩
      rw [realPullbackAlongSmoothMap_comp hU hg_cont hg_cd hUi_open
        (contDiff_faceEmbed 0 i).contDiffOn (Set.mapsTo_preimage _ U) α h0]
    | succ m =>
      dsimp only [euclideanSimplexIntegral]
      refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x hx ↦ ?_
      rw [realPullbackAlongSmoothMap_comp hU hg_cont hg_cd hUi_open
        (contDiff_faceEmbed (m + 1) i).contDiffOn (Set.mapsTo_preimage _ U) α (hUi_sub hx)]
  have hRHS_eq :
      realCInfSimplexIntegral E M (k + 1) σ (realCInfExtDeriv E M k α) =
        euclideanSimplexIntegral (k + 1) (extDeriv η) := by
    rw [realCInfSimplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd (realCInfExtDeriv E M k α)]
    dsimp only [euclideanSimplexIntegral]
    refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (k + 1)) fun x hx ↦ ?_
    rw [extDeriv_realPullbackAlongSmoothMap hU hg_cont hg_cd α (hsub hx)]
  simp_rw [hLHS_term]
  rw [hRHS_eq]
  exact euclidean_simplex_stokes hU hsub hη_cd

theorem realCInfSimplexIntegral_pullbackForm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂)
    (σ : (RealSmoothSingularSet E₁ M₁) _⦋k⦌) (α : RealCInfForm E₂ M₂ k) :
    realCInfSimplexIntegral E₁ M₁ k σ (realCInfPullbackForm f k α) =
      realCInfSimplexIntegral E₂ M₂ k ((realSmoothSingularSetMap f).app (op ⦋k⦌) σ) α := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
  have hfg_cont : ContinuousOn (f.toFun ∘ g) U := f.continuous.comp_continuousOn hg_cont
  have hfg_cd : ∀ e₂ ∈ atlas E₂ M₂, ContDiffOn ℝ ∞ (e₂ ∘ (f.toFun ∘ g))
      (U ∩ (f.toFun ∘ g) ⁻¹' e₂.source) := by
    intro e₂ he₂ x hx
    let e₁ := chartAt E₁ (g x)
    have he₁ : e₁ ∈ atlas E₁ M₁ := chart_mem_atlas _ _
    have hx1 : g x ∈ e₁.source := mem_chart_source _ _
    have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) := hg_cont.isOpen_inter_preimage hU e₁.open_source
    have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hcd_f : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
      (f.contDiffOn_inCharts he₁ he₂).contDiffAt
        (hopen_mid.mem_nhds ⟨e₁.map_source hx1, by simpa [e₁.left_inv hx1] using hx.2⟩)
    have hcd_g : ContDiffAt ℝ ∞ (e₁ ∘ g) x :=
      (hg_cd e₁ he₁).contDiffAt (hopen1.mem_nhds ⟨hx.1, hx1⟩)
    have hev : (e₂ ∘ f.toFun ∘ g) =ᶠ[𝓝 x] ((e₂ ∘ f.toFun ∘ e₁.symm) ∘ (e₁ ∘ g)) := by
      filter_upwards [hopen1.mem_nhds ⟨hx.1, hx1⟩] with y hy
      change e₂ (f.toFun (g y)) = e₂ (f.toFun (e₁.symm (e₁ (g y))))
      rw [e₁.left_inv hy.2]
    exact ((hcd_f.comp x hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt
  rw [realCInfSimplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd
      (realCInfPullbackForm f k α),
    realCInfSimplexIntegral_eq_of_ext ((realSmoothSingularSetMap f).app (op ⦋k⦌) σ) hU hsub
      hfg_cont (fun x hx ↦ congrArg f.toFun (hagree x hx)) hfg_cd α]
  cases k with
  | zero =>
    dsimp only [euclideanSimplexIntegral]
    have h0 : (0 : Fin 0 → ℝ) ∈ U := hsub ⟨fun j ↦ j.elim0, by simp⟩
    rw [realPullbackAlongSmoothMap_pullbackForm f hU hg_cont hg_cd α h0]
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x hx ↦ ?_
    rw [realPullbackAlongSmoothMap_pullbackForm f hU hg_cont hg_cd α (hsub hx)]

/-- Cochain-level `C^∞` de Rham integration map `Ω^k_{C^∞}(M) →ₗ[ℂ] C^k_{sm}(M, ℂ)`. -/
def realCInfDeRhamCochainMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) :
    RealCInfForm E M k →ₗ[ℂ] RealSmoothSingularCochain E M k where
  toFun α σ := realCInfSimplexIntegral E M k σ α
  map_add' α β := funext fun σ ↦ map_add (realCInfSimplexIntegral E M k σ) α β
  map_smul' c α := funext fun σ ↦ map_smul (realCInfSimplexIntegral E M k σ) c α

theorem realSmoothSingularCoboundary_deRhamCochainMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (α : RealCInfForm E M k) :
    realSmoothSingularCoboundary E M k (realCInfDeRhamCochainMap E M k α) =
      realCInfDeRhamCochainMap E M (k + 1) (realCInfExtDeriv E M k α) :=
  funext fun σ ↦ realCInfSimplexIntegral_extDeriv σ α

/-- Canonical `C^∞` de Rham to smooth singular cohomology map on any real `C^∞` manifold `M`. -/
def realCInfDeRhamToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) :
    RealCInfDeRhamCohomology E M k →ₗ[ℂ] RealSmoothSingularCohomology E M k :=
  let onClosed : RealCInfClosedForms E M k →ₗ[ℂ] RealSmoothSingularCohomology E M k :=
    { toFun := fun α ↦ Submodule.Quotient.mk ⟨realCInfDeRhamCochainMap E M k α.val, by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker,
          realSmoothSingularCoboundary_deRhamCochainMap,
          show realCInfExtDeriv E M k α.val = 0 from α.prop, map_zero]⟩
      map_add' := fun α β ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (realCInfDeRhamCochainMap E M k) α.val β.val
      map_smul' := fun c α ↦ by
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (realCInfDeRhamCochainMap E M k) c α.val }
  Submodule.liftQ (RealCInfExactForms E M k) onClosed (by
    intro α hα
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [RealCInfExactForms, Submodule.mem_bot] at hα
      subst hα; exact map_zero onClosed
    | succ k =>
      rcases hα with ⟨η, hη⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨realCInfDeRhamCochainMap E M k η, by
        rw [realSmoothSingularCoboundary_deRhamCochainMap, hη]; rfl⟩)

/-- Naturality of `realCInfDeRhamToSmoothSingular` under ALL real `C^∞` maps `f`. -/
theorem realCInfDeRhamToSmoothSingular_pullback {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (x : RealCInfDeRhamCohomology E₂ M₂ k) :
    realCInfDeRhamToSmoothSingular E₁ M₁ k (realCInfDeRhamPullback f k x) =
      realSmoothSingularCohomologyPullback f k (realCInfDeRhamToSmoothSingular E₂ M₂ k x) := by
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; funext σ
  exact realCInfSimplexIntegral_pullbackForm f σ α

/-- Restriction of a rational singular cochain to a complex smooth singular cochain on `M`. -/
def realRestrictCochainToSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (φ : SingularCochain (TopCat.of M) k) : RealSmoothSingularCochain E M k :=
  fun σ ↦ ((φ ((realSmoothToContSSet E M).app (op ⦋k⦌) σ) : ℚ) : ℂ)

lemma realSmoothSingularCoboundary_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (φ : SingularCochain (TopCat.of M) k) :
    realSmoothSingularCoboundary E M k (realRestrictCochainToSmooth E M k φ) =
      realRestrictCochainToSmooth E M (k + 1) (singularCoboundary (TopCat.of M) k φ) := by
  funext σ
  dsimp [realSmoothSingularCoboundary, realRestrictCochainToSmooth, singularCoboundary]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : (realSmoothToContSSet E M).app (op ⦋k⦌) ((RealSmoothSingularSet E M).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of M)).δ i ((realSmoothToContSSet E M).app (op ⦋k + 1⦌) σ) :=
    ConcreteCategory.congr_hom
      ((realSmoothToContSSet E M).naturality (SimplexCategory.δ i).op).symm σ
  rw [hnat]

/-- Restriction of `SingularCohomologyGroup (TopCat.of M) k` (`ℚ`) to
`RealSmoothSingularCohomology E M k` (`ℂ`). -/
def realSingularGroupToSmoothFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) (x : SingularCohomologyGroup (TopCat.of M) k) : RealSmoothSingularCohomology E M k :=
  Quotient.liftOn x
    (fun φ ↦ Submodule.Quotient.mk ⟨realRestrictCochainToSmooth E M k φ.val, by
      rw [RealSmoothSingularCocycles, LinearMap.mem_ker, realSmoothSingularCoboundary_restrict,
        show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
      funext σ; simp [realRestrictCochainToSmooth]⟩)
    (fun φ₁ φ₂ hrel ↦ by
      have hsub : φ₁ - φ₂ ∈ singularCoboundaries (TopCat.of M) k :=
        (Submodule.quotientRel_def (singularCoboundaries (TopCat.of M) k)).mp hrel
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      cases k with
      | zero =>
        rw [singularCoboundaries, Submodule.mem_bot] at hsub
        have hEq : φ₁ = φ₂ := sub_eq_zero.mp hsub
        subst hEq; simp
      | succ k =>
        rcases hsub with ⟨ψ, hψ⟩
        refine ⟨realRestrictCochainToSmooth E M k ψ, ?_⟩
        rw [realSmoothSingularCoboundary_restrict, hψ]
        funext σ; change (((φ₁.val - φ₂.val) _ : ℚ) : ℂ) = _; simp [realRestrictCochainToSmooth])

lemma realSingularGroupToSmoothFun_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (φ : singularCocycles (TopCat.of M) k) :
    realSingularGroupToSmoothFun E M k (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨realRestrictCochainToSmooth E M k φ.val, by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker, realSmoothSingularCoboundary_restrict,
          show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
        funext σ; simp [realRestrictCochainToSmooth]⟩ := rfl

lemma realSingularGroupToSmoothFun_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (x y : SingularCohomologyGroup (TopCat.of M) k) :
    realSingularGroupToSmoothFun E M k (x + y) =
      realSingularGroupToSmoothFun E M k x + realSingularGroupToSmoothFun E M k y := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) y
  rw [← Submodule.Quotient.mk_add, realSingularGroupToSmoothFun_mk,
    realSingularGroupToSmoothFun_mk, realSingularGroupToSmoothFun_mk, ← Submodule.Quotient.mk_add]
  congr 1; apply Subtype.ext; funext σ; simp [realRestrictCochainToSmooth]

lemma realSingularGroupToSmoothFun_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (q : ℚ) (x : SingularCohomologyGroup (TopCat.of M) k) :
    realSingularGroupToSmoothFun E M k (q • x) =
      (q : ℂ) • realSingularGroupToSmoothFun E M k x := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) x
  rw [← Submodule.Quotient.mk_smul, realSingularGroupToSmoothFun_mk,
    realSingularGroupToSmoothFun_mk, ← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext; funext σ; simp [realRestrictCochainToSmooth]

/-- Canonical singular-to-smooth-singular comparison map on any real `C^∞` manifold `M`. -/
def realSingularToSmoothSingular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (k : ℕ) :
    Complexification (RationalSingularCohomology (TopCat.of M) k) →ₗ[ℂ]
      RealSmoothSingularCohomology E M k :=
  letI modQ : Module ℚ (RealSmoothSingularCohomology E M k) :=
    { smul := fun q x ↦ (q : ℂ) • x
      one_smul := fun x ↦ by change ((1 : ℚ) : ℂ) • x = x; rw [Rat.cast_one, one_smul]
      mul_smul := fun q₁ q₂ x ↦ by
        change ((q₁ * q₂ : ℚ) : ℂ) • x = (q₁ : ℂ) • (q₂ : ℂ) • x
        rw [Rat.cast_mul, mul_smul]
      smul_zero := fun q ↦ smul_zero (q : ℂ)
      smul_add := fun q x y ↦ smul_add (q : ℂ) x y
      add_smul := fun q₁ q₂ x ↦ by
        change ((q₁ + q₂ : ℚ) : ℂ) • x = (q₁ : ℂ) • x + (q₂ : ℂ) • x
        rw [Rat.cast_add, add_smul]
      zero_smul := fun x ↦ by change ((0 : ℚ) : ℂ) • x = 0; rw [Rat.cast_zero, zero_smul] }
  let φQ : RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ] RealSmoothSingularCohomology E M k :=
    { toFun := fun α ↦
        realSingularGroupToSmoothFun E M k
          ((singularCohomologyEquivRational (TopCat.of M) k).symm α)
      map_add' := fun α β ↦ by rw [map_add, realSingularGroupToSmoothFun_add]
      map_smul' := fun q α ↦ by rw [map_smul, realSingularGroupToSmoothFun_smul]; rfl }
  let bilin : ℂ →ₗ[ℚ] RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ]
      RealSmoothSingularCohomology E M k :=
    { toFun := fun c ↦
        { toFun := fun α ↦ c • φQ α
          map_add' := fun α β ↦ by rw [map_add, smul_add]
          map_smul' := fun q α ↦ by
            have hq : φQ (q • α) = (q : ℂ) • φQ α := φQ.map_smul' q α
            rw [hq]; exact smul_comm c (q : ℂ) (φQ α) }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun α ↦ add_smul c₁ c₂ (φQ α)
      map_smul' := fun q c ↦ LinearMap.ext fun α ↦ by
        change (q • c) • φQ α = (q : ℂ) • (c • φQ α)
        have hqc : q • c = (q : ℂ) * c := Algebra.smul_def q c
        rw [hqc, mul_smul] }
  let lifted := TensorProduct.lift bilin
  { toFun := lifted
    map_add' := fun x y ↦ map_add lifted x y
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      induction x using TensorProduct.inductionOn with
      | tmul a α =>
        have hsm : c • (a ⊗ₜ[ℚ] α) = (c * a) ⊗ₜ[ℚ] α := rfl
        rw [hsm]; simp [lifted, bilin, mul_smul]
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

lemma realSingularToSmoothSingular_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (c : ℂ) (φ : singularCocycles (TopCat.of M) k) :
    realSingularToSmoothSingular E M k
        (c ⊗ₜ[ℚ] singularCohomologyEquivRational (TopCat.of M) k (Submodule.Quotient.mk φ)) =
      c • Submodule.Quotient.mk ⟨realRestrictCochainToSmooth E M k φ.val, by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker, realSmoothSingularCoboundary_restrict,
          show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
        funext σ; simp [realRestrictCochainToSmooth]⟩ := by
  change c • realSingularGroupToSmoothFun E M k
      ((singularCohomologyEquivRational (TopCat.of M) k).symm
        (singularCohomologyEquivRational (TopCat.of M) k (Submodule.Quotient.mk φ))) = _
  rw [(singularCohomologyEquivRational (TopCat.of M) k).symm_apply_apply]
  rfl

/-- Naturality of `realSingularToSmoothSingular` under ALL real `C^∞` maps `f`. -/
theorem realSingularToSmoothSingular_pullback {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂)
    (x : Complexification (RationalSingularCohomology (TopCat.of M₂) k)) :
    realSingularToSmoothSingular E₁ M₁ k
        (LinearMap.baseChange ℂ
          (singularCohomologyPullback (TopCat.ofHom ⟨f.toFun, f.continuous⟩) k) x) =
      realSmoothSingularCohomologyPullback f k (realSingularToSmoothSingular E₂ M₂ k x) := by
  let fTop : TopCat.of M₁ ⟶ TopCat.of M₂ := TopCat.ofHom ⟨f.toFun, f.continuous⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c α =>
    obtain ⟨g, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M₂) k).surjective α
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M₂) k) g
    change realSingularToSmoothSingular E₁ M₁ k
        (c ⊗ₜ[ℚ] singularCohomologyPullback fTop k
          (singularCohomologyEquivRational (TopCat.of M₂) k (Submodule.Quotient.mk φ))) = _
    rw [← singularCohomologyEquivRational_pullback fTop k (Submodule.Quotient.mk φ),
      singularCohomologyGroupPullback_mk, realSingularToSmoothSingular_mk,
      realSingularToSmoothSingular_mk, map_smul]
    congr 1

-- === SECTION 1C: C^∞ de Rham Cohomology on Complex Manifolds & Harmonic Injection ===

/-- Closed `C^∞` `k`-forms `Z^k_{dR,C^∞}(M) = ker(cinfExtDeriv)` on a complex manifold `M`. -/
def CInfClosedForms (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Submodule ℂ (CInfDifferentialForm n M k) :=
  LinearMap.ker (cinfExtDeriv n M k)

/-- Exact `C^∞` `k`-forms `B^k_{dR,C^∞}(M) ≤ Z^k_{dR,C^∞}(M)` on a complex manifold `M`. -/
def CInfExactForms (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Submodule ℂ (CInfClosedForms n M k) :=
  match k with
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (cinfExtDeriv n M k)).comap (CInfClosedForms n M (k + 1)).subtype

/-- **`C^∞` de Rham Cohomology `H^k_{dR,C^∞}(M, ℂ) = Z^k_{C^∞} ⧸ B^k_{C^∞}`** on any complex
analytic manifold `M`. -/
abbrev CInfDeRhamCohomology (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Type _ :=
  CInfClosedForms n M k ⧸ CInfExactForms n M k

/-- The `C^∞` de Rham cohomology class `[α] ∈ CInfDeRhamCohomology n M k`. -/
def cinfDeRhamClass {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) (hα : cinfExtDeriv n M k α = 0) :
    CInfDeRhamCohomology n M k :=
  Submodule.Quotient.mk ⟨α, hα⟩

/-- Canonical `ℂ`-linear equivalence between `CInfDifferentialForm n M k` and
`RealCInfForm (Fin n → ℂ) M k` (under `isManifold_real_infty n M`). -/
def cinfFormEquivReal (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    letI := isManifold_real_infty n M
    CInfDifferentialForm n M k ≃ₗ[ℂ] RealCInfForm (Fin n → ℂ) M k :=
  letI := isManifold_real_infty n M
  { toFun := fun α ↦
      { inChart := α.inChart
        zero_outside := α.zero_outside
        contDiffOn := α.contDiffOn
        pullback_compat := α.pullback_compat }
    invFun := fun β ↦
      { inChart := β.inChart
        zero_outside := β.zero_outside
        contDiffOn := β.contDiffOn
        pullback_compat := β.pullback_compat }
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

lemma cinfFormEquivReal_extDeriv {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    letI := isManifold_real_infty n M
    cinfFormEquivReal n M (k + 1) (cinfExtDeriv n M k α) =
      realCInfExtDeriv (Fin n → ℂ) M k (cinfFormEquivReal n M k α) := by
  have := isManifold_real_infty n M
  apply RealCInfForm.ext
  intro e he w
  by_cases hw : w ∈ e.target
  · change (cinfExtDeriv n M k α).inChart e he w = _
    rw [cinfExtDeriv_inChart_of_mem α e he hw, realCInfExtDeriv_inChart_of_mem _ e he hw]
    rfl
  · change (cinfExtDeriv n M k α).inChart e he w = _
    rw [(cinfExtDeriv n M k α).zero_outside e he w hw,
      (realCInfExtDeriv (Fin n → ℂ) M k _).zero_outside e he w hw]

/-- Canonical `ℂ`-linear equivalence between `CInfDeRhamCohomology n M k` and
`RealCInfDeRhamCohomology (Fin n → ℂ) M k`. -/
def cinfDeRhamEquivReal (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    letI := isManifold_real_infty n M
    CInfDeRhamCohomology n M k ≃ₗ[ℂ] RealCInfDeRhamCohomology (Fin n → ℂ) M k :=
  letI := isManifold_real_infty n M
  let fwd : CInfDeRhamCohomology n M k →ₗ[ℂ] RealCInfDeRhamCohomology (Fin n → ℂ) M k :=
    Submodule.liftQ (CInfExactForms n M k)
      { toFun := fun α ↦ realCInfDeRhamClass (cinfFormEquivReal n M k α.val) (by
          rw [← cinfFormEquivReal_extDeriv, show cinfExtDeriv n M k α.val = 0 from α.prop,
            map_zero])
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by
        intro α hα; rw [LinearMap.mem_ker]
        cases k with
        | zero => rw [CInfExactForms, Submodule.mem_bot] at hα; subst hα; rfl
        | succ k =>
          rcases hα with ⟨η, hη⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨cinfFormEquivReal n M k η, by rw [← cinfFormEquivReal_extDeriv, hη]; rfl⟩)
  let bwd : RealCInfDeRhamCohomology (Fin n → ℂ) M k →ₗ[ℂ] CInfDeRhamCohomology n M k :=
    Submodule.liftQ (RealCInfExactForms (Fin n → ℂ) M k)
      { toFun := fun β ↦ cinfDeRhamClass ((cinfFormEquivReal n M k).symm β.val) (by
          apply (cinfFormEquivReal n M (k + 1)).injective
          rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply, map_zero]
          exact β.prop)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by
        intro β hβ; rw [LinearMap.mem_ker]
        cases k with
        | zero => rw [RealCInfExactForms, Submodule.mem_bot] at hβ; subst hβ; rfl
        | succ k =>
          rcases hβ with ⟨η, hη⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨(cinfFormEquivReal n M k).symm η, ?_⟩
          apply (cinfFormEquivReal n M (k + 1)).injective
          rw [cinfFormEquivReal_extDeriv, LinearEquiv.apply_symm_apply]
          change (realCInfExtDeriv (Fin n → ℂ) M k) η =
            (cinfFormEquivReal n M (k + 1)) ((cinfFormEquivReal n M (k + 1)).symm β.val)
          rw [LinearEquiv.apply_symm_apply]
          exact hη)
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun x ↦ by
      obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- **Canonical `C^∞` de Rham to Smooth Singular Comparison Map** on any complex manifold `M`:
`CInfDeRhamCohomology n M k →ₗ[ℂ] SmoothSingularCohomology n M k`. -/
def cinfDeRhamToSmoothSingular (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    CInfDeRhamCohomology n M k →ₗ[ℂ] SmoothSingularCohomology n M k :=
  letI := isManifold_real_infty n M
  (realCInfDeRhamToSmoothSingular (Fin n → ℂ) M k).comp (cinfDeRhamEquivReal n M k).toLinearMap

/-- Canonical inclusion `DeRhamCohomology n M k →ₗ[ℂ] CInfDeRhamCohomology n M k` (`C^ω ↪ C^∞`). -/
def deRhamToCInfDeRham (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    DeRhamCohomology n M k →ₗ[ℂ] CInfDeRhamCohomology n M k :=
  Submodule.liftQ (ExactSmoothForms n M k)
    { toFun := fun α ↦ cinfDeRhamClass (SmoothDifferentialForm.toCInf k α.val) (by
        rw [← toCInf_globalExtDeriv, show globalExtDeriv n M k α.val = 0 from α.prop, map_zero])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      intro α hα; rw [LinearMap.mem_ker]
      cases k with
      | zero => rw [ExactSmoothForms, Submodule.mem_bot] at hα; subst hα; rfl
      | succ k =>
        rcases hα with ⟨η, hη⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨SmoothDifferentialForm.toCInf k η, by rw [← toCInf_globalExtDeriv, hη]; rfl⟩)

/-- **Exact Factorization**:
`cinfDeRhamToSmoothSingular ∘ deRhamToCInfDeRham = deRhamToSmoothSingular`. -/
theorem cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    (cinfDeRhamToSmoothSingular n M k).comp (deRhamToCInfDeRham n M k) =
      deRhamToSmoothSingular n M k := by
  have := isManifold_real_infty n M
  apply LinearMap.ext; intro x
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1

/-- `realSingularToSmoothSingular` on a complex manifold agrees identically with
`singularToSmoothSingular`. -/
lemma realSingularToSmoothSingular_eq_complex (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    letI := isManifold_real_infty n M
    realSingularToSmoothSingular (Fin n → ℂ) M k = singularToSmoothSingular n M k := by
  have := isManifold_real_infty n M
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    have h1 := map_add (realSingularToSmoothSingular (Fin n → ℂ) M k) a b
    have h2 := map_add (singularToSmoothSingular n M k) a b
    exact h1.trans ((congrArg₂ (· + ·) ha hb).trans h2.symm)
  | tmul c α =>
    obtain ⟨g, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) k).surjective α
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) g
    have h1 := realSingularToSmoothSingular_mk (E := Fin n → ℂ) (M := M) c φ
    have h2 := singularToSmoothSingular_mk (n := n) (M := M) (k := k) c φ
    exact h1.trans h2.symm

/-- Global wedge product `CInfDifferentialForm n M p → CInfDifferentialForm n M q →
CInfDifferentialForm n M (p + q)`. -/
def cinfWedge (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    CInfDifferentialForm n M (p + q) where
  inChart e he w := altWedge (α.inChart e he w) (β.inChart e he w)
  zero_outside e he w hw := by rw [α.zero_outside e he w hw, altWedge_zero_left_form]
  contDiffOn e he :=
    ((altWedgeCLM n p q).contDiff.comp_contDiffOn (α.contDiffOn e he)).clm_apply (β.contDiffOn e he)
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    rw [altWedge_compContinuousLinearMap, α.pullback_compat e₁ he₁ e₂ he₂ w hw,
      β.pullback_compat e₁ he₁ e₂ he₂ w hw]

lemma cinfWedge_zero_right {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) :
    cinfWedge n M p q α 0 = 0 := by
  apply CInfDifferentialForm.ext
  intro e he w
  exact altWedge_zero_right_form (α.inChart e he w)

/-- Graded Leibniz rule `d(α ∧ β) = dα ∧ β + (-1)^p α ∧ dβ` for `CInfDifferentialForm`. -/
theorem cinfExtDeriv_wedge {n p q : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M p) (β : CInfDifferentialForm n M q) :
    cinfExtDeriv n M (p + q) (cinfWedge n M p q α β) =
      CInfDifferentialForm.castDeg (Nat.succ_add p q)
        (cinfWedge n M (p + 1) q (cinfExtDeriv n M p α) β) +
      ((-1 : ℂ) ^ p) • cinfWedge n M p (q + 1) α (cinfExtDeriv n M q β) := by
  apply CInfDifferentialForm.ext
  intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfExtDeriv_inChart_of_mem _ e he hw, CInfDifferentialForm.inChart_add,
      CInfDifferentialForm.inChart_smul]
    have hα : DifferentiableAt ℝ (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
      ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    change extDeriv (fun y ↦ altWedge (α.inChart e he y) (β.inChart e he y)) w =
      altDomCast (Nat.succ_add p q) (altWedge ((cinfExtDeriv n M p α).inChart e he w)
        (β.inChart e he w)) +
      ((-1 : ℂ) ^ p) • altWedge (α.inChart e he w) ((cinfExtDeriv n M q β).inChart e he w)
    rw [cinfExtDeriv_inChart_of_mem α e he hw, cinfExtDeriv_inChart_of_mem β e he hw]
    exact extDeriv_altWedge hα hβ
  · rw [(cinfExtDeriv n M (p + q) _).zero_outside e he w hw, CInfDifferentialForm.inChart_add,
      CInfDifferentialForm.inChart_smul, (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
      (cinfWedge n M p (q + 1) _ _).zero_outside e he w hw, smul_zero, add_zero]

/-- Canonical map `ℋ^k(M, g) →ₗ[ℂ] CInfDeRhamCohomology n M k`. -/
def harmonicToCInfDeRham {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    HarmonicDeRhamForms g k →ₗ[ℂ] CInfDeRhamCohomology n M k :=
  (deRhamToCInfDeRham n M k).comp (harmonicToDeRham g k)

/-- **CRITICAL UNIQUENESS THEOREM (`harmonicToCInfDeRham_injective`)**:
On every compact Hausdorff Kähler manifold `(M, g)`, a harmonic `k`-form `α` is `C^∞`-exact iff
`α = 0`! Proved directly from `manifoldIntegral_cinfExtDeriv_eq_zero` and `cinfExtDeriv_wedge`. -/
theorem harmonicToCInfDeRham_injective {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    Function.Injective (harmonicToCInfDeRham g k) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  apply Subtype.ext
  have hmem : (⟨SmoothDifferentialForm.toCInf k α.val, by
      change cinfExtDeriv n M k (SmoothDifferentialForm.toCInf k α.val) = 0
      rw [← toCInf_globalExtDeriv, harmonicDeRham_closed g α.prop, map_zero]⟩ :
      CInfClosedForms n M k) ∈ CInfExactForms n M k :=
    (Submodule.Quotient.mk_eq_zero _).mp hα
  cases k with
  | zero =>
    rw [CInfExactForms, Submodule.mem_bot] at hmem
    have h0 : SmoothDifferentialForm.toCInf 0 α.val = 0 := congrArg Subtype.val hmem
    apply SmoothDifferentialForm.ext
    funext e he w
    exact congrArg (fun f : CInfDifferentialForm n M 0 ↦ f.inChart e he w) h0
  | succ k =>
    obtain ⟨η, hη⟩ := hmem
    have hη_eq : cinfExtDeriv n M k η = SmoothDifferentialForm.toCInf (k + 1) α.val := hη
    by_cases hk : k + 1 ≤ 2 * n
    · have hn1 : 1 ≤ n := by omega
      have hdstar0 : globalDStar g k α.val = 0 := ((harmonicDeRham_succ_iff g α.val).mp α.prop).2
      let γ : SmoothDifferentialForm n M (2 * n - (k + 1)) :=
        globalHodgeStar g (k + 1) (conjForm n M (k + 1) α.val)
      have hdγ : globalExtDeriv n M (2 * n - (k + 1)) γ = 0 := by
        have hconj_dstar : conjForm n M k (globalDStar g k α.val) = 0 := by
          rw [hdstar0, map_zero]
        have h1 : SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
            (globalHodgeStar g (2 * n - (k + 1) + 1)
              (globalExtDeriv n M (2 * n - (k + 1)) γ)) = 0 := by
          dsimp only [globalDStar] at hconj_dstar
          simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, map_neg, neg_eq_zero] at hconj_dstar
          have hconj_cast : ∀ {a b : ℕ} (h : a = b) (ζ : SmoothDifferentialForm n M a),
              conjForm n M b (SmoothDifferentialForm.castDeg h ζ) =
                SmoothDifferentialForm.castDeg h (conjForm n M a ζ) := fun {_ _} _ _ ↦ by
            ext e he w v; rfl
          rw [hconj_cast, ← globalHodgeStar_conj, ← globalExtDeriv_conjForm,
            ← globalHodgeStar_conj] at hconj_dstar
          exact hconj_dstar
        have h2 : globalHodgeStar g (2 * n - (k + 1) + 1)
            (globalExtDeriv n M (2 * n - (k + 1)) γ) = 0 :=
          (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).injective
            (by rw [map_zero]; exact h1)
        have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) g
          (globalExtDeriv n M (2 * n - (k + 1)) γ)
        rw [h2, map_zero] at hinv
        have hsign : ((-1 : ℂ) ^ (2 * n - (k + 1) + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hcast0 : SmoothDifferentialForm.castDeg
            (by omega : 2 * n - (2 * n - (2 * n - (k + 1) + 1)) = 2 * n - (k + 1) + 1)
            (0 : SmoothDifferentialForm n M (2 * n - (2 * n - (2 * n - (k + 1) + 1)))) = 0 :=
          map_zero _
        rw [hcast0] at hinv
        exact smul_eq_zero.mp hinv.symm |>.resolve_left hsign
      let ζ : CInfDifferentialForm n M (2 * n - 1) :=
        CInfDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1)) = 2 * n - 1)
          (cinfWedge n M k (2 * n - (k + 1)) η
            (SmoothDifferentialForm.toCInf (2 * n - (k + 1)) γ))
      have hstokes := manifoldIntegral_cinfExtDeriv_eq_zero hn1 ζ
      have hcast_ext : ∀ {a b : ℕ} (h : a = b) (ξ : CInfDifferentialForm n M a),
          cinfExtDeriv n M b (CInfDifferentialForm.castDeg h ξ) =
            CInfDifferentialForm.castDeg (congrArg (· + 1) h) (cinfExtDeriv n M a ξ) := by
        intro a b h ξ; subst h
        have h1 : CInfDifferentialForm.castDeg rfl ξ = ξ := by
          ext e he w v; change altDomCast rfl (ξ.inChart e he w) v = _; rw [altDomCast_rfl]
        have h2 : CInfDifferentialForm.castDeg rfl (cinfExtDeriv n M a ξ) =
            cinfExtDeriv n M a ξ := by
          ext e he w v
          change altDomCast rfl ((cinfExtDeriv n M a ξ).inChart e he w) v = _
          rw [altDomCast_rfl]
        rw [h1, h2]
      have hdζ :
          CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
              (cinfExtDeriv n M (2 * n - 1) ζ) =
            SmoothDifferentialForm.toCInf (2 * n)
              (SmoothDifferentialForm.castDeg (by omega : (k + 1) + (2 * n - (k + 1)) = 2 * n)
                (globalWedge n M (k + 1) (2 * n - (k + 1)) α.val γ)) := by
        dsimp only [ζ]
        rw [hcast_ext, cinfExtDeriv_wedge, hη_eq, ← toCInf_globalExtDeriv, hdγ, map_zero,
          cinfWedge_zero_right, smul_zero, add_zero]
        apply CInfDifferentialForm.ext
        intro e he w
        ext v
        rfl
      have hinner0 : formL2Inner g (k + 1) α.val α.val = 0 := by
        rw [formL2Inner_of_le hk]
        change manifoldIntegral n M (SmoothDifferentialForm.toCInf (2 * n) _) = 0
        rw [← hdζ]
        exact hstokes
      exact (formL2Inner_self_eq_zero_iff g α.val).mp hinner0
    · exact smoothDifferentialForm_eq_zero_of_gt (by omega) α.val

/-- If `cinfDeRhamToSmoothSingular n M k` is injective, then `harmonicToSmoothSingular g k` is
injective! -/
theorem harmonicToSmoothSingular_injective_of_cinfDeRham_injective {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (hinj : Function.Injective (cinfDeRhamToSmoothSingular n M k)) :
    Function.Injective (harmonicToSmoothSingular g k) := by
  have hfac : harmonicToSmoothSingular g k =
      (cinfDeRhamToSmoothSingular n M k).comp (harmonicToCInfDeRham g k) := by
    dsimp [harmonicToSmoothSingular, harmonicToCInfDeRham]
    rw [← LinearMap.comp_assoc, cinfDeRhamToSmoothSingular_comp_deRhamToCInfDeRham]
  rw [hfac]
  exact hinj.comp (harmonicToCInfDeRham_injective g)

-- === SECTION 1D: Homotopy Invariance (3 Theories), Point/Empty Manifold & Star-Shaped Poincaré ===

/-- Product `ChartedSpace (E₀ × E₁) (M₀ × M₁)` (unwrapping `ModelProd`). -/
@[instance_reducible]
def realProdChartedSpace (E₀ E₁ M₀ M₁ : Type*)
    [TopologicalSpace E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
    [TopologicalSpace E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁] :
    ChartedSpace (E₀ × E₁) (M₀ × M₁) :=
  prodChartedSpace E₀ M₀ E₁ M₁

/-- Product of two real `C^∞` manifolds is a real `C^∞` manifold modelled on `E₀ × E₁`. -/
lemma isManifold_real_prod (E₀ E₁ M₀ M₁ : Type*)
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold (𝓘(ℝ, E₀)) ∞ M₀]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁] :
    letI := realProdChartedSpace E₀ E₁ M₀ M₁
    IsManifold (𝓘(ℝ, E₀ × E₁)) ∞ (M₀ × M₁) := by
  let := realProdChartedSpace E₀ E₁ M₀ M₁
  have : HasGroupoid (M₀ × M₁) (contDiffGroupoid ∞ (𝓘(ℝ, E₀ × E₁))) := by
    refine ⟨fun {e e'} he he' ↦ ?_⟩
    rcases Set.mem_image2.mp he with ⟨e₀, he₀, e₁, he₁, rfl⟩
    rcases Set.mem_image2.mp he' with ⟨e₀', he₀', e₁', he₁', rfl⟩
    have haux : ∀ {a₀ b₀ : OpenPartialHomeomorph M₀ E₀} {a₁ b₁ : OpenPartialHomeomorph M₁ E₁},
        a₀ ∈ atlas E₀ M₀ → b₀ ∈ atlas E₀ M₀ → a₁ ∈ atlas E₁ M₁ → b₁ ∈ atlas E₁ M₁ →
        ContDiffOn ℝ ∞ ((a₀.prod a₁).symm.trans (b₀.prod b₁))
          ((a₀.prod a₁).symm.trans (b₀.prod b₁)).source := by
      intro a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁
      have hcd := (realChartTransition_contDiffOn ha₀ hb₀).prodMap
        (realChartTransition_contDiffOn ha₁ hb₁)
      have hsrc : ((a₀.prod a₁).symm.trans (b₀.prod b₁)).source =
          (a₀.symm.trans b₀).source ×ˢ (a₁.symm.trans b₁).source := by
        ext ⟨x, y⟩
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.prod_source, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_prod, OpenPartialHomeomorph.prod_symm_apply]
        tauto
      rw [hsrc]
      exact hcd.congr fun _ _ ↦ rfl
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
      Set.inter_univ, Function.id_comp, Function.comp_id]
    exact ⟨haux he₀ he₀' he₁ he₁', haux he₀' he₀ he₁' he₁⟩
  exact ⟨⟩

lemma prodChart_refl_mem_atlas {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) :
    letI := realProdChartedSpace ℝ E ℝ M
    (OpenPartialHomeomorph.refl ℝ).prod e ∈ atlas (ℝ × E) (ℝ × M) :=
  Set.mem_image2_of_mem (by simp [chartedSpaceSelf_atlas]) he

/-- Smooth slice map `x ↦ (t, x) : M → ℝ × M` for fixed `t : ℝ`. -/
def RealSmoothMap.prodSlice {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (t : ℝ) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    RealSmoothMap E (ℝ × E) M (ℝ × M) :=
  letI := realProdChartedSpace ℝ E ℝ M
  letI := isManifold_real_prod ℝ E ℝ M
  RealSmoothMap.ofLocalChart (fun x ↦ (t, x)) (continuous_const.prodMk continuous_id) fun x ↦ by
    let e := chartAt E x
    have he : e ∈ atlas E M := chart_mem_atlas E x
    have hx : x ∈ e.source := mem_chart_source E x
    refine ⟨e, he, (OpenPartialHomeomorph.refl ℝ).prod e, prodChart_refl_mem_atlas he,
      hx, ⟨Set.mem_univ t, hx⟩, ?_⟩
    have hev : (((OpenPartialHomeomorph.refl ℝ).prod e) ∘ (fun y ↦ (t, y)) ∘ e.symm) =ᶠ[
        𝓝 (e x)] fun w ↦ (t, w) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with w hw
      change (t, e (e.symm w)) = (t, w)
      rw [e.right_inv hw]
    exact (contDiffAt_const.prodMk contDiffAt_id).congr_of_eventuallyEq hev

lemma realCInfPullbackForm_congr {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f g : RealSmoothMap E₁ E₂ M₁ M₂} (hfg : ∀ x, f.toFun x = g.toFun x) (k : ℕ) :
    realCInfPullbackForm f k = realCInfPullbackForm g k := by
  have hfun : f.toFun = g.toFun := funext hfg
  apply LinearMap.ext; intro α
  apply RealCInfForm.ext; intro e₁ he₁ w
  by_cases hw : w ∈ e₁.target
  · let e₂ := chartAt E₂ (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas E₂ M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    have hg2 : g.toFun (e₁.symm w) ∈ e₂.source := hfun ▸ hf2
    rw [realCInfPullbackForm_inChart_of_mem f α he₁ he₂ hw hf2,
      realCInfPullbackForm_inChart_of_mem g α he₁ he₂ hw hg2, hfun]
  · rw [(realCInfPullbackForm f k α).zero_outside e₁ he₁ w hw,
      (realCInfPullbackForm g k α).zero_outside e₁ he₁ w hw]

lemma realCInfDeRhamPullback_congr {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f g : RealSmoothMap E₁ E₂ M₁ M₂} (hfg : ∀ x, f.toFun x = g.toFun x) (k : ℕ) :
    realCInfDeRhamPullback f k = realCInfDeRhamPullback g k := by
  apply LinearMap.ext; intro x
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact LinearMap.congr_fun (realCInfPullbackForm_congr hfg k) α.val

lemma realSmoothSingularCohomologyPullback_congr {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f g : RealSmoothMap E₁ E₂ M₁ M₂} (hfg : ∀ x, f.toFun x = g.toFun x) (k : ℕ) :
    realSmoothSingularCohomologyPullback f k = realSmoothSingularCohomologyPullback g k := by
  have htop : (TopCat.ofHom ⟨f.toFun, f.continuous⟩ : TopCat.of M₁ ⟶ TopCat.of M₂) =
      TopCat.ofHom ⟨g.toFun, g.continuous⟩ := by
    ext x; exact hfg x
  apply LinearMap.ext; intro x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; funext σ
  change φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.continuous⟩)).app (op ⦋k⦌) σ.val, _⟩ =
    φ.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨g.toFun, g.continuous⟩)).app (op ⦋k⦌) σ.val, _⟩
  exact congrArg φ.val (Subtype.ext
    (congrArg (fun m ↦ (TopCat.toSSet.map m).app (op ⦋k⦌) σ.val) htop))

/-- A `C^∞` homotopy `H : ℝ × M₁ → M₂` between two `RealSmoothMap`s `f₀` and `f₁`. -/
structure RealSmoothHomotopy {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f₀ f₁ : RealSmoothMap E₁ E₂ M₁ M₂) where
  /-- Underlying `C^∞` map `ℝ × M₁ → M₂`. -/
  homotopy :
    letI := realProdChartedSpace ℝ E₁ ℝ M₁
    letI := isManifold_real_prod ℝ E₁ ℝ M₁
    RealSmoothMap (ℝ × E₁) E₂ (ℝ × M₁) M₂
  /-- Value at `t = 0`. -/
  map_zero :
    letI := realProdChartedSpace ℝ E₁ ℝ M₁
    letI := isManifold_real_prod ℝ E₁ ℝ M₁
    ∀ x, homotopy.toFun (0, x) = f₀.toFun x
  /-- Value at `t = 1`. -/
  map_one :
    letI := realProdChartedSpace ℝ E₁ ℝ M₁
    letI := isManifold_real_prod ℝ E₁ ℝ M₁
    ∀ x, homotopy.toFun (1, x) = f₁.toFun x

/-- Contraction `ι_{∂/∂t} : Λ^{k+1}(ℝ × E, ℂ) →L[ℝ] Λ^k(E, ℂ)` with `(1, 0)`. -/
def iotaT (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin k]→L[ℝ] ℂ) ((1 : ℝ), (0 : E))).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ × E) (F := ℂ)
        (n := k)).toContinuousLinearMap)

lemma iotaT_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ξ : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (v : Fin k → E) :
    iotaT E k ξ v = ξ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, v j))) := by
  dsimp only [iotaT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact ContinuousAlternatingMap.curryLeft_apply_apply ξ ((1 : ℝ), (0 : E)) (fun j ↦ (0, v j))

lemma iotaT_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (c : ℂ) (ξ : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    iotaT E k (c • ξ) = c • iotaT E k ξ := by
  ext v
  simp only [iotaT_apply, ContinuousAlternatingMap.smul_apply]

lemma fin_removeNth_succ_cons {α : Type*} {k : ℕ} (a : α) (f : Fin (k + 1) → α)
    (j : Fin (k + 1)) :
    Fin.removeNth j.succ (Fin.cons a f : Fin (k + 2) → α) =
      (Fin.cons a (Fin.removeNth j f) : Fin (k + 1) → α) := by
  funext r
  refine Fin.cases ?_ (fun s ↦ ?_) r
  · simp [Fin.removeNth, Fin.succAbove]
  · simp only [Fin.removeNth, Fin.succ_succAbove_succ, Fin.cons_succ]

lemma realCInfPullbackForm_prodSlice_inChart {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (t : ℝ) {k : ℕ}
    (β : letI := realProdChartedSpace ℝ E ℝ M; letI := isManifold_real_prod ℝ E ℝ M
      RealCInfForm (ℝ × E) (ℝ × M) k)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {w : E} (hw : w ∈ e.target) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    (realCInfPullbackForm (RealSmoothMap.prodSlice (E := E) (M := M) t) k β).inChart e he w =
      (β.inChart ((OpenPartialHomeomorph.refl ℝ).prod e) (prodChart_refl_mem_atlas he)
        (t, w)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E) := by
  let := realProdChartedSpace ℝ E ℝ M
  have := isManifold_real_prod ℝ E ℝ M
  have hmem : (RealSmoothMap.prodSlice (E := E) (M := M) t).toFun (e.symm w) ∈
      ((OpenPartialHomeomorph.refl ℝ).prod e).source :=
    ⟨Set.mem_univ t, e.map_target hw⟩
  rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.prodSlice (E := E) (M := M) t) β he
    (prodChart_refl_mem_atlas he) hw hmem]
  have hpt : ((OpenPartialHomeomorph.refl ℝ).prod e)
      ((RealSmoothMap.prodSlice (E := E) (M := M) t).toFun (e.symm w)) = (t, w) := by
    change (t, e (e.symm w)) = (t, w)
    rw [e.right_inv hw]
  have hev : (((OpenPartialHomeomorph.refl ℝ).prod e) ∘
      (RealSmoothMap.prodSlice (E := E) (M := M) t).toFun ∘ e.symm) =ᶠ[𝓝 w] fun y ↦ (t, y) := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    change (t, e (e.symm y)) = (t, y)
    rw [e.right_inv hy]
  have hfd : fderiv ℝ (((OpenPartialHomeomorph.refl ℝ).prod e) ∘
      (RealSmoothMap.prodSlice (E := E) (M := M) t).toFun ∘ e.symm) w =
      ContinuousLinearMap.inr ℝ ℝ E := by
    rw [hev.fderiv_eq]
    exact ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)).fderiv
  rw [hpt, hfd]

open Classical in
/-- **Cartan Homotopy Integral Operator**
`K : Ω^{k+1}_{C^∞}(ℝ × M) →ₗ[ℂ] Ω^k_{C^∞}(M)` given in charts by
`(K β)_e(w) = ∫ t in [0, 1], ι_{∂/∂t}(β_{(refl × e)}(t, w)) dt`. -/
def cartanHomotopyOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    RealCInfForm (ℝ × E) (ℝ × M) (k + 1) →ₗ[ℂ] RealCInfForm E M k :=
  letI := realProdChartedSpace ℝ E ℝ M
  letI := isManifold_real_prod ℝ E ℝ M
  { toFun := fun β ↦
      { inChart := fun e he w ↦
          if w ∈ e.target then
            ∫ t in Set.Icc (0 : ℝ) 1,
              iotaT E k (β.inChart ((OpenPartialHomeomorph.refl ℝ).prod e)
                (prodChart_refl_mem_atlas he) (t, w))
          else 0
        zero_outside := fun _ _ _ hw ↦ by simp [hw]
        contDiffOn := fun e he ↦ by
          let f : E → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) := fun w t ↦
            iotaT E k (β.inChart ((OpenPartialHomeomorph.refl ℝ).prod e)
              (prodChart_refl_mem_atlas he) (t, w))
          have hswap : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ (p.2, p.1))
              (e.target ×ˢ Set.Icc (0 : ℝ) 1) :=
            contDiffOn_snd.prodMk contDiffOn_fst
          have hmaps : Set.MapsTo (fun p : E × ℝ ↦ (p.2, p.1))
              (e.target ×ˢ Set.Icc (0 : ℝ) 1) ((OpenPartialHomeomorph.refl ℝ).prod e).target :=
            fun p hp ↦ ⟨Set.mem_univ p.2, hp.1⟩
          have hf_cd : ContDiffOn ℝ ∞ f.uncurry (e.target ×ˢ Set.Icc (0 : ℝ) 1) :=
            (iotaT E k).contDiff.comp_contDiffOn
              ((β.contDiffOn ((OpenPartialHomeomorph.refl ℝ).prod e)
                (prodChart_refl_mem_atlas he)).comp hswap hmaps)
          have hparam : ContDiffOn ℝ ∞ (fun w ↦ ∫ t in Set.Icc (0 : ℝ) 1, f w t) e.target :=
            ContDiffOn.parametric_integral e.open_target isCompact_Icc Subset.rfl hf_cd (by simp)
          exact hparam.congr fun w hw ↦ by simp [f, hw]
        pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
          have hw1 : w ∈ e₁.target := hw.1
          have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
          simp only [hw1, hw2, ↓reduceIte]
          let L : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
            ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ (e₁.symm.trans e₂) w)
          have hint : IntegrableOn
              (fun t : ℝ ↦ iotaT E k (β.inChart ((OpenPartialHomeomorph.refl ℝ).prod e₂)
                (prodChart_refl_mem_atlas he₂) (t, (e₁.symm.trans e₂) w)))
              (Set.Icc (0 : ℝ) 1) volume := by
            refine ((iotaT E k).continuous.comp_continuousOn ?_).integrableOn_compact isCompact_Icc
            exact (β.contDiffOn ((OpenPartialHomeomorph.refl ℝ).prod e₂)
              (prodChart_refl_mem_atlas he₂)).continuousOn.comp
                (continuous_id.prodMk continuous_const).continuousOn
                fun t _ ↦ ⟨Set.mem_univ t, hw2⟩
          change L (∫ t in Set.Icc (0 : ℝ) 1, _) = _
          rw [← L.integral_comp_comm hint]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          have htr_prod : (t, w) ∈
              (((OpenPartialHomeomorph.refl ℝ).prod e₁).symm.trans
                ((OpenPartialHomeomorph.refl ℝ).prod e₂)).source :=
            ⟨⟨Set.mem_univ t, hw.1⟩, ⟨Set.mem_univ t, hw.2⟩⟩
          have hcompat := β.pullback_compat ((OpenPartialHomeomorph.refl ℝ).prod e₁)
            (prodChart_refl_mem_atlas he₁) ((OpenPartialHomeomorph.refl ℝ).prod e₂)
            (prodChart_refl_mem_atlas he₂) (t, w) htr_prod
          have hfd_tr :
              fderiv ℝ (((OpenPartialHomeomorph.refl ℝ).prod e₁).symm.trans
                ((OpenPartialHomeomorph.refl ℝ).prod e₂)) (t, w) =
              (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (e₁.symm.trans e₂) w) := by
            have hdφ : HasFDerivAt (e₁.symm.trans e₂) (fderiv ℝ (e₁.symm.trans e₂) w) w :=
              (((realChartTransition_contDiffOn he₁ he₂).contDiffAt
                ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt
                  (by simp)).hasFDerivAt
            exact (HasFDerivAt.prodMap (p := (t, w)) (hasFDerivAt_id t) hdφ).fderiv
          ext v
          have hpt := congrArg (fun ξ ↦ ξ (Fin.cons ((1 : ℝ), (0 : E)) (fun j ↦ (0, v j)))) hcompat
          rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd_tr] at hpt
          rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply, iotaT_apply, iotaT_apply]
          refine Eq.trans ?_ hpt
          congr 1; funext r
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simp
          · simp }
    map_add' := fun α β ↦ RealCInfForm.ext fun e he w ↦ by
      by_cases hw : w ∈ e.target
      · simp only [RealCInfForm.inChart_add, hw, ↓reduceIte]
        have hint : ∀ γ : RealCInfForm (ℝ × E) (ℝ × M) (k + 1), IntegrableOn
            (fun t : ℝ ↦ iotaT E k (γ.inChart ((OpenPartialHomeomorph.refl ℝ).prod e)
              (prodChart_refl_mem_atlas he) (t, w))) (Set.Icc (0 : ℝ) 1) volume := fun γ ↦
          ((iotaT E k).continuous.comp_continuousOn
            ((γ.contDiffOn ((OpenPartialHomeomorph.refl ℝ).prod e)
              (prodChart_refl_mem_atlas he)).continuousOn.comp
                (continuous_id.prodMk continuous_const).continuousOn
                fun t _ ↦ ⟨Set.mem_univ t, hw⟩)).integrableOn_compact isCompact_Icc
        simp_rw [map_add]
        exact MeasureTheory.integral_add (hint α) (hint β)
      · simp only [RealCInfForm.inChart_add, hw, ↓reduceIte, add_zero]
    map_smul' := fun c α ↦ RealCInfForm.ext fun e he w ↦ by
      change (if w ∈ e.target then _ else 0) = c • (if w ∈ e.target then _ else 0)
      by_cases hw : w ∈ e.target
      · simp only [RealCInfForm.inChart_smul, hw, ↓reduceIte]
        simp_rw [iotaT_smul_complex]
        exact MeasureTheory.integral_smul c _
      · simp only [hw, ↓reduceIte, smul_zero] }

lemma cartanHomotopyOp_inChart_of_mem {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {k : ℕ}
    (β : letI := realProdChartedSpace ℝ E ℝ M; letI := isManifold_real_prod ℝ E ℝ M
      RealCInfForm (ℝ × E) (ℝ × M) (k + 1))
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {w : E} (hw : w ∈ e.target) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    (cartanHomotopyOp E M k β).inChart e he w =
      ∫ t in Set.Icc (0 : ℝ) 1,
        iotaT E k (β.inChart ((OpenPartialHomeomorph.refl ℝ).prod e)
          (prodChart_refl_mem_atlas he) (t, w)) := by
  let := realProdChartedSpace ℝ E ℝ M
  have := isManifold_real_prod ℝ E ℝ M
  dsimp only [cartanHomotopyOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hw, ↓reduceIte]

/-- Cartan homotopy formula in degree `0`: `K(dβ) = i₁^* β - i₀^* β`. -/
theorem cartanHomotopyOp_zero {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (β : letI := realProdChartedSpace ℝ E ℝ M; letI := isManifold_real_prod ℝ E ℝ M
      RealCInfForm (ℝ × E) (ℝ × M) 0) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    cartanHomotopyOp E M 0 (realCInfExtDeriv (ℝ × E) (ℝ × M) 0 β) =
      realCInfPullbackForm (RealSmoothMap.prodSlice 1) 0 β -
        realCInfPullbackForm (RealSmoothMap.prodSlice 0) 0 β := by
  let := realProdChartedSpace ℝ E ℝ M
  have := isManifold_real_prod ℝ E ℝ M
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cartanHomotopyOp_inChart_of_mem _ he hw, RealCInfForm.inChart_sub,
      realCInfPullbackForm_prodSlice_inChart 1 β he hw,
      realCInfPullbackForm_prodSlice_inChart 0 β he hw]
    let ep := (OpenPartialHomeomorph.refl ℝ).prod e
    have hep : ep ∈ atlas (ℝ × E) (ℝ × M) := prodChart_refl_mem_atlas he
    let F := β.inChart ep hep
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    let eval0 : (E [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ E ℂ v
    have hint : IntegrableOn (fun t : ℝ ↦ iotaT E 0 ((realCInfExtDeriv (ℝ × E) (ℝ × M) 0 β).inChart
        ep hep (t, w))) (Set.Icc (0 : ℝ) 1) volume := by
      refine ((iotaT E 0).continuous.comp_continuousOn ?_).integrableOn_compact isCompact_Icc
      exact ((realCInfExtDeriv (ℝ × E) (ℝ × M) 0 β).contDiffOn ep hep).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun t _ ↦ ⟨Set.mem_univ t, hw⟩
    change eval0 (∫ t in Set.Icc (0 : ℝ) 1, _) = _
    rw [← eval0.integral_comp_comm hint]
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eval0 (iotaT E 0 ((realCInfExtDeriv (ℝ × E) (ℝ × M) 0 β).inChart ep hep (t, w))) =
          (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) := by
      intro t _
      rw [realCInfExtDeriv_inChart_of_mem β ep hep ⟨Set.mem_univ t, hw⟩]
      dsimp only [eval0, ContinuousAlternatingMap.apply_apply]
      rw [iotaT_apply]
      have hdiff : DifferentiableAt ℝ F (t, w) :=
        ((β.contDiffOn ep hep).contDiffAt
          (ep.open_target.mem_nhds ⟨Set.mem_univ t, hw⟩)).differentiableAt (by simp)
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ F (s, w) (fun j ↦ (0, v j)))
          ((fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j))) t := by
      intro t _
      have hdiff : HasFDerivAt F (fderiv ℝ F (t, w)) (t, w) :=
        (((β.contDiffOn ep hep).contDiffAt
          (ep.open_target.mem_nhds ⟨Set.mem_univ t, hw⟩)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (s, w)) ((1 : ℝ), (0 : E)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
      have hcomp := hdiff.comp_hasDerivAt t hline
      exact (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
        (fun j ↦ (0, v j))).hasFDerivAt.comp_hasDerivAt t hcomp
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)))
        (Set.uIcc (0 : ℝ) 1) := by
      have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) ep.target :=
        ((β.contDiffOn ep hep).fderivWithin ep.open_target.uniqueDiffOn (by simp)).congr
          fun p hp ↦ (fderivWithin_of_isOpen ep.open_target hp).symm
      have hfd_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (t, w)) (Set.uIcc (0 : ℝ) 1) :=
        hfd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t _ ↦ ⟨Set.mem_univ t, hw⟩
      exact ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun j ↦ (0, v j))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin 0]→L[ℝ] ℂ)
          ((1 : ℝ), (0 : E)))).continuous.comp_continuousOn hfd_cont
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    rfl
  · rw [(cartanHomotopyOp E M 0 _).zero_outside e he w hw, RealCInfForm.inChart_sub,
      (realCInfPullbackForm _ 0 β).zero_outside e he w hw,
      (realCInfPullbackForm _ 0 β).zero_outside e he w hw, sub_self]

/-- **Cartan Magic Formula** in positive degrees `k + 1`:
`d(K β) + K(d β) = i₁^* β - i₀^* β`. -/
theorem cartanHomotopyOp_succ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ)
    (β : letI := realProdChartedSpace ℝ E ℝ M; letI := isManifold_real_prod ℝ E ℝ M
      RealCInfForm (ℝ × E) (ℝ × M) (k + 1)) :
    letI := realProdChartedSpace ℝ E ℝ M
    letI := isManifold_real_prod ℝ E ℝ M
    realCInfExtDeriv E M k (cartanHomotopyOp E M k β) +
        cartanHomotopyOp E M (k + 1) (realCInfExtDeriv (ℝ × E) (ℝ × M) (k + 1) β) =
      realCInfPullbackForm (RealSmoothMap.prodSlice 1) (k + 1) β -
        realCInfPullbackForm (RealSmoothMap.prodSlice 0) (k + 1) β := by
  let := realProdChartedSpace ℝ E ℝ M
  have := isManifold_real_prod ℝ E ℝ M
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [RealCInfForm.inChart_add, RealCInfForm.inChart_sub,
      realCInfExtDeriv_inChart_of_mem _ e he hw,
      cartanHomotopyOp_inChart_of_mem _ he hw,
      realCInfPullbackForm_prodSlice_inChart 1 β he hw,
      realCInfPullbackForm_prodSlice_inChart 0 β he hw]
    let ep := (OpenPartialHomeomorph.refl ℝ).prod e
    have hep : ep ∈ atlas (ℝ × E) (ℝ × M) := prodChart_refl_mem_atlas he
    let F := β.inChart ep hep
    let G : E → ℝ → (E [⋀^Fin k]→L[ℝ] ℂ) := fun y t ↦ iotaT E k (F (t, y))
    have hG_cd : ContDiffOn ℝ 1 G.uncurry (e.target ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hswap : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ (p.2, p.1))
          (e.target ×ˢ Set.Icc (0 : ℝ) 1) :=
        contDiffOn_snd.prodMk contDiffOn_fst
      have hcd_inf : ContDiffOn ℝ ∞ G.uncurry (e.target ×ˢ Set.Icc (0 : ℝ) 1) :=
        (iotaT E k).contDiff.comp_contDiffOn
          ((β.contDiffOn ep hep).comp hswap fun p hp ↦ ⟨Set.mem_univ p.2, hp.1⟩)
      exact hcd_inf.of_le (by simp)
    have hK_ev : (cartanHomotopyOp E M k β).inChart e he =ᶠ[𝓝 w]
        fun y ↦ ∫ t in Set.Icc (0 : ℝ) 1, G y t := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      exact cartanHomotopyOp_inChart_of_mem β he hy
    have hK_fderiv : HasFDerivAt (fun y ↦ ∫ t in Set.Icc (0 : ℝ) 1, G y t)
        (∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) w) w :=
      hasFDerivAt_integral_of_contDiffOn (e.open_target.mem_nhds hw) isCompact_Icc
        (by simp) Subset.rfl hG_cd
    have hfd_G : ∀ t : ℝ, fderiv ℝ (fun y ↦ G y t) w =
        (iotaT E k).comp ((fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      intro t
      have hF_diff : HasFDerivAt F (fderiv ℝ F (t, w)) (t, w) :=
        (((β.contDiffOn ep hep).contDiffAt
          (ep.open_target.mem_nhds ⟨Set.mem_univ t, hw⟩)).differentiableAt (by simp)).hasFDerivAt
      have hinr : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) w :=
        (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
      exact ((iotaT E k).hasFDerivAt.comp w (hF_diff.comp w hinr)).fderiv
    have hF_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) ep.target :=
      ((β.contDiffOn ep hep).fderivWithin ep.open_target.uniqueDiffOn (by simp)).congr
        fun p hp ↦ (fderivWithin_of_isOpen ep.open_target hp).symm
    have hfd_G_int : IntegrableOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) w)
        (Set.Icc (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) w) (Set.Icc (0 : ℝ) 1) := by
        have hEq : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ G y t) w) =
            fun t : ℝ ↦ (iotaT E k).comp
              ((fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := funext hfd_G
        rw [hEq]
        let compL : ((ℝ × E) →L[ℝ] ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) →L[ℝ]
            (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) :=
          (ContinuousLinearMap.compL ℝ E ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
            (E [⋀^Fin k]→L[ℝ] ℂ) (iotaT E k)).comp
            ((ContinuousLinearMap.compL ℝ E (ℝ × E)
              ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)).flip (ContinuousLinearMap.inr ℝ ℝ E))
        exact compL.continuous.comp_continuousOn
          (hF_fd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t _ ↦ ⟨Set.mem_univ t, hw⟩)
      exact hcont.integrableOn_compact isCompact_Icc
    ext v
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
    have hdK_eval : extDeriv ((cartanHomotopyOp E M k β).inChart e he) w v =
        ∫ t in Set.Icc (0 : ℝ) 1,
          ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
            (fderiv ℝ F (t, w) ((0 : ℝ), v j))
              (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) := by
      rw [hK_ev.extDeriv_eq, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        hK_fderiv.fderiv]
      have hterm : ∀ j : Fin (k + 1),
          ((-1 : ℤ) ^ j.val) •
            ((∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) w) (v j))
              (Fin.removeNth j v) =
          ∫ t in Set.Icc (0 : ℝ) 1,
            ((-1 : ℤ) ^ j.val) •
              (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) := by
        intro j
        let evalj : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
          ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.removeNth j v)).comp
            (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (v j)))
        change evalj (∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun y ↦ G y t) w) = _
        rw [← evalj.integral_comp_comm hfd_G_int]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        dsimp [evalj]
        rw [hfd_G t]
        exact congrArg (((-1 : ℤ) ^ j.val) • ·) (iotaT_apply _ _)
      simp_rw [hterm]
      have hterm_int : ∀ j : Fin (k + 1), IntegrableOn (fun t : ℝ ↦ ((-1 : ℤ) ^ j.val) •
          (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
          (Set.Icc (0 : ℝ) 1) volume := fun j ↦ by
        let evalj : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
          ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.removeNth j v)).comp
            (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (v j)))
        have hEq : (fun t : ℝ ↦ ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
            fun t : ℝ ↦ evalj (fderiv ℝ (fun y ↦ G y t) w) := by
          funext t; dsimp [evalj]; rw [hfd_G t]
          exact (congrArg (((-1 : ℤ) ^ j.val) • ·) (iotaT_apply _ _)).symm
        rw [hEq]; exact evalj.integrable_comp hfd_G_int
      have hfin_sum : ∀ s : Finset (Fin (k + 1)), IntegrableOn
          (fun t : ℝ ↦ ∑ j ∈ s, ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
          (Set.Icc (0 : ℝ) 1) volume := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert b s' hb ih' =>
          have hEq' : (fun t : ℝ ↦ ∑ j ∈ insert b s', ((-1 : ℤ) ^ j.val) •
              (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
              fun t : ℝ ↦ ((-1 : ℤ) ^ b.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v b))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth b v r))) +
                ∑ j ∈ s', ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                  (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) :=
            funext fun t ↦ Finset.sum_insert hb
          rw [hEq']; exact (hterm_int b).add ih'
      have hsum_int : ∀ s : Finset (Fin (k + 1)),
          ∑ j ∈ s, ∫ t in Set.Icc (0 : ℝ) 1,
            ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
              (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) =
          ∫ t in Set.Icc (0 : ℝ) 1, ∑ j ∈ s,
            ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
              (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih,
            ← MeasureTheory.integral_add (hterm_int a) (hfin_sum s)]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          rw [Finset.sum_insert ha]
      exact hsum_int Finset.univ
    have hKd_eval :
        (∫ t in Set.Icc (0 : ℝ) 1,
          iotaT E (k + 1) ((realCInfExtDeriv (ℝ × E) (ℝ × M) (k + 1) β).inChart ep hep (t, w))) v =
        ∫ t in Set.Icc (0 : ℝ) 1,
          ((fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) -
            ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
              (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) := by
      let evalv : (E [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ E ℂ v
      have hint_d : IntegrableOn (fun t : ℝ ↦ iotaT E (k + 1)
          ((realCInfExtDeriv (ℝ × E) (ℝ × M) (k + 1) β).inChart ep hep (t, w)))
          (Set.Icc (0 : ℝ) 1) volume := by
        refine ((iotaT E (k + 1)).continuous.comp_continuousOn ?_).integrableOn_compact
          isCompact_Icc
        exact ((realCInfExtDeriv (ℝ × E) (ℝ × M) (k + 1) β).contDiffOn ep hep).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun t _ ↦ ⟨Set.mem_univ t, hw⟩
      change evalv (∫ t in Set.Icc (0 : ℝ) 1, _) = _
      rw [← evalv.integral_comp_comm hint_d]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [realCInfExtDeriv_inChart_of_mem β ep hep ⟨Set.mem_univ t, hw⟩]
      dsimp only [evalv, ContinuousAlternatingMap.apply_apply]
      rw [iotaT_apply, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
        Fin.tail_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Fin.cons_succ,
        fin_removeNth_succ_cons, Finset.sum_neg_distrib, sub_eq_add_neg]
      rfl
    have hint1 : IntegrableOn (fun t : ℝ ↦ ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) •
        (fderiv ℝ F (t, w) ((0 : ℝ), v j))
          (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
        (Set.Icc (0 : ℝ) 1) volume := by
      have hterm_int : ∀ j : Fin (k + 1), IntegrableOn (fun t : ℝ ↦ ((-1 : ℤ) ^ j.val) •
          (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
          (Set.Icc (0 : ℝ) 1) volume := fun j ↦ by
        let evalj : (E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
          ((-1 : ℤ) ^ j.val) • ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.removeNth j v)).comp
            (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (v j)))
        have hEq : (fun t : ℝ ↦ ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
            fun t : ℝ ↦ evalj (fderiv ℝ (fun y ↦ G y t) w) := by
          funext t; dsimp [evalj]; rw [hfd_G t]
          exact (congrArg (((-1 : ℤ) ^ j.val) • ·) (iotaT_apply _ _)).symm
        rw [hEq]; exact evalj.integrable_comp hfd_G_int
      have hfin_int : ∀ s : Finset (Fin (k + 1)), IntegrableOn (fun t : ℝ ↦ ∑ j ∈ s,
          ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
          (Set.Icc (0 : ℝ) 1) volume := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hEq : (fun t : ℝ ↦ ∑ j ∈ insert a s, ((-1 : ℤ) ^ j.val) •
              (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
              fun t : ℝ ↦ ((-1 : ℤ) ^ a.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v a))
                (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth a v r))) +
                ∑ j ∈ s, ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
                  (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))) :=
            funext fun t ↦ Finset.sum_insert ha
          rw [hEq]; exact (hterm_int a).add ih
      exact hfin_int Finset.univ
    have hcont0 : ContinuousOn
        (fun t : ℝ ↦ (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)))
        (Set.uIcc (0 : ℝ) 1) := by
      exact ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun j ↦ (0, v j))).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
          ((1 : ℝ), (0 : E)))).continuous.comp_continuousOn
        (hF_fd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t _ ↦ ⟨Set.mem_univ t, hw⟩)
    have hint0 : IntegrableOn
        (fun t : ℝ ↦ (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)))
        (Set.Icc (0 : ℝ) 1) volume :=
      (hcont0.mono (by simp)).integrableOn_compact isCompact_Icc
    have hint_diff : IntegrableOn (fun t : ℝ ↦
        (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) -
          ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r))))
        (Set.Icc (0 : ℝ) 1) volume := hint0.sub hint1
    rw [hdK_eval, hKd_eval, ← MeasureTheory.integral_add hint1 hint_diff]
    have hcancel : ∀ t : ℝ,
        (∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
            (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) +
          ((fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) -
            ∑ j : Fin (k + 1), ((-1 : ℤ) ^ j.val) • (fderiv ℝ F (t, w) ((0 : ℝ), v j))
              (Fin.cons ((1 : ℝ), (0 : E)) (fun r ↦ (0, Fin.removeNth j v r)))) =
        (fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j)) := fun _ ↦ by ring
    simp_rw [hcancel]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ F (s, w) (fun j ↦ (0, v j)))
          ((fderiv ℝ F (t, w) ((1 : ℝ), (0 : E))) (fun j ↦ (0, v j))) t := by
      intro t _
      have hdiff : HasFDerivAt F (fderiv ℝ F (t, w)) (t, w) :=
        (((β.contDiffOn ep hep).contDiffAt
          (ep.open_target.mem_nhds ⟨Set.mem_univ t, hw⟩)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (s, w)) ((1 : ℝ), (0 : E)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
      exact (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ
        (fun j ↦ (0, v j))).hasFDerivAt.comp_hasDerivAt t (hdiff.comp_hasDerivAt t hline)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont0.intervalIntegrable]
    rfl
  · rw [RealCInfForm.inChart_add, RealCInfForm.inChart_sub,
      (realCInfExtDeriv E M k _).zero_outside e he w hw,
      (cartanHomotopyOp E M (k + 1) _).zero_outside e he w hw,
      (realCInfPullbackForm _ (k + 1) β).zero_outside e he w hw,
      (realCInfPullbackForm _ (k + 1) β).zero_outside e he w hw, add_zero, sub_self]

/-- **Smooth Homotopy Invariance of `C^∞` de Rham Cohomology**:
homotopic `RealSmoothMap`s induce identical pullbacks `f₀^* = f₁^*` on
`RealCInfDeRhamCohomology`. -/
theorem realCInfDeRham_homotopy_invariance {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f₀ f₁ : RealSmoothMap E₁ E₂ M₁ M₂} (H : RealSmoothHomotopy f₀ f₁) (k : ℕ) :
    realCInfDeRhamPullback f₀ k = realCInfDeRhamPullback f₁ k := by
  let := realProdChartedSpace ℝ E₁ ℝ M₁
  have := isManifold_real_prod ℝ E₁ ℝ M₁
  have h0 : realCInfPullbackForm (H.homotopy.comp (RealSmoothMap.prodSlice 0)) k =
      realCInfPullbackForm f₀ k := realCInfPullbackForm_congr H.map_zero k
  have h1 : realCInfPullbackForm (H.homotopy.comp (RealSmoothMap.prodSlice 1)) k =
      realCInfPullbackForm f₁ k := realCInfPullbackForm_congr H.map_one k
  apply LinearMap.ext; intro x
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hdα : realCInfExtDeriv E₂ M₂ k α = 0 := hα
  let β := realCInfPullbackForm H.homotopy k α
  have hdβ : realCInfExtDeriv (ℝ × E₁) (ℝ × M₁) k β = 0 := by
    dsimp [β]; rw [realCInfExtDeriv_pullbackForm, hdα, map_zero]
  have hf0 : realCInfPullbackForm f₀ k α =
      realCInfPullbackForm (RealSmoothMap.prodSlice 0) k β := by
    rw [← LinearMap.congr_fun h0 α, realCInfPullbackForm_comp]
  have hf1 : realCInfPullbackForm f₁ k α =
      realCInfPullbackForm (RealSmoothMap.prodSlice 1) k β := by
    rw [← LinearMap.congr_fun h1 α, realCInfPullbackForm_comp]
  symm
  rw [← sub_eq_zero]
  change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = 0
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  cases k with
  | zero =>
    rw [RealCInfExactForms, Submodule.mem_bot]
    apply Subtype.ext
    change realCInfPullbackForm f₁ 0 α - realCInfPullbackForm f₀ 0 α = 0
    rw [hf1, hf0, ← cartanHomotopyOp_zero β, hdβ, map_zero]
  | succ m =>
    refine ⟨cartanHomotopyOp E₁ M₁ m β, ?_⟩
    change realCInfExtDeriv E₁ M₁ m (cartanHomotopyOp E₁ M₁ m β) =
      realCInfPullbackForm f₁ (m + 1) α - realCInfPullbackForm f₀ (m + 1) α
    have hmagic := cartanHomotopyOp_succ m β
    rw [hdβ, map_zero, add_zero] at hmagic
    rw [hf1, hf0, hmagic]

/-- Affine coordinate weight `θ_s(z) = (StdSimplex.map s z).weights 1 ∈ [0, 1]` for any simplex
`s ∈ Δ[1]_m`. -/
def simplexOneWeight {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌) (z : StdSimplex ℝ (Fin (m + 1))) : ℝ :=
  (StdSimplex.map (SSet.stdSimplex.objEquiv s).toOrderHom z).weights 1

lemma simplexOneWeight_continuous {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌) :
    Continuous (simplexOneWeight s) :=
  (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp
    (StdSimplex.continuous_map ℝ (SSet.stdSimplex.objEquiv s).toOrderHom)

lemma simplexOneWeight_map {j m : ℕ} (f : ⦋j⦌ ⟶ ⦋m⦌) (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (z : StdSimplex ℝ (Fin (j + 1))) :
    simplexOneWeight ((Δ[1] : SSet.{u}).map f.op s) z =
      simplexOneWeight s (StdSimplex.map f.toOrderHom z) := by
  dsimp only [simplexOneWeight]
  have hobj : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f.op s) =
      f ≫ SSet.stdSimplex.objEquiv s := by
    rw [← Equiv.eq_symm_apply]; rfl
  rw [hobj]
  change (StdSimplex.map ((SSet.stdSimplex.objEquiv s).toOrderHom ∘ f.toOrderHom) z).weights 1 = _
  rw [StdSimplex.map_comp]

lemma stdSimplex_map_weights_fin {a b : ℕ} (φ : Fin a → Fin b)
    (z : StdSimplex ℝ (Fin a)) (y : Fin b) :
    (StdSimplex.map φ z).weights y = ∑ r ∈ Finset.univ.filter (fun r ↦ φ r = y), z.weights r := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero]

lemma simplexOneWeight_contDiff_embed {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌) :
    ∃ θ : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ θ ∧
      ∀ (x : Fin m → ℝ) (hx : x ∈ stdEuclideanSimplex m),
        θ x = simplexOneWeight s (simplexEmbedToStd m ⟨x, hx⟩) := by
  let φ : Fin (m + 1) →o Fin 2 := (SSet.stdSimplex.objEquiv s).toOrderHom
  let w : Fin (m + 1) → (Fin m → ℝ) → ℝ :=
    Fin.cases (fun x ↦ 1 - ∑ j : Fin m, x j) (fun j x ↦ x j)
  refine ⟨fun x ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ φ r = 1), w r x, ?_, ?_⟩
  · refine ContDiff.sum fun r _ ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · exact contDiff_const.sub (ContDiff.sum fun j _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j)
    · exact contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j
  · intro x hx
    change ∑ r ∈ Finset.univ.filter (fun r ↦ φ r = 1), w r x =
      (StdSimplex.map φ (simplexEmbedToStd m ⟨x, hx⟩)).weights 1
    rw [stdSimplex_map_weights_fin]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) r <;> rfl

lemma simplexOneWeight_objMk₁_zero {m : ℕ} (z : StdSimplex ℝ (Fin (m + 1))) :
    simplexOneWeight (SSet.stdSimplex.objMk₁.{u} (Fin.last (m + 1))) z = 0 := by
  dsimp only [simplexOneWeight]
  rw [stdSimplex_map_weights_fin]
  have hemp : (Finset.univ.filter fun r : Fin (m + 1) ↦
      (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} (Fin.last (m + 1)))).toOrderHom r = 1) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    have hr : (SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objMk₁.{u} (Fin.last (m + 1)))).toOrderHom r = 0 := by
      change SSet.stdSimplex.objMk₁.{u} (Fin.last (m + 1)) r = 0
      rw [SSet.stdSimplex.objMk₁_of_castSucc_lt.{u}]
      exact r.castSucc_lt_last
    rw [hr]; decide
  rw [hemp, Finset.sum_empty]

lemma simplexOneWeight_objMk₁_one {m : ℕ} (z : StdSimplex ℝ (Fin (m + 1))) :
    simplexOneWeight (SSet.stdSimplex.objMk₁.{u} (0 : Fin (m + 2))) z = 1 := by
  dsimp only [simplexOneWeight]
  rw [stdSimplex_map_weights_fin]
  have huniv : (Finset.univ.filter fun r : Fin (m + 1) ↦
      (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} (0 : Fin (m + 2)))).toOrderHom r = 1) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro r _
    change SSet.stdSimplex.objMk₁.{u} (0 : Fin (m + 2)) r = 1
    exact SSet.stdSimplex.objMk₁_of_le_castSucc.{u} 0 r (Fin.zero_le _)
  rw [huniv]
  simp

/-- Explicit `SimplicialObject.Homotopy` on `RealSmoothSingularSet` induced by any
`RealSmoothHomotopy H`. -/
def smoothSimplicialHomotopy {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f₀ f₁ : RealSmoothMap E₁ E₂ M₁ M₂} (H : RealSmoothHomotopy f₀ f₁) :
    SimplicialObject.Homotopy (realSmoothSingularSetMap f₀) (realSmoothSingularSetMap f₁) :=
  letI := realProdChartedSpace ℝ E₁ ℝ M₁
  letI := isManifold_real_prod ℝ E₁ ℝ M₁
  let mkSimp : ∀ {n : ℕ} (i : Fin (n + 1)) (σ : (RealSmoothSingularSet E₁ M₁) _⦋n⦌),
      (TopCat.toSSet.obj (TopCat.of M₂)) _⦋n + 1⦌ := fun {n} i σ ↦
    (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 1⦌)).symm
      ⟨fun z ↦ H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc) z,
            (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
              (StdSimplex.map (SimplexCategory.σ i).toOrderHom z)),
        H.homotopy.continuous.comp
          ((simplexOneWeight_continuous _).prodMk
            ((TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val).continuous.comp
              (StdSimplex.continuous_map ℝ _)))⟩
  have hsmooth : ∀ {n : ℕ} (i : Fin (n + 1)) (σ : (RealSmoothSingularSet E₁ M₁) _⦋n⦌),
      IsRealSmoothSimplex E₂ M₂ (n + 1) (mkSimp i σ) := by
    intro n i σ
    obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ :=
      isRealSmoothSimplex_map (SimplexCategory.σ i) σ.prop
    obtain ⟨θ, hθ_cd, hθ_eq⟩ :=
      simplexOneWeight_contDiff_embed (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)
    let pairSimp : (TopCat.toSSet.obj (TopCat.of (ℝ × M₁))) _⦋n + 1⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of (ℝ × M₁)) (op ⦋n + 1⦌)).symm
        ⟨fun z ↦ (simplexOneWeight (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc) z,
            (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
              (StdSimplex.map (SimplexCategory.σ i).toOrderHom z)),
          (simplexOneWeight_continuous _).prodMk
            ((TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val).continuous.comp
              (StdSimplex.continuous_map ℝ _))⟩
    have hpair_smooth : IsRealSmoothSimplex (ℝ × E₁) (ℝ × M₁) (n + 1) pairSimp := by
      refine ⟨U, fun x ↦ (θ x, g x), hU, hsub, hθ_cd.continuous.continuousOn.prodMk hg_cont,
        fun x hx ↦ ?_, fun ep hep ↦ ?_⟩
      · exact Prod.ext (hθ_eq x hx) (hagree x hx)
      · rcases Set.mem_image2.mp hep with ⟨e₀, he₀, e₁, he₁, rfl⟩
        simp only [chartedSpaceSelf_atlas] at he₀
        subst he₀
        have hdom : U ∩ (fun x ↦ (θ x, g x)) ⁻¹' ((OpenPartialHomeomorph.refl ℝ).prod e₁).source =
            U ∩ g ⁻¹' e₁.source := by ext x; simp
        rw [hdom]
        exact (hθ_cd.contDiffOn.mono Set.inter_subset_left).prodMk (hg_cd e₁ he₁)
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨H.homotopy.toFun, H.homotopy.continuous⟩)).app
        (op ⦋n + 1⦌) pairSimp = mkSimp i σ := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 1⦌)).injective
      ext z; rfl
    rw [← hEq]
    exact isRealSmoothSimplex_pushforward H.homotopy hpair_smooth
  { h := fun i ↦ TypeCat.ofHom fun σ ↦ ⟨mkSimp i σ, hsmooth i σ⟩
    h_zero_comp_δ_zero := fun n ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n⦌)).injective
      ext z
      change H.homotopy.toFun (simplexOneWeight
            (SSet.stdSimplex.objMk₁ (0 : Fin (n + 1)).succ.castSucc)
          (StdSimplex.map (SimplexCategory.δ 0).toOrderHom z),
        (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
          (StdSimplex.map (SimplexCategory.σ 0).toOrderHom
            (StdSimplex.map (SimplexCategory.δ 0).toOrderHom z))) =
        f₁.toFun ((TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val) z)
      rw [← simplexOneWeight_map,
        show (Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op
          (SSet.stdSimplex.objMk₁.{u} (0 : Fin (n + 1)).succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} (0 : Fin (n + 2)) by
          change (Δ[1] : SSet.{u}).δ 0 _ = _
          rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp)]; rfl,
        simplexOneWeight_objMk₁_one, ← StdSimplex.map_comp,
        show (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom ∘
          (SimplexCategory.δ 0).toOrderHom = _root_.id from
          congrArg (fun m : ⦋n⦌ ⟶ ⦋n⦌ ↦ (m.toOrderHom : Fin (n + 1) → Fin (n + 1)))
            (SimplexCategory.δ_comp_σ_self (i := 0)),
        StdSimplex.map_id, H.map_one]
    h_last_comp_δ_last := fun n ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ (Fin.last n).succ.castSucc)
            (StdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ (Fin.last n)).toOrderHom
              (StdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom z))) =
        f₀.toFun ((TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val) z)
      rw [← simplexOneWeight_map,
        show (Δ[1] : SSet.{u}).map (SimplexCategory.δ (Fin.last (n + 1))).op
          (SSet.stdSimplex.objMk₁.{u} (Fin.last n).succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} (Fin.last (n + 1)) by
          change (Δ[1] : SSet.{u}).δ (Fin.last (n + 1)) _ = _
          rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
          rfl,
        simplexOneWeight_objMk₁_zero, ← StdSimplex.map_comp,
        show (SimplexCategory.σ (Fin.last n)).toOrderHom ∘
          (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom = _root_.id from
          congrArg (fun m : ⦋n⦌ ⟶ ⦋n⦌ ↦ (m.toOrderHom : Fin (n + 1) → Fin (n + 1)))
            (SimplexCategory.δ_comp_σ_succ (i := Fin.last n)),
        StdSimplex.map_id, H.map_zero]
    h_succ_comp_δ_castSucc_of_lt := fun {n} i j hij ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 1⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc)
            (StdSimplex.map (SimplexCategory.δ i.castSucc).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j.succ).toOrderHom
              (StdSimplex.map (SimplexCategory.δ i.castSucc).toOrderHom z))) =
        H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.castSucc) z,
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.δ i).toOrderHom
              (StdSimplex.map (SimplexCategory.σ j).toOrderHom z)))
      have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ i.castSucc).op
          (SSet.stdSimplex.objMk₁.{u} j.succ.succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} j.succ.castSucc := by
        change (Δ[1] : SSet.{u}).δ i.castSucc _ = _
        rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by
          rw [Fin.lt_def]
          have h := Fin.le_iff_val_le_val.mp hij
          simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
          omega)]
        rfl
      have h2 : (SimplexCategory.σ j.succ).toOrderHom ∘
          (SimplexCategory.δ i.castSucc).toOrderHom =
          (SimplexCategory.δ i).toOrderHom ∘ (SimplexCategory.σ j).toOrderHom :=
        congrArg (fun m : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ ↦ (m.toOrderHom : Fin (n + 2) → Fin (n + 2)))
          (SimplexCategory.δ_comp_σ_of_le hij)
      rw [← simplexOneWeight_map, h1, ← StdSimplex.map_comp, ← StdSimplex.map_comp, h2]
    h_succ_comp_δ_castSucc_succ := fun {n} j ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 1⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc)
            (StdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j.succ).toOrderHom
              (StdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom z))) =
        H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc)
            (StdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom
              (StdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom z)))
      have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ j.castSucc.succ).op
          (SSet.stdSimplex.objMk₁.{u} j.succ.succ.castSucc) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.δ j.castSucc.succ).op
            (SSet.stdSimplex.objMk₁.{u} j.castSucc.succ.castSucc) := by
        change (Δ[1] : SSet.{u}).δ j.castSucc.succ _ = (Δ[1] : SSet.{u}).δ j.castSucc.succ _
        rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp),
          SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
        rfl
      have h2 : SimplexCategory.δ j.castSucc.succ ≫ SimplexCategory.σ j.succ =
          SimplexCategory.δ j.castSucc.succ ≫ SimplexCategory.σ j.castSucc := by
        rw [SimplexCategory.δ_comp_σ_succ, ← Fin.castSucc_succ, SimplexCategory.δ_comp_σ_self]
      rw [← simplexOneWeight_map, ← simplexOneWeight_map, h1, ← StdSimplex.map_comp,
        ← StdSimplex.map_comp,
        show (SimplexCategory.σ j.succ).toOrderHom ∘
          (SimplexCategory.δ j.castSucc.succ).toOrderHom =
          (SimplexCategory.σ j.castSucc).toOrderHom ∘
          (SimplexCategory.δ j.castSucc.succ).toOrderHom from
          congrArg (fun m : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ ↦ (m.toOrderHom : Fin (n + 2) → Fin (n + 2))) h2]
    h_castSucc_comp_δ_succ_of_lt := fun {n} i j hji ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 1⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc)
            (StdSimplex.map (SimplexCategory.δ i.succ).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom
              (StdSimplex.map (SimplexCategory.δ i.succ).toOrderHom z))) =
        H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.castSucc) z,
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n + 1⦌) σ.val)
            (StdSimplex.map (SimplexCategory.δ i).toOrderHom
              (StdSimplex.map (SimplexCategory.σ j).toOrderHom z)))
      have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ i.succ).op
          (SSet.stdSimplex.objMk₁.{u} j.castSucc.succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} j.succ.castSucc := by
        change (Δ[1] : SSet.{u}).δ i.succ _ = _
        rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by
          rw [Fin.le_iff_val_le_val]
          have h := Fin.lt_def.mp hji
          simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
          omega)]
        rfl
      have h2 : (SimplexCategory.σ j.castSucc).toOrderHom ∘
          (SimplexCategory.δ i.succ).toOrderHom =
          (SimplexCategory.δ i).toOrderHom ∘ (SimplexCategory.σ j).toOrderHom :=
        congrArg (fun m : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ ↦ (m.toOrderHom : Fin (n + 2) → Fin (n + 2)))
          (SimplexCategory.δ_comp_σ_of_gt hji)
      rw [← simplexOneWeight_map, h1, ← StdSimplex.map_comp, ← StdSimplex.map_comp, h2]
    h_comp_σ_castSucc_of_le := fun {n} i j hij ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 2⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.castSucc)
            (StdSimplex.map (SimplexCategory.σ i.castSucc).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j).toOrderHom
              (StdSimplex.map (SimplexCategory.σ i.castSucc).toOrderHom z))) =
        H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc) z,
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ i).toOrderHom
              (StdSimplex.map (SimplexCategory.σ j.succ).toOrderHom z)))
      have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.σ i.castSucc).op
          (SSet.stdSimplex.objMk₁.{u} j.succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} j.succ.succ.castSucc := by
        change (Δ[1] : SSet.{u}).σ i.castSucc _ = _
        rw [SSet.stdSimplex.σ_objMk₁_of_lt _ _ (by simpa)]
        exact congrArg SSet.stdSimplex.objMk₁.{u} (Fin.ext (by simp))
      have h2 : (SimplexCategory.σ j).toOrderHom ∘
          (SimplexCategory.σ i.castSucc).toOrderHom =
          (SimplexCategory.σ i).toOrderHom ∘ (SimplexCategory.σ j.succ).toOrderHom :=
        congrArg (fun m : ⦋n + 2⦌ ⟶ ⦋n⦌ ↦ (m.toOrderHom : Fin (n + 3) → Fin (n + 1)))
          (SimplexCategory.σ_comp_σ hij)
      rw [← simplexOneWeight_map, h1, ← StdSimplex.map_comp, ← StdSimplex.map_comp, h2]
    h_comp_σ_succ_of_lt := fun {n} i j hji ↦ by
      ext σ; apply Subtype.ext
      apply (TopCat.toSSetObjEquiv (TopCat.of M₂) (op ⦋n + 2⦌)).injective
      ext z
      change H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.succ.castSucc)
            (StdSimplex.map (SimplexCategory.σ i.succ).toOrderHom z),
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ j).toOrderHom
              (StdSimplex.map (SimplexCategory.σ i.succ).toOrderHom z))) =
        H.homotopy.toFun
          (simplexOneWeight (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc) z,
          (TopCat.toSSetObjEquiv (TopCat.of M₁) (op ⦋n⦌) σ.val)
            (StdSimplex.map (SimplexCategory.σ i).toOrderHom
              (StdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom z)))
      have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.σ i.succ).op
          (SSet.stdSimplex.objMk₁.{u} j.succ.castSucc) =
          SSet.stdSimplex.objMk₁.{u} j.castSucc.succ.castSucc := by
        change (Δ[1] : SSet.{u}).σ i.succ _ = _
        rw [SSet.stdSimplex.σ_objMk₁_of_le _ _ (by simpa)]; rfl
      have h2 : (SimplexCategory.σ j).toOrderHom ∘ (SimplexCategory.σ i.succ).toOrderHom =
          (SimplexCategory.σ i).toOrderHom ∘ (SimplexCategory.σ j.castSucc).toOrderHom :=
        congrArg (fun m : ⦋n + 2⦌ ⟶ ⦋n⦌ ↦ (m.toOrderHom : Fin (n + 3) → Fin (n + 1)))
          (SimplexCategory.σ_comp_σ hji).symm
      rw [← simplexOneWeight_map, h1, ← StdSimplex.map_comp, ← StdSimplex.map_comp, h2] }

/-- Any `SimplicialObject.Homotopy H : f ≃ g` between simplicial set maps induces a cochain homotopy
on `ℂ`-valued cochains: `f^* φ - g^* φ = 0` in degree `0`, and `= d(K φ)` on cocycles in degree
`m + 1`. -/
theorem sSetCochain_homotopy_of_cocycle {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (k : ℕ) (φ : Y _⦋k⦌ → ℂ)
    (hφ : ∀ τ : Y _⦋k + 1⦌, ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) * φ (Y.δ i τ) = 0) :
    match k with
    | 0 => ∀ σ : X _⦋0⦌, φ (f.app (op ⦋0⦌) σ) = φ (g.app (op ⦋0⦌) σ)
    | m + 1 =>
      ∃ ψ : X _⦋m⦌ → ℂ, ∀ σ : X _⦋m + 1⦌,
        ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) * ψ (X.δ i σ) =
          φ (f.app (op ⦋m + 1⦌) σ) - φ (g.app (op ⦋m + 1⦌) σ) := by
  let R : ModuleCat.{u} ℂ := ModuleCat.of ℂ (ULift.{u} ℂ)
  let downL : ULift.{u} ℂ →ₗ[ℂ] ℂ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ch := H.sSetChainComplexMap R
  let evalF : Y _⦋k⦌ → (R ⟶ R) := fun τ ↦ ModuleCat.ofHom
    { toFun := fun c ↦ ULift.up (c.down * φ τ)
      map_add' := fun a b ↦ by ext; simp [add_mul]
      map_smul' := fun c a ↦ by ext; simp [mul_assoc] }
  let eval : (Y.chainComplex R).X k ⟶ R := Limits.Sigma.desc evalF
  have heval_ι : ∀ τ : Y _⦋k⦌, ∀ c : ULift.{u} ℂ,
      downL ((Y.ιChainComplex τ ≫ eval).hom c) = c.down * φ τ := fun τ c ↦ by
    have hι : Y.ιChainComplex τ ≫ eval = evalF τ := Limits.Sigma.ι_comp_desc evalF τ
    rw [hι]; rfl
  have hd_eval : (Y.chainComplex R).d (k + 1) k ≫ eval = 0 := by
    apply Y.chainComplex_hom_ext; intro τ
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Limits.comp_zero]
    simp_rw [Preadditive.zsmul_comp]
    ext c
    let L : R ⟶ R := ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • (Y.ιChainComplex (Y.δ i τ) ≫ eval)
    have hsum : downL (L.hom c) =
        c.down * ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) * φ (Y.δ i τ) := by
      dsimp only [L]
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, heval_ι, zsmul_eq_mul]
      push_cast; ring
    change downL (L.hom c) = 0
    rw [hsum, hφ τ, mul_zero]
  cases k with
  | zero =>
    intro σ
    have hcomm := congrArg (fun m ↦ downL ((X.ιChainComplex σ ≫ m ≫ eval).hom (ULift.up (1 : ℂ))))
      (ch.comm 0)
    have hdnext0 : dNext 0 ch.hom = 0 := dNext_eq_zero ch.hom 0 (by simp)
    have hprev0 : prevD 0 ch.hom = ch.hom 0 1 ≫ (Y.chainComplex R).d 1 0 :=
      prevD_eq ch.hom (by simp : (ComplexShape.down ℕ).Rel 1 0)
    rw [hdnext0, hprev0, zero_add] at hcomm
    simp only [Preadditive.add_comp, Category.assoc, hd_eval, Limits.comp_zero, zero_add,
      SSet.ι_chainComplexMap_f_assoc, heval_ι, one_mul] at hcomm
    exact hcomm
  | succ m =>
    let ψ : X _⦋m⦌ → ℂ := fun τ ↦
      downL ((X.ιChainComplex τ ≫ ch.hom m (m + 1) ≫ eval).hom (ULift.up (1 : ℂ)))
    refine ⟨ψ, fun σ ↦ ?_⟩
    have hcomm := congrArg (fun m' ↦ downL ((X.ιChainComplex σ ≫ m' ≫ eval).hom (ULift.up (1 : ℂ))))
      (ch.comm (m + 1))
    have hdnext : dNext (m + 1) ch.hom = (X.chainComplex R).d (m + 1) m ≫ ch.hom m (m + 1) :=
      dNext_eq ch.hom (by simp : (ComplexShape.down ℕ).Rel (m + 1) m)
    have hprev : prevD (m + 1) ch.hom =
        ch.hom (m + 1) (m + 2) ≫ (Y.chainComplex R).d (m + 2) (m + 1) :=
      prevD_eq ch.hom (by simp : (ComplexShape.down ℕ).Rel (m + 2) (m + 1))
    rw [hdnext, hprev] at hcomm
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, hd_eval,
      Limits.comp_zero, add_zero, SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_d_assoc,
      Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_add, LinearMap.add_apply,
      map_add, heval_ι, one_mul] at hcomm
    have hsum : downL ((∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val •
        (X.ιChainComplex (X.δ i σ) ≫ ch.hom m (m + 1) ≫ eval)).hom (ULift.up (1 : ℂ))) =
        ∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) * ψ (X.δ i σ) := by
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, zsmul_eq_mul]
      push_cast; rfl
    rw [hsum] at hcomm
    linear_combination -hcomm

/-- **Smooth Homotopy Invariance of Smooth Singular Cohomology**:
homotopic `RealSmoothMap`s induce identical pullbacks `f₀^* = f₁^*` on
`RealSmoothSingularCohomology`. -/
theorem realSmoothSingular_homotopy_invariance {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f₀ f₁ : RealSmoothMap E₁ E₂ M₁ M₂} (H : RealSmoothHomotopy f₀ f₁) (k : ℕ) :
    realSmoothSingularCohomologyPullback f₀ k = realSmoothSingularCohomologyPullback f₁ k := by
  apply LinearMap.ext; intro x
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hcoc : ∀ τ : (RealSmoothSingularSet E₂ M₂) _⦋k + 1⦌,
      ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) * φ ((RealSmoothSingularSet E₂ M₂).δ i τ) = 0 :=
    fun τ ↦ congrFun hφ τ
  have hht := sSetCochain_homotopy_of_cocycle (smoothSimplicialHomotopy H) k φ hcoc
  rw [← sub_eq_zero]
  change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = 0
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  cases k with
  | zero =>
    rw [RealSmoothSingularCoboundaries, Submodule.mem_bot]
    apply Subtype.ext; funext σ
    change φ ((realSmoothSingularSetMap f₀).app (op ⦋0⦌) σ) -
      φ ((realSmoothSingularSetMap f₁).app (op ⦋0⦌) σ) = 0
    rw [hht σ, sub_self]
  | succ m =>
    obtain ⟨ψ, hψ⟩ := hht
    refine ⟨ψ, ?_⟩
    funext σ
    exact hψ σ

/-- **Topological Homotopy Invariance of Rational Singular Cohomology** via Mathlib's
`TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor`. -/
theorem singular_homotopy_invariance_top {X Y : TopCat.{u}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) (k : ℕ) :
    singularCohomologyPullback f₀ k = singularCohomologyPullback f₁ k := by
  have hhom : singularHomologyMap f₀ k = singularHomologyMap f₁ k :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H RatCoeffObj.{u} k
  ext α x
  change α ((singularHomologyMap f₀ k).hom x) = α ((singularHomologyMap f₁ k).hom x)
  rw [hhom]

/-- **Smooth Homotopy Invariance of Rational Singular Cohomology**. -/
theorem singular_homotopy_invariance {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f₀ f₁ : RealSmoothMap E₁ E₂ M₁ M₂} (H : RealSmoothHomotopy f₀ f₁) (k : ℕ) :
    singularCohomologyPullback (TopCat.ofHom ⟨f₀.toFun, f₀.continuous⟩ :
        TopCat.of M₁ ⟶ TopCat.of M₂) k =
      singularCohomologyPullback (TopCat.ofHom ⟨f₁.toFun, f₁.continuous⟩ :
        TopCat.of M₁ ⟶ TopCat.of M₂) k := by
  let := realProdChartedSpace ℝ E₁ ℝ M₁
  have := isManifold_real_prod ℝ E₁ ℝ M₁
  let Htop : TopCat.Homotopy
      (TopCat.ofHom ⟨f₀.toFun, f₀.continuous⟩ : TopCat.of M₁ ⟶ TopCat.of M₂)
      (TopCat.ofHom ⟨f₁.toFun, f₁.continuous⟩ : TopCat.of M₁ ⟶ TopCat.of M₂) :=
    { toFun := fun p ↦ H.homotopy.toFun (p.1.val, p.2)
      continuous_toFun := H.homotopy.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x ↦ H.map_zero x
      map_one_left := fun x ↦ H.map_one x }
  exact singular_homotopy_invariance_top Htop k

/-- Smooth homotopy equivalence between two real `C^∞` manifolds `M₁` and `M₂`. -/
structure RealSmoothHomotopyEquiv (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂] where
  /-- Forward smooth map `M₁ → M₂`. -/
  toFun : RealSmoothMap E₁ E₂ M₁ M₂
  /-- Homotopy inverse `M₂ → M₁`. -/
  invFun : RealSmoothMap E₂ E₁ M₂ M₁
  /-- Smooth homotopy `invFun ∘ toFun ≃ id_{M₁}`. -/
  left_inv : RealSmoothHomotopy (invFun.comp toFun) (RealSmoothMap.id E₁ M₁)
  /-- Smooth homotopy `toFun ∘ invFun ≃ id_{M₂}`. -/
  right_inv : RealSmoothHomotopy (toFun.comp invFun) (RealSmoothMap.id E₂ M₂)

namespace RealSmoothHomotopyEquiv

/-- Induced `ℂ`-linear equivalence on `RealCInfDeRhamCohomology`. -/
def deRhamEquiv {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) (k : ℕ) :
    RealCInfDeRhamCohomology E₂ M₂ k ≃ₗ[ℂ] RealCInfDeRhamCohomology E₁ M₁ k :=
  LinearEquiv.ofLinearMap
    (realCInfDeRhamPullback e.toFun k)
    (realCInfDeRhamPullback e.invFun k)
    (by
      rw [← realCInfDeRhamPullback_comp, realCInfDeRham_homotopy_invariance e.left_inv k,
        realCInfDeRhamPullback_id])
    (by
      rw [← realCInfDeRhamPullback_comp, realCInfDeRham_homotopy_invariance e.right_inv k,
        realCInfDeRhamPullback_id])

/-- Induced `ℂ`-linear equivalence on `RealSmoothSingularCohomology`. -/
def smoothSingularEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) (k : ℕ) :
    RealSmoothSingularCohomology E₂ M₂ k ≃ₗ[ℂ] RealSmoothSingularCohomology E₁ M₁ k :=
  LinearEquiv.ofLinearMap
    (realSmoothSingularCohomologyPullback e.toFun k)
    (realSmoothSingularCohomologyPullback e.invFun k)
    (by
      rw [← realSmoothSingularCohomologyPullback_comp,
        realSmoothSingular_homotopy_invariance e.left_inv k,
        realSmoothSingularCohomologyPullback_id])
    (by
      rw [← realSmoothSingularCohomologyPullback_comp,
        realSmoothSingular_homotopy_invariance e.right_inv k,
        realSmoothSingularCohomologyPullback_id])

/-- Induced `ℚ`-linear equivalence on `RationalSingularCohomology`. -/
def rationalSingularEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) (k : ℕ) :
    RationalSingularCohomology (TopCat.of M₂) k ≃ₗ[ℚ]
      RationalSingularCohomology (TopCat.of M₁) k :=
  let fTop : TopCat.of M₁ ⟶ TopCat.of M₂ := TopCat.ofHom ⟨e.toFun.toFun, e.toFun.continuous⟩
  let gTop : TopCat.of M₂ ⟶ TopCat.of M₁ := TopCat.ofHom ⟨e.invFun.toFun, e.invFun.continuous⟩
  LinearEquiv.ofLinearMap
    (singularCohomologyPullback fTop k)
    (singularCohomologyPullback gTop k)
    (by
      rw [← singularCohomologyPullback_comp]
      change singularCohomologyPullback
          (TopCat.ofHom ⟨(e.invFun.comp e.toFun).toFun, (e.invFun.comp e.toFun).continuous⟩) k =
        LinearMap.id
      rw [singular_homotopy_invariance e.left_inv k]
      exact singularCohomologyPullback_id (TopCat.of M₁) k)
    (by
      rw [← singularCohomologyPullback_comp]
      change singularCohomologyPullback
          (TopCat.ofHom ⟨(e.toFun.comp e.invFun).toFun, (e.toFun.comp e.invFun).continuous⟩) k =
        LinearMap.id
      rw [singular_homotopy_invariance e.right_inv k]
      exact singularCohomologyPullback_id (TopCat.of M₂) k)

/-- Transport of `realCInfDeRhamToSmoothSingular` bijectivity across a smooth homotopy
equivalence. -/
theorem cinfDeRhamToSmoothSingular_bijective_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E₁ M₁ k) ↔
      Function.Bijective (realCInfDeRhamToSmoothSingular E₂ M₂ k) := by
  have hsq : (realCInfDeRhamToSmoothSingular E₁ M₁ k : _ → _) ∘ (e.deRhamEquiv k) =
      (e.smoothSingularEquiv k) ∘ (realCInfDeRhamToSmoothSingular E₂ M₂ k : _ → _) :=
    funext fun x ↦ realCInfDeRhamToSmoothSingular_pullback e.toFun x
  constructor
  · intro h1
    have hcomp : Function.Bijective
        ((e.smoothSingularEquiv k) ∘ (realCInfDeRhamToSmoothSingular E₂ M₂ k : _ → _)) := by
      rw [← hsq]; exact h1.comp (e.deRhamEquiv k).bijective
    exact (Function.Bijective.of_comp_iff' (e.smoothSingularEquiv k).bijective _).mp hcomp
  · intro h2
    have hcomp : Function.Bijective
        ((realCInfDeRhamToSmoothSingular E₁ M₁ k : _ → _) ∘ (e.deRhamEquiv k)) := by
      rw [hsq]; exact (e.smoothSingularEquiv k).bijective.comp h2
    exact (Function.Bijective.of_comp_iff _ (e.deRhamEquiv k).bijective).mp hcomp

/-- Transport of `realSingularToSmoothSingular` bijectivity across a smooth homotopy
equivalence. -/
theorem realSingularToSmoothSingular_bijective_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E₁ M₁ k) ↔
      Function.Bijective (realSingularToSmoothSingular E₂ M₂ k) := by
  let eC := LinearEquiv.baseChange ℚ ℂ _ _ (e.rationalSingularEquiv k)
  have hsq : (realSingularToSmoothSingular E₁ M₁ k : _ → _) ∘ eC =
      (e.smoothSingularEquiv k) ∘ (realSingularToSmoothSingular E₂ M₂ k : _ → _) :=
    funext fun x ↦ realSingularToSmoothSingular_pullback e.toFun x
  constructor
  · intro h1
    have hcomp : Function.Bijective
        ((e.smoothSingularEquiv k) ∘ (realSingularToSmoothSingular E₂ M₂ k : _ → _)) := by
      rw [← hsq]; exact h1.comp eC.bijective
    exact (Function.Bijective.of_comp_iff' (e.smoothSingularEquiv k).bijective _).mp hcomp
  · intro h2
    have hcomp : Function.Bijective
        ((realSingularToSmoothSingular E₁ M₁ k : _ → _) ∘ eC) := by
      rw [hsq]; exact (e.smoothSingularEquiv k).bijective.comp h2
    exact (Function.Bijective.of_comp_iff _ eC.bijective).mp hcomp

/-- Construct a `RealSmoothHomotopyEquiv` from a real `C^∞` diffeomorphism (`g ∘ f = id`,
`f ∘ g = id`). -/
def ofDiffeo {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (g : RealSmoothMap E₂ E₁ M₂ M₁)
    (hl : ∀ x, g.toFun (f.toFun x) = x) (hr : ∀ y, f.toFun (g.toFun y) = y) :
    RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂ where
  toFun := f
  invFun := g
  left_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ E₁ ℝ M₁
        letI := isManifold_real_prod ℝ E₁ ℝ M₁
        RealSmoothMap.ofLocalChart Prod.snd continuous_snd fun p ↦ by
          let e := chartAt E₁ p.2
          refine ⟨(OpenPartialHomeomorph.refl ℝ).prod e,
            prodChart_refl_mem_atlas (chart_mem_atlas E₁ p.2),
            e, chart_mem_atlas E₁ p.2, ⟨Set.mem_univ p.1, mem_chart_source E₁ p.2⟩,
            mem_chart_source E₁ p.2, ?_⟩
          have hev : (e ∘ Prod.snd ∘ ((OpenPartialHomeomorph.refl ℝ).prod e).symm) =ᶠ[
              𝓝 ((OpenPartialHomeomorph.refl ℝ).prod e p)] Prod.snd := by
            filter_upwards [((OpenPartialHomeomorph.refl ℝ).prod e).open_target.mem_nhds
              (((OpenPartialHomeomorph.refl ℝ).prod e).map_source
                ⟨Set.mem_univ p.1, mem_chart_source E₁ p.2⟩)] with q hq
            exact e.right_inv hq.2
          exact contDiffAt_snd.congr_of_eventuallyEq hev
      map_zero := fun x ↦ (hl x).symm
      map_one := fun _ ↦ rfl }
  right_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ E₂ ℝ M₂
        letI := isManifold_real_prod ℝ E₂ ℝ M₂
        RealSmoothMap.ofLocalChart Prod.snd continuous_snd fun p ↦ by
          let e := chartAt E₂ p.2
          refine ⟨(OpenPartialHomeomorph.refl ℝ).prod e,
            prodChart_refl_mem_atlas (chart_mem_atlas E₂ p.2),
            e, chart_mem_atlas E₂ p.2, ⟨Set.mem_univ p.1, mem_chart_source E₂ p.2⟩,
            mem_chart_source E₂ p.2, ?_⟩
          have hev : (e ∘ Prod.snd ∘ ((OpenPartialHomeomorph.refl ℝ).prod e).symm) =ᶠ[
              𝓝 ((OpenPartialHomeomorph.refl ℝ).prod e p)] Prod.snd := by
            filter_upwards [((OpenPartialHomeomorph.refl ℝ).prod e).open_target.mem_nhds
              (((OpenPartialHomeomorph.refl ℝ).prod e).map_source
                ⟨Set.mem_univ p.1, mem_chart_source E₂ p.2⟩)] with q hq
            exact e.right_inv hq.2
          exact contDiffAt_snd.congr_of_eventuallyEq hev
      map_zero := fun y ↦ (hr y).symm
      map_one := fun _ ↦ rfl }

end RealSmoothHomotopyEquiv

lemma complexification_subsingleton {V : Type u} [AddCommGroup V] [Module ℚ V] [Subsingleton V] :
    Subsingleton (Complexification V) := by
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : Complexification V, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c α => rw [Subsingleton.elim α 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hzero x, hzero y]

/-- On any empty manifold `M`, `RealCInfForm E M k` is `Subsingleton`. -/
lemma realCInfForm_subsingleton_of_isEmpty {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [IsEmpty M] (k : ℕ) :
    Subsingleton (RealCInfForm E M k) := by
  refine ⟨fun α β ↦ RealCInfForm.ext fun e he w ↦ ?_⟩
  have hw : w ∉ e.target := fun h ↦ IsEmpty.false (e.symm w)
  rw [α.zero_outside e he w hw, β.zero_outside e he w hw]

/-- On any empty manifold `M`, all three cohomology spaces are `Subsingleton` and both comparison
maps are bijective. -/
theorem realCInfDeRham_subsingleton_of_isEmpty {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [IsEmpty M] (k : ℕ) :
    Subsingleton (RealCInfDeRhamCohomology E M k) := by
  have := realCInfForm_subsingleton_of_isEmpty (E := E) (M := M) k
  infer_instance

theorem realSmoothSingular_subsingleton_of_isEmpty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [IsEmpty M] (k : ℕ) :
    Subsingleton (RealSmoothSingularCohomology E M k) := by
  have hEmpty : IsEmpty ((RealSmoothSingularSet E M) _⦋k⦌) :=
    ⟨fun σ ↦ IsEmpty.false ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val)
      (StdSimplex.single 0))⟩
  infer_instance

theorem rationalSingular_subsingleton_of_isEmpty {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (k : ℕ) : Subsingleton (RationalSingularCohomology (TopCat.of M) k) := by
  have hEmpty : IsEmpty ((TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) :=
    ⟨fun σ ↦ IsEmpty.false ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ)
      (StdSimplex.single 0))⟩
  have hsub : Subsingleton (SingularCohomologyGroup (TopCat.of M) k) := by infer_instance
  exact (singularCohomologyEquivRational (TopCat.of M) k).symm.injective.subsingleton

theorem realCInfDeRhamToSmoothSingular_bijective_of_isEmpty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [IsEmpty M] (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E M k) := by
  have := realCInfDeRham_subsingleton_of_isEmpty (E := E) (M := M) k
  have := realSmoothSingular_subsingleton_of_isEmpty (E := E) (M := M) k
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

theorem realSingularToSmoothSingular_bijective_of_isEmpty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [IsEmpty M] (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E M k) := by
  have := rationalSingular_subsingleton_of_isEmpty (M := M) k
  have := complexification_subsingleton (V := RationalSingularCohomology (TopCat.of M) k)
  have := realSmoothSingular_subsingleton_of_isEmpty (E := E) (M := M) k
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Clean global chart `PUnit.{u+1} ≃ (Fin 0 → ℝ)` for `ChartedSpace (Fin 0 → ℝ) PUnit.{u+1}`. -/
def punitRealChart : OpenPartialHomeomorph PUnit.{u + 1} (Fin 0 → ℝ) where
  toFun _ := 0
  invFun _ := PUnit.unit
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' _ _ := rfl
  right_inv' y _ := Subsingleton.elim _ y
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

instance instChartedSpacePUnitReal : ChartedSpace (Fin 0 → ℝ) PUnit.{u + 1} where
  atlas := {punitRealChart.{u}}
  chartAt _ := punitRealChart.{u}
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Set.mem_singleton _

instance instIsManifoldPUnitReal : IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ PUnit.{u + 1} := by
  have : HasGroupoid PUnit.{u + 1} (contDiffGroupoid ∞ (𝓘(ℝ, Fin 0 → ℝ))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    have h1 : e₁ = punitRealChart.{u} := Set.mem_singleton_iff.mp he₁
    have h2 : e₂ = punitRealChart.{u} := Set.mem_singleton_iff.mp he₂
    subst h1; subst h2
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
      Set.inter_univ, Function.id_comp, Function.comp_id]
    exact ⟨contDiffOn_const, contDiffOn_const⟩
  exact ⟨⟩

/-- Constant `1` 0-form on `PUnit.{u+1}`. -/
def punitOneForm : RealCInfForm (Fin 0 → ℝ) PUnit.{u + 1} 0 where
  inChart _ _ _ := ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℝ) (ι := Fin 0) (1 : ℂ)
  zero_outside _ he w hw := by
    have hEq : _ = punitRealChart.{u} := Set.mem_singleton_iff.mp he
    subst hEq; exact absurd (Set.mem_univ w) hw
  contDiffOn _ _ := contDiffOn_const
  pullback_compat _ _ _ _ _ _ := by ext v; rfl

theorem realCInfDeRhamCohomology_punit_succ (k : ℕ) :
    Subsingleton (RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} (k + 1)) := by
  have h0 : Subsingleton (RealCInfForm (Fin 0 → ℝ) PUnit.{u + 1} (k + 1)) := by
    refine ⟨fun α β ↦ RealCInfForm.ext fun e he w ↦ ?_⟩
    ext v
    have hzero : v 0 = 0 := Subsingleton.elim _ _
    have hα := (α.inChart e he w).map_coord_zero 0 hzero
    have hβ := (β.inChart e he w).map_coord_zero 0 hzero
    exact hα.trans hβ.symm
  infer_instance

/-- `H^0_{dR,C^∞}(pt, ℂ) ≃ₗ[ℂ] ℂ`. -/
def realCInfDeRhamCohomology_punit_zero :
    RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 ≃ₗ[ℂ] ℂ :=
  let eval : RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 →ₗ[ℂ] ℂ :=
    Submodule.liftQ (RealCInfExactForms (Fin 0 → ℝ) PUnit.{u + 1} 0)
      { toFun := fun α ↦ α.val.inChart punitRealChart.{u} (Set.mem_singleton _) 0 ![]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by intro α hα; rw [RealCInfExactForms, Submodule.mem_bot] at hα; subst hα; simp)
  let mk : ℂ →ₗ[ℂ] RealCInfDeRhamCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 :=
    { toFun := fun c ↦ realCInfDeRhamClass (c • punitOneForm.{u}) (by
        have hsub : Subsingleton (RealCInfForm (Fin 0 → ℝ) PUnit.{u + 1} 1) := by
          refine ⟨fun α β ↦ RealCInfForm.ext fun e he w ↦ ?_⟩
          ext v
          have hz : v 0 = 0 := Subsingleton.elim _ _
          exact ((α.inChart e he w).map_coord_zero 0 hz).trans
            ((β.inChart e he w).map_coord_zero 0 hz).symm
        exact Subsingleton.elim _ _)
      map_add' := fun c₁ c₂ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; exact add_smul c₁ c₂ _
      map_smul' := fun c₁ c₂ ↦ by
        change Submodule.Quotient.mk _ = c₁ • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; exact mul_smul c₁ c₂ _ }
  LinearEquiv.ofLinearMap eval mk
    (LinearMap.ext fun c ↦ by
      change (c • punitOneForm.{u}).inChart punitRealChart.{u} (Set.mem_singleton _) 0 ![] = c
      change c * (1 : ℂ) = c; ring)
    (LinearMap.ext fun x ↦ by
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply RealCInfForm.ext; intro e he w
      have hEq : e = punitRealChart.{u} := Set.mem_singleton_iff.mp he
      subst hEq
      have hw0 : w = 0 := Subsingleton.elim w 0
      subst hw0
      ext v
      have hv : v = ![] := Subsingleton.elim _ _
      subst hv
      change α.inChart punitRealChart.{u} (Set.mem_singleton _) 0 ![] * (1 : ℂ) =
        α.inChart punitRealChart.{u} (Set.mem_singleton _) 0 ![]
      ring)

/-- Unique smooth `k`-simplex in `PUnit.{u+1}`. -/
def punitSmoothSimplex (k : ℕ) : (RealSmoothSingularSet (Fin 0 → ℝ) PUnit.{u + 1}) _⦋k⦌ :=
  ⟨(TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1}) (op ⦋k⦌)).symm
      ⟨fun _ ↦ PUnit.unit, continuous_const⟩,
    ⟨Set.univ, fun _ ↦ PUnit.unit, isOpen_univ, Set.subset_univ _, continuousOn_const,
      fun _ _ ↦ rfl, fun _ _ ↦ contDiffOn_const⟩⟩

lemma punitSmoothSimplex_unique (k : ℕ)
    (σ : (RealSmoothSingularSet (Fin 0 → ℝ) PUnit.{u + 1}) _⦋k⦌) :
    σ = punitSmoothSimplex.{u} k := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of PUnit.{u + 1}) (op ⦋k⦌)).injective
  ext z

theorem realSmoothSingularCohomology_punit_succ (k : ℕ) :
    Subsingleton (RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} (k + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨⟨φ, hφ⟩, hxy⟩ := Submodule.Quotient.mk_surjective _ (x - y)
  rw [← hxy, Submodule.Quotient.mk_eq_zero]
  have hcoc : ∑ i : Fin (k + 3), ((-1 : ℂ) ^ i.val) * φ (punitSmoothSimplex.{u} (k + 1)) = 0 := by
    have h0 := congrFun hφ (punitSmoothSimplex.{u} (k + 2))
    dsimp [realSmoothSingularCoboundary] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
    rw [punitSmoothSimplex_unique (k + 1)
      ((RealSmoothSingularSet (Fin 0 → ℝ) PUnit.{u + 1}).δ i (punitSmoothSimplex.{u} (k + 2)))]
  have halt : ∀ n : ℕ, ∑ i : Fin (n + 1), ((-1 : ℂ) ^ i.val) = if Even n then 1 else 0 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      rw [ih]
      by_cases hm : Even m
      · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp only [hm, hodd, ↓reduceIte, Fin.val_last]
        rw [pow_succ, hm.neg_one_pow]; ring
      · have hev : Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp only [hm, hev, ↓reduceIte, Fin.val_last, zero_add]
        exact hev.neg_one_pow
  by_cases hk : Even (k + 1)
  · refine ⟨fun _ ↦ φ (punitSmoothSimplex.{u} (k + 1)), funext fun σ ↦ ?_⟩
    dsimp [realSmoothSingularCoboundary]
    rw [← Finset.sum_mul, halt (k + 1)]
    simp only [hk, ↓reduceIte, one_mul]
    rw [punitSmoothSimplex_unique (k + 1) σ]
  · refine ⟨0, funext fun σ ↦ ?_⟩
    rw [map_zero]
    have hev2 : Even (k + 2) := by
      have : Even k := by simpa [Nat.even_add_one] using hk
      exact this.add even_two
    rw [← Finset.sum_mul, halt (k + 2)] at hcoc
    simp only [hev2, ↓reduceIte, one_mul] at hcoc
    change (0 : ℂ) = φ σ
    rw [punitSmoothSimplex_unique (k + 1) σ, hcoc]

/-- `H^0_{sm}(pt, ℂ) ≃ₗ[ℂ] ℂ`. -/
def realSmoothSingularCohomology_punit_zero :
    RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 ≃ₗ[ℂ] ℂ :=
  let eval : RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 →ₗ[ℂ] ℂ :=
    Submodule.liftQ (RealSmoothSingularCoboundaries (Fin 0 → ℝ) PUnit.{u + 1} 0)
      { toFun := fun φ ↦ φ.val (punitSmoothSimplex.{u} 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by intro φ hφ; rw [RealSmoothSingularCoboundaries, Submodule.mem_bot] at hφ; subst hφ; simp)
  let mk : ℂ →ₗ[ℂ] RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0 :=
    { toFun := fun c ↦ Submodule.Quotient.mk ⟨fun _ ↦ c, by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker]
        funext σ; dsimp [realSmoothSingularCoboundary]
        rw [Fin.sum_univ_two]; norm_num⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap eval mk
    (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun x ↦ by
      obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
      change φ (punitSmoothSimplex.{u} 0) = φ σ
      rw [punitSmoothSimplex_unique 0 σ])

/-- `H^0_{sing}(pt, ℚ) ≃ₗ[ℚ] ℚ` and `Subsingleton (H^{k+1}_{sing}(pt, ℚ))`. -/
def rationalSingularCohomology_punit_zero :
    RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 0 ≃ₗ[ℚ] ℚ :=
  let h : TopCat.of PUnit.{u + 1} ≅ pointTop.{u} :=
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique PUnit.{u + 1} pointTop.{u})
  let e1 : RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 0 ≃ₗ[ℚ]
      RationalSingularCohomology pointTop.{u} 0 :=
    LinearEquiv.ofLinearMap
      (singularCohomologyPullback h.inv 0)
      (singularCohomologyPullback h.hom 0)
      (by rw [← singularCohomologyPullback_comp, h.inv_hom_id, singularCohomologyPullback_id])
      (by rw [← singularCohomologyPullback_comp, h.hom_inv_id, singularCohomologyPullback_id])
  e1.trans pointCohom0LinearEquiv.{u}

theorem rationalSingularCohomology_punit_succ (k : ℕ) :
    Subsingleton (RationalSingularCohomology (TopCat.of PUnit.{u + 1}) (k + 1)) := by
  let h : TopCat.of PUnit.{u + 1} ≅ pointTop.{u} :=
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique PUnit.{u + 1} pointTop.{u})
  let e1 : RationalSingularCohomology (TopCat.of PUnit.{u + 1}) (k + 1) ≃ₗ[ℚ]
      RationalSingularCohomology pointTop.{u} (k + 1) :=
    LinearEquiv.ofLinearMap
      (singularCohomologyPullback h.inv (k + 1))
      (singularCohomologyPullback h.hom (k + 1))
      (by rw [← singularCohomologyPullback_comp, h.inv_hom_id, singularCohomologyPullback_id])
      (by rw [← singularCohomologyPullback_comp, h.hom_inv_id, singularCohomologyPullback_id])
  have hsub : Subsingleton (RationalSingularCohomology pointTop.{u} (k + 1)) :=
    pointCohom_subsingleton_of_ne_zero.{u} (Nat.succ_ne_zero k)
  exact e1.injective.subsingleton

theorem realCInfDeRhamToSmoothSingular_punit_bijective (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} k) := by
  cases k with
  | zero =>
    have hcomp :
        (realSmoothSingularCohomology_punit_zero.{u}).toLinearMap.comp
          ((realCInfDeRhamToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} 0).comp
            (realCInfDeRhamCohomology_punit_zero.{u}).symm.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro c
      change realCInfSimplexIntegral (Fin 0 → ℝ) PUnit.{u + 1} 0 (punitSmoothSimplex.{u} 0)
        (c • punitOneForm.{u}) = c
      rw [realCInfSimplexIntegral_eq_of_ext (punitSmoothSimplex.{u} 0) isOpen_univ
        (Set.subset_univ _) continuousOn_const (fun _ _ ↦ rfl) (fun _ _ ↦ contDiffOn_const)]
      dsimp only [euclideanSimplexIntegral]
      rw [realPullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
        (fun _ _ ↦ contDiffOn_const) (c • punitOneForm.{u}) (Set.mem_singleton _) trivial trivial,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      change c * (1 : ℂ) = c; ring
    have hbij : Function.Bijective
        ((realSmoothSingularCohomology_punit_zero.{u} : _ → _) ∘
          ((realCInfDeRhamToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} 0 : _ → _) ∘
          (realCInfDeRhamCohomology_punit_zero.{u}.symm : _ → _))) := by
      have : ((realSmoothSingularCohomology_punit_zero.{u} : _ → _) ∘
          ((realCInfDeRhamToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} 0 : _ → _) ∘
          (realCInfDeRhamCohomology_punit_zero.{u}.symm : _ → _))) = _root_.id :=
        funext fun c ↦ LinearMap.congr_fun hcomp c
      rw [this]; exact Function.bijective_id
    have hbij' :=
      (Function.Bijective.of_comp_iff' realSmoothSingularCohomology_punit_zero.{u}.bijective _).mp
        hbij
    exact (Function.Bijective.of_comp_iff _
      realCInfDeRhamCohomology_punit_zero.{u}.symm.bijective).mp hbij'
  | succ m =>
    have := realCInfDeRhamCohomology_punit_succ.{u} m
    have := realSmoothSingularCohomology_punit_succ.{u} m
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

theorem realSingularToSmoothSingular_punit_bijective (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} k) := by
  cases k with
  | zero =>
    let ridC : Complexification ℚ ≃ₗ[ℂ] ℂ :=
      { toFun := TensorProduct.rid ℚ ℂ
        invFun := (TensorProduct.rid ℚ ℂ).symm
        left_inv := (TensorProduct.rid ℚ ℂ).left_inv
        right_inv := (TensorProduct.rid ℚ ℂ).right_inv
        map_add' := (TensorProduct.rid ℚ ℂ).map_add'
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply]
          induction x using TensorProduct.inductionOn with
          | tmul a q =>
            have hsm : c • (a ⊗ₜ[ℚ] q) = (c * a) ⊗ₜ[ℚ] q := rfl
            rw [hsm]
            simp only [TensorProduct.rid_tmul]
            change q • (c * a) = c * (q • a)
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }
    let eC : Complexification (RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 0) ≃ₗ[ℂ] ℂ :=
      (LinearEquiv.baseChange ℚ ℂ _ _ rationalSingularCohomology_punit_zero.{u}).trans ridC
    have hsurj :
        Function.Surjective (realSingularToSmoothSingular (Fin 0 → ℝ) PUnit.{u + 1} 0) := by
      intro y
      let φ1 : singularCocycles (TopCat.of PUnit.{u + 1}) 0 :=
        ⟨fun _ ↦ 1, by
          rw [singularCocycles, LinearMap.mem_ker]
          funext σ; dsimp [singularCoboundary]; rw [Fin.sum_univ_two]; norm_num⟩
      let c := realSmoothSingularCohomology_punit_zero.{u} y
      refine ⟨c ⊗ₜ[ℚ] singularCohomologyEquivRational (TopCat.of PUnit.{u + 1}) 0
        (Submodule.Quotient.mk φ1), ?_⟩
      rw [realSingularToSmoothSingular_mk]
      apply realSmoothSingularCohomology_punit_zero.{u}.injective
      rw [map_smul]
      have h1 : realSmoothSingularCohomology_punit_zero.{u}
          (Submodule.Quotient.mk ⟨realRestrictCochainToSmooth (Fin 0 → ℝ) PUnit.{u + 1} 0 φ1.val,
            by
              rw [RealSmoothSingularCocycles, LinearMap.mem_ker,
                realSmoothSingularCoboundary_restrict,
                show singularCoboundary (TopCat.of PUnit.{u + 1}) 0 φ1.val = 0 from φ1.prop]
              funext σ; simp [realRestrictCochainToSmooth]⟩) = 1 := by
        change ((1 : ℚ) : ℂ) = 1
        norm_num
      rw [h1, smul_eq_mul, mul_one]
    have hfin1 : Module.finrank ℂ
        (Complexification (RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 0)) = 1 := by
      rw [eC.finrank_eq, Module.finrank_self]
    have hfin2 :
        Module.finrank ℂ (RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0) = 1 := by
      rw [realSmoothSingularCohomology_punit_zero.{u}.finrank_eq, Module.finrank_self]
    have : Module.Finite ℂ
        (Complexification (RationalSingularCohomology (TopCat.of PUnit.{u + 1}) 0)) :=
      Module.Finite.equiv eC.symm
    have : Module.Finite ℂ (RealSmoothSingularCohomology (Fin 0 → ℝ) PUnit.{u + 1} 0) :=
      Module.Finite.equiv realSmoothSingularCohomology_punit_zero.{u}.symm
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin1.trans hfin2.symm)).mpr
      hsurj, hsurj⟩
  | succ m =>
    have := rationalSingularCohomology_punit_succ.{u} m
    have := complexification_subsingleton
      (V := RationalSingularCohomology (TopCat.of PUnit.{u + 1}) (m + 1))
    have := realSmoothSingularCohomology_punit_succ.{u} m
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- An open set `U ⊆ E` is **star-shaped** around `x₀ ∈ U` if every segment `[x₀, x]` (`x ∈ U`)
stays inside `U`. -/
def IsStarShaped {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x₀ : E) : Prop :=
  x₀ ∈ U ∧ ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ U

/-- Every nonempty convex open set is star-shaped around any of its points. -/
lemma isStarShaped_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (hconv : Convex ℝ (U : Set E)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    IsStarShaped U x₀ := by
  refine ⟨hx₀, fun x hx t ht ↦ ?_⟩
  have hmem := hconv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hEq : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  exact hEq ▸ hmem

/-- **Smooth Contraction of a Star-Shaped Open Set** `U ⊆ E` to a point `PUnit`, using
`Real.smoothTransition` so the homotopy is globally `C^∞` on `ℝ × U`. -/
def starShapedHomotopyEquiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x₀ : E) (hstar : IsStarShaped U x₀) :
    RealSmoothHomotopyEquiv E (Fin 0 → ℝ) U PUnit.{u + 1} where
  toFun := RealSmoothMap.const PUnit.unit
  invFun := RealSmoothMap.const ⟨x₀, hstar.1⟩
  left_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ E ℝ U
        letI := isManifold_real_prod ℝ E ℝ U
        have hmem : ∀ p : ℝ × U, x₀ + Real.smoothTransition p.1 • (p.2.val - x₀) ∈ U := fun p ↦
          hstar.2 p.2.val p.2.prop (Real.smoothTransition p.1)
            ⟨Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1⟩
        let Hraw : RealSmoothMap (ℝ × E) E (ℝ × U) E :=
          RealSmoothMap.ofLocalChart
            (fun p : ℝ × U ↦ x₀ + Real.smoothTransition p.1 • (p.2.val - x₀))
            (continuous_const.add
              ((Real.smoothTransition.continuous.comp continuous_fst).smul
                ((continuous_subtypeVal.comp continuous_snd).sub continuous_const)))
            fun p ↦ by
              let eU := chartAt E p.2
              refine ⟨(OpenPartialHomeomorph.refl ℝ).prod eU,
                prodChart_refl_mem_atlas (chart_mem_atlas E p.2),
                OpenPartialHomeomorph.refl E, by simp [chartedSpaceSelf_atlas],
                ⟨Set.mem_univ p.1, mem_chart_source E p.2⟩, trivial, ?_⟩
              have hev : (OpenPartialHomeomorph.refl E ∘
                  (fun q : ℝ × U ↦ x₀ + Real.smoothTransition q.1 • (q.2.val - x₀)) ∘
                  ((OpenPartialHomeomorph.refl ℝ).prod eU).symm) =ᶠ[
                  𝓝 (((OpenPartialHomeomorph.refl ℝ).prod eU) p)]
                  fun q : ℝ × E ↦ x₀ + Real.smoothTransition q.1 • (q.2 - x₀) := by
                filter_upwards [((OpenPartialHomeomorph.refl ℝ).prod eU).open_target.mem_nhds
                  (((OpenPartialHomeomorph.refl ℝ).prod eU).map_source
                    ⟨Set.mem_univ p.1, mem_chart_source E p.2⟩)] with q hq
                have hval : (eU.symm q.2).val = q.2 := eU.right_inv hq.2
                change x₀ + Real.smoothTransition q.1 • ((eU.symm q.2).val - x₀) = _
                rw [hval]
              have hcd : ContDiffAt ℝ ∞
                  (fun q : ℝ × E ↦ x₀ + Real.smoothTransition q.1 • (q.2 - x₀))
                  (((OpenPartialHomeomorph.refl ℝ).prod eU) p) :=
                contDiffAt_const.add
                  ((Real.smoothTransition.contDiffAt.comp _ contDiffAt_fst).smul
                    (contDiffAt_snd.sub contDiffAt_const))
              exact hcd.congr_of_eventuallyEq hev
        RealSmoothMap.codRestrictOpens Hraw U hmem
      map_zero := fun x ↦ by
        apply Subtype.ext; change x₀ + Real.smoothTransition 0 • (x.val - x₀) = x₀
        rw [Real.smoothTransition.zero, zero_smul, add_zero]
      map_one := fun x ↦ by
        apply Subtype.ext; change x₀ + Real.smoothTransition 1 • (x.val - x₀) = x.val
        rw [Real.smoothTransition.one, one_smul, add_sub_cancel] }
  right_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        letI := isManifold_real_prod ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        RealSmoothMap.const PUnit.unit
      map_zero := fun _ ↦ rfl
      map_one := fun _ ↦ rfl }

/-- **Star-Shaped Poincaré Lemma (Degree 0, `C^∞` de Rham)**: `H^0_{dR,C^∞}(U, ℂ) ≃ₗ[ℂ] ℂ`. -/
def poincareLemma_starShaped_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) :
    RealCInfDeRhamCohomology E U 0 ≃ₗ[ℂ] ℂ :=
  ((starShapedHomotopyEquiv U x₀ hstar).deRhamEquiv 0).symm.trans
    realCInfDeRhamCohomology_punit_zero.{u}

/-- **Star-Shaped Poincaré Lemma (Positive Degrees, `C^∞` de Rham)**: `H^{k+1}_{dR,C^∞}(U) = 0`. -/
theorem poincareLemma_starShaped_succ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) (k : ℕ) :
    Subsingleton (RealCInfDeRhamCohomology E U (k + 1)) := by
  have := realCInfDeRhamCohomology_punit_succ.{u} k
  exact ((starShapedHomotopyEquiv U x₀ hstar).deRhamEquiv (k + 1)).symm.injective.subsingleton

/-- **Star-Shaped Smooth Singular Cohomology** (`H^0 ≃ ℂ`, `H^{k+1} = 0`). -/
def smoothSingular_starShaped_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) :
    RealSmoothSingularCohomology E U 0 ≃ₗ[ℂ] ℂ :=
  ((starShapedHomotopyEquiv U x₀ hstar).smoothSingularEquiv 0).symm.trans
    realSmoothSingularCohomology_punit_zero.{u}

theorem smoothSingular_starShaped_succ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) (k : ℕ) :
    Subsingleton (RealSmoothSingularCohomology E U (k + 1)) := by
  have := realSmoothSingularCohomology_punit_succ.{u} k
  exact ((starShapedHomotopyEquiv U x₀ hstar).smoothSingularEquiv
    (k + 1)).symm.injective.subsingleton

/-- **Star-Shaped Rational Singular Cohomology** (`H^0 ≃ ℚ`, `H^{k+1} = 0`). -/
def singular_starShaped_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) :
    RationalSingularCohomology (TopCat.of U) 0 ≃ₗ[ℚ] ℚ :=
  ((starShapedHomotopyEquiv U x₀ hstar).rationalSingularEquiv 0).symm.trans
    rationalSingularCohomology_punit_zero.{u}

theorem singular_starShaped_succ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) (k : ℕ) :
    Subsingleton (RationalSingularCohomology (TopCat.of U) (k + 1)) := by
  have := rationalSingularCohomology_punit_succ.{u} k
  exact ((starShapedHomotopyEquiv U x₀ hstar).rationalSingularEquiv
    (k + 1)).symm.injective.subsingleton

/-- **Star-Shaped Comparison Theorem (`C^∞` de Rham ≃ Smooth Singular)**. -/
theorem realCInfDeRhamToSmoothSingular_starShaped_bijective {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E U k) :=
  ((starShapedHomotopyEquiv U x₀ hstar).cinfDeRhamToSmoothSingular_bijective_iff k).mpr
    (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k)

/-- **Star-Shaped Comparison Theorem (Rational Singular ≃ Smooth Singular)**. -/
theorem realSingularToSmoothSingular_starShaped_bijective {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {x₀ : E} (hstar : IsStarShaped U x₀) (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E U k) :=
  ((starShapedHomotopyEquiv U x₀ hstar).realSingularToSmoothSingular_bijective_iff k).mpr
    (realSingularToSmoothSingular_punit_bijective.{u} k)

-- === SECTION 2: Affine Barycentric Subdivision (`affSd`, `affT`) and Small Simplices Theorem ===

-- === SECTION 2A: Affine Simplices, Evaluation, and Smooth Composition ===

/-- An affine `k`-simplex inside the standard `m`-simplex `Δ^m`, specified by its `k + 1`
vertices in `StdSimplex ℝ (Fin (m + 1))`. -/
abbrev AffSimplex (m k : ℕ) : Type := Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))

/-- Free `ℤ`-module of formal affine `k`-chains inside `Δ^m`. -/
abbrev AffChain (m k : ℕ) : Type := AffSimplex m k →₀ ℤ

/-- The identity affine `m`-simplex on `Δ^m` (`i ↦ e_i`). -/
def idAffSimplex (m : ℕ) : AffSimplex m m := fun i ↦ StdSimplex.single i

/-- Helper: sum of weights of a `StdSimplex` over a `Fintype` equals `1`. -/
lemma stdSimplex_sum_weights {I : Type*} [Fintype I] (z : StdSimplex ℝ I) :
    ∑ i : I, z.weights i = 1 := by
  have h := z.total
  rwa [Finsupp.sum_fintype z.weights (fun _ r ↦ r) (fun _ ↦ rfl)] at h

/-- Helper: membership in the support of a `Finset.sum` of `Finsupp`s. -/
lemma mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M] {s : Finset ι}
    {f : ι → α →₀ M} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x s, h1⟩
    · obtain ⟨i, hi, hai⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hai⟩

/-- Evaluate an affine `k`-simplex `v` at `z ∈ Δ^k` by convex combination of its vertices. -/
def affEval {m k : ℕ} (v : AffSimplex m k) (z : StdSimplex ℝ (Fin (k + 1))) :
    StdSimplex ℝ (Fin (m + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    ∑ i : Fin (k + 1), z.weights i * (v i).weights j
  nonneg j := by
    change (0 : ℝ) ≤ ∑ i : Fin (k + 1), z.weights i * (v i).weights j
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (z.nonneg i) ((v i).nonneg j)
  total := by
    rw [Finsupp.sum_fintype _ (fun _ r ↦ r) (fun _ ↦ rfl)]
    change ∑ j : Fin (m + 1), ∑ i : Fin (k + 1), z.weights i * (v i).weights j = 1
    rw [Finset.sum_comm]
    have hv : ∀ i : Fin (k + 1), ∑ j : Fin (m + 1), z.weights i * (v i).weights j =
        z.weights i := fun i ↦ by
      rw [← Finset.mul_sum, stdSimplex_sum_weights (v i), mul_one]
    simp_rw [hv]
    exact stdSimplex_sum_weights z

@[simp]
lemma affEval_weights {m k : ℕ} (v : AffSimplex m k) (z : StdSimplex ℝ (Fin (k + 1)))
    (j : Fin (m + 1)) :
    (affEval v z).weights j = ∑ i : Fin (k + 1), z.weights i * (v i).weights j := rfl

lemma affEval_single {m k : ℕ} (v : AffSimplex m k) (i : Fin (k + 1)) :
    affEval v (StdSimplex.single i) = v i := by
  ext j
  rw [affEval_weights]
  simp only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma affEval_map {m k l : ℕ} (v : AffSimplex m k) (φ : Fin (l + 1) → Fin (k + 1))
    (z : StdSimplex ℝ (Fin (l + 1))) :
    affEval v (StdSimplex.map φ z) = affEval (v ∘ φ) z := by
  ext j
  rw [affEval_weights, affEval_weights]
  have h1 : ∑ i : Fin (k + 1), (StdSimplex.map φ z).weights i * (v i).weights j =
      (Finsupp.mapDomain φ z.weights).sum (fun i r ↦ r * (v i).weights j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    rfl
  rw [h1, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rfl

lemma affEval_comp {m k l : ℕ} (v : AffSimplex m k) (w : AffSimplex k l)
    (z : StdSimplex ℝ (Fin (l + 1))) :
    affEval v (affEval w z) = affEval (fun i ↦ affEval v (w i)) z := by
  ext j
  simp only [affEval_weights, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

lemma affEval_id {m : ℕ} (z : StdSimplex ℝ (Fin (m + 1))) :
    affEval (idAffSimplex m) z = z := by
  ext j
  rw [affEval_weights]
  simp only [idAffSimplex, StdSimplex.weights_single, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma continuous_affEval {m k : ℕ} (v : AffSimplex m k) : Continuous (affEval v) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
  refine continuous_pi fun j ↦ ?_
  change Continuous (fun z : StdSimplex ℝ (Fin (k + 1)) ↦
    ∑ i : Fin (k + 1), z.weights i * (v i).weights j)
  have hsum : ∀ s : Finset (Fin (k + 1)),
      Continuous (fun z : StdSimplex ℝ (Fin (k + 1)) ↦
        ∑ i ∈ s, z.weights i * (v i).weights j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      have hEq : (fun z : StdSimplex ℝ (Fin (k + 1)) ↦
          ∑ i ∈ insert a s, z.weights i * (v i).weights j) =
          fun z ↦ z.weights a * (v a).weights j + ∑ i ∈ s, z.weights i * (v i).weights j :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hEq]
      exact ((StdSimplex.continuous_weights_apply ℝ a).mul continuous_const).add ih
  exact hsum Finset.univ

/-- Affine linear extension of `affEval v` to Euclidean coordinates `(Fin k → ℝ) → (Fin m → ℝ)`. -/
def affEuclideanMap {m k : ℕ} (v : AffSimplex m k) (x : Fin k → ℝ) : Fin m → ℝ :=
  fun j ↦ (1 - ∑ i : Fin k, x i) * (v 0).weights j.succ +
    ∑ i : Fin k, x i * (v i.succ).weights j.succ

lemma contDiff_affEuclideanMap {m k : ℕ} (v : AffSimplex m k) :
    ContDiff ℝ ∞ (affEuclideanMap v) := by
  refine contDiff_pi.mpr fun j ↦ ContDiff.add ?_ ?_
  · exact (contDiff_const.sub (ContDiff.sum fun i _ ↦
      contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i)).mul contDiff_const
  · exact ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).mul contDiff_const

lemma affEuclideanMap_mapsTo {m k : ℕ} (v : AffSimplex m k) {x : Fin k → ℝ}
    (hx : x ∈ stdEuclideanSimplex k) :
    affEuclideanMap v x ∈ stdEuclideanSimplex m := by
  have h0 : 0 ≤ 1 - ∑ i : Fin k, x i := sub_nonneg.mpr hx.2
  refine ⟨fun j ↦ add_nonneg (mul_nonneg h0 ((v 0).nonneg j.succ))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i) ((v i.succ).nonneg j.succ)), ?_⟩
  have hsum_v : ∀ r : Fin (k + 1), ∑ j : Fin m, (v r).weights j.succ ≤ 1 := fun r ↦ by
    have ht : (v r).weights 0 + ∑ j : Fin m, (v r).weights j.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact stdSimplex_sum_weights (v r)
    have h0r : (0 : ℝ) ≤ (v r).weights 0 := (v r).nonneg 0
    linarith
  dsimp only [affEuclideanMap]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have h1 : (1 - ∑ i : Fin k, x i) * ∑ j : Fin m, (v 0).weights j.succ ≤
      (1 - ∑ i : Fin k, x i) * 1 :=
    mul_le_mul_of_nonneg_left (hsum_v 0) h0
  have h2 : ∑ i : Fin k, ∑ j : Fin m, x i * (v i.succ).weights j.succ ≤ ∑ i : Fin k, x i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    calc x i * ∑ j : Fin m, (v i.succ).weights j.succ
        ≤ x i * 1 := mul_le_mul_of_nonneg_left (hsum_v i.succ) (hx.1 i)
      _ = x i := mul_one _
  linarith

lemma simplexEmbed_affEuclideanMap {m k : ℕ} (v : AffSimplex m k) {x : Fin k → ℝ}
    (hx : x ∈ stdEuclideanSimplex k) :
    simplexEmbedToStd m ⟨affEuclideanMap v x, affEuclideanMap_mapsTo v hx⟩ =
      affEval v (simplexEmbedToStd k ⟨x, hx⟩) := by
  have hsucc : ∀ j : Fin m,
      (simplexEmbedToStd m ⟨affEuclideanMap v x, affEuclideanMap_mapsTo v hx⟩).weights j.succ =
        (affEval v (simplexEmbedToStd k ⟨x, hx⟩)).weights j.succ := fun j ↦ by
    rw [affEval_weights, Fin.sum_univ_succ]
    simp [simplexEmbedToStd, affEuclideanMap]
  ext r
  refine Fin.cases ?_ hsucc r
  have hL : (simplexEmbedToStd m ⟨affEuclideanMap v x, affEuclideanMap_mapsTo v hx⟩).weights 0 +
      ∑ j : Fin m,
        (simplexEmbedToStd m ⟨affEuclideanMap v x, affEuclideanMap_mapsTo v hx⟩).weights j.succ =
      1 := by
    rw [← Fin.sum_univ_succ]; exact stdSimplex_sum_weights (simplexEmbedToStd m _)
  have hR : (affEval v (simplexEmbedToStd k ⟨x, hx⟩)).weights 0 +
      ∑ j : Fin m, (affEval v (simplexEmbedToStd k ⟨x, hx⟩)).weights j.succ = 1 := by
    rw [← Fin.sum_univ_succ]; exact stdSimplex_sum_weights (affEval v _)
  simp_rw [hsucc] at hL
  linarith

/-- Precompose a singular `m`-simplex `σ : Δ^m → M` with an affine `k`-simplex `v : Δ^k → Δ^m`. -/
def affCompSimplex {M : Type u} [TopologicalSpace M] {m k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌) (v : AffSimplex m k) :
    (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).symm
    ⟨(TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ) ∘ affEval v,
      (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ).continuous.comp (continuous_affEval v)⟩

@[simp]
lemma affCompSimplex_apply {M : Type u} [TopologicalSpace M] {m k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌) (v : AffSimplex m k)
    (z : StdSimplex ℝ (Fin (k + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (affCompSimplex σ v)) z =
      (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ) (affEval v z) := by
  dsimp [affCompSimplex]
  rw [Equiv.apply_symm_apply]; rfl

lemma affCompSimplex_comp {M : Type u} [TopologicalSpace M] {m k l : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌) (v : AffSimplex m k) (w : AffSimplex k l) :
    affCompSimplex (affCompSimplex σ v) w =
      affCompSimplex σ (fun i ↦ affEval v (w i)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋l⦌)).injective
  ext (z : StdSimplex ℝ (Fin (l + 1)))
  change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋l⦌) (affCompSimplex (affCompSimplex σ v) w)) z =
    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋l⦌)
      (affCompSimplex σ (fun i ↦ affEval v (w i)))) z
  rw [affCompSimplex_apply, affCompSimplex_apply, affCompSimplex_apply, affEval_comp]

lemma affCompSimplex_id {M : Type u} [TopologicalSpace M] {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌) :
    affCompSimplex σ (idAffSimplex m) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌)).injective
  ext (z : StdSimplex ℝ (Fin (m + 1)))
  change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) (affCompSimplex σ (idAffSimplex m))) z =
    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌) σ) z
  rw [affCompSimplex_apply, affEval_id]

lemma affCompSimplex_face {M : Type u} [TopologicalSpace M] {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m + 1⦌) (i : Fin (m + 2)) :
    affCompSimplex σ (idAffSimplex (m + 1) ∘ i.succAbove) =
      (TopCat.toSSet.obj (TopCat.of M)).δ i σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋m⦌)).injective
  ext z
  rw [affCompSimplex_apply, ← affEval_map, affEval_id]
  rfl

/-- Precomposing a smooth singular `m`-simplex with any affine `k`-simplex preserves smoothness. -/
theorem isRealSmoothSimplex_affComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌} (hσ : IsRealSmoothSimplex E M m σ)
    (v : AffSimplex m k) :
    IsRealSmoothSimplex E M k (affCompSimplex σ v) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := hσ
  refine ⟨affEuclideanMap v ⁻¹' U, g ∘ affEuclideanMap v,
    hU.preimage (contDiff_affEuclideanMap v).continuous,
    fun x hx ↦ hsub (affEuclideanMap_mapsTo v hx),
    hg_cont.comp (contDiff_affEuclideanMap v).continuous.continuousOn (Set.mapsTo_preimage _ U),
    fun x hx ↦ ?_, fun e he ↦ ?_⟩
  · change g (affEuclideanMap v x) =
      (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (affCompSimplex σ v))
        (simplexEmbedToStd k ⟨x, hx⟩)
    rw [affCompSimplex_apply, ← simplexEmbed_affEuclideanMap v hx]
    exact hagree (affEuclideanMap v x) (affEuclideanMap_mapsTo v hx)
  · exact (hg_cd e he).comp (contDiff_affEuclideanMap v).contDiffOn fun x hx ↦ ⟨hx.1, hx.2⟩

-- === SECTION 2B: Affine Boundary, Cone, Barycentric Subdivision (`affSd`), and Chain Homotopy (`affT`) ===

/-- Simplicial identity for `Fin.succAbove`: if `j < i`, then `i.succAbove ∘ j.succAbove =
j.castSucc.succAbove ∘ (i - 1).succAbove`. -/
lemma succAbove_comp_succAbove {k : ℕ} {i : Fin (k + 3)} {j : Fin (k + 2)}
    (hji : j.val < i.val) :
    i.succAbove ∘ j.succAbove =
      j.castSucc.succAbove ∘ (⟨i.val - 1, by omega⟩ : Fin (k + 2)).succAbove := by
  ext r
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Boundary operator `∂_k : AffChain m (k + 1) →ₗ[ℤ] AffChain m k`. -/
def affBd (m k : ℕ) : AffChain m (k + 1) →ₗ[ℤ] AffChain m k :=
  Finsupp.linearCombination ℤ fun v ↦
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1

lemma affBd_single (m k : ℕ) (v : AffSimplex m (k + 1)) :
    affBd m k (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 := by
  simp [affBd]

/-- Nilpotency `∂ ∘ ∂ = 0` on affine chains. -/
theorem affBd_sq (m k : ℕ) (c : AffChain m (k + 2)) :
    affBd m k (affBd m (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single v n =>
    have hsm : Finsupp.single v n = n • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul]
    suffices h1 : affBd m k (affBd m (k + 1) (Finsupp.single v 1)) = 0 by rw [h1, smul_zero]
    rw [affBd_single, map_sum]
    simp_rw [map_smul, affBd_single, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type']
    let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p ↦ p.2.val < p.1.val
    let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p ↦ p.1.val ≤ p.2.val
    have hpart : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S₁ ∪ S₂ := by
      ext p
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hneg :
        ∑ p ∈ S₁, ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
          Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) (1 : ℤ) =
        -∑ q ∈ S₂, ((-1 : ℤ) ^ q.1.val * (-1 : ℤ) ^ q.2.val) •
          Finsupp.single ((v ∘ q.1.succAbove) ∘ q.2.succAbove) (1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp ↦ (p.2.castSucc, ⟨p.1.val - 1, by
          have h1 := (Finset.mem_filter.mp hp).2; have h2 := p.1.isLt; omega⟩))
        (fun p hp ↦ by
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
            at hp ⊢
          omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Prod.mk.injEq] at h
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hv1 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg Fin.val h.2
          exact Prod.ext (Fin.ext (by omega)) (Fin.castSucc_injective _ h.1))
        (fun q hq ↦ by
          have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
          · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
          · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
        (fun p hp ↦ by
          have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
          have hcomp : (v ∘ p.1.succAbove) ∘ p.2.succAbove =
              (v ∘ p.2.castSucc.succAbove) ∘
                (⟨p.1.val - 1, by have := p.1.isLt; omega⟩ : Fin (k + 2)).succAbove := by
            rw [Function.comp_assoc, succAbove_comp_succAbove hlt, ← Function.comp_assoc]
          rw [hcomp, ← neg_smul]
          congr 1
          have hexp : p.1.val = (p.1.val - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
          simp only [Fin.val_castSucc]; ring)
    rw [hneg, neg_add_cancel]

/-- Augmentation `ε : AffChain m 0 →ₗ[ℤ] ℤ` summing coefficients. -/
def affAug (m : ℕ) : AffChain m 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ ↦ (1 : ℤ)

lemma affAug_single (m : ℕ) (v : AffSimplex m 0) : affAug m (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_affBd (m : ℕ) (c : AffChain m 1) : affAug m (affBd m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single v n =>
    have hsm : Finsupp.single v n = n • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, affBd_single, map_sum, Fin.sum_univ_two]
    simp [affAug_single]

/-- Cone operator `b * - : AffChain m k →ₗ[ℤ] AffChain m (k + 1)` placing `b` as vertex `0`. -/
def affCone (m k : ℕ) (b : StdSimplex ℝ (Fin (m + 1))) :
    AffChain m k →ₗ[ℤ] AffChain m (k + 1) :=
  Finsupp.linearCombination ℤ fun v ↦ Finsupp.single (Fin.cons b v) 1

lemma affCone_single (m k : ℕ) (b : StdSimplex ℝ (Fin (m + 1))) (v : AffSimplex m k) :
    affCone m k b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [affCone]

/-- Boundary of a cone in degree `0`: `∂(b * c) = c - ε(c) • [b]`. -/
lemma affBd_affCone_zero (m : ℕ) (b : StdSimplex ℝ (Fin (m + 1))) (c : AffChain m 0) :
    affBd m 0 (affCone m 0 b c) = c - (affAug m c) • Finsupp.single (fun _ ↦ b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, add_smul]
    abel
  | single v n =>
    have hsm : Finsupp.single v n = n • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, affCone_single, affBd_single, Fin.sum_univ_two,
      affAug_single, smul_eq_mul, mul_one, ← smul_sub]
    congr 1
    have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
      ext r; fin_cases r; rfl
    have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = fun _ ↦ b := by
      ext r; fin_cases r; rfl
    rw [h0, h1]; simp [sub_eq_add_neg]

/-- Boundary of a cone in degree `k + 1`: `∂(b * c) = c - b * (∂ c)`. -/
lemma affBd_affCone_succ (m k : ℕ) (b : StdSimplex ℝ (Fin (m + 1))) (c : AffChain m (k + 1)) :
    affBd m (k + 1) (affCone m (k + 1) b c) = c - affCone m k b (affBd m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]
    abel
  | single v n =>
    have hsm : Finsupp.single v n = n • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [affCone_single, affBd_single, Fin.sum_univ_succ]
    have h0 : Fin.cons b v ∘ (0 : Fin (k + 3)).succAbove = v := by
      ext r; simp
    rw [h0, Fin.val_zero, pow_zero, one_smul, affBd_single, map_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, affCone_single]
    have hj : Fin.cons b v ∘ j.succ.succAbove = Fin.cons b (v ∘ j.succAbove) := by
      funext r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simp [Fin.succAbove]
      · have hss : j.succ.succAbove s.succ = (j.succAbove s).succ := by
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        simp [hss]
    rw [hj, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- Standard barycenter of `Δ^k` with equal weights `1 / (k + 1)`. -/
def baryStd (k : ℕ) : StdSimplex ℝ (Fin (k + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 : ℝ) / ((k : ℝ) + 1)
  nonneg _ := by
    change (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1)
    positivity
  total := by
    rw [Finsupp.sum_fintype _ (fun _ r ↦ r) (fun _ ↦ rfl)]
    change ∑ _i : Fin (k + 1), (1 : ℝ) / ((k : ℝ) + 1) = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]

@[simp]
lemma baryStd_weights (k : ℕ) (i : Fin (k + 1)) :
    (baryStd k).weights i = (1 : ℝ) / ((k : ℝ) + 1) := rfl

/-- Barycenter of an affine `k`-simplex `v` in `Δ^m`. -/
def barycenter {m k : ℕ} (v : AffSimplex m k) : StdSimplex ℝ (Fin (m + 1)) :=
  affEval v (baryStd k)

lemma barycenter_weights {m k : ℕ} (v : AffSimplex m k) (j : Fin (m + 1)) :
    (barycenter v).weights j = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).weights j := by
  rw [barycenter, affEval_weights, Finset.mul_sum]
  rfl

/-- Pushforward of affine simplices along an affine simplex `w : Δ^m → Δ^n`. -/
def affMapSimplex {n m k : ℕ} (w : AffSimplex n m) (v : AffSimplex m k) : AffSimplex n k :=
  fun i ↦ affEval w (v i)

lemma barycenter_affMapSimplex {n m k : ℕ} (w : AffSimplex n m) (v : AffSimplex m k) :
    barycenter (affMapSimplex w v) = affEval w (barycenter v) := by
  rw [barycenter, barycenter, affEval_comp]; rfl

/-- Pushforward of affine chains along `w : AffSimplex n m`. -/
def affMapChain {n m : ℕ} (w : AffSimplex n m) (k : ℕ) :
    AffChain m k →ₗ[ℤ] AffChain n k :=
  Finsupp.linearCombination ℤ fun v ↦ Finsupp.single (affMapSimplex w v) 1

lemma affMapChain_single {n m k : ℕ} (w : AffSimplex n m) (v : AffSimplex m k) :
    affMapChain w k (Finsupp.single v 1) = Finsupp.single (affMapSimplex w v) 1 := by
  simp [affMapChain]

lemma affMapChain_affBd {n m k : ℕ} (w : AffSimplex n m) (c : AffChain m (k + 1)) :
    affMapChain w k (affBd m k c) = affBd n k (affMapChain w (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v a =>
    have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affBd_single, map_sum, affMapChain_single, affBd_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, affMapChain_single]; rfl

lemma affMapChain_affCone {n m k : ℕ} (w : AffSimplex n m) (b : StdSimplex ℝ (Fin (m + 1)))
    (c : AffChain m k) :
    affMapChain w (k + 1) (affCone m k b c) =
      affCone n k (affEval w b) (affMapChain w k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v a =>
    have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [affCone_single, affMapChain_single, affMapChain_single, affCone_single]
    congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Affine barycentric subdivision operator `affSd m k : AffChain m k →ₗ[ℤ] AffChain m k`. -/
def affSd (m : ℕ) (k : ℕ) : AffChain m k →ₗ[ℤ] AffChain m k :=
  match k with
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ fun v ↦
      affCone m k (barycenter v) (affSd m k (affBd m k (Finsupp.single v 1)))

lemma affSd_zero (m : ℕ) (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma affSd_succ_single (m k : ℕ) (v : AffSimplex m (k + 1)) :
    affSd m (k + 1) (Finsupp.single v 1) =
      affCone m k (barycenter v) (affSd m k (affBd m k (Finsupp.single v 1))) := by
  simp [affSd]

/-- `affSd` is a chain map: `∂ ∘ affSd = affSd ∘ ∂`. -/
theorem affBd_affSd (m : ℕ) (k : ℕ) (c : AffChain m (k + 1)) :
    affBd m k (affSd m (k + 1) c) = affSd m k (affBd m k c) := by
  induction k with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [affSd_succ_single, affSd_zero, affBd_affCone_zero, affAug_affBd, zero_smul, sub_zero]
  | succ k ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [affSd_succ_single, affBd_affCone_succ, ih, affBd_sq, map_zero, map_zero, sub_zero]

/-- Naturality of `affSd` under affine maps. -/
theorem affMapChain_affSd {n m : ℕ} (w : AffSimplex n m) (k : ℕ) (c : AffChain m k) :
    affMapChain w k (affSd m k c) = affSd n k (affMapChain w k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [affSd_succ_single, affMapChain_affCone, ih, affMapChain_affBd,
        affMapChain_single, affSd_succ_single, barycenter_affMapSimplex]

/-- Affine chain homotopy `affT m k : AffChain m k →ₗ[ℤ] AffChain m (k + 1)` from `id` to
`affSd`. -/
def affT (m : ℕ) (k : ℕ) : AffChain m k →ₗ[ℤ] AffChain m (k + 1) :=
  match k with
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ fun v ↦
      affCone m (k + 1) (barycenter v)
        (affSd m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          affT m k (affBd m k (Finsupp.single v 1)))

lemma affT_zero (m : ℕ) (c : AffChain m 0) : affT m 0 c = 0 := rfl

lemma affT_succ_single (m k : ℕ) (v : AffSimplex m (k + 1)) :
    affT m (k + 1) (Finsupp.single v 1) =
      affCone m (k + 1) (barycenter v)
        (affSd m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          affT m k (affBd m k (Finsupp.single v 1))) := by
  simp [affT]

/-- Homotopy equation in degree `0`: `∂(affT 0 c) = affSd 0 c - c` (`= 0`). -/
theorem affBd_affT_zero (m : ℕ) (c : AffChain m 0) :
    affBd m 0 (affT m 0 c) = affSd m 0 c - c := by
  rw [affT_zero, map_zero, affSd_zero, sub_self]

/-- Homotopy equation in positive degrees: `∂(affT (k+1) c) + affT k (∂ c) = affSd (k+1) c - c`. -/
theorem affBd_affT_succ (m : ℕ) (k : ℕ) (c : AffChain m (k + 1)) :
    affBd m (k + 1) (affT m (k + 1) c) + affT m k (affBd m k c) = affSd m (k + 1) c - c := by
  induction k with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      calc (affBd m 1 (affT m 1 x) + affBd m 1 (affT m 1 y)) +
              (affT m 0 (affBd m 0 x) + affT m 0 (affBd m 0 y))
          = (affBd m 1 (affT m 1 x) + affT m 0 (affBd m 0 x)) +
              (affBd m 1 (affT m 1 y) + affT m 0 (affBd m 0 y)) := by abel
        _ = (affSd m 1 x - x) + (affSd m 1 y - y) := by rw [hx, hy]
        _ = (affSd m 1 x + affSd m 1 y) - (x + y) := by abel
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affT_succ_single, affBd_affCone_succ, affT_zero, sub_zero, map_sub, affBd_affSd m 0,
        affSd_zero, sub_self, map_zero, sub_zero, add_zero]
  | succ k ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      calc (affBd m (k + 2) (affT m (k + 2) x) + affBd m (k + 2) (affT m (k + 2) y)) +
              (affT m (k + 1) (affBd m (k + 1) x) + affT m (k + 1) (affBd m (k + 1) y))
          = (affBd m (k + 2) (affT m (k + 2) x) + affT m (k + 1) (affBd m (k + 1) x)) +
              (affBd m (k + 2) (affT m (k + 2) y) + affT m (k + 1) (affBd m (k + 1) y)) := by abel
        _ = (affSd m (k + 2) x - x) + (affSd m (k + 2) y - y) := by rw [hx, hy]
        _ = (affSd m (k + 2) x + affSd m (k + 2) y) - (x + y) := by abel
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affT_succ_single, affBd_affCone_succ]
      have hbd_u : affBd m (k + 1) (affSd m (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
          affT m (k + 1) (affBd m (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBd_affSd m (k + 1)]
        have hih := ih (affBd m (k + 1) (Finsupp.single v 1))
        rw [affBd_sq, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hbd_u, map_zero, sub_zero, sub_add_cancel]

/-- Naturality of `affT` under affine maps. -/
theorem affMapChain_affT {n m : ℕ} (w : AffSimplex n m) (k : ℕ) (c : AffChain m k) :
    affMapChain w (k + 1) (affT m k c) = affT n k (affMapChain w k c) := by
  induction k with
  | zero => simp [affT]
  | succ k ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v a =>
      have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul]; congr 1
      rw [affT_succ_single, affMapChain_affCone, affMapChain_single, affT_succ_single,
        barycenter_affMapSimplex]
      congr 1
      rw [map_sub, map_sub, affMapChain_affSd w (k + 1), ih, affMapChain_affBd,
        affMapChain_single]

/-- `r`-fold iterated barycentric subdivision `affSdIter r m k`. -/
def affSdIter (r m k : ℕ) : AffChain m k →ₗ[ℤ] AffChain m k :=
  match r with
  | 0 => LinearMap.id
  | r + 1 => (affSd m k).comp (affSdIter r m k)

/-- `r`-fold iterated subdivision chain homotopy `affTIter r m k`. -/
def affTIter (r m k : ℕ) : AffChain m k →ₗ[ℤ] AffChain m (k + 1) :=
  match r with
  | 0 => 0
  | r + 1 => affTIter r m k + (affT m k).comp (affSdIter r m k)

lemma affSdIter_zero (m k : ℕ) (c : AffChain m k) : affSdIter 0 m k c = c := rfl

lemma affSdIter_succ (r m k : ℕ) (c : AffChain m k) :
    affSdIter (r + 1) m k c = affSd m k (affSdIter r m k c) := rfl

lemma affTIter_zero (m k : ℕ) (c : AffChain m k) : affTIter 0 m k c = 0 := rfl

lemma affTIter_succ (r m k : ℕ) (c : AffChain m k) :
    affTIter (r + 1) m k c = affTIter r m k c + affT m k (affSdIter r m k c) := rfl

lemma affBd_affSdIter (r m k : ℕ) (c : AffChain m (k + 1)) :
    affBd m k (affSdIter r m (k + 1) c) = affSdIter r m k (affBd m k c) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [affSdIter_succ, affSdIter_succ, affBd_affSd, ih]

lemma affMapChain_affSdIter {n m : ℕ} (w : AffSimplex n m) (r k : ℕ) (c : AffChain m k) :
    affMapChain w k (affSdIter r m k c) = affSdIter r n k (affMapChain w k c) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [affSdIter_succ, affSdIter_succ, affMapChain_affSd, ih]

lemma affMapChain_affTIter {n m : ℕ} (w : AffSimplex n m) (r k : ℕ) (c : AffChain m k) :
    affMapChain w (k + 1) (affTIter r m k c) = affTIter r n k (affMapChain w k c) := by
  induction r with
  | zero => simp [affTIter]
  | succ r ih =>
    rw [affTIter_succ, affTIter_succ, map_add, ih, affMapChain_affT, affMapChain_affSdIter]

lemma affBd_affTIter_zero (r m : ℕ) (c : AffChain m 0) :
    affBd m 0 (affTIter r m 0 c) = affSdIter r m 0 c - c := by
  induction r with
  | zero => simp [affTIter, affSdIter]
  | succ r ih =>
    rw [affTIter_succ, map_add, ih, affBd_affT_zero, affSdIter_succ]; abel

lemma affBd_affTIter_succ (r m k : ℕ) (c : AffChain m (k + 1)) :
    affBd m (k + 1) (affTIter r m (k + 1) c) + affTIter r m k (affBd m k c) =
      affSdIter r m (k + 1) c - c := by
  induction r with
  | zero => simp [affTIter, affSdIter]
  | succ r ih =>
    rw [affTIter_succ, affTIter_succ, map_add, ← affBd_affSdIter r m k c]
    have hstep := affBd_affT_succ m k (affSdIter r m (k + 1) c)
    calc (affBd m (k + 1) (affTIter r m (k + 1) c) +
            affBd m (k + 1) (affT m (k + 1) (affSdIter r m (k + 1) c))) +
            (affTIter r m k (affBd m k c) + affT m k (affBd m k (affSdIter r m (k + 1) c)))
        = (affBd m (k + 1) (affTIter r m (k + 1) c) + affTIter r m k (affBd m k c)) +
            (affBd m (k + 1) (affT m (k + 1) (affSdIter r m (k + 1) c)) +
              affT m k (affBd m k (affSdIter r m (k + 1) c))) := by abel
      _ = (affSdIter r m (k + 1) c - c) +
            (affSd m (k + 1) (affSdIter r m (k + 1) c) - affSdIter r m (k + 1) c) := by
          rw [ih, hstep]
      _ = affSdIter (r + 1) m (k + 1) c - c := by rw [affSdIter_succ]; abel

-- === SECTION 2C: `k / (k + 1)` Diameter Contraction, Lebesgue Number, and Hatcher `ρ`–`D` Excision ===

open Classical in
/-- Support over-approximation of 1-step barycentric subdivision of `v : AffSimplex m k`. -/
def affSubsimplices1 {m : ℕ} (k : ℕ) (v : AffSimplex m k) : Finset (AffSimplex m k) :=
  match k with
  | 0 => {v}
  | k + 1 => Finset.univ.biUnion fun i : Fin (k + 2) ↦
      (affSubsimplices1 k (v ∘ i.succAbove)).image (Fin.cons (barycenter v))

open Classical in
/-- Support over-approximation of `r`-step iterated barycentric subdivision of `v`. -/
def affSubsimplices {m k : ℕ} (r : ℕ) (v : AffSimplex m k) : Finset (AffSimplex m k) :=
  match r with
  | 0 => {v}
  | r + 1 => (affSubsimplices r v).biUnion (affSubsimplices1 k)

lemma affSd_support_subset {m : ℕ} (k : ℕ) (v : AffSimplex m k) :
    (affSd m k (Finsupp.single v 1)).support ⊆ affSubsimplices1 k v := by
  classical
  induction k with
  | zero =>
    intro w hw
    rw [affSd_zero, Finsupp.mem_support_iff] at hw
    simp only [affSubsimplices1, Finset.mem_singleton]
    by_contra hne; exact hw (Finsupp.single_eq_of_ne hne)
  | succ k ih =>
    intro w hw
    rw [affSd_succ_single, affBd_single, map_sum, map_sum] at hw
    obtain ⟨i, _, hi⟩ := mem_support_finset_sum hw
    rw [map_smul, map_smul] at hi
    have hi' : w ∈ (affCone m k (barycenter v)
        (affSd m k (Finsupp.single (v ∘ i.succAbove) 1))).support :=
      Finsupp.support_smul hi
    have hcone : (affCone m k (barycenter v)
        (affSd m k (Finsupp.single (v ∘ i.succAbove) 1))).support ⊆
        (affSd m k (Finsupp.single (v ∘ i.succAbove) 1)).support.image
          (Fin.cons (barycenter v)) := by
      intro u hu
      have hsum_eq : affCone m k (barycenter v) (affSd m k (Finsupp.single (v ∘ i.succAbove) 1)) =
          ∑ x ∈ (affSd m k (Finsupp.single (v ∘ i.succAbove) 1)).support,
            (affSd m k (Finsupp.single (v ∘ i.succAbove) 1) x) •
              Finsupp.single (Fin.cons (barycenter v) x) 1 := by
        simp [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hsum_eq] at hu
      obtain ⟨x, hx, hxu⟩ := mem_support_finset_sum hu
      have hxu' := Finsupp.support_smul hxu
      rw [Finsupp.mem_support_iff] at hxu'
      have hu_eq : u = Fin.cons (barycenter v) x := by
        by_contra hne; exact hxu' (Finsupp.single_eq_of_ne hne)
      exact Finset.mem_image.mpr ⟨x, hx, hu_eq.symm⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hcone hi')
    simp only [affSubsimplices1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨i, u, ih (v ∘ i.succAbove) hu, rfl⟩

lemma affSdIter_support_subset {m k : ℕ} (r : ℕ) (v : AffSimplex m k) :
    (affSdIter r m k (Finsupp.single v 1)).support ⊆ affSubsimplices r v := by
  classical
  induction r with
  | zero =>
    intro w hw
    rw [affSdIter_zero, Finsupp.mem_support_iff] at hw
    simp only [affSubsimplices, Finset.mem_singleton]
    by_contra hne; exact hw (Finsupp.single_eq_of_ne hne)
  | succ r ih =>
    intro w hw
    rw [affSdIter_succ] at hw
    have hexp : affSd m k (affSdIter r m k (Finsupp.single v 1)) =
        ∑ u ∈ (affSdIter r m k (Finsupp.single v 1)).support,
          (affSdIter r m k (Finsupp.single v 1) u) • affSd m k (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single (affSdIter r m k (Finsupp.single v 1))]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show Finsupp.single u (affSdIter r m k (Finsupp.single v 1) u) =
        (affSdIter r m k (Finsupp.single v 1) u) • Finsupp.single u 1 by simp, map_smul]
    rw [hexp] at hw
    obtain ⟨u, hu, hwu⟩ := mem_support_finset_sum hw
    have hwu' := Finsupp.support_smul hwu
    simp only [affSubsimplices, Finset.mem_biUnion]
    exact ⟨u, ih hu, affSd_support_subset k u hwu'⟩

/-- Every vertex of every subsimplex in `affSubsimplices1 k v` is a convex combination of `v`. -/
lemma affSubsimplices1_mem_range {m : ℕ} (k : ℕ) (v : AffSimplex m k)
    {w : AffSimplex m k} (hw : w ∈ affSubsimplices1 k v)
    (a : Fin (k + 1)) : ∃ z : StdSimplex ℝ (Fin (k + 1)), w a = affEval v z := by
  classical
  induction k with
  | zero =>
    rw [affSubsimplices1, Finset.mem_singleton] at hw; subst hw
    exact ⟨StdSimplex.single a, (affEval_single w a).symm⟩
  | succ k ih =>
    simp only [affSubsimplices1, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hw
    obtain ⟨i, u, hu, rfl⟩ := hw
    refine Fin.cases ⟨baryStd (k + 1), rfl⟩ (fun r ↦ ?_) a
    obtain ⟨z, hz⟩ := ih (v ∘ i.succAbove) hu r
    exact ⟨StdSimplex.map i.succAbove z, by rw [Fin.cons_succ, hz, affEval_map]⟩

/-- Every simplex in `(affT m k (single v 1)).support` has vertices in the convex hull of `v`. -/
lemma affT_support_mem_range {m : ℕ} (k : ℕ) (v : AffSimplex m k)
    {w : AffSimplex m (k + 1)} (hw : w ∈ (affT m k (Finsupp.single v 1)).support)
    (a : Fin (k + 2)) : ∃ z : StdSimplex ℝ (Fin (k + 1)), w a = affEval v z := by
  classical
  induction k with
  | zero => simp [affT] at hw
  | succ k ih =>
    rw [affT_succ_single] at hw
    have hcone : ∀ (c : AffChain m (k + 1)),
        w ∈ (affCone m (k + 1) (barycenter v) c).support →
        ∃ u ∈ c.support, w = Fin.cons (barycenter v) u := by
      intro c hc
      have hsum_eq : affCone m (k + 1) (barycenter v) c =
          ∑ x ∈ c.support, (c x) • Finsupp.single (Fin.cons (barycenter v) x) 1 := by
        simp [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hsum_eq] at hc
      obtain ⟨x, hx, hxw⟩ := mem_support_finset_sum hc
      have hxw' := Finsupp.support_smul hxw
      rw [Finsupp.mem_support_iff] at hxw'
      refine ⟨x, hx, ?_⟩
      by_contra hne; exact hxw' (Finsupp.single_eq_of_ne hne)
    obtain ⟨u, hu, rfl⟩ := hcone _ hw
    refine Fin.cases ⟨baryStd (k + 1), rfl⟩ (fun r ↦ ?_) a
    rw [Fin.cons_succ]
    have hu_split : u ∈ (affSd m (k + 1) (Finsupp.single v 1)).support ∨
        u ∈ (Finsupp.single v (1 : ℤ)).support ∨
        u ∈ (affT m k (affBd m k (Finsupp.single v 1))).support := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hu) with h12 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hu_split with h1 | h2 | h3
    · exact affSubsimplices1_mem_range (k + 1) v (affSd_support_subset (k + 1) v h1) r
    · rw [Finsupp.mem_support_iff] at h2
      have huv : u = v := by by_contra hne; exact h2 (Finsupp.single_eq_of_ne hne)
      subst huv; exact ⟨StdSimplex.single r, (affEval_single u r).symm⟩
    · rw [affBd_single, map_sum] at h3
      obtain ⟨i, _, hi⟩ := mem_support_finset_sum h3
      rw [map_smul] at hi
      have hi' := Finsupp.support_smul hi
      obtain ⟨z, hz⟩ := ih (v ∘ i.succAbove) hi' r
      exact ⟨StdSimplex.map i.succAbove z, by rw [hz, affEval_map]⟩

open Classical in
/-- Naturality of `affSubsimplices1` under affine pushforward. -/
lemma affSubsimplices1_affMapSimplex {n m : ℕ} (w : AffSimplex n m) (k : ℕ)
    (v : AffSimplex m k) :
    affSubsimplices1 k (affMapSimplex w v) =
      (affSubsimplices1 k v).image (affMapSimplex w) := by
  induction k with
  | zero => simp [affSubsimplices1]
  | succ k ih =>
    ext u
    simp only [affSubsimplices1, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      have hface : affMapSimplex w v ∘ i.succAbove = affMapSimplex w (v ∘ i.succAbove) := rfl
      rw [hface, ih (v ∘ i.succAbove), Finset.mem_image] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      refine ⟨Fin.cons (barycenter v) s, ⟨i, s, hs, rfl⟩, ?_⟩
      funext r; refine Fin.cases ?_ (fun _ ↦ rfl) r
      exact (barycenter_affMapSimplex w v).symm
    · rintro ⟨_, ⟨i, s, hs, rfl⟩, rfl⟩
      refine ⟨i, affMapSimplex w s, ?_, ?_⟩
      · have hface : affMapSimplex w v ∘ i.succAbove = affMapSimplex w (v ∘ i.succAbove) := rfl
        rw [hface, ih (v ∘ i.succAbove)]
        exact Finset.mem_image_of_mem _ hs
      · funext r; refine Fin.cases ?_ (fun _ ↦ rfl) r
        exact barycenter_affMapSimplex w v

open Classical in
lemma affSubsimplices_affMapSimplex {n m k : ℕ} (w : AffSimplex n m) (r : ℕ)
    (v : AffSimplex m k) :
    affSubsimplices r (affMapSimplex w v) = (affSubsimplices r v).image (affMapSimplex w) := by
  induction r with
  | zero => simp [affSubsimplices]
  | succ r ih =>
    ext u
    simp only [affSubsimplices, ih, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hu⟩
      rw [affSubsimplices1_affMapSimplex, Finset.mem_image] at hu
      obtain ⟨t, ht, rfl⟩ := hu
      exact ⟨t, ⟨s, hs, ht⟩, rfl⟩
    · rintro ⟨t, ⟨s, hs, ht⟩, rfl⟩
      refine ⟨affMapSimplex w s, ⟨s, hs, rfl⟩, ?_⟩
      rw [affSubsimplices1_affMapSimplex]
      exact Finset.mem_image_of_mem _ ht

/-- Every `r`-th subsimplex of a face `v ∘ i.succAbove` is a face of some `r`-th subsimplex of
`v`! -/
lemma affSubsimplices_face_exists {m k : ℕ} (r : ℕ) (v : AffSimplex m (k + 1))
    (i : Fin (k + 2)) {u : AffSimplex m k}
    (hu : u ∈ affSubsimplices r (v ∘ i.succAbove)) :
    ∃ w ∈ affSubsimplices r v, ∃ j : Fin (k + 2), u = w ∘ j.succAbove := by
  classical
  induction r generalizing u with
  | zero =>
    rw [affSubsimplices, Finset.mem_singleton] at hu
    exact ⟨v, by simp [affSubsimplices], i, hu⟩
  | succ r ih =>
    rw [affSubsimplices, Finset.mem_biUnion] at hu
    obtain ⟨u₀, hu₀, hu₁⟩ := hu
    obtain ⟨w₀, hw₀, j₀, rfl⟩ := ih hu₀
    refine ⟨Fin.cons (barycenter w₀) u, ?_, 0, ?_⟩
    · rw [affSubsimplices, Finset.mem_biUnion]
      refine ⟨w₀, hw₀, ?_⟩
      simp only [affSubsimplices1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨j₀, u, hu₁, rfl⟩
    · funext a; simp

/-- Embed `StdSimplex ℝ (Fin (m + 1))` into the `ℓ^∞` metric space `Fin (m + 1) → ℝ`. -/
def stdVec {m : ℕ} (p : StdSimplex ℝ (Fin (m + 1))) : Fin (m + 1) → ℝ :=
  fun j ↦ p.weights j

/-- Maximum pairwise `ℓ^∞` distance between vertices of `v : AffSimplex m k`. -/
def simplexDiam {m k : ℕ} (v : AffSimplex m k) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty)
    (fun p : Fin (k + 1) × Fin (k + 1) ↦ dist (stdVec (v p.1)) (stdVec (v p.2)))

lemma simplexDiam_nonneg {m k : ℕ} (v : AffSimplex m k) : 0 ≤ simplexDiam v :=
  le_trans dist_nonneg (Finset.le_sup'
    (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ dist (stdVec (v p.1)) (stdVec (v p.2)))
    (Finset.mem_univ (0, 0)))

lemma dist_le_simplexDiam {m k : ℕ} (v : AffSimplex m k) (i j : Fin (k + 1)) :
    dist (stdVec (v i)) (stdVec (v j)) ≤ simplexDiam v :=
  Finset.le_sup'
    (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ dist (stdVec (v p.1)) (stdVec (v p.2)))
    (Finset.mem_univ (i, j))

lemma simplexDiam_le_iff {m k : ℕ} {v : AffSimplex m k} {d : ℝ} :
    simplexDiam v ≤ d ↔ ∀ i j : Fin (k + 1), dist (stdVec (v i)) (stdVec (v j)) ≤ d := by
  rw [simplexDiam, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const, Prod.forall]

lemma simplexDiam_id_le_one (k : ℕ) : simplexDiam (idAffSimplex k) ≤ 1 := by
  rw [simplexDiam_le_iff]
  intro i j
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro r
  simp only [Pi.sub_apply, stdVec, idAffSimplex, StdSimplex.weights_single, Finsupp.single_apply,
    Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Convex-combination distance bound in `ℓ^∞`: `dist (affEval v z) p ≤ max_i dist (v i) p`. -/
lemma dist_affEval_le {m k : ℕ} (v : AffSimplex m k) (z : StdSimplex ℝ (Fin (k + 1)))
    (p : StdSimplex ℝ (Fin (m + 1))) {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ i : Fin (k + 1), dist (stdVec (v i)) (stdVec p) ≤ d) :
    dist (stdVec (affEval v z)) (stdVec p) ≤ d := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hd]
  intro r
  have hz : ∑ i : Fin (k + 1), z.weights i = 1 := stdSimplex_sum_weights z
  have hdiff : stdVec (affEval v z) r - stdVec p r =
      ∑ i : Fin (k + 1), z.weights i * ((v i).weights r - p.weights r) := by
    simp only [stdVec, affEval_weights, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz,
      one_mul]
  rw [Pi.sub_apply, Real.norm_eq_abs, hdiff]
  calc |∑ i : Fin (k + 1), z.weights i * ((v i).weights r - p.weights r)|
      ≤ ∑ i : Fin (k + 1), |z.weights i * ((v i).weights r - p.weights r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), z.weights i * |(v i).weights r - p.weights r| := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (z.nonneg i)]
    _ ≤ ∑ i : Fin (k + 1), z.weights i * d := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (z.nonneg i)
        have hi := hv i
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hd] at hi
        simpa [stdVec, Real.norm_eq_abs] using hi r
    _ = d := by rw [← Finset.sum_mul, hz, one_mul]

/-- Any point in the image of `affEval v` lies within `simplexDiam v` of vertex `v i`. -/
lemma dist_affEval_vertex_le {m k : ℕ} (v : AffSimplex m k) (z : StdSimplex ℝ (Fin (k + 1)))
    (i : Fin (k + 1)) :
    dist (stdVec (affEval v z)) (stdVec (v i)) ≤ simplexDiam v :=
  dist_affEval_le v z (v i) (simplexDiam_nonneg v) fun j ↦ dist_le_simplexDiam v j i

/-- Barycenter-to-vertex shrinkage: `dist (barycenter v) (v i) ≤ (k / (k + 1)) * simplexDiam v`. -/
lemma dist_barycenter_vertex_le {m k : ℕ} (v : AffSimplex m k) (i : Fin (k + 1)) :
    dist (stdVec (barycenter v)) (stdVec (v i)) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam v := by
  have hd : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam v :=
    mul_nonneg (by positivity) (simplexDiam_nonneg v)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hd]
  intro r
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff : stdVec (barycenter v) r - stdVec (v i) r =
      (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.univ.erase i, ((v j).weights r - (v i).weights r) := by
    simp only [stdVec, barycenter_weights]
    have hsplit : ∑ j : Fin (k + 1), ((v j).weights r - (v i).weights r) =
        ∑ j ∈ Finset.univ.erase i, ((v j).weights r - (v i).weights r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
    rw [← hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hk1.ne']
  rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hk1)]
  calc (1 / ((k : ℝ) + 1)) * |∑ j ∈ Finset.univ.erase i, ((v j).weights r - (v i).weights r)|
      ≤ (1 / ((k : ℝ) + 1)) *
          ∑ j ∈ Finset.univ.erase i, |(v j).weights r - (v i).weights r| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _j ∈ Finset.univ.erase i, simplexDiam v := by
        gcongr with j _
        have hj := dist_le_simplexDiam v j i
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (simplexDiam_nonneg v)] at hj
        simpa [stdVec, Real.norm_eq_abs] using hj r
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam v := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- **1-Step Barycentric Subdivision Diameter Bound**:
every subsimplex in `affSubsimplices1 k v` has diameter `≤ (k / (k + 1)) * simplexDiam v`. -/
theorem simplexDiam_affSubsimplices1_le {m : ℕ} (k : ℕ) (v : AffSimplex m k)
    {w : AffSimplex m k} (hw : w ∈ affSubsimplices1 k v) :
    simplexDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam v := by
  classical
  induction k with
  | zero =>
    rw [affSubsimplices1, Finset.mem_singleton] at hw; subst hw
    rw [simplexDiam_le_iff]; intro i j; fin_cases i; fin_cases j; simp
  | succ k ih =>
    simp only [affSubsimplices1, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hw
    obtain ⟨i, u, hu, rfl⟩ := hw
    have hD : 0 ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * simplexDiam v :=
      mul_nonneg (by positivity) (simplexDiam_nonneg v)
    have hu_diam :
        simplexDiam u ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * simplexDiam v := by
      have hih := ih (v ∘ i.succAbove) hu
      have hface : simplexDiam (v ∘ i.succAbove) ≤ simplexDiam v :=
        simplexDiam_le_iff.mpr fun a b ↦ dist_le_simplexDiam v (i.succAbove a) (i.succAbove b)
      have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
        have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ h1 h2]
        push_cast; nlinarith
      calc simplexDiam u ≤ ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam (v ∘ i.succAbove) := hih
        _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam v := by gcongr
        _ ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * simplexDiam v := by
            gcongr; exact simplexDiam_nonneg v
    have hbu : ∀ a : Fin (k + 1), dist (stdVec (u a)) (stdVec (barycenter v)) ≤
        (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * simplexDiam v := fun a ↦ by
      obtain ⟨z, hz⟩ := affSubsimplices1_mem_range k (v ∘ i.succAbove) hu a
      rw [hz, ← affEval_map]
      exact dist_affEval_le v (StdSimplex.map i.succAbove z) (barycenter v) hD fun j ↦ by
        rw [dist_comm]; exact dist_barycenter_vertex_le v j
    rw [simplexDiam_le_iff]
    intro a b
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (by simpa using hD) (fun b' ↦ ?_) b
      rw [Fin.cons_zero, Fin.cons_succ, dist_comm]; exact hbu b'
    · refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [Fin.cons_succ, Fin.cons_zero]; exact hbu a'
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact (dist_le_simplexDiam u a' b').trans hu_diam

/-- **Iterated Barycentric Subdivision Diameter Bound**:
every `r`-th subsimplex of `v` has diameter `≤ (k / (k + 1))^r * simplexDiam v`. -/
theorem simplexDiam_affSubsimplices_le {m k : ℕ} (r : ℕ) (v : AffSimplex m k)
    {w : AffSimplex m k} (hw : w ∈ affSubsimplices r v) :
    simplexDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r * simplexDiam v := by
  classical
  induction r generalizing w with
  | zero =>
    rw [affSubsimplices, Finset.mem_singleton] at hw; subst hw; simp
  | succ r ih =>
    rw [affSubsimplices, Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    calc simplexDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * simplexDiam u :=
          simplexDiam_affSubsimplices1_le k u hwu
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) / ((k : ℝ) + 1)) ^ r * simplexDiam v) := by
          gcongr; exact ih hu
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (r + 1) * simplexDiam v := by rw [pow_succ']; ring

/-- A singular `k`-simplex `σ : Δ^k → M` is `(U, V)`-small if its entire image lies in `U` or in
`V`. -/
def IsSmallSimplex {M : Type u} [TopologicalSpace M] (U V : Opens M) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  (∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) z ∈ U) ∨
  (∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) z ∈ V)

/-- `σ` becomes `(U, V)`-small after `r` iterated barycentric subdivisions. -/
def IsSubdivSmall {M : Type u} [TopologicalSpace M] (U V : Opens M) {k : ℕ} (r : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  ∀ w ∈ affSubsimplices r (idAffSimplex k), IsSmallSimplex U V (affCompSimplex σ w)

lemma isSubdivSmall_zero_iff {M : Type u} [TopologicalSpace M] (U V : Opens M) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) :
    IsSubdivSmall U V 0 σ ↔ IsSmallSimplex U V σ := by
  simp only [IsSubdivSmall, affSubsimplices, Finset.mem_singleton, forall_eq, affCompSimplex_id]

lemma isSmallSimplex_affComp_of_range_subset {M : Type u} [TopologicalSpace M] {U V : Opens M}
    {m k : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌} {v : AffSimplex m k}
    (hσ : IsSmallSimplex U V σ) :
    IsSmallSimplex U V (affCompSimplex σ v) := by
  rcases hσ with hU | hV
  · exact Or.inl fun z ↦ by rw [affCompSimplex_apply]; exact hU (affEval v z)
  · exact Or.inr fun z ↦ by rw [affCompSimplex_apply]; exact hV (affEval v z)

lemma isSubdivSmall_succ {M : Type u} [TopologicalSpace M] {U V : Opens M} {k : ℕ} {r : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌} (h : IsSubdivSmall U V r σ) :
    IsSubdivSmall U V (r + 1) σ := by
  classical
  intro w hw
  rw [affSubsimplices, Finset.mem_biUnion] at hw
  obtain ⟨u, hu, hwu⟩ := hw
  have hsmall_u := h u hu
  have hrange : ∀ z : StdSimplex ℝ (Fin (k + 1)),
      ∃ z' : StdSimplex ℝ (Fin (k + 1)), affEval w z = affEval u z' := fun z ↦ by
    have hchoose : ∀ a : Fin (k + 1), ∃ y : StdSimplex ℝ (Fin (k + 1)), w a = affEval u y :=
      affSubsimplices1_mem_range k u hwu
    choose y hy using hchoose
    refine ⟨affEval y z, ?_⟩
    rw [affEval_comp]
    congr 1; funext a; exact hy a
  rcases hsmall_u with hU | hV
  · exact Or.inl fun z ↦ by
      obtain ⟨z', hz'⟩ := hrange z
      rw [affCompSimplex_apply, hz']
      have hU' := hU z'; rwa [affCompSimplex_apply] at hU'
  · exact Or.inr fun z ↦ by
      obtain ⟨z', hz'⟩ := hrange z
      rw [affCompSimplex_apply, hz']
      have hV' := hV z'; rwa [affCompSimplex_apply] at hV'

lemma isSubdivSmall_mono {M : Type u} [TopologicalSpace M] {U V : Opens M} {k : ℕ} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (h : IsSubdivSmall U V r₁ σ) : IsSubdivSmall U V r₂ σ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isSubdivSmall_succ ih

lemma isSubdivSmall_face {M : Type u} [TopologicalSpace M] {U V : Opens M} {k r : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k + 1⦌} (h : IsSubdivSmall U V r σ)
    (i : Fin (k + 2)) :
    IsSubdivSmall U V r ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) := by
  classical
  intro u hu
  have hu' : affMapSimplex (idAffSimplex (k + 1) ∘ i.succAbove) u ∈
      affSubsimplices r (idAffSimplex (k + 1) ∘ i.succAbove) := by
    have hEq : idAffSimplex (k + 1) ∘ i.succAbove =
        affMapSimplex (idAffSimplex (k + 1) ∘ i.succAbove) (idAffSimplex k) := by
      funext a; exact (affEval_single _ a).symm
    have hset : affSubsimplices r (idAffSimplex (k + 1) ∘ i.succAbove) =
        (affSubsimplices r (idAffSimplex k)).image
          (affMapSimplex (idAffSimplex (k + 1) ∘ i.succAbove)) := by
      conv_lhs => rw [hEq]
      exact affSubsimplices_affMapSimplex _ r _
    rw [hset]
    exact Finset.mem_image_of_mem _ hu
  obtain ⟨w, hw, j, hj⟩ := affSubsimplices_face_exists r (idAffSimplex (k + 1)) i hu'
  have hEqSimp : affCompSimplex ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) u =
      affCompSimplex (affCompSimplex σ w) (idAffSimplex (k + 1) ∘ j.succAbove) := by
    rw [← affCompSimplex_face σ i, affCompSimplex_comp, affCompSimplex_comp]
    congr 1
    funext a
    calc affEval (idAffSimplex (k + 1) ∘ i.succAbove) (u a)
        = (w ∘ j.succAbove) a := congrFun hj a
      _ = affEval w ((idAffSimplex (k + 1) ∘ j.succAbove) a) :=
          (affEval_single w (j.succAbove a)).symm
  rw [hEqSimp]
  exact isSmallSimplex_affComp_of_range_subset (h w hw)

/-- **Lebesgue Number Subdivision Theorem**: for any open cover `U ⊔ V = ⊤` of `M` and any
singular `k`-simplex `σ : Δ^k → M`, sufficiently many barycentric subdivisions make every
subsimplex `(U, V)`-small. -/
theorem exists_isSubdivSmall {M : Type u} [TopologicalSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) :
    ∃ r : ℕ, IsSubdivSmall U V r σ := by
  let f : C(StdSimplex ℝ (Fin (k + 1)), M) := TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ
  have hEmb := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))
  have hU_open : IsOpen (f ⁻¹' (U : Set M)) := U.isOpen.preimage f.continuous
  have hV_open : IsOpen (f ⁻¹' (V : Set M)) := V.isOpen.preimage f.continuous
  rw [hEmb.isInducing.isOpen_iff] at hU_open hV_open
  obtain ⟨A, hA_open, hA_eq⟩ := hU_open
  obtain ⟨B, hB_open, hB_eq⟩ := hV_open
  have hK_compact : IsCompact (Set.range (stdVec : StdSimplex ℝ (Fin (k + 1)) →
      (Fin (k + 1) → ℝ))) :=
    isCompact_range hEmb.continuous
  let cov : Bool → Set (Fin (k + 1) → ℝ) := fun b ↦ if b then A else B
  have hcov_open : ∀ b : Bool, IsOpen (cov b) := fun b ↦ by cases b <;> assumption
  have hcov_sub : Set.range (stdVec : StdSimplex ℝ (Fin (k + 1)) → (Fin (k + 1) → ℝ)) ⊆
      ⋃ b : Bool, cov b := by
    rintro _ ⟨z, rfl⟩
    have hmem : f z ∈ (U : Set M) ∪ (V : Set M) := by
      have : f z ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
      exact this
    rcases hmem with hzU | hzV
    · refine Set.mem_iUnion.mpr ⟨true, ?_⟩
      change stdVec z ∈ A
      have : z ∈ (fun t : StdSimplex ℝ (Fin (k + 1)) ↦ (t.weights : Fin (k + 1) → ℝ)) ⁻¹' A := by
        rw [hA_eq]; exact hzU
      exact this
    · refine Set.mem_iUnion.mpr ⟨false, ?_⟩
      change stdVec z ∈ B
      have : z ∈ (fun t : StdSimplex ℝ (Fin (k + 1)) ↦ (t.weights : Fin (k + 1) → ℝ)) ⁻¹' B := by
        rw [hB_eq]; exact hzV
      exact this
  obtain ⟨δ, hδ_pos, hball⟩ := lebesgue_number_lemma_of_metric hK_compact hcov_open hcov_sub
  have hratio_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ_pos hratio_lt
  refine ⟨r, fun w hw ↦ ?_⟩
  have hdiam_lt : simplexDiam w < δ := by
    calc simplexDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r * simplexDiam (idAffSimplex k) :=
          simplexDiam_affSubsimplices_le r (idAffSimplex k) hw
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r * 1 := by
          gcongr; exact simplexDiam_id_le_one k
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ r := mul_one _
      _ < δ := hr
  obtain ⟨b, hb⟩ := hball (stdVec (w 0)) ⟨w 0, rfl⟩
  cases b
  · refine Or.inr fun z ↦ ?_
    have hz_ball : stdVec (affEval w z) ∈ Metric.ball (stdVec (w 0)) δ := by
      rw [Metric.mem_ball]
      exact (dist_affEval_vertex_le w z 0).trans_lt hdiam_lt
    have hzB : affEval w z ∈
        (fun t : StdSimplex ℝ (Fin (k + 1)) ↦ (t.weights : Fin (k + 1) → ℝ)) ⁻¹' B := hb hz_ball
    rw [hB_eq] at hzB
    change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (affCompSimplex σ w)) z ∈ V
    rw [affCompSimplex_apply]; exact hzB
  · refine Or.inl fun z ↦ ?_
    have hz_ball : stdVec (affEval w z) ∈ Metric.ball (stdVec (w 0)) δ := by
      rw [Metric.mem_ball]
      exact (dist_affEval_vertex_le w z 0).trans_lt hdiam_lt
    have hzA : affEval w z ∈
        (fun t : StdSimplex ℝ (Fin (k + 1)) ↦ (t.weights : Fin (k + 1) → ℝ)) ⁻¹' A := hb hz_ball
    rw [hA_eq] at hzA
    change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (affCompSimplex σ w)) z ∈ U
    rw [affCompSimplex_apply]; exact hzA

open Classical in
/-- Minimal subdivision depth making `σ` `(U, V)`-small. -/
def subdivCount {M : Type u} [TopologicalSpace M] {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : ℕ :=
  Nat.find (exists_isSubdivSmall hUV σ)

open Classical in
lemma subdivCount_spec {M : Type u} [TopologicalSpace M] {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) :
    IsSubdivSmall U V (subdivCount hUV σ) σ :=
  Nat.find_spec (exists_isSubdivSmall hUV σ)

open Classical in
lemma subdivCount_eq_zero_of_small {M : Type u} [TopologicalSpace M] {U V : Opens M}
    (hUV : U ⊔ V = ⊤) {k : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (hσ : IsSmallSimplex U V σ) :
    subdivCount hUV σ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (exists_isSubdivSmall hUV σ)
    ((isSubdivSmall_zero_iff U V σ).mpr hσ))

open Classical in
lemma subdivCount_face_le {M : Type u} [TopologicalSpace M] {U V : Opens M} (hUV : U ⊔ V = ⊤)
    {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k + 1⦌) (i : Fin (k + 2)) :
    subdivCount hUV ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) ≤ subdivCount hUV σ :=
  Nat.find_min' (exists_isSubdivSmall hUV _) (isSubdivSmall_face (subdivCount_spec hUV σ) i)

/-- A family of singular simplices on `M` closed under affine reparametrization (`affCompSimplex`).
Covers BOTH all continuous singular simplices (`contSimplexFamily M`) and all `C^∞` smooth
singular simplices (`smoothSimplexFamily E M`)! -/
structure SimplexFamily (M : Type u) [TopologicalSpace M] where
  isMem : (k : ℕ) → ((TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) → Prop
  affComp_mem : ∀ {m k : ℕ} {σ}, isMem m σ → ∀ v : AffSimplex m k, isMem k (affCompSimplex σ v)

namespace SimplexFamily

variable {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)

/-- The subtype of `k`-simplices belonging to `F`. -/
abbrev Simplex (k : ℕ) : Type u :=
  { σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌ // F.isMem k σ }

/-- The subtype of `(U, V)`-small `k`-simplices belonging to `F`. -/
abbrev SmallSimplex (U V : Opens M) (k : ℕ) : Type u :=
  { σ : F.Simplex k // IsSmallSimplex U V σ.val }

/-- Face map on `F.Simplex`. -/
def face {k : ℕ} (i : Fin (k + 2)) (σ : F.Simplex (k + 1)) : F.Simplex k :=
  ⟨(TopCat.toSSet.obj (TopCat.of M)).δ i σ.val, by
    rw [← affCompSimplex_face σ.val i]
    exact F.affComp_mem σ.prop _⟩

/-- Face map on `(U, V)`-small simplices. -/
def smallFace {U V : Opens M} {k : ℕ} (i : Fin (k + 2)) (σ : F.SmallSimplex U V (k + 1)) :
    F.SmallSimplex U V k :=
  ⟨F.face i σ.val, by
    have hEq : (F.face i σ.val).val =
        affCompSimplex σ.val.val (idAffSimplex (k + 1) ∘ i.succAbove) :=
      (affCompSimplex_face σ.val.val i).symm
    rw [hEq]
    exact isSmallSimplex_affComp_of_range_subset σ.prop⟩

/-- Free `ℤ`-chains on `F.Simplex k`. -/
abbrev Chain (k : ℕ) : Type u := F.Simplex k →₀ ℤ

/-- Boundary operator `∂_k : F.Chain (k + 1) →ₗ[ℤ] F.Chain k`. -/
def bd (k : ℕ) : F.Chain (k + 1) →ₗ[ℤ] F.Chain k :=
  Finsupp.linearCombination ℤ fun σ ↦
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (F.face i σ) 1

lemma bd_single {k : ℕ} (σ : F.Simplex (k + 1)) :
    F.bd k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (F.face i σ) 1 := by
  simp [bd]

/-- Push an affine chain inside `Δ^m` forward along `σ : F.Simplex m`. -/
def pushAff {m : ℕ} (σ : F.Simplex m) (k : ℕ) : AffChain m k →ₗ[ℤ] F.Chain k :=
  Finsupp.linearCombination ℤ fun v ↦
    Finsupp.single ⟨affCompSimplex σ.val v, F.affComp_mem σ.prop v⟩ 1

lemma pushAff_single {m k : ℕ} (σ : F.Simplex m) (v : AffSimplex m k) :
    F.pushAff σ k (Finsupp.single v 1) =
      Finsupp.single ⟨affCompSimplex σ.val v, F.affComp_mem σ.prop v⟩ 1 := by
  simp [pushAff]

lemma pushAff_affBd {m k : ℕ} (σ : F.Simplex m) (c : AffChain m (k + 1)) :
    F.pushAff σ k (affBd m k c) = F.bd k (F.pushAff σ (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v a =>
    have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [affBd_single, map_sum, pushAff_single, bd_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, pushAff_single]
    congr 2; apply Subtype.ext
    change affCompSimplex σ.val (v ∘ i.succAbove) =
      (TopCat.toSSet.obj (TopCat.of M)).δ i (affCompSimplex σ.val v)
    rw [← affCompSimplex_face, affCompSimplex_comp]
    congr 1; funext r; exact (affEval_single v (i.succAbove r)).symm

lemma pushAff_affMapChain_face {m k : ℕ} (σ : F.Simplex (m + 1)) (i : Fin (m + 2))
    (c : AffChain m k) :
    F.pushAff (F.face i σ) k c =
      F.pushAff σ k (affMapChain (idAffSimplex (m + 1) ∘ i.succAbove) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single v a =>
    have hsm : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul]; congr 1
    rw [pushAff_single, affMapChain_single, pushAff_single]
    congr 1; apply Subtype.ext
    change affCompSimplex ((TopCat.toSSet.obj (TopCat.of M)).δ i σ.val) v =
      affCompSimplex σ.val (affMapSimplex (idAffSimplex (m + 1) ∘ i.succAbove) v)
    rw [← affCompSimplex_face, affCompSimplex_comp]; rfl

lemma bd_sq (k : ℕ) (c : F.Chain (k + 2)) : F.bd k (F.bd (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, map_smul]
    have hpush : Finsupp.single σ 1 =
        F.pushAff σ (k + 2) (Finsupp.single (idAffSimplex (k + 2)) 1) := by
      rw [pushAff_single]; congr 1; apply Subtype.ext; exact (affCompSimplex_id σ.val).symm
    rw [hpush, ← pushAff_affBd, ← pushAff_affBd, affBd_sq, map_zero, smul_zero]

/-- `r`-fold barycentric subdivision on `F.Chain k`. -/
def Sd (r k : ℕ) : F.Chain k →ₗ[ℤ] F.Chain k :=
  Finsupp.linearCombination ℤ fun σ ↦
    F.pushAff σ k (affSdIter r k k (Finsupp.single (idAffSimplex k) 1))

/-- `r`-fold subdivision chain homotopy on `F.Chain k`. -/
def T (r k : ℕ) : F.Chain k →ₗ[ℤ] F.Chain (k + 1) :=
  Finsupp.linearCombination ℤ fun σ ↦
    F.pushAff σ (k + 1) (affTIter r k k (Finsupp.single (idAffSimplex k) 1))

lemma Sd_single (r k : ℕ) (σ : F.Simplex k) :
    F.Sd r k (Finsupp.single σ 1) =
      F.pushAff σ k (affSdIter r k k (Finsupp.single (idAffSimplex k) 1)) := by
  simp [Sd]

lemma T_single (r k : ℕ) (σ : F.Simplex k) :
    F.T r k (Finsupp.single σ 1) =
      F.pushAff σ (k + 1) (affTIter r k k (Finsupp.single (idAffSimplex k) 1)) := by
  simp [T]

lemma Sd_zero (k : ℕ) (c : F.Chain k) : F.Sd 0 k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul]; congr 1
    rw [Sd_single, affSdIter_zero, pushAff_single]
    congr 1; apply Subtype.ext; exact affCompSimplex_id σ.val

lemma T_zero (k : ℕ) (c : F.Chain k) : F.T 0 k c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, T_single, affTIter_zero, map_zero, smul_zero]

lemma bd_T_zero (r : ℕ) (c : F.Chain 0) : F.bd 0 (F.T r 0 c) = F.Sd r 0 c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, ← smul_sub]; congr 1
    rw [T_single, ← pushAff_affBd, affBd_affTIter_zero, map_sub, ← Sd_single, pushAff_single]
    congr 2; apply Subtype.ext; exact affCompSimplex_id σ.val

lemma bd_T_succ (r k : ℕ) (c : F.Chain (k + 1)) :
    F.bd (k + 1) (F.T r (k + 1) c) + F.T r k (F.bd k c) = F.Sd r (k + 1) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add]
    calc (F.bd (k + 1) (F.T r (k + 1) x) + F.bd (k + 1) (F.T r (k + 1) y)) +
            (F.T r k (F.bd k x) + F.T r k (F.bd k y))
        = (F.bd (k + 1) (F.T r (k + 1) x) + F.T r k (F.bd k x)) +
            (F.bd (k + 1) (F.T r (k + 1) y) + F.T r k (F.bd k y)) := by abel
      _ = (F.Sd r (k + 1) x - x) + (F.Sd r (k + 1) y - y) := by rw [hx, hy]
      _ = (F.Sd r (k + 1) x + F.Sd r (k + 1) y) - (x + y) := by abel
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]; congr 1
    have hTbd : F.T r k (F.bd k (Finsupp.single σ 1)) =
        F.pushAff σ (k + 1) (affTIter r (k + 1) k (affBd (k + 1) k
          (Finsupp.single (idAffSimplex (k + 1)) 1))) := by
      rw [bd_single, affBd_single, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, map_smul, T_single, pushAff_affMapChain_face,
        affMapChain_affTIter, affMapChain_single]
      congr 2
      have hEq : affMapSimplex (idAffSimplex (k + 1) ∘ i.succAbove) (idAffSimplex k) =
          idAffSimplex (k + 1) ∘ i.succAbove := by
        funext r; exact affEval_single _ r
      rw [hEq]
    rw [T_single, ← pushAff_affBd, hTbd, ← map_add, affBd_affTIter_succ, map_sub, ← Sd_single,
      pushAff_single]
    congr 2; apply Subtype.ext; exact affCompSimplex_id σ.val

/-- Hatcher's adaptive subdivision homotopy `D : F.Chain k →ₗ[ℤ] F.Chain (k + 1)`. -/
def hatcherD {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) : F.Chain k →ₗ[ℤ] F.Chain (k + 1) :=
  Finsupp.linearCombination ℤ fun σ ↦
    F.T (subdivCount hUV σ.val) k (Finsupp.single σ 1)

lemma hatcherD_single {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ} (σ : F.Simplex k) :
    F.hatcherD hUV k (Finsupp.single σ 1) = F.T (subdivCount hUV σ.val) k (Finsupp.single σ 1) := by
  simp [hatcherD]

/-- Hatcher's adaptive subdivision chain map `ρ : F.Chain k →ₗ[ℤ] F.Chain k`. -/
def hatcherRho {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) : F.Chain k →ₗ[ℤ] F.Chain k :=
  match k with
  | 0 => Finsupp.linearCombination ℤ fun σ ↦
      F.Sd (subdivCount hUV σ.val) 0 (Finsupp.single σ 1)
  | k + 1 => Finsupp.linearCombination ℤ fun σ ↦
      F.Sd (subdivCount hUV σ.val) (k + 1) (Finsupp.single σ 1) +
        F.hatcherD hUV k (F.bd k (Finsupp.single σ 1)) -
        F.T (subdivCount hUV σ.val) k (F.bd k (Finsupp.single σ 1))

lemma hatcherRho_zero_single {U V : Opens M} (hUV : U ⊔ V = ⊤) (σ : F.Simplex 0) :
    F.hatcherRho hUV 0 (Finsupp.single σ 1) =
      F.Sd (subdivCount hUV σ.val) 0 (Finsupp.single σ 1) := by
  simp [hatcherRho]

lemma hatcherRho_succ_single {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ} (σ : F.Simplex (k + 1)) :
    F.hatcherRho hUV (k + 1) (Finsupp.single σ 1) =
      F.Sd (subdivCount hUV σ.val) (k + 1) (Finsupp.single σ 1) +
        F.hatcherD hUV k (F.bd k (Finsupp.single σ 1)) -
        F.T (subdivCount hUV σ.val) k (F.bd k (Finsupp.single σ 1)) := by
  simp [hatcherRho]

/-- Homotopy equation in degree `0`: `∂(D c) = ρ c - c`. -/
lemma bd_hatcherD_zero {U V : Opens M} (hUV : U ⊔ V = ⊤) (c : F.Chain 0) :
    F.bd 0 (F.hatcherD hUV 0 c) = F.hatcherRho hUV 0 c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, ← smul_sub]; congr 1
    rw [hatcherD_single, hatcherRho_zero_single, bd_T_zero]

/-- Homotopy equation in positive degrees: `∂(D c) + D(∂ c) = ρ c - c`. -/
lemma bd_hatcherD_succ {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) (c : F.Chain (k + 1)) :
    F.bd (k + 1) (F.hatcherD hUV (k + 1) c) + F.hatcherD hUV k (F.bd k c) =
      F.hatcherRho hUV (k + 1) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add]
    calc (F.bd (k + 1) (F.hatcherD hUV (k + 1) x) + F.bd (k + 1) (F.hatcherD hUV (k + 1) y)) +
            (F.hatcherD hUV k (F.bd k x) + F.hatcherD hUV k (F.bd k y))
        = (F.bd (k + 1) (F.hatcherD hUV (k + 1) x) + F.hatcherD hUV k (F.bd k x)) +
            (F.bd (k + 1) (F.hatcherD hUV (k + 1) y) + F.hatcherD hUV k (F.bd k y)) := by abel
      _ = (F.hatcherRho hUV (k + 1) x - x) + (F.hatcherRho hUV (k + 1) y - y) := by rw [hx, hy]
      _ = (F.hatcherRho hUV (k + 1) x + F.hatcherRho hUV (k + 1) y) - (x + y) := by abel
  | single σ a =>
    have hsm : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]; congr 1
    rw [hatcherD_single, hatcherRho_succ_single]
    have hT := F.bd_T_succ (subdivCount hUV σ.val) k (Finsupp.single σ 1)
    have hT' : F.bd (k + 1) (F.T (subdivCount hUV σ.val) (k + 1) (Finsupp.single σ 1)) =
        F.Sd (subdivCount hUV σ.val) (k + 1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
          F.T (subdivCount hUV σ.val) k (F.bd k (Finsupp.single σ 1)) :=
      eq_sub_of_add_eq hT
    rw [hT']; abel

/-- `ρ` is a chain map: `∂ ∘ ρ = ρ ∘ ∂`. -/
lemma bd_hatcherRho {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) (c : F.Chain (k + 1)) :
    F.bd k (F.hatcherRho hUV (k + 1) c) = F.hatcherRho hUV k (F.bd k c) := by
  have hρ : F.hatcherRho hUV (k + 1) c =
      c + F.bd (k + 1) (F.hatcherD hUV (k + 1) c) + F.hatcherD hUV k (F.bd k c) := by
    have h := F.bd_hatcherD_succ hUV k c
    calc F.hatcherRho hUV (k + 1) c
        = (F.hatcherRho hUV (k + 1) c - c) + c := by abel
      _ = (F.bd (k + 1) (F.hatcherD hUV (k + 1) c) + F.hatcherD hUV k (F.bd k c)) + c := by
          rw [h]
      _ = c + F.bd (k + 1) (F.hatcherD hUV (k + 1) c) + F.hatcherD hUV k (F.bd k c) := by abel
  rw [hρ, map_add, map_add, F.bd_sq, add_zero]
  cases k with
  | zero =>
    rw [F.bd_hatcherD_zero hUV]; abel
  | succ k' =>
    have h := F.bd_hatcherD_succ hUV k' (F.bd (k' + 1) c)
    rw [F.bd_sq, map_zero, add_zero] at h
    rw [h]; abel

/-- On small simplices, `D` vanishes and `ρ` is the identity. -/
lemma hatcherD_eq_zero_of_small {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ} {σ : F.Simplex k}
    (hσ : IsSmallSimplex U V σ.val) :
    F.hatcherD hUV k (Finsupp.single σ 1) = 0 := by
  rw [hatcherD_single, subdivCount_eq_zero_of_small hUV hσ, T_zero]

lemma hatcherRho_eq_self_of_small {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ} {σ : F.Simplex k}
    (hσ : IsSmallSimplex U V σ.val) :
    F.hatcherRho hUV k (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  cases k with
  | zero =>
    rw [hatcherRho_zero_single, subdivCount_eq_zero_of_small hUV hσ, Sd_zero]
  | succ k' =>
    rw [hatcherRho_succ_single, subdivCount_eq_zero_of_small hUV hσ, Sd_zero, T_zero, sub_zero]
    have hDbd : F.hatcherD hUV k' (F.bd k' (Finsupp.single σ 1)) = 0 := by
      rw [bd_single, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hatcherD_eq_zero_of_small F hUV]
      · simp
      · have hEq : (F.face i σ).val =
            affCompSimplex σ.val (idAffSimplex (k' + 1) ∘ i.succAbove) :=
          (affCompSimplex_face σ.val i).symm
        rw [hEq]; exact isSmallSimplex_affComp_of_range_subset hσ
    rw [hDbd, add_zero]

/-- Support helper: `pushAff σ k c` is supported on `affCompSimplex σ.val v` for `v ∈ c.support`. -/
lemma pushAff_support_mem {m k : ℕ} (σ : F.Simplex m) (c : AffChain m k) {τ : F.Simplex k}
    (hτ : τ ∈ (F.pushAff σ k c).support) :
    ∃ v ∈ c.support, τ.val = affCompSimplex σ.val v := by
  have hsum : F.pushAff σ k c =
      ∑ v ∈ c.support, (c v) •
        Finsupp.single ⟨affCompSimplex σ.val v, F.affComp_mem σ.prop v⟩ 1 := by
    simp [pushAff, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum] at hτ
  obtain ⟨v, hv, hvτ⟩ := mem_support_finset_sum hτ
  have hvτ' := Finsupp.support_smul hvτ
  rw [Finsupp.mem_support_iff] at hvτ'
  have hEq : τ = ⟨affCompSimplex σ.val v, F.affComp_mem σ.prop v⟩ := by
    by_contra hne; exact hvτ' (Finsupp.single_eq_of_ne hne)
  exact ⟨v, hv, congrArg Subtype.val hEq⟩

/-- Every simplex in the support of `ρ k (single σ 1)` is `(U, V)`-small! -/
theorem hatcherRho_support_small {U V : Opens M} (hUV : U ⊔ V = ⊤) {k : ℕ} (σ : F.Simplex k)
    {τ : F.Simplex k} (hτ : τ ∈ (F.hatcherRho hUV k (Finsupp.single σ 1)).support) :
    IsSmallSimplex U V τ.val := by
  classical
  cases k with
  | zero =>
    have h0 : ∀ s : F.Simplex 0, IsSmallSimplex U V s.val := fun s ↦ by
      have hmem : (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌) s.val)
          (StdSimplex.single 0) ∈ (U : Set M) ∪ (V : Set M) := by
        have htop : (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌) s.val)
            (StdSimplex.single 0) ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
        exact htop
      have huniq : ∀ z : StdSimplex ℝ (Fin 1), z = StdSimplex.single 0 := fun z ↦ by
        apply StdSimplex.ext; apply Finsupp.ext; intro j; fin_cases j
        have ht : z.weights 0 = 1 := by
          have := stdSimplex_sum_weights z; rwa [Fin.sum_univ_one] at this
        simp [ht]
      rcases hmem with hU | hV
      · exact Or.inl fun z ↦ by rw [huniq z]; exact hU
      · exact Or.inr fun z ↦ by rw [huniq z]; exact hV
    exact h0 τ
  | succ k' =>
    rw [hatcherRho_succ_single] at hτ
    have hsplit :
        F.Sd (subdivCount hUV σ.val) (k' + 1) (Finsupp.single σ 1) +
          F.hatcherD hUV k' (F.bd k' (Finsupp.single σ 1)) -
          F.T (subdivCount hUV σ.val) k' (F.bd k' (Finsupp.single σ 1)) =
        F.Sd (subdivCount hUV σ.val) (k' + 1) (Finsupp.single σ 1) +
          ∑ i : Fin (k' + 2), ((-1 : ℤ) ^ i.val) •
            (F.T (subdivCount hUV (F.face i σ).val) k' (Finsupp.single (F.face i σ) 1) -
              F.T (subdivCount hUV σ.val) k' (Finsupp.single (F.face i σ) 1)) := by
      rw [bd_single, map_sum, map_sum, add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hatcherD_single, smul_sub]
    rw [hsplit] at hτ
    rcases Finset.mem_union.mp (Finsupp.support_add hτ) with hSd | hDiff
    · rw [Sd_single] at hSd
      obtain ⟨w, hw, hEq⟩ := F.pushAff_support_mem σ _ hSd
      rw [hEq]
      exact subdivCount_spec hUV σ.val w (affSdIter_support_subset _ _ hw)
    · obtain ⟨i, _, hi⟩ := mem_support_finset_sum hDiff
      have hi' := Finsupp.support_smul hi
      have hle : subdivCount hUV (F.face i σ).val ≤ subdivCount hUV σ.val :=
        subdivCount_face_le hUV σ.val i
      have hstep_small : ∀ {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
          (hsmall : IsSubdivSmall U V r₁ (F.face i σ).val) {t : F.Simplex (k' + 1)},
          t ∈ (F.T r₁ k' (Finsupp.single (F.face i σ) 1) -
            F.T r₂ k' (Finsupp.single (F.face i σ) 1)).support →
          IsSmallSimplex U V t.val := by
        intro r₁ r₂ h12 hsmall
        induction h12 with
        | refl => intro t ht; simp at ht
        | @step m hm ih =>
          intro t ht
          have hdecomp : F.T r₁ k' (Finsupp.single (F.face i σ) 1) -
              F.T (m + 1) k' (Finsupp.single (F.face i σ) 1) =
              (F.T r₁ k' (Finsupp.single (F.face i σ) 1) -
                F.T m k' (Finsupp.single (F.face i σ) 1)) -
              F.pushAff (F.face i σ) (k' + 1)
                (affT k' k' (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1))) := by
            simp only [T_single, affTIter_succ, map_add]; abel
          rw [hdecomp] at ht
          rcases Finset.mem_union.mp (Finsupp.support_sub ht) with hprev | hnew
          · exact ih hprev
          · obtain ⟨u, hu, hEq⟩ := F.pushAff_support_mem (F.face i σ) _ hnew
            have hexp : affT k' k' (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1)) =
                ∑ v ∈ (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1)).support,
                  (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1) v) •
                    affT k' k' (Finsupp.single v 1) := by
              conv_lhs =>
                rw [← Finsupp.sum_single (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1))]
              rw [Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [show Finsupp.single v
                  (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1) v) =
                (affSdIter m k' k' (Finsupp.single (idAffSimplex k') 1) v) •
                  Finsupp.single v 1 by simp, map_smul]
            rw [hexp] at hu
            obtain ⟨v, hv, huv⟩ := mem_support_finset_sum hu
            have huv' := Finsupp.support_smul huv
            have hv_small : IsSmallSimplex U V (affCompSimplex (F.face i σ).val v) :=
              isSubdivSmall_mono hm hsmall v (affSdIter_support_subset m _ hv)
            have hrange : ∀ z : StdSimplex ℝ (Fin (k' + 2)),
                ∃ z' : StdSimplex ℝ (Fin (k' + 1)), affEval u z = affEval v z' := fun z ↦ by
              choose y hy using affT_support_mem_range k' v huv'
              refine ⟨affEval y z, ?_⟩
              rw [affEval_comp]; congr 1; funext a; exact hy a
            rw [hEq]
            rcases hv_small with hU | hV
            · exact Or.inl fun z ↦ by
                obtain ⟨z', hz'⟩ := hrange z
                rw [affCompSimplex_apply, hz']
                have hU' := hU z'; rwa [affCompSimplex_apply] at hU'
            · exact Or.inr fun z ↦ by
                obtain ⟨z', hz'⟩ := hrange z
                rw [affCompSimplex_apply, hz']
                have hV' := hV z'; rwa [affCompSimplex_apply] at hV'
      exact hstep_small hle (subdivCount_spec hUV (F.face i σ).val) hi'

-- === SECTION 2D: General `K`-Coefficient Small Simplices Excision Isomorphism ===

section GenericExcision

variable (K : Type*) [Field K]

/-- `K`-valued `k`-cochains on `F`. -/
abbrev Cochain (k : ℕ) : Type _ := F.Simplex k → K

/-- `K`-valued `(U, V)`-small `k`-cochains on `F`. -/
abbrev SmallCochain (U V : Opens M) (k : ℕ) : Type _ := F.SmallSimplex U V k → K

/-- Coboundary operator `d^k` on `F.Cochain K k`. -/
def coboundary (k : ℕ) : F.Cochain K k →ₗ[K] F.Cochain K (k + 1) where
  toFun φ σ := ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F.face i σ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coboundary operator `d^k` on `F.SmallCochain K U V k`. -/
def smallCoboundary (U V : Opens M) (k : ℕ) :
    F.SmallCochain K U V k →ₗ[K] F.SmallCochain K U V (k + 1) where
  toFun φ σ := ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F.smallFace i σ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pairing a `ℤ`-chain `c : F.Chain k` with a `K`-cochain `φ : F.Cochain K k`. -/
def evalChain {k : ℕ} (c : F.Chain k) (φ : F.Cochain K k) : K :=
  c.sum fun σ n ↦ (n : K) * φ σ

lemma evalChain_zero {k : ℕ} (φ : F.Cochain K k) : F.evalChain K (0 : F.Chain k) φ = 0 := by
  simp [evalChain]

lemma evalChain_single {k : ℕ} (σ : F.Simplex k) (n : ℤ) (φ : F.Cochain K k) :
    F.evalChain K (Finsupp.single σ n) φ = (n : K) * φ σ := by
  simp [evalChain]

lemma evalChain_add {k : ℕ} (c₁ c₂ : F.Chain k) (φ : F.Cochain K k) :
    F.evalChain K (c₁ + c₂) φ = F.evalChain K c₁ φ + F.evalChain K c₂ φ := by
  simp only [evalChain]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

lemma evalChain_sub {k : ℕ} (c₁ c₂ : F.Chain k) (φ : F.Cochain K k) :
    F.evalChain K (c₁ - c₂) φ = F.evalChain K c₁ φ - F.evalChain K c₂ φ := by
  have h := F.evalChain_add K (c₁ - c₂) c₂ φ
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalChain_smul {k : ℕ} (n : ℤ) (c : F.Chain k) (φ : F.Cochain K k) :
    F.evalChain K (n • c) φ = (n : K) * F.evalChain K c φ := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalChain]
  | add x y hx hy => rw [smul_add, evalChain_add, evalChain_add, hx, hy, mul_add]
  | single σ m =>
    rw [Finsupp.smul_single, smul_eq_mul, evalChain_single, evalChain_single]
    push_cast; ring

lemma evalChain_cochain_add {k : ℕ} (c : F.Chain k) (φ₁ φ₂ : F.Cochain K k) :
    F.evalChain K c (φ₁ + φ₂) = F.evalChain K c φ₁ + F.evalChain K c φ₂ := by
  simp only [evalChain, Pi.add_apply, mul_add, Finsupp.sum_add]

lemma evalChain_cochain_smul {k : ℕ} (c : F.Chain k) (a : K) (φ : F.Cochain K k) :
    F.evalChain K c (a • φ) = a * F.evalChain K c φ := by
  simp only [evalChain, Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Duality between chain boundary `F.bd` and cochain coboundary `F.coboundary`. -/
lemma evalChain_bd {k : ℕ} (c : F.Chain (k + 1)) (φ : F.Cochain K k) :
    F.evalChain K (F.bd k c) φ = F.evalChain K c (F.coboundary K k φ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalChain]
  | add x y hx hy => rw [map_add, evalChain_add, evalChain_add, hx, hy]
  | single σ n =>
    have hsm : Finsupp.single σ n = n • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, evalChain_smul, evalChain_smul]; congr 1
    rw [bd_single, evalChain_single, Int.cast_one, one_mul]
    have hsum : ∀ s : Finset (Fin (k + 2)),
        F.evalChain K (∑ i ∈ s, ((-1 : ℤ) ^ i.val) • Finsupp.single (F.face i σ) 1) φ =
          ∑ i ∈ s, ((-1 : K) ^ i.val) * φ (F.face i σ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [evalChain]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, evalChain_add, ih, evalChain_smul, evalChain_single,
          Finset.sum_insert ha]
        simp
    exact hsum Finset.univ

lemma coboundary_sq (k : ℕ) (φ : F.Cochain K k) :
    F.coboundary K (k + 1) (F.coboundary K k φ) = 0 := by
  funext σ
  calc (F.coboundary K (k + 1) (F.coboundary K k φ)) σ
      = F.evalChain K (Finsupp.single σ 1) (F.coboundary K (k + 1) (F.coboundary K k φ)) := by
          rw [evalChain_single, Int.cast_one, one_mul]
    _ = F.evalChain K (F.bd (k + 1) (Finsupp.single σ 1)) (F.coboundary K k φ) :=
          (F.evalChain_bd K _ _).symm
    _ = F.evalChain K (F.bd k (F.bd (k + 1) (Finsupp.single σ 1))) φ :=
          (F.evalChain_bd K _ _).symm
    _ = 0 := by rw [F.bd_sq, evalChain_zero]

/-- Restriction of cochains to `(U, V)`-small simplices. -/
def smallRestrict (U V : Opens M) (k : ℕ) :
    F.Cochain K k →ₗ[K] F.SmallCochain K U V k where
  toFun φ σ := φ σ.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smallRestrict_coboundary (U V : Opens M) (k : ℕ) (φ : F.Cochain K k) :
    F.smallRestrict K U V (k + 1) (F.coboundary K k φ) =
      F.smallCoboundary K U V k (F.smallRestrict K U V k φ) := rfl

lemma smallCoboundary_sq (U V : Opens M) (k : ℕ) (φ : F.SmallCochain K U V k) :
    F.smallCoboundary K U V (k + 1) (F.smallCoboundary K U V k φ) = 0 := by
  open Classical in
  let extφ : F.Cochain K k := fun σ ↦ if h : IsSmallSimplex U V σ.val then φ ⟨σ, h⟩ else 0
  have hext : F.smallRestrict K U V k extφ = φ := by
    funext σ; simp [smallRestrict, extφ, σ.prop]
  rw [← hext, ← smallRestrict_coboundary, ← smallRestrict_coboundary, coboundary_sq, map_zero]

/-- Cocycles, coboundaries, and cohomology of `F` with coefficients in `K`. -/
abbrev Cocycles (k : ℕ) : Submodule K (F.Cochain K k) := LinearMap.ker (F.coboundary K k)

def Coboundaries (k : ℕ) : Submodule K (F.Cocycles K k) :=
  match k with
  | 0 => ⊥
  | k' + 1 =>
    (LinearMap.range (F.coboundary K k')).comap (F.Cocycles K (k' + 1)).subtype

abbrev FamCohom (k : ℕ) : Type _ := F.Cocycles K k ⧸ F.Coboundaries K k

/-- Cocycles, coboundaries, and cohomology of `(U, V)`-small cochains on `F`. -/
abbrev SmallCocycles (U V : Opens M) (k : ℕ) : Submodule K (F.SmallCochain K U V k) :=
  LinearMap.ker (F.smallCoboundary K U V k)

def SmallCoboundaries (U V : Opens M) (k : ℕ) : Submodule K (F.SmallCocycles K U V k) :=
  match k with
  | 0 => ⊥
  | k' + 1 =>
    (LinearMap.range (F.smallCoboundary K U V k')).comap
      (F.SmallCocycles K U V (k' + 1)).subtype

abbrev SmallFamCohom (U V : Opens M) (k : ℕ) : Type _ :=
  F.SmallCocycles K U V k ⧸ F.SmallCoboundaries K U V k

/-- Restriction map on cohomology `H^k(F; K) →ₗ[K] H^k_{U+V}(F; K)`. -/
def smallRestrictCohom (U V : Opens M) (k : ℕ) :
    F.FamCohom K k →ₗ[K] F.SmallFamCohom K U V k :=
  let toCyc : F.Cocycles K k →ₗ[K] F.SmallCocycles K U V k :=
    { toFun := fun φ ↦ ⟨F.smallRestrict K U V k φ.val, by
        rw [SmallCocycles, LinearMap.mem_ker, ← smallRestrict_coboundary,
          show F.coboundary K k φ.val = 0 from φ.prop, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ (F.Coboundaries K k)
    ((Submodule.mkQ (F.SmallCoboundaries K U V k)).comp toCyc)
    (by
      intro φ hφ
      cases k with
      | zero =>
        rw [Coboundaries, Submodule.mem_bot] at hφ; subst hφ; simp
      | succ k' =>
        rcases hφ with ⟨ψ, hψ⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨F.smallRestrict K U V k' ψ, by
          rw [← smallRestrict_coboundary, hψ]; rfl⟩)

open Classical in
/-- Pullback of a `(U, V)`-small cochain along Hatcher's `ρ`: `C^k_{U+V}(F; K) →ₗ[K] C^k(F; K)`. -/
def hatcherRhoDual {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    F.SmallCochain K U V k →ₗ[K] F.Cochain K k where
  toFun ψ σ :=
    F.evalChain K (F.hatcherRho hUV k (Finsupp.single σ 1))
      (fun τ ↦ if h : IsSmallSimplex U V τ.val then ψ ⟨τ, h⟩ else 0)
  map_add' ψ₁ ψ₂ := funext fun σ ↦ by
    have hEq : (fun τ : F.Simplex k ↦
          if h : IsSmallSimplex U V τ.val then (ψ₁ + ψ₂) ⟨τ, h⟩ else 0) =
        (fun τ : F.Simplex k ↦ if h : IsSmallSimplex U V τ.val then ψ₁ ⟨τ, h⟩ else 0) +
        (fun τ : F.Simplex k ↦ if h : IsSmallSimplex U V τ.val then ψ₂ ⟨τ, h⟩ else 0) := by
      funext τ; by_cases h : IsSmallSimplex U V τ.val
      · simp only [h, ↓reduceDIte, Pi.add_apply]
      · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
    rw [hEq, evalChain_cochain_add]; rfl
  map_smul' a ψ := funext fun σ ↦ by
    have hEq : (fun τ : F.Simplex k ↦ if h : IsSmallSimplex U V τ.val then (a • ψ) ⟨τ, h⟩ else 0) =
        a • (fun τ : F.Simplex k ↦ if h : IsSmallSimplex U V τ.val then ψ ⟨τ, h⟩ else 0) := by
      funext τ; by_cases h : IsSmallSimplex U V τ.val
      · simp only [h, ↓reduceDIte, Pi.smul_apply]
      · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero]
    rw [hEq, evalChain_cochain_smul]; rfl

/-- Dual of Hatcher's homotopy `D`: `C^{k+1}(F; K) →ₗ[K] C^k(F; K)`. -/
def hatcherDDual {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    F.Cochain K (k + 1) →ₗ[K] F.Cochain K k where
  toFun φ σ := F.evalChain K (F.hatcherD hUV k (Finsupp.single σ 1)) φ
  map_add' _ _ := funext fun _ ↦ evalChain_cochain_add F K _ _ _
  map_smul' _ _ := funext fun _ ↦ evalChain_cochain_smul F K _ _ _

lemma evalChain_congr_support {k : ℕ} (c : F.Chain k) {φ₁ φ₂ : F.Cochain K k}
    (h : ∀ σ ∈ c.support, φ₁ σ = φ₂ σ) :
    F.evalChain K c φ₁ = F.evalChain K c φ₂ := by
  simp only [evalChain, Finsupp.sum]
  exact Finset.sum_congr rfl fun σ hσ ↦ congrArg _ (h σ hσ)

lemma evalChain_hatcherRho_ext {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : F.Chain k) (ψ : F.SmallCochain K U V k) :
    open Classical in
    F.evalChain K (F.hatcherRho hUV k c)
      (fun τ ↦ if h : IsSmallSimplex U V τ.val then ψ ⟨τ, h⟩ else 0) =
      F.evalChain K c (F.hatcherRhoDual K hUV k ψ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalChain]
  | add x y hx hy => rw [map_add, evalChain_add, evalChain_add, hx, hy]
  | single σ n =>
    have hsm : Finsupp.single σ n = n • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, evalChain_smul, evalChain_smul]; congr 1
    rw [evalChain_single, Int.cast_one, one_mul]; rfl

lemma evalChain_hatcherD {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : F.Chain k) (φ : F.Cochain K (k + 1)) :
    F.evalChain K (F.hatcherD hUV k c) φ = F.evalChain K c (F.hatcherDDual K hUV k φ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalChain]
  | add x y hx hy => rw [map_add, evalChain_add, evalChain_add, hx, hy]
  | single σ n =>
    have hsm : Finsupp.single σ n = n • Finsupp.single σ 1 := by simp
    rw [hsm, map_smul, evalChain_smul, evalChain_smul]; congr 1
    rw [evalChain_single, Int.cast_one, one_mul]; rfl

/-- `smallRestrict ∘ hatcherRhoDual = id` strictly on cochains! -/
lemma smallRestrict_hatcherRhoDual {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (ψ : F.SmallCochain K U V k) :
    F.smallRestrict K U V k (F.hatcherRhoDual K hUV k ψ) = ψ := by
  funext σ
  change F.evalChain K (F.hatcherRho hUV k (Finsupp.single σ.val 1)) _ = ψ σ
  rw [F.hatcherRho_eq_self_of_small hUV σ.prop, evalChain_single, Int.cast_one, one_mul]
  simp [σ.prop]

/-- `hatcherRhoDual` is a cochain map: `d ∘ ρ^* = ρ^* ∘ d`. -/
lemma coboundary_hatcherRhoDual {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (ψ : F.SmallCochain K U V k) :
    F.coboundary K k (F.hatcherRhoDual K hUV k ψ) =
      F.hatcherRhoDual K hUV (k + 1) (F.smallCoboundary K U V k ψ) := by
  open Classical in
  funext σ
  let extψ : F.Cochain K k := fun τ ↦ if h : IsSmallSimplex U V τ.val then ψ ⟨τ, h⟩ else 0
  let extdψ : F.Cochain K (k + 1) :=
    fun τ ↦ if h : IsSmallSimplex U V τ.val then (F.smallCoboundary K U V k ψ) ⟨τ, h⟩ else 0
  have h1 : (F.coboundary K k (F.hatcherRhoDual K hUV k ψ)) σ =
      F.evalChain K (F.bd k (Finsupp.single σ 1)) (F.hatcherRhoDual K hUV k ψ) := by
    rw [evalChain_bd, evalChain_single, Int.cast_one, one_mul]
  rw [h1, ← F.evalChain_hatcherRho_ext K hUV k (F.bd k (Finsupp.single σ 1)) ψ,
    ← F.bd_hatcherRho hUV k (Finsupp.single σ 1), evalChain_bd]
  change F.evalChain K (F.hatcherRho hUV (k + 1) (Finsupp.single σ 1)) (F.coboundary K k extψ) =
    F.evalChain K (F.hatcherRho hUV (k + 1) (Finsupp.single σ 1)) extdψ
  refine F.evalChain_congr_support K _ fun τ hτ ↦ ?_
  have hsmall := F.hatcherRho_support_small hUV σ hτ
  dsimp only [extdψ, coboundary, smallCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hsmall, ↓reduceDIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface_small : IsSmallSimplex U V (F.face i τ).val := by
    have hEq : (F.face i τ).val =
        affCompSimplex τ.val (idAffSimplex (k + 1) ∘ i.succAbove) :=
      (affCompSimplex_face τ.val i).symm
    rw [hEq]; exact isSmallSimplex_affComp_of_range_subset hsmall
  dsimp only [extψ]; simp only [hface_small, ↓reduceDIte]; rfl

/-- Cochain homotopy equations for `hatcherRhoDual ∘ smallRestrict - id`. -/
lemma hatcherRhoDual_smallRestrict_zero {U V : Opens M} (hUV : U ⊔ V = ⊤) (φ : F.Cochain K 0) :
    F.hatcherRhoDual K hUV 0 (F.smallRestrict K U V 0 φ) - φ =
      F.hatcherDDual K hUV 0 (F.coboundary K 0 φ) := by
  open Classical in
  funext σ
  have hcongr : (F.hatcherRhoDual K hUV 0 (F.smallRestrict K U V 0 φ)) σ =
      F.evalChain K (F.hatcherRho hUV 0 (Finsupp.single σ 1)) φ := by
    refine F.evalChain_congr_support K _ fun τ hτ ↦ ?_
    have hsmall := F.hatcherRho_support_small hUV σ hτ
    simp [smallRestrict, hsmall]
  change (F.hatcherRhoDual K hUV 0 (F.smallRestrict K U V 0 φ)) σ - φ σ =
    F.evalChain K (F.hatcherD hUV 0 (Finsupp.single σ 1)) (F.coboundary K 0 φ)
  rw [hcongr, ← evalChain_bd, F.bd_hatcherD_zero hUV, evalChain_sub, evalChain_single,
    Int.cast_one, one_mul]

lemma hatcherRhoDual_smallRestrict_succ {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (φ : F.Cochain K (k + 1)) :
    F.hatcherRhoDual K hUV (k + 1) (F.smallRestrict K U V (k + 1) φ) - φ =
      F.hatcherDDual K hUV (k + 1) (F.coboundary K (k + 1) φ) +
        F.coboundary K k (F.hatcherDDual K hUV k φ) := by
  open Classical in
  funext σ
  have hcongr : (F.hatcherRhoDual K hUV (k + 1) (F.smallRestrict K U V (k + 1) φ)) σ =
      F.evalChain K (F.hatcherRho hUV (k + 1) (Finsupp.single σ 1)) φ := by
    refine F.evalChain_congr_support K _ fun τ hτ ↦ ?_
    have hsmall := F.hatcherRho_support_small hUV σ hτ
    simp [smallRestrict, hsmall]
  have h2 : (F.coboundary K k (F.hatcherDDual K hUV k φ)) σ =
      F.evalChain K (F.hatcherD hUV k (F.bd k (Finsupp.single σ 1))) φ := by
    rw [F.evalChain_hatcherD K hUV k, evalChain_bd, evalChain_single, Int.cast_one, one_mul]
  change (F.hatcherRhoDual K hUV (k + 1) (F.smallRestrict K U V (k + 1) φ)) σ - φ σ =
    F.evalChain K (F.hatcherD hUV (k + 1) (Finsupp.single σ 1)) (F.coboundary K (k + 1) φ) +
      (F.coboundary K k (F.hatcherDDual K hUV k φ)) σ
  rw [hcongr, h2, ← evalChain_bd, ← evalChain_add, F.bd_hatcherD_succ hUV, evalChain_sub,
    evalChain_single, Int.cast_one, one_mul]

/-- **Universal Small-Simplices Excision Isomorphism**:
for ANY `SimplexFamily F`, ANY field `K`, and ANY open cover `U ⊔ V = ⊤` of `M`, restricting
cochains to `(U, V)`-small simplices induces an isomorphism on cohomology in ALL degrees! -/
theorem smallRestrictCohom_bijective {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective (F.smallRestrictCohom K U V k) := by
  let invToCyc : F.SmallCocycles K U V k →ₗ[K] F.Cocycles K k :=
    { toFun := fun ψ ↦ ⟨F.hatcherRhoDual K hUV k ψ.val, by
        rw [Cocycles, LinearMap.mem_ker, F.coboundary_hatcherRhoDual K hUV k,
          show F.smallCoboundary K U V k ψ.val = 0 from ψ.prop, map_zero]⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by apply Subtype.ext; exact map_smul _ _ _ }
  let invMap : F.SmallFamCohom K U V k →ₗ[K] F.FamCohom K k :=
    Submodule.liftQ (F.SmallCoboundaries K U V k)
      ((Submodule.mkQ (F.Coboundaries K k)).comp invToCyc)
      (by
        intro ψ hψ
        cases k with
        | zero =>
          rw [SmallCoboundaries, Submodule.mem_bot] at hψ; subst hψ; simp
        | succ k' =>
          rcases hψ with ⟨η, hη⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨F.hatcherRhoDual K hUV k' η, by
            rw [F.coboundary_hatcherRhoDual K hUV k', hη]; rfl⟩)
  have hright : Function.RightInverse invMap (F.smallRestrictCohom K U V k) := fun y ↦ by
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk ψ
    congr 1; apply Subtype.ext; exact F.smallRestrict_hatcherRhoDual K hUV k ψ.val
  have hleft : Function.LeftInverse invMap (F.smallRestrictCohom K U V k) := fun x ↦ by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk φ
    rw [Submodule.Quotient.eq]
    cases k with
    | zero =>
      rw [Coboundaries, Submodule.mem_bot]
      apply Subtype.ext
      change F.hatcherRhoDual K hUV 0 (F.smallRestrict K U V 0 φ.val) - φ.val = 0
      rw [F.hatcherRhoDual_smallRestrict_zero K hUV φ.val,
        show F.coboundary K 0 φ.val = 0 from φ.prop, map_zero]
    | succ k' =>
      exact ⟨F.hatcherDDual K hUV k' φ.val, by
        change F.coboundary K k' (F.hatcherDDual K hUV k' φ.val) =
          F.hatcherRhoDual K hUV (k' + 1) (F.smallRestrict K U V (k' + 1) φ.val) - φ.val
        rw [F.hatcherRhoDual_smallRestrict_succ K hUV k' φ.val,
          show F.coboundary K (k' + 1) φ.val = 0 from φ.prop, map_zero, zero_add]⟩
  exact ⟨hleft.injective, hright.surjective⟩

end GenericExcision

end SimplexFamily

/-- The `SimplexFamily` of ALL continuous singular simplices on `M`. -/
def contSimplexFamily (M : Type u) [TopologicalSpace M] : SimplexFamily M where
  isMem _ _ := True
  affComp_mem _ _ := trivial

/-- The `SimplexFamily` of `C^∞` smooth singular simplices on a real manifold `M`. -/
def smoothSimplexFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    SimplexFamily M where
  isMem k σ := IsRealSmoothSimplex E M k σ
  affComp_mem hσ v := isRealSmoothSimplex_affComp hσ v

/-- Canonical `ℂ`-linear isomorphism identifying `RealSmoothSingularCohomology E M k` with
`(smoothSimplexFamily E M).FamCohom ℂ k` (definitionally identical!). -/
def realSmoothSingularCohomologyEquivFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (k : ℕ) :
    RealSmoothSingularCohomology E M k ≃ₗ[ℂ] (smoothSimplexFamily E M).FamCohom ℂ k :=
  LinearEquiv.refl ℂ _

/-- Canonical `ℚ`-linear isomorphism identifying `SingularCohomologyGroup (TopCat.of M) k` with
`(contSimplexFamily M).FamCohom ℚ k`. -/
def singularCohomologyGroupEquivFamily (M : Type u) [TopologicalSpace M] (k : ℕ) :
    SingularCohomologyGroup (TopCat.of M) k ≃ₗ[ℚ] (contSimplexFamily M).FamCohom ℚ k :=
  let toCocycle : singularCocycles (TopCat.of M) k ≃ₗ[ℚ] (contSimplexFamily M).Cocycles ℚ k :=
    { toFun := fun φ ↦ ⟨fun σ ↦ φ.val σ.val, by
        rw [SimplexFamily.Cocycles, LinearMap.mem_ker]
        funext σ
        exact congrFun (show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop) σ.val⟩
      invFun := fun ψ ↦ ⟨fun σ ↦ ψ.val ⟨σ, trivial⟩, by
        rw [singularCocycles, LinearMap.mem_ker]
        funext σ
        exact congrFun (show (contSimplexFamily M).coboundary ℚ k ψ.val = 0 from ψ.prop)
          ⟨σ, trivial⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : SingularCohomologyGroup (TopCat.of M) k →ₗ[ℚ] (contSimplexFamily M).FamCohom ℚ k :=
    Submodule.liftQ (singularCoboundaries (TopCat.of M) k)
      ((Submodule.mkQ ((contSimplexFamily M).Coboundaries ℚ k)).comp toCocycle.toLinearMap)
      (by
        intro φ hφ
        cases k with
        | zero =>
          rw [singularCoboundaries, Submodule.mem_bot] at hφ; subst hφ; simp
        | succ k' =>
          rcases hφ with ⟨η, hη⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨fun σ ↦ η σ.val, funext fun σ ↦ congrFun hη σ.val⟩)
  let bwd : (contSimplexFamily M).FamCohom ℚ k →ₗ[ℚ] SingularCohomologyGroup (TopCat.of M) k :=
    Submodule.liftQ ((contSimplexFamily M).Coboundaries ℚ k)
      ((Submodule.mkQ (singularCoboundaries (TopCat.of M) k)).comp toCocycle.symm.toLinearMap)
      (by
        intro ψ hψ
        cases k with
        | zero =>
          rw [SimplexFamily.Coboundaries, Submodule.mem_bot] at hψ; subst hψ; simp
        | succ k' =>
          rcases hψ with ⟨η, hη⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨fun σ ↦ η ⟨σ, trivial⟩, funext fun σ ↦ congrFun hη ⟨σ, trivial⟩⟩)
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; intro y
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl)
    (by
      apply LinearMap.ext; intro x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- **Small-Simplices Excision for Smooth Singular Cohomology (`ℂ`)**. -/
theorem smoothSmallRestrictCohom_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k) :=
  (smoothSimplexFamily E M).smallRestrictCohom_bijective ℂ hUV k

/-- **Small-Simplices Excision for Rational Singular Cohomology (`ℚ`)**. -/
theorem contSmallRestrictCohom_bijective {M : Type u} [TopologicalSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective ((contSimplexFamily M).smallRestrictCohom ℚ U V k) :=
  (contSimplexFamily M).smallRestrictCohom_bijective ℚ hUV k

-- === SECTION 3: Abstract Chain Complexes, Snake Lemma, Five Lemma, and Mayer–Vietoris ===

-- === SECTION 3A: Short Exact Sequences, Long Exact Cohomology Sequence, and Algebraic Five Lemma ===

/-- A `ℕ`-graded cochain complex over a field `K`. -/
structure SimpleCochainComplex (K : Type*) [Field K] where
  obj : ℕ → Type*
  [addCommGroup : ∀ k, AddCommGroup (obj k)]
  [module : ∀ k, Module K (obj k)]
  d : ∀ k, obj k →ₗ[K] obj (k + 1)
  d_comp_d : ∀ k x, d (k + 1) (d k x) = 0

attribute [instance] SimpleCochainComplex.addCommGroup SimpleCochainComplex.module

namespace SimpleCochainComplex

variable {K : Type*} [Field K] (A : SimpleCochainComplex K)

/-- `k`-cocycles `ker d^k`. -/
abbrev Z (k : ℕ) : Submodule K (A.obj k) := LinearMap.ker (A.d k)

/-- `k`-coboundaries inside `k`-cocycles (`⊥` in degree `0`, `im d^{k-1}` in degree `k`). -/
def B (k : ℕ) : Submodule K (A.Z k) :=
  match k with
  | 0 => ⊥
  | k' + 1 => (LinearMap.range (A.d k')).comap (A.Z (k' + 1)).subtype

/-- Degree-`k` cohomology `H^k(A) = Z^k(A) / B^k(A)`. -/
abbrev H (k : ℕ) : Type _ := A.Z k ⧸ A.B k

/-- Form the cohomology class `[x] ∈ H^k(A)` of a `k`-cocycle `x`. -/
def mkClass {k : ℕ} (x : A.obj k) (hx : A.d k x = 0) : A.H k :=
  Submodule.Quotient.mk ⟨x, LinearMap.mem_ker.mpr hx⟩

lemma mk_eq_mkClass {k : ℕ} (z : A.Z k) :
    Submodule.Quotient.mk z = A.mkClass z.val (LinearMap.mem_ker.mp z.prop) := rfl

lemma mkClass_eq_zero_zero {x : A.obj 0} (hx : A.d 0 x = 0) :
    A.mkClass x hx = 0 ↔ x = 0 := by
  dsimp [mkClass]
  rw [Submodule.Quotient.mk_eq_zero, B, Submodule.mem_bot, Subtype.ext_iff]
  rfl

lemma mkClass_eq_zero_succ {k : ℕ} {x : A.obj (k + 1)} (hx : A.d (k + 1) x = 0) :
    A.mkClass x hx = 0 ↔ ∃ y : A.obj k, A.d k y = x := by
  dsimp [mkClass]
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

lemma mkClass_eq_iff_zero {x₁ x₂ : A.obj 0} (hx₁ : A.d 0 x₁ = 0) (hx₂ : A.d 0 x₂ = 0) :
    A.mkClass x₁ hx₁ = A.mkClass x₂ hx₂ ↔ x₁ = x₂ := by
  dsimp [mkClass]
  rw [Submodule.Quotient.eq, B, Submodule.mem_bot, sub_eq_zero, Subtype.ext_iff]

lemma mkClass_eq_iff_succ {k : ℕ} {x₁ x₂ : A.obj (k + 1)}
    (hx₁ : A.d (k + 1) x₁ = 0) (hx₂ : A.d (k + 1) x₂ = 0) :
    A.mkClass x₁ hx₁ = A.mkClass x₂ hx₂ ↔ ∃ y : A.obj k, A.d k y = x₁ - x₂ := by
  dsimp [mkClass]
  rw [Submodule.Quotient.eq]
  rfl

lemma mkClass_add {k : ℕ} {x₁ x₂ : A.obj k} (hx₁ : A.d k x₁ = 0) (hx₂ : A.d k x₂ = 0) :
    A.mkClass (x₁ + x₂) (by rw [map_add, hx₁, hx₂, add_zero]) =
      A.mkClass x₁ hx₁ + A.mkClass x₂ hx₂ := rfl

lemma mkClass_smul {k : ℕ} (c : K) {x : A.obj k} (hx : A.d k x = 0) :
    A.mkClass (c • x) (by rw [map_smul, hx, smul_zero]) = c • A.mkClass x hx := rfl

end SimpleCochainComplex

/-- Morphism of `SimpleCochainComplex K`s. -/
structure SimpleCochainHom {K : Type*} [Field K] (A B : SimpleCochainComplex K) where
  f : ∀ k, A.obj k →ₗ[K] B.obj k
  comm : ∀ k x, B.d k (f k x) = f (k + 1) (A.d k x)

namespace SimpleCochainHom

variable {K : Type*} [Field K] {A B C : SimpleCochainComplex K}

/-- Induced linear map on degree-`k` cohomology `H^k(A) →ₗ[K] H^k(B)`. -/
def cohom (φ : SimpleCochainHom A B) (k : ℕ) : A.H k →ₗ[K] B.H k :=
  let toZ : A.Z k →ₗ[K] B.Z k :=
    { toFun := fun x ↦ ⟨φ.f k x.val, by
        rw [SimpleCochainComplex.Z, LinearMap.mem_ker, φ.comm,
          show A.d k x.val = 0 from x.prop, map_zero]⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by apply Subtype.ext; exact map_smul _ _ _ }
  Submodule.liftQ (A.B k) ((Submodule.mkQ (B.B k)).comp toZ)
    (by
      intro x hx
      cases k with
      | zero =>
        rw [SimpleCochainComplex.B, Submodule.mem_bot] at hx; subst hx; simp
      | succ k' =>
        rcases hx with ⟨y, hy⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨φ.f k' y, by rw [φ.comm, hy]; rfl⟩)

lemma cohom_mk (φ : SimpleCochainHom A B) {k : ℕ} (x : A.obj k) (hx : A.d k x = 0) :
    φ.cohom k (A.mkClass x hx) =
      B.mkClass (φ.f k x) (by rw [φ.comm, hx, map_zero]) := rfl

end SimpleCochainHom

/-- A short exact sequence `0 → A → B → C → 0` of `SimpleCochainComplex K`s. -/
structure SimpleCochainSES {K : Type*} [Field K] (A B C : SimpleCochainComplex K) where
  i : SimpleCochainHom A B
  p : SimpleCochainHom B C
  i_inj : ∀ k, Function.Injective (i.f k)
  p_surj : ∀ k, Function.Surjective (p.f k)
  exact : ∀ k, Function.Exact (i.f k) (p.f k)

namespace SimpleCochainSES

variable {K : Type*} [Field K] {A B C : SimpleCochainComplex K} (S : SimpleCochainSES A B C)

/-- Snake lemma lift: for any `c ∈ Z^k(C)` and `b ∈ B^k` with `p b = c`, there is a unique
`a ∈ Z^{k+1}(A)` with `i a = d b`. -/
lemma exists_snakeLift {k : ℕ} (c : C.obj k) (hc : C.d k c = 0) (b : B.obj k)
    (hb : S.p.f k b = c) :
    ∃ a : A.obj (k + 1), S.i.f (k + 1) a = B.d k b ∧ A.d (k + 1) a = 0 := by
  have hpdb : S.p.f (k + 1) (B.d k b) = 0 := by
    rw [← S.p.comm, hb, hc]
  obtain ⟨a, ha⟩ := (S.exact (k + 1) (B.d k b)).mp hpdb
  refine ⟨a, ha, S.i_inj (k + 2) ?_⟩
  rw [← S.i.comm, ha, B.d_comp_d, map_zero]

/-- The cohomology class `[a] ∈ H^{k+1}(A)` produced by the snake lift is independent of the choice
of lift `b`. -/
lemma snakeLift_wellDefined {k : ℕ} {c : C.obj k} {b₁ b₂ : B.obj k}
    (hb₁ : S.p.f k b₁ = c) (hb₂ : S.p.f k b₂ = c)
    {a₁ a₂ : A.obj (k + 1)} (ha₁ : S.i.f (k + 1) a₁ = B.d k b₁)
    (ha₂ : S.i.f (k + 1) a₂ = B.d k b₂)
    (hd₁ : A.d (k + 1) a₁ = 0) (hd₂ : A.d (k + 1) a₂ = 0) :
    A.mkClass a₁ hd₁ = A.mkClass a₂ hd₂ := by
  rw [A.mkClass_eq_iff_succ hd₁ hd₂]
  have hp0 : S.p.f k (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
  obtain ⟨a₀, ha₀⟩ := (S.exact k (b₁ - b₂)).mp hp0
  refine ⟨a₀, S.i_inj (k + 1) ?_⟩
  rw [← S.i.comm, ha₀, map_sub, map_sub, ha₁, ha₂]

/-- Connecting homomorphism `δ^k : H^k(C) →ₗ[K] H^{k+1}(A)` of a short exact sequence of cochain
complexes (Snake Lemma). -/
def δ (k : ℕ) : C.H k →ₗ[K] A.H (k + 1) :=
  let liftVal : C.Z k → A.H (k + 1) := fun z ↦
    let b := Classical.choose (S.p_surj k z.val)
    let hb := Classical.choose_spec (S.p_surj k z.val)
    let h := S.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b hb
    A.mkClass (Classical.choose h) (Classical.choose_spec h).2
  have hlift_spec : ∀ (z : C.Z k) (b : B.obj k) (_ : S.p.f k b = z.val)
      (a : A.obj (k + 1)) (_ : S.i.f (k + 1) a = B.d k b) (hd : A.d (k + 1) a = 0),
      liftVal z = A.mkClass a hd := fun z b hb a ha hd ↦ by
    dsimp only [liftVal]
    let b₀ := Classical.choose (S.p_surj k z.val)
    have hb₀ : S.p.f k b₀ = z.val := Classical.choose_spec (S.p_surj k z.val)
    have h₀ := S.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b₀ hb₀
    exact S.snakeLift_wellDefined hb₀ hb (Classical.choose_spec h₀).1 ha
      (Classical.choose_spec h₀).2 hd
  let toZ : C.Z k →ₗ[K] A.H (k + 1) :=
    { toFun := liftVal
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨b₁, hb₁⟩ := S.p_surj k z₁.val
        obtain ⟨b₂, hb₂⟩ := S.p_surj k z₂.val
        obtain ⟨a₁, ha₁, hd₁⟩ := S.exists_snakeLift z₁.val (LinearMap.mem_ker.mp z₁.prop) b₁ hb₁
        obtain ⟨a₂, ha₂, hd₂⟩ := S.exists_snakeLift z₂.val (LinearMap.mem_ker.mp z₂.prop) b₂ hb₂
        rw [hlift_spec z₁ b₁ hb₁ a₁ ha₁ hd₁, hlift_spec z₂ b₂ hb₂ a₂ ha₂ hd₂,
          ← A.mkClass_add hd₁ hd₂]
        exact hlift_spec (z₁ + z₂) (b₁ + b₂) (by rw [map_add, hb₁, hb₂]; rfl) (a₁ + a₂)
          (by rw [map_add, map_add, ha₁, ha₂]) _
      map_smul' := fun r z ↦ by
        obtain ⟨b, hb⟩ := S.p_surj k z.val
        obtain ⟨a, ha, hd⟩ := S.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b hb
        rw [hlift_spec z b hb a ha hd, RingHom.id_apply, ← A.mkClass_smul r hd]
        exact hlift_spec (r • z) (r • b) (by rw [map_smul, hb]; rfl) (r • a)
          (by rw [map_smul, map_smul, ha]) _ }
  Submodule.liftQ (C.B k) toZ (by
    intro z hz
    cases k with
    | zero =>
      rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz; simp
    | succ k' =>
      rcases hz with ⟨c₀, hc₀⟩
      obtain ⟨b₀, hb₀⟩ := S.p_surj k' c₀
      have hb : S.p.f (k' + 1) (B.d k' b₀) = z.val := by rw [← S.p.comm, hb₀]; exact hc₀
      have ha0 : S.i.f (k' + 2) 0 = B.d (k' + 1) (B.d k' b₀) := by rw [map_zero, B.d_comp_d]
      change liftVal z = 0
      rw [hlift_spec z (B.d k' b₀) hb 0 ha0 (map_zero _)]
      rfl)

lemma δ_mk {k : ℕ} {c : C.obj k} (hc : C.d k c = 0) {b : B.obj k} (hb : S.p.f k b = c)
    {a : A.obj (k + 1)} (ha : S.i.f (k + 1) a = B.d k b) (hd : A.d (k + 1) a = 0) :
    S.δ k (C.mkClass c hc) = A.mkClass a hd := by
  let b₀ := Classical.choose (S.p_surj k c)
  have hb₀ : S.p.f k b₀ = c := Classical.choose_spec (S.p_surj k c)
  have h₀ := S.exists_snakeLift c hc b₀ hb₀
  exact S.snakeLift_wellDefined hb₀ hb (Classical.choose_spec h₀).1 ha
    (Classical.choose_spec h₀).2 hd

/-- Exactness at `H^0(A)`: `H^0(i)` is injective. -/
theorem i_cohom_zero_injective : Function.Injective (S.i.cohom 0) := by
  intro x₁ x₂ hEq
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
  rw [A.mk_eq_mkClass z₁, A.mk_eq_mkClass z₂, S.i.cohom_mk, S.i.cohom_mk,
    B.mkClass_eq_iff_zero] at hEq
  have hval := S.i_inj 0 hEq
  exact congrArg Submodule.Quotient.mk (Subtype.ext hval)

/-- Exactness at `H^k(B)`: `ker H^k(p) = im H^k(i)`. -/
theorem exact_i_p (k : ℕ) : Function.Exact (S.i.cohom k) (S.p.cohom k) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro hp0
    rw [B.mk_eq_mkClass z, S.p.cohom_mk] at hp0
    cases k with
    | zero =>
      rw [C.mkClass_eq_zero_zero] at hp0
      obtain ⟨a, ha⟩ := (S.exact 0 z.val).mp hp0
      have hda : A.d 0 a = 0 := S.i_inj 1 (by
        rw [← S.i.comm, ha, show B.d 0 z.val = 0 from z.prop, map_zero])
      refine ⟨A.mkClass a hda, ?_⟩
      rw [S.i.cohom_mk, B.mk_eq_mkClass z, B.mkClass_eq_iff_zero]; exact ha
    | succ k' =>
      rw [C.mkClass_eq_zero_succ] at hp0
      obtain ⟨c₀, hc₀⟩ := hp0
      obtain ⟨b₀, hb₀⟩ := S.p_surj k' c₀
      have hp_sub : S.p.f (k' + 1) (z.val - B.d k' b₀) = 0 := by
        rw [map_sub, ← S.p.comm, hb₀, hc₀, sub_self]
      obtain ⟨a, ha⟩ := (S.exact (k' + 1) (z.val - B.d k' b₀)).mp hp_sub
      have hda : A.d (k' + 1) a = 0 := S.i_inj (k' + 2) (by
        rw [← S.i.comm, ha, map_sub, show B.d (k' + 1) z.val = 0 from z.prop, B.d_comp_d,
          sub_self, map_zero])
      refine ⟨A.mkClass a hda, ?_⟩
      rw [S.i.cohom_mk, B.mk_eq_mkClass z, B.mkClass_eq_iff_succ]
      exact ⟨-b₀, by rw [map_neg, ha]; abel⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← hx, A.mk_eq_mkClass w, S.i.cohom_mk, S.p.cohom_mk]
    have h0 : S.p.f k (S.i.f k w.val) = 0 := (S.exact k _).mpr ⟨w.val, rfl⟩
    cases k with
    | zero => rw [C.mkClass_eq_zero_zero]; exact h0
    | succ k' => rw [C.mkClass_eq_zero_succ]; exact ⟨0, by rw [map_zero, h0]⟩

/-- Exactness at `H^k(C)`: `ker δ^k = im H^k(p)`. -/
theorem exact_p_δ (k : ℕ) : Function.Exact (S.p.cohom k) (S.δ k) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro hδ0
    obtain ⟨b, hb⟩ := S.p_surj k z.val
    obtain ⟨a, ha, hda⟩ := S.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b hb
    rw [C.mk_eq_mkClass z, S.δ_mk (LinearMap.mem_ker.mp z.prop) hb ha hda,
      A.mkClass_eq_zero_succ] at hδ0
    obtain ⟨a₀, ha₀⟩ := hδ0
    have hdb : B.d k (b - S.i.f k a₀) = 0 := by
      rw [map_sub, ← ha, S.i.comm, ha₀, sub_self]
    refine ⟨B.mkClass (b - S.i.f k a₀) hdb, ?_⟩
    rw [S.p.cohom_mk, C.mk_eq_mkClass z]
    have hp_eq : S.p.f k (b - S.i.f k a₀) = z.val := by
      rw [map_sub, hb, (S.exact k _).mpr ⟨a₀, rfl⟩, sub_zero]
    cases k with
    | zero => rw [C.mkClass_eq_iff_zero]; exact hp_eq
    | succ k' => rw [C.mkClass_eq_iff_succ]; exact ⟨0, by rw [map_zero, hp_eq, sub_self]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← hx, B.mk_eq_mkClass w, S.p.cohom_mk]
    have ha0 : S.i.f (k + 1) 0 = B.d k w.val := by
      rw [map_zero, show B.d k w.val = 0 from w.prop]
    rw [S.δ_mk _ rfl ha0 (map_zero _)]
    rfl

/-- Exactness at `H^{k+1}(A)`: `ker H^{k+1}(i) = im δ^k`. -/
theorem exact_δ_i (k : ℕ) : Function.Exact (S.δ k) (S.i.cohom (k + 1)) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro hi0
    rw [A.mk_eq_mkClass z, S.i.cohom_mk, B.mkClass_eq_zero_succ] at hi0
    obtain ⟨b, hb⟩ := hi0
    have hdc : C.d k (S.p.f k b) = 0 := by
      rw [S.p.comm, hb, (S.exact (k + 1) _).mpr ⟨z.val, rfl⟩]
    refine ⟨C.mkClass (S.p.f k b) hdc, ?_⟩
    rw [A.mk_eq_mkClass z]
    exact S.δ_mk hdc rfl hb.symm (LinearMap.mem_ker.mp z.prop)
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← hx, C.mk_eq_mkClass w]
    obtain ⟨b, hb⟩ := S.p_surj k w.val
    obtain ⟨a, ha, hda⟩ := S.exists_snakeLift w.val (LinearMap.mem_ker.mp w.prop) b hb
    rw [S.δ_mk (LinearMap.mem_ker.mp w.prop) hb ha hda, S.i.cohom_mk, B.mkClass_eq_zero_succ]
    exact ⟨b, ha.symm⟩

end SimpleCochainSES

/-- Morphism of short exact sequences of cochain complexes. -/
structure SimpleCochainSESMorphism {K : Type*} [Field K]
    {A₁ B₁ C₁ A₂ B₂ C₂ : SimpleCochainComplex K}
    (S₁ : SimpleCochainSES A₁ B₁ C₁) (S₂ : SimpleCochainSES A₂ B₂ C₂) where
  α : SimpleCochainHom A₁ A₂
  β : SimpleCochainHom B₁ B₂
  γ : SimpleCochainHom C₁ C₂
  comm_i : ∀ k x, S₂.i.f k (α.f k x) = β.f k (S₁.i.f k x)
  comm_p : ∀ k x, S₂.p.f k (β.f k x) = γ.f k (S₁.p.f k x)

namespace SimpleCochainSESMorphism

variable {K : Type*} [Field K] {A₁ B₁ C₁ A₂ B₂ C₂ : SimpleCochainComplex K}
  {S₁ : SimpleCochainSES A₁ B₁ C₁} {S₂ : SimpleCochainSES A₂ B₂ C₂}
  (M : SimpleCochainSESMorphism S₁ S₂)

lemma cohom_comm_i (k : ℕ) (x : A₁.H k) :
    S₂.i.cohom k (M.α.cohom k x) = M.β.cohom k (S₁.i.cohom k x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; exact M.comm_i k z.val

lemma cohom_comm_p (k : ℕ) (x : B₁.H k) :
    S₂.p.cohom k (M.β.cohom k x) = M.γ.cohom k (S₁.p.cohom k x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; exact M.comm_p k z.val

/-- Naturality of the connecting homomorphism `δ` under SES morphisms. -/
theorem cohom_comm_δ (k : ℕ) (x : C₁.H k) :
    M.α.cohom (k + 1) (S₁.δ k x) = S₂.δ k (M.γ.cohom k x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb⟩ := S₁.p_surj k z.val
  obtain ⟨a, ha, hda⟩ := S₁.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b hb
  rw [C₁.mk_eq_mkClass z, S₁.δ_mk (LinearMap.mem_ker.mp z.prop) hb ha hda,
    M.α.cohom_mk, M.γ.cohom_mk]
  symm
  refine S₂.δ_mk _ (b := M.β.f k b) (by rw [M.comm_p, hb]) ?_ _
  rw [M.comm_i, ha, M.β.comm]

end SimpleCochainSESMorphism

/-- **First Four Lemma (Injectivity)**: in a commutative 4-term diagram with exact rows,
if `h₁` is surjective and `h₂, h₄` are injective, then `h₃` is injective. -/
theorem four_lemma_injective {K : Type*} [Field K]
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*}
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup X₃] [Module K X₃] [AddCommGroup X₄] [Module K X₄]
    [AddCommGroup Y₁] [Module K Y₁] [AddCommGroup Y₂] [Module K Y₂]
    [AddCommGroup Y₃] [Module K Y₃] [AddCommGroup Y₄] [Module K Y₄]
    {f₁ : X₁ →ₗ[K] X₂} {f₂ : X₂ →ₗ[K] X₃} {f₃ : X₃ →ₗ[K] X₄}
    {g₁ : Y₁ →ₗ[K] Y₂} {g₂ : Y₂ →ₗ[K] Y₃} {g₃ : Y₃ →ₗ[K] Y₄}
    {h₁ : X₁ →ₗ[K] Y₁} {h₂ : X₂ →ₗ[K] Y₂} {h₃ : X₃ →ₗ[K] Y₃} {h₄ : X₄ →ₗ[K] Y₄}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃)
    (hg₁₂ : Function.Exact g₁ g₂)
    (hc₁ : ∀ x, g₁ (h₁ x) = h₂ (f₁ x))
    (hc₂ : ∀ x, g₂ (h₂ x) = h₃ (f₂ x))
    (hc₃ : ∀ x, g₃ (h₃ x) = h₄ (f₃ x))
    (hh₁ : Function.Surjective h₁) (hh₂ : Function.Injective h₂)
    (hh₄ : Function.Injective h₄) :
    Function.Injective h₃ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hf₃x : f₃ x = 0 := hh₄ (by rw [← hc₃, hx, map_zero, map_zero])
  obtain ⟨x₂, rfl⟩ := (hf₂₃ x).mp hf₃x
  have hg₂ : g₂ (h₂ x₂) = 0 := by rw [hc₂, hx]
  obtain ⟨y₁, hy₁⟩ := (hg₁₂ (h₂ x₂)).mp hg₂
  obtain ⟨x₁, rfl⟩ := hh₁ y₁
  rw [hc₁] at hy₁
  have hx₂_eq : f₁ x₁ = x₂ := hh₂ hy₁
  rw [← hx₂_eq]
  exact (hf₁₂ (f₁ x₁)).mpr ⟨x₁, rfl⟩

/-- **Second Four Lemma (Surjectivity)**: in a commutative 4-term diagram with exact rows,
if `h₁, h₃` are surjective and `h₄` is injective, then `h₂` is surjective. -/
theorem four_lemma_surjective {K : Type*} [Field K]
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Type*}
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup X₃] [Module K X₃] [AddCommGroup X₄] [Module K X₄]
    [AddCommGroup Y₁] [Module K Y₁] [AddCommGroup Y₂] [Module K Y₂]
    [AddCommGroup Y₃] [Module K Y₃] [AddCommGroup Y₄] [Module K Y₄]
    {f₁ : X₁ →ₗ[K] X₂} {f₂ : X₂ →ₗ[K] X₃} {f₃ : X₃ →ₗ[K] X₄}
    {g₁ : Y₁ →ₗ[K] Y₂} {g₂ : Y₂ →ₗ[K] Y₃} {g₃ : Y₃ →ₗ[K] Y₄}
    {h₁ : X₁ →ₗ[K] Y₁} {h₂ : X₂ →ₗ[K] Y₂} {h₃ : X₃ →ₗ[K] Y₃} {h₄ : X₄ →ₗ[K] Y₄}
    (hf₂₃ : Function.Exact f₂ f₃)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃)
    (hc₁ : ∀ x, g₁ (h₁ x) = h₂ (f₁ x))
    (hc₂ : ∀ x, g₂ (h₂ x) = h₃ (f₂ x))
    (hc₃ : ∀ x, g₃ (h₃ x) = h₄ (f₃ x))
    (hh₁ : Function.Surjective h₁) (hh₃ : Function.Surjective h₃)
    (hh₄ : Function.Injective h₄) :
    Function.Surjective h₂ := by
  intro y₂
  obtain ⟨x₃, hx₃⟩ := hh₃ (g₂ y₂)
  have hf₃x : f₃ x₃ = 0 := hh₄ (by
    rw [← hc₃, hx₃, (hg₂₃ (g₂ y₂)).mpr ⟨y₂, rfl⟩, map_zero])
  obtain ⟨x₂, rfl⟩ := (hf₂₃ x₃).mp hf₃x
  have hg₂_sub : g₂ (y₂ - h₂ x₂) = 0 := by rw [map_sub, hc₂, hx₃, sub_self]
  obtain ⟨y₁, hy₁⟩ := (hg₁₂ (y₂ - h₂ x₂)).mp hg₂_sub
  obtain ⟨x₁, rfl⟩ := hh₁ y₁
  rw [hc₁] at hy₁
  refine ⟨x₂ + f₁ x₁, ?_⟩
  rw [map_add, hy₁]; abel

/-- **Algebraic Five Lemma**: in a commutative 5-term ladder with exact rows, if `h₁` is
surjective, `h₂, h₄` are bijective, and `h₅` is injective, then `h₃` is bijective! -/
theorem five_lemma_bijective {K : Type*} [Field K]
    {X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Y₅ : Type*}
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup X₃] [Module K X₃] [AddCommGroup X₄] [Module K X₄]
    [AddCommGroup X₅] [Module K X₅]
    [AddCommGroup Y₁] [Module K Y₁] [AddCommGroup Y₂] [Module K Y₂]
    [AddCommGroup Y₃] [Module K Y₃] [AddCommGroup Y₄] [Module K Y₄]
    [AddCommGroup Y₅] [Module K Y₅]
    {f₁ : X₁ →ₗ[K] X₂} {f₂ : X₂ →ₗ[K] X₃} {f₃ : X₃ →ₗ[K] X₄} {f₄ : X₄ →ₗ[K] X₅}
    {g₁ : Y₁ →ₗ[K] Y₂} {g₂ : Y₂ →ₗ[K] Y₃} {g₃ : Y₃ →ₗ[K] Y₄} {g₄ : Y₄ →ₗ[K] Y₅}
    {h₁ : X₁ →ₗ[K] Y₁} {h₂ : X₂ →ₗ[K] Y₂} {h₃ : X₃ →ₗ[K] Y₃}
    {h₄ : X₄ →ₗ[K] Y₄} {h₅ : X₅ →ₗ[K] Y₅}
    (hf₁₂ : Function.Exact f₁ f₂) (hf₂₃ : Function.Exact f₂ f₃) (hf₃₄ : Function.Exact f₃ f₄)
    (hg₁₂ : Function.Exact g₁ g₂) (hg₂₃ : Function.Exact g₂ g₃) (hg₃₄ : Function.Exact g₃ g₄)
    (hc₁ : ∀ x, g₁ (h₁ x) = h₂ (f₁ x))
    (hc₂ : ∀ x, g₂ (h₂ x) = h₃ (f₂ x))
    (hc₃ : ∀ x, g₃ (h₃ x) = h₄ (f₃ x))
    (hc₄ : ∀ x, g₄ (h₄ x) = h₅ (f₄ x))
    (hh₁ : Function.Surjective h₁) (hh₂ : Function.Bijective h₂)
    (hh₄ : Function.Bijective h₄) (hh₅ : Function.Injective h₅) :
    Function.Bijective h₃ :=
  ⟨four_lemma_injective hf₁₂ hf₂₃ hg₁₂ hc₁ hc₂ hc₃ hh₁ hh₂.1 hh₄.1,
   four_lemma_surjective hf₃₄ hg₂₃ hg₃₄ hc₂ hc₃ hc₄ hh₂.2 hh₄.2 hh₅⟩

/-- **Five Lemma for Morphisms of Short Exact Sequences of Cochain Complexes**:
if `β` and `γ` induce cohomology isomorphisms in ALL degrees, then so does `α`! -/
theorem SimpleCochainSESMorphism.bijective_of_sides {K : Type*} [Field K]
    {A₁ B₁ C₁ A₂ B₂ C₂ : SimpleCochainComplex K}
    {S₁ : SimpleCochainSES A₁ B₁ C₁} {S₂ : SimpleCochainSES A₂ B₂ C₂}
    (M : SimpleCochainSESMorphism S₁ S₂)
    (hβ : ∀ k, Function.Bijective (M.β.cohom k))
    (hγ : ∀ k, Function.Bijective (M.γ.cohom k)) (k : ℕ) :
    Function.Bijective (M.α.cohom k) := by
  cases k with
  | zero =>
    constructor
    · intro x₁ x₂ hEq
      apply S₁.i_cohom_zero_injective
      apply (hβ 0).1
      rw [← M.cohom_comm_i 0, ← M.cohom_comm_i 0, hEq]
    · intro y₂
      obtain ⟨b₁, hb₁⟩ := (hβ 0).2 (S₂.i.cohom 0 y₂)
      have hp1 : S₁.p.cohom 0 b₁ = 0 := (hγ 0).1 (by
        rw [← M.cohom_comm_p 0, hb₁, (S₂.exact_i_p 0 _).mpr ⟨y₂, rfl⟩, map_zero])
      obtain ⟨a₁, ha₁⟩ := (S₁.exact_i_p 0 b₁).mp hp1
      refine ⟨a₁, S₂.i_cohom_zero_injective ?_⟩
      rw [M.cohom_comm_i 0, ha₁, hb₁]
  | succ k' =>
    exact five_lemma_bijective
      (S₁.exact_p_δ k') (S₁.exact_δ_i k') (S₁.exact_i_p (k' + 1))
      (S₂.exact_p_δ k') (S₂.exact_δ_i k') (S₂.exact_i_p (k' + 1))
      (M.cohom_comm_p k') (fun x ↦ (M.cohom_comm_δ k' x).symm)
      (M.cohom_comm_i (k' + 1)) (M.cohom_comm_p (k' + 1))
      (hβ k').2 (hγ k') (hβ (k' + 1)) (hγ (k' + 1)).1

/-- **Complexified Five Lemma (`ℚ`-SES → `ℂ`-SES via `Module.Flat.lTensor_exact`)**:
given a `ℚ`-SES `S₁`, a `ℂ`-SES `S₂`, and additive maps `fA, fB, fC` commuting with `d, i, p`
whose `ℂ`-linear extensions on cohomology are bijective on `B` and `C` in all degrees,
the `ℂ`-linear extension on `A` is bijective in all degrees! -/
theorem complexified_SES_fiveLemma
    {A₁ B₁ C₁ : SimpleCochainComplex ℚ} {A₂ B₂ C₂ : SimpleCochainComplex ℂ}
    (S₁ : SimpleCochainSES A₁ B₁ C₁) (S₂ : SimpleCochainSES A₂ B₂ C₂)
    (fA : ∀ k, A₁.obj k → A₂.obj k)
    (fB : ∀ k, B₁.obj k → B₂.obj k)
    (fC : ∀ k, C₁.obj k → C₂.obj k)
    (hfA0 : ∀ k, fA k 0 = 0)
    (hfB0 : ∀ k, fB k 0 = 0)
    (hfC0 : ∀ k, fC k 0 = 0)
    (hdA : ∀ k x, A₂.d k (fA k x) = fA (k + 1) (A₁.d k x))
    (hdB : ∀ k x, B₂.d k (fB k x) = fB (k + 1) (B₁.d k x))
    (hdC : ∀ k x, C₂.d k (fC k x) = fC (k + 1) (C₁.d k x))
    (hi : ∀ k x, S₂.i.f k (fA k x) = fB k (S₁.i.f k x))
    (hp : ∀ k x, S₂.p.f k (fB k x) = fC k (S₁.p.f k x))
    (hA_map : ∀ k, Complexification (A₁.H k) →ₗ[ℂ] A₂.H k)
    (hB_map : ∀ k, Complexification (B₁.H k) →ₗ[ℂ] B₂.H k)
    (hC_map : ∀ k, Complexification (C₁.H k) →ₗ[ℂ] C₂.H k)
    (hA_tmul : ∀ k c (x : A₁.obj k) (hx : A₁.d k x = 0),
      hA_map k (c ⊗ₜ[ℚ] A₁.mkClass x hx) =
        c • A₂.mkClass (fA k x) (by rw [hdA, hx, hfA0]))
    (hB_tmul : ∀ k c (x : B₁.obj k) (hx : B₁.d k x = 0),
      hB_map k (c ⊗ₜ[ℚ] B₁.mkClass x hx) =
        c • B₂.mkClass (fB k x) (by rw [hdB, hx, hfB0]))
    (hC_tmul : ∀ k c (x : C₁.obj k) (hx : C₁.d k x = 0),
      hC_map k (c ⊗ₜ[ℚ] C₁.mkClass x hx) =
        c • C₂.mkClass (fC k x) (by rw [hdC, hx, hfC0]))
    (hB_bij : ∀ k, Function.Bijective (hB_map k))
    (hC_bij : ∀ k, Function.Bijective (hC_map k)) (k : ℕ) :
    Function.Bijective (hA_map k) := by
  have : Module.Flat ℚ ℂ := Module.Flat.of_free
  let iC (m : ℕ) : Complexification (A₁.H m) →ₗ[ℂ] Complexification (B₁.H m) :=
    (S₁.i.cohom m).baseChange ℂ
  let pC (m : ℕ) : Complexification (B₁.H m) →ₗ[ℂ] Complexification (C₁.H m) :=
    (S₁.p.cohom m).baseChange ℂ
  let δC (m : ℕ) : Complexification (C₁.H m) →ₗ[ℂ] Complexification (A₁.H (m + 1)) :=
    (S₁.δ m).baseChange ℂ
  have hi0_inj : Function.Injective (iC 0) :=
    Module.Flat.lTensor_preserves_injective_linearMap (S₁.i.cohom 0) S₁.i_cohom_zero_injective
  have hex_ip : ∀ m, Function.Exact (iC m) (pC m) := fun m ↦
    Module.Flat.lTensor_exact ℂ (S₁.exact_i_p m)
  have hex_pδ : ∀ m, Function.Exact (pC m) (δC m) := fun m ↦
    Module.Flat.lTensor_exact ℂ (S₁.exact_p_δ m)
  have hex_δi : ∀ m, Function.Exact (δC m) (iC (m + 1)) := fun m ↦
    Module.Flat.lTensor_exact ℂ (S₁.exact_δ_i m)
  have hcomm_i : ∀ m x, S₂.i.cohom m (hA_map m x) = hB_map m (iC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul c y =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [A₁.mk_eq_mkClass z]
      change S₂.i.cohom m (hA_map m (c ⊗ₜ[ℚ] A₁.mkClass z.val (LinearMap.mem_ker.mp z.prop))) =
        hB_map m (c ⊗ₜ[ℚ] S₁.i.cohom m (A₁.mkClass z.val (LinearMap.mem_ker.mp z.prop)))
      rw [hA_tmul, S₁.i.cohom_mk, hB_tmul, map_smul, S₂.i.cohom_mk]
      congr 1; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hi m z.val
  have hcomm_p : ∀ m x, S₂.p.cohom m (hB_map m x) = hC_map m (pC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul c y =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [B₁.mk_eq_mkClass z]
      change S₂.p.cohom m (hB_map m (c ⊗ₜ[ℚ] B₁.mkClass z.val (LinearMap.mem_ker.mp z.prop))) =
        hC_map m (c ⊗ₜ[ℚ] S₁.p.cohom m (B₁.mkClass z.val (LinearMap.mem_ker.mp z.prop)))
      rw [hB_tmul, S₁.p.cohom_mk, hC_tmul, map_smul, S₂.p.cohom_mk]
      congr 1; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hp m z.val
  have hcomm_δ : ∀ m x, S₂.δ m (hC_map m x) = hA_map (m + 1) (δC m x) := fun m x ↦ by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul c y =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨b, hb⟩ := S₁.p_surj m z.val
      obtain ⟨a, ha, hda⟩ := S₁.exists_snakeLift z.val (LinearMap.mem_ker.mp z.prop) b hb
      rw [C₁.mk_eq_mkClass z]
      change S₂.δ m (hC_map m (c ⊗ₜ[ℚ] C₁.mkClass z.val (LinearMap.mem_ker.mp z.prop))) =
        hA_map (m + 1) (c ⊗ₜ[ℚ] S₁.δ m (C₁.mkClass z.val (LinearMap.mem_ker.mp z.prop)))
      rw [hC_tmul, S₁.δ_mk (LinearMap.mem_ker.mp z.prop) hb ha hda, hA_tmul, map_smul]
      congr 1
      refine S₂.δ_mk _ (b := fB m b) (by rw [hp, hb]) ?_ _
      rw [hi, ha, hdB]
  cases k with
  | zero =>
    constructor
    · intro x₁ x₂ hEq
      apply hi0_inj
      apply (hB_bij 0).1
      rw [← hcomm_i 0, ← hcomm_i 0, hEq]
    · intro y₂
      obtain ⟨b₁, hb₁⟩ := (hB_bij 0).2 (S₂.i.cohom 0 y₂)
      have hp1 : pC 0 b₁ = 0 := (hC_bij 0).1 (by
        rw [← hcomm_p 0, hb₁, (S₂.exact_i_p 0 _).mpr ⟨y₂, rfl⟩, map_zero])
      obtain ⟨a₁, ha₁⟩ := (hex_ip 0 b₁).mp hp1
      refine ⟨a₁, S₂.i_cohom_zero_injective ?_⟩
      rw [hcomm_i 0, ha₁, hb₁]
  | succ k' =>
    exact five_lemma_bijective
      (hex_pδ k') (hex_δi k') (hex_ip (k' + 1))
      (S₂.exact_p_δ k') (S₂.exact_δ_i k') (S₂.exact_i_p (k' + 1))
      (hcomm_p k') (hcomm_δ k') (hcomm_i (k' + 1)) (hcomm_p (k' + 1))
      (hB_bij k').2 (hC_bij k') (hB_bij (k' + 1)) (hC_bij (k' + 1)).1

-- === SECTION 3B: Two-Element Smooth Partition of Unity and de Rham Mayer–Vietoris SES ===

/-- Existence of a `C^∞` 2-element partition of unity subordinate to `U ⊔ V = ⊤` on any Hausdorff
σ-compact real `C^∞` manifold `M`. -/
theorem exists_two_smooth_partition_of_unity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) :
    ∃ (ρU ρV : M → ℝ),
      (∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρU ∘ e.symm) e.target) ∧
      (∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρV ∘ e.symm) e.target) ∧
      tsupport ρU ⊆ (U : Set M) ∧ tsupport ρV ⊆ (V : Set M) ∧
      (∀ x, ρU x + ρV x = 1) := by
  let cov : Fin 2 → Set M := fun i ↦ if i = 0 then (U : Set M) else (V : Set M)
  have hopen : ∀ i, IsOpen (cov i) := fun i ↦ by fin_cases i <;> [exact U.isOpen; exact V.isOpen]
  have hcover : (Set.univ : Set M) ⊆ ⋃ i : Fin 2, cov i := fun x _ ↦ by
    have hmem : x ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
    rcases hmem with hxU | hxV
    · exact Set.mem_iUnion.mpr ⟨0, hxU⟩
    · exact Set.mem_iUnion.mpr ⟨1, hxV⟩
  obtain ⟨f, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Fin 2) (I := 𝓘(ℝ, E))
    (M := M) isClosed_univ cov hopen hcover
  have hcd_chart : ∀ (i : Fin 2) (e : OpenPartialHomeomorph M E), e ∈ atlas E M →
      ContDiffOn ℝ ∞ ((f i : M → ℝ) ∘ e.symm) e.target := fun i e he w hw ↦ by
    have hmd : ContMDiffAt (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f i) (e.symm w) := (f i).contMDiff.contMDiffAt
    have h1 := (contMDiffAt_iff.mp hmd).2
    let e0 := chartAt E (e.symm w)
    have htrans : ContDiffAt ℝ ∞ (e0 ∘ e.symm) w := by
      have hmem : w ∈ (e.symm.trans e0).source :=
        ⟨hw, mem_chart_source E (e.symm w)⟩
      exact (realChartTransition_contDiffOn he (chart_mem_atlas E (e.symm w))).contDiffAt
        ((e.symm.trans e0).open_source.mem_nhds hmem)
    have hcd_f : ContDiffAt ℝ ∞ ((f i : M → ℝ) ∘ e0.symm) (e0 (e.symm w)) := by
      exact h1.contDiffAt (by simp [modelWithCornersSelf_coe, Set.range_id])
    have hev : ((f i : M → ℝ) ∘ e.symm) =ᶠ[𝓝 w] (((f i : M → ℝ) ∘ e0.symm) ∘ (e0 ∘ e.symm)) := by
      have hopen_src : IsOpen (e.target ∩ e.symm ⁻¹' e0.source) :=
        e.isOpen_inter_preimage_symm e0.open_source
      filter_upwards [hopen_src.mem_nhds ⟨hw, mem_chart_source E (e.symm w)⟩] with y hy
      change (f i) (e.symm y) = (f i) (e0.symm (e0 (e.symm y)))
      rw [e0.left_inv hy.2]
    have hcomp : ContDiffAt ℝ ∞ (((f i : M → ℝ) ∘ e0.symm) ∘ (e0 ∘ e.symm)) w :=
      hcd_f.comp w htrans
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨f 0, f 1, hcd_chart 0, hcd_chart 1, hsub 0, hsub 1, fun x ↦ ?_⟩
  have hsum := f.sum_eq_one (Set.mem_univ x)
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at hsum
  exact hsum

@[ext]
lemma RealSmoothMap.ext {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    {f g : RealSmoothMap E₁ E₂ M₁ M₂} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private lemma compCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ξ : E [⋀^Fin k]→L[ℝ] ℂ) (A B : E →L[ℝ] E) :
    (ξ.compContinuousLinearMap A).compContinuousLinearMap B =
      ξ.compContinuousLinearMap (A.comp B) := by
  ext v; rfl

private lemma compCLM_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (c : ℂ) (ξ : E [⋀^Fin k]→L[ℝ] ℂ) (A : E →L[ℝ] E) :
    (c • ξ).compContinuousLinearMap A = c • (ξ.compContinuousLinearMap A) := by
  ext v; rfl

open Classical in
/-- Multiply a `RealCInfForm` on `U ⊓ V` by a real `C^∞` cutoff `ρ` with `tsupport ρ ⊆ V` and
extend by zero to all of `U`! -/
def extendByZeroToLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (ρ : M → ℝ)
    (hρ_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_supp : tsupport ρ ⊆ (V : Set M)) {k : ℕ}
    (γ : RealCInfForm E (U ⊓ V : Opens M) k) : RealCInfForm E U k where
  inChart eU heU w :=
    if hw : w ∈ eU.target then
      if hv : (eU.symm w).val ∈ V then
        let x : (U ⊓ V : Opens M) := ⟨(eU.symm w).val, (eU.symm w).prop, hv⟩
        let eM := chartAt E x.val
        let eUV := eM.subtypeRestr ⟨x⟩
        (ρ x.val : ℂ) • (γ.inChart eUV (chart_mem_atlas E x) (eUV x)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ Subtype.val ∘ eU.symm) w)
      else 0
    else 0
  zero_outside eU _ w hw := by simp only [hw, ↓reduceDIte]
  contDiffOn eU heU := by
    intro w hw
    by_cases hv : (eU.symm w).val ∈ V
    · let x : (U ⊓ V : Opens M) := ⟨(eU.symm w).val, (eU.symm w).prop, hv⟩
      let eM := chartAt E x.val
      let heM : eM ∈ atlas E M := chart_mem_atlas E x.val
      let eUV := eM.subtypeRestr ⟨x⟩
      let heUV : eUV ∈ atlas E (U ⊓ V : Opens M) := chart_mem_atlas E x
      let W : Set E := eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' ((V : Set M) ∩ eM.source))
      have hW_open : IsOpen W :=
        eU.isOpen_inter_preimage_symm
          ((V.isOpen.inter eM.open_source).preimage continuous_subtypeVal)
      have hwW : w ∈ W := ⟨hw, hv, mem_chart_source E x.val⟩
      let φ : E → E := eM ∘ Subtype.val ∘ eU.symm
      have hφ_cd : ContDiffOn ℝ ∞ φ W := by
        intro y hy
        have heU_m := (RealSmoothMap.opensSubtypeVal (E := E) U).contDiffOn_inCharts heU heM
        have hopen_tr : IsOpen (eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
          eU.isOpen_inter_preimage_symm (eM.open_source.preimage continuous_subtypeVal)
        exact (heU_m.contDiffAt (hopen_tr.mem_nhds ⟨hy.1, hy.2.2⟩)).contDiffWithinAt
      have hφ_maps : Set.MapsTo φ W eUV.target := fun y hy ↦ by
        have hyUV : (⟨(eU.symm y).val, (eU.symm y).prop, hy.2.1⟩ : (U ⊓ V : Opens M)) ∈
            eUV.source := by
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy.2.2
        simpa [φ, eUV] using eUV.map_source hyUV
      have hγ_cd : ContDiffOn ℝ ∞ (fun y ↦ γ.inChart eUV heUV (φ y)) W :=
        (γ.contDiffOn eUV heUV).comp hφ_cd hφ_maps
      have hpb_cd : ContDiffOn ℝ ∞
          (fun y ↦ (γ.inChart eUV heUV (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) W :=
        contDiffOn_compCLM_fderiv hW_open hφ_cd hγ_cd
      have hρ_W : ContDiffOn ℝ ∞ (fun y ↦ (ρ (eU.symm y).val : ℂ)) W := by
        have h1 : ContDiffOn ℝ ∞ (fun y ↦ Complex.ofRealCLM ((ρ ∘ eM.symm) (φ y))) W :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn
            ((hρ_cd eM heM).comp hφ_cd fun y hy ↦ eM.map_source hy.2.2)
        refine h1.congr fun y hy ↦ ?_
        symm
        change Complex.ofRealCLM (ρ (eM.symm (eM (eU.symm y).val))) = _
        rw [eM.left_inv hy.2.2]; rfl
      have hprod_cd : ContDiffOn ℝ ∞
          (fun y ↦ (ρ (eU.symm y).val : ℂ) •
            (γ.inChart eUV heUV (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) W :=
        hρ_W.smul hpb_cd
      have hev : (fun y ↦
          if hy : y ∈ eU.target then
            if hyv : (eU.symm y).val ∈ V then
              let xy : (U ⊓ V : Opens M) := ⟨(eU.symm y).val, (eU.symm y).prop, hyv⟩
              let eMy := chartAt E xy.val
              let eUVy := eMy.subtypeRestr ⟨xy⟩
              (ρ xy.val : ℂ) •
                (γ.inChart eUVy (chart_mem_atlas E xy) (eUVy xy)).compContinuousLinearMap
                  (fderiv ℝ (eMy ∘ Subtype.val ∘ eU.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w]
          (fun y ↦ (ρ (eU.symm y).val : ℂ) •
            (γ.inChart eUV heUV (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        have hyv : (eU.symm y).val ∈ V := hy.2.1
        simp only [hy.1, hyv, ↓reduceDIte]
        congr 1
        let xy : (U ⊓ V : Opens M) := ⟨(eU.symm y).val, (eU.symm y).prop, hyv⟩
        let eMy := chartAt E xy.val
        let eUVy := eMy.subtypeRestr ⟨xy⟩
        have hsym : eUV.symm (φ y) = xy := by
          apply Subtype.ext
          change (Subtype.val ∘ eUV.symm) (φ y) = (eU.symm y).val
          rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hy)]
          exact eM.left_inv hy.2.2
        have hmem_tr : φ y ∈ (eUV.symm.trans eUVy).source := by
          refine ⟨hφ_maps hy, ?_⟩
          change eUV.symm (φ y) ∈ eUVy.source
          rw [hsym]; exact mem_chart_source E xy
        have hcompat := γ.pullback_compat eUV heUV eUVy (chart_mem_atlas E xy) (φ y) hmem_tr
        have heq_xy : (eUV.symm.trans eUVy) (φ y) = eUVy xy := by
          change eUVy (eUV.symm (φ y)) = eUVy xy
          rw [hsym]
        have hcomp_deriv :
            fderiv ℝ (eMy ∘ Subtype.val ∘ eU.symm) y =
              (fderiv ℝ (eUV.symm.trans eUVy) (φ y)).comp (fderiv ℝ φ y) := by
          have hd1 : DifferentiableAt ℝ (eUV.symm.trans eUVy) (φ y) :=
            ((realChartTransition_contDiffOn heUV (chart_mem_atlas E xy)).contDiffAt
              ((eUV.symm.trans eUVy).open_source.mem_nhds hmem_tr)).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ φ y :=
            (hφ_cd.contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by simp)
          have hev_comp : (eMy ∘ Subtype.val ∘ eU.symm) =ᶠ[𝓝 y]
              ((eUV.symm.trans eUVy) ∘ φ) := by
            filter_upwards [hW_open.mem_nhds hy] with z hz
            have hsymz : (eUV.symm (φ z)).val = (eU.symm z).val := by
              change (Subtype.val ∘ eUV.symm) (φ z) = _
              rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hz)]
              exact eM.left_inv hz.2.2
            change eMy (eU.symm z).val = eMy (eUV.symm (φ z)).val
            rw [hsymz]
          rw [hev_comp.fderiv_eq, fderiv_comp y hd1 hd2]
        rw [hcomp_deriv, ← compCLM_comp, ← heq_xy, hcompat]
      exact ((hprod_cd.contDiffAt (hW_open.mem_nhds hwW)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hnot_tsupp : (eU.symm w).val ∉ tsupport ρ := fun h ↦ hv (hρ_supp h)
      let W : Set E := eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' (tsupport ρ)ᶜ)
      have hW_open : IsOpen W :=
        eU.isOpen_inter_preimage_symm ((isClosed_tsupport ρ).isOpen_compl.preimage
          continuous_subtypeVal)
      have hwW : w ∈ W := ⟨hw, hnot_tsupp⟩
      have hev : (fun y ↦
          if hy : y ∈ eU.target then
            if hyv : (eU.symm y).val ∈ V then
              let xy : (U ⊓ V : Opens M) := ⟨(eU.symm y).val, (eU.symm y).prop, hyv⟩
              let eMy := chartAt E xy.val
              let eUVy := eMy.subtypeRestr ⟨xy⟩
              (ρ xy.val : ℂ) •
                (γ.inChart eUVy (chart_mem_atlas E xy) (eUVy xy)).compContinuousLinearMap
                  (fderiv ℝ (eMy ∘ Subtype.val ∘ eU.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w] (fun _ ↦ 0) := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        simp only [hy.1, ↓reduceDIte]
        by_cases hyv : (eU.symm y).val ∈ V
        · simp only [hyv, ↓reduceDIte]
          have hρ0 : ρ (eU.symm y).val = 0 := image_eq_zero_of_notMem_tsupport hy.2
          simp [hρ0]
        · simp only [hyv, ↓reduceDIte]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym_eq : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceDIte]
    by_cases hv : (e₁.symm w).val ∈ V
    · have hv2 : (e₂.symm ((e₁.symm.trans e₂) w)).val ∈ V := by rwa [hsym_eq]
      simp only [hv, hv2, ↓reduceDIte]
      let x : (U ⊓ V : Opens M) := ⟨(e₁.symm w).val, (e₁.symm w).prop, hv⟩
      let eM := chartAt E x.val
      have hcongr_x : (⟨(e₂.symm ((e₁.symm.trans e₂) w)).val,
          (e₂.symm ((e₁.symm.trans e₂) w)).prop, hv2⟩ : (U ⊓ V : Opens M)) = x :=
        Subtype.ext (congrArg (Subtype.val : U → M) hsym_eq)
      have hd1 : DifferentiableAt ℝ (eM ∘ Subtype.val ∘ e₂.symm) ((e₁.symm.trans e₂) w) := by
        have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
          e₂.isOpen_inter_preimage_symm (eM.open_source.preimage continuous_subtypeVal)
        have hmem : (e₁.symm.trans e₂) w ∈ e₂.target ∩ e₂.symm ⁻¹' (Subtype.val ⁻¹' eM.source) :=
          ⟨hw2, by
            change (e₂.symm ((e₁.symm.trans e₂) w)).val ∈ eM.source
            rw [hsym_eq]; exact mem_chart_source E x.val⟩
        exact ((RealSmoothMap.opensSubtypeVal (E := E) U).contDiffOn_inCharts he₂
          (chart_mem_atlas E x.val)).contDiffAt (hopen.mem_nhds hmem) |>.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
        ((realChartTransition_contDiffOn he₁ he₂).contDiffAt
          ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
      have hev : ((eM ∘ Subtype.val ∘ e₂.symm) ∘ (e₁.symm.trans e₂)) =ᶠ[𝓝 w]
          (eM ∘ Subtype.val ∘ e₁.symm) := by
        filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
        change eM (e₂.symm (e₂ (e₁.symm y))).val = eM (e₁.symm y).val
        rw [e₂.left_inv (show e₁.symm y ∈ e₂.source from hy.2)]
      have hfderiv : (fderiv ℝ (eM ∘ Subtype.val ∘ e₂.symm) ((e₁.symm.trans e₂) w)).comp
          (fderiv ℝ (e₁.symm.trans e₂) w) = fderiv ℝ (eM ∘ Subtype.val ∘ e₁.symm) w := by
        rw [← fderiv_comp w hd1 hd2, hev.fderiv_eq]
      have hchart := congrArg (fun t : (U ⊓ V : Opens M) ↦
        γ.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
          (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hcongr_x
      have hderiv_eq := congrArg (fun t : (U ⊓ V : Opens M) ↦
        fderiv ℝ (chartAt E t.val ∘ Subtype.val ∘ e₂.symm) ((e₁.symm.trans e₂) w)) hcongr_x
      rw [compCLM_smul]
      refine congrArg₂ (· • ·) (by rw [hsym_eq]) ?_
      rw [compCLM_comp, hchart, hderiv_eq, hfderiv]
    · have hv2 : (e₂.symm ((e₁.symm.trans e₂) w)).val ∉ V := by rwa [hsym_eq]
      simp only [hv, hv2, ↓reduceDIte]
      ext _; simp

lemma realCInfPullbackForm_extendByZeroToLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] {U V : Opens M} (ρ : M → ℝ)
    (hρ_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_supp : tsupport ρ ⊆ (V : Set M)) {k : ℕ}
    (γ : RealCInfForm E (U ⊓ V : Opens M) k) :
    ∀ (eUV : OpenPartialHomeomorph (U ⊓ V : Opens M) E)
      (heUV : eUV ∈ atlas E (U ⊓ V : Opens M)) (w : E), w ∈ eUV.target →
      (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k
        (extendByZeroToLeft ρ hρ_cd hρ_supp γ)).inChart eUV heUV w =
        (ρ (eUV.symm w).val : ℂ) • γ.inChart eUV heUV w := by
  intro eUV heUV w hw
  let x : (U ⊓ V : Opens M) := eUV.symm w
  let y : U := ⟨x.val, x.prop.1⟩
  let eU := chartAt E y
  have heU : eU ∈ atlas E U := chart_mem_atlas E y
  have hy_src : y ∈ eU.source := mem_chart_source E y
  rw [realCInfPullbackForm_inChart_of_mem _ _ heUV heU hw hy_src]
  change ((extendByZeroToLeft ρ hρ_cd hρ_supp γ).inChart eU heU (eU y)).compContinuousLinearMap
      (fderiv ℝ (eU ∘ Set.inclusion (inf_le_left : U ⊓ V ≤ U) ∘ eUV.symm) w) = _
  dsimp only [extendByZeroToLeft]
  have hy_tgt : eU y ∈ eU.target := eU.map_source hy_src
  have hsym_y : eU.symm (eU y) = y := eU.left_inv hy_src
  have hv : (eU.symm (eU y)).val ∈ V := by rw [hsym_y]; exact x.prop.2
  simp only [hy_tgt, hv, ↓reduceDIte]
  rw [compCLM_smul]
  have hx_eq : (⟨(eU.symm (eU y)).val, (eU.symm (eU y)).prop, hv⟩ : (U ⊓ V : Opens M)) = x :=
    Subtype.ext (congrArg (Subtype.val : U → M) hsym_y)
  refine congrArg₂ (· • ·) (by rw [hsym_y]) ?_
  let eM := chartAt E x.val
  let eUV0 := eM.subtypeRestr ⟨x⟩
  have hcompat := γ.pullback_compat eUV heUV eUV0 (chart_mem_atlas E x) w
    ⟨hw, mem_chart_source E x⟩
  have hd1 : DifferentiableAt ℝ (eM ∘ Subtype.val ∘ eU.symm) (eU y) := by
    have hopen : IsOpen (eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
      eU.isOpen_inter_preimage_symm (eM.open_source.preimage continuous_subtypeVal)
    have hmem : eU y ∈ eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' eM.source) :=
      ⟨hy_tgt, by
        change (eU.symm (eU y)).val ∈ eM.source
        rw [hsym_y]; exact mem_chart_source E x.val⟩
    exact ((RealSmoothMap.opensSubtypeVal (E := E) U).contDiffOn_inCharts heU
      (chart_mem_atlas E x.val)).contDiffAt (hopen.mem_nhds hmem) |>.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (eU ∘ Set.inclusion (inf_le_left : U ⊓ V ≤ U) ∘ eUV.symm) w := by
    have hopen : IsOpen (eUV.target ∩ eUV.symm ⁻¹' (Set.inclusion (inf_le_left : U ⊓ V ≤ U) ⁻¹'
        eU.source)) :=
      eUV.isOpen_inter_preimage_symm (eU.open_source.preimage (continuous_inclusion inf_le_left))
    have hmem : w ∈ eUV.target ∩ eUV.symm ⁻¹' (Set.inclusion (inf_le_left : U ⊓ V ≤ U) ⁻¹'
        eU.source) := ⟨hw, hy_src⟩
    exact ((RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)).contDiffOn_inCharts
      heUV heU).contDiffAt (hopen.mem_nhds hmem) |>.differentiableAt (by simp)
  have hev : ((eM ∘ Subtype.val ∘ eU.symm) ∘
      (eU ∘ Set.inclusion (inf_le_left : U ⊓ V ≤ U) ∘ eUV.symm)) =ᶠ[𝓝 w]
      (eUV.symm.trans eUV0) := by
    have hopen : IsOpen (eUV.target ∩ eUV.symm ⁻¹' (Set.inclusion (inf_le_left : U ⊓ V ≤ U) ⁻¹'
        eU.source)) :=
      eUV.isOpen_inter_preimage_symm (eU.open_source.preimage (continuous_inclusion inf_le_left))
    filter_upwards [hopen.mem_nhds ⟨hw, hy_src⟩] with z hz
    change eM (eU.symm (eU ⟨(eUV.symm z).val, (eUV.symm z).prop.1⟩)).val = eM (eUV.symm z).val
    rw [eU.left_inv hz.2]
  have hchart := congrArg (fun t : (U ⊓ V : Opens M) ↦
    γ.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
      (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hx_eq
  have hderiv_eq := congrArg (fun t : (U ⊓ V : Opens M) ↦
    fderiv ℝ (chartAt E t.val ∘ Subtype.val ∘ eU.symm) (eU y)) hx_eq
  have hfderiv : (fderiv ℝ (chartAt E x.val ∘ Subtype.val ∘ eU.symm) (eU y)).comp
      (fderiv ℝ (eU ∘ Set.inclusion (inf_le_left : U ⊓ V ≤ U) ∘ eUV.symm) w) =
      fderiv ℝ (eUV.symm.trans eUV0) w := by
    have hcomp := fderiv_comp w hd1 hd2
    rw [hev.fderiv_eq] at hcomp
    exact hcomp.symm
  rw [← hcompat, compCLM_comp, hchart, hderiv_eq, hfderiv]; rfl

open Classical in
/-- Multiply a `RealCInfForm` on `U : Opens M` by a real `C^∞` cutoff `ρ : M → ℝ` with
`tsupport ρ ⊆ U` and extend by zero to all of `M`! -/
def extendByZeroToM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U : Opens M} (ρ : M → ℝ)
    (hρ_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_supp : tsupport ρ ⊆ (U : Set M)) {k : ℕ}
    (α : RealCInfForm E U k) : RealCInfForm E M k where
  inChart e he w :=
    if hw : w ∈ e.target then
      if hu : e.symm w ∈ U then
        let x : U := ⟨e.symm w, hu⟩
        let eM := chartAt E x.val
        let eU := eM.subtypeRestr ⟨x⟩
        (ρ x.val : ℂ) • (α.inChart eU (chart_mem_atlas E x) (eU x)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ e.symm) w)
      else 0
    else 0
  zero_outside e _ w hw := by simp only [hw, ↓reduceDIte]
  contDiffOn e he := by
    intro w hw
    by_cases hu : e.symm w ∈ U
    · let x : U := ⟨e.symm w, hu⟩
      let eM := chartAt E x.val
      let heM : eM ∈ atlas E M := chart_mem_atlas E x.val
      let eU := eM.subtypeRestr ⟨x⟩
      let heU : eU ∈ atlas E U := chart_mem_atlas E x
      let W : Set E := e.target ∩ e.symm ⁻¹' ((U : Set M) ∩ eM.source)
      have hW_open : IsOpen W := e.isOpen_inter_preimage_symm (U.isOpen.inter eM.open_source)
      have hwW : w ∈ W := ⟨hw, hu, mem_chart_source E x.val⟩
      let φ : E → E := eM ∘ e.symm
      have hφ_cd : ContDiffOn ℝ ∞ φ W :=
        (realChartTransition_contDiffOn he heM).mono fun y hy ↦ ⟨hy.1, hy.2.2⟩
      have hφ_maps : Set.MapsTo φ W eU.target := fun y hy ↦ by
        have hyU : (⟨e.symm y, hy.2.1⟩ : U) ∈ eU.source := by
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy.2.2
        simpa [φ, eU] using eU.map_source hyU
      have hα_cd : ContDiffOn ℝ ∞ (fun y ↦ α.inChart eU heU (φ y)) W :=
        (α.contDiffOn eU heU).comp hφ_cd hφ_maps
      have hpb_cd : ContDiffOn ℝ ∞
          (fun y ↦ (α.inChart eU heU (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) W :=
        contDiffOn_compCLM_fderiv hW_open hφ_cd hα_cd
      have hρ_W : ContDiffOn ℝ ∞ (fun y ↦ (ρ (e.symm y) : ℂ)) W :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ_cd e he)).mono fun y hy ↦ hy.1
      have hprod_cd : ContDiffOn ℝ ∞
          (fun y ↦ (ρ (e.symm y) : ℂ) •
            (α.inChart eU heU (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) W :=
        hρ_W.smul hpb_cd
      have hev : (fun y ↦
          if hy : y ∈ e.target then
            if huy : e.symm y ∈ U then
              let xy : U := ⟨e.symm y, huy⟩
              let eMy := chartAt E xy.val
              let eUy := eMy.subtypeRestr ⟨xy⟩
              (ρ xy.val : ℂ) •
                (α.inChart eUy (chart_mem_atlas E xy) (eUy xy)).compContinuousLinearMap
                  (fderiv ℝ (eMy ∘ e.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w]
          (fun y ↦ (ρ (e.symm y) : ℂ) •
            (α.inChart eU heU (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        have huy : e.symm y ∈ U := hy.2.1
        simp only [hy.1, huy, ↓reduceDIte]
        congr 1
        let xy : U := ⟨e.symm y, huy⟩
        let eMy := chartAt E xy.val
        let eUy := eMy.subtypeRestr ⟨xy⟩
        have hsym : eU.symm (φ y) = xy := by
          apply Subtype.ext
          change (Subtype.val ∘ eU.symm) (φ y) = e.symm y
          rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hy)]
          exact eM.left_inv hy.2.2
        have hmem_tr : φ y ∈ (eU.symm.trans eUy).source := by
          refine ⟨hφ_maps hy, ?_⟩
          change eU.symm (φ y) ∈ eUy.source
          rw [hsym]; exact mem_chart_source E xy
        have hcompat := α.pullback_compat eU heU eUy (chart_mem_atlas E xy) (φ y) hmem_tr
        have heq_xy : (eU.symm.trans eUy) (φ y) = eUy xy := by
          change eUy (eU.symm (φ y)) = eUy xy; rw [hsym]
        have hcomp_deriv :
            fderiv ℝ (eMy ∘ e.symm) y =
              (fderiv ℝ (eU.symm.trans eUy) (φ y)).comp (fderiv ℝ φ y) := by
          have hd1 : DifferentiableAt ℝ (eU.symm.trans eUy) (φ y) :=
            ((realChartTransition_contDiffOn heU (chart_mem_atlas E xy)).contDiffAt
              ((eU.symm.trans eUy).open_source.mem_nhds hmem_tr)).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ φ y :=
            (hφ_cd.contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by simp)
          have hev_comp : (eMy ∘ e.symm) =ᶠ[𝓝 y] ((eU.symm.trans eUy) ∘ φ) := by
            filter_upwards [hW_open.mem_nhds hy] with z hz
            have hsymz : (eU.symm (φ z)).val = e.symm z := by
              change (Subtype.val ∘ eU.symm) (φ z) = _
              rw [eM.subtypeRestr_symm_apply ⟨x⟩ (hφ_maps hz)]
              exact eM.left_inv hz.2.2
            change eMy (e.symm z) = eMy (eU.symm (φ z)).val; rw [hsymz]
          rw [hev_comp.fderiv_eq, fderiv_comp y hd1 hd2]
        rw [hcomp_deriv, ← compCLM_comp, ← heq_xy, hcompat]
      exact ((hprod_cd.contDiffAt (hW_open.mem_nhds hwW)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hnot_tsupp : e.symm w ∉ tsupport ρ := fun h ↦ hu (hρ_supp h)
      let W : Set E := e.target ∩ e.symm ⁻¹' (tsupport ρ)ᶜ
      have hW_open : IsOpen W := e.isOpen_inter_preimage_symm (isClosed_tsupport ρ).isOpen_compl
      have hwW : w ∈ W := ⟨hw, hnot_tsupp⟩
      have hev : (fun y ↦
          if hy : y ∈ e.target then
            if huy : e.symm y ∈ U then
              let xy : U := ⟨e.symm y, huy⟩
              let eMy := chartAt E xy.val
              let eUy := eMy.subtypeRestr ⟨xy⟩
              (ρ xy.val : ℂ) •
                (α.inChart eUy (chart_mem_atlas E xy) (eUy xy)).compContinuousLinearMap
                  (fderiv ℝ (eMy ∘ e.symm) y)
            else 0
          else 0) =ᶠ[𝓝 w] (fun _ ↦ 0) := by
        filter_upwards [hW_open.mem_nhds hwW] with y hy
        simp only [hy.1, ↓reduceDIte]
        by_cases huy : e.symm y ∈ U
        · simp only [huy, ↓reduceDIte]
          have hρ0 : ρ (e.symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
          simp [hρ0]
        · simp only [huy, ↓reduceDIte]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    have hsym_eq : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
    simp only [hw1, hw2, ↓reduceDIte]
    by_cases hu : e₁.symm w ∈ U
    · have hu2 : e₂.symm ((e₁.symm.trans e₂) w) ∈ U := by rwa [hsym_eq]
      simp only [hu, hu2, ↓reduceDIte]
      let x : U := ⟨e₁.symm w, hu⟩
      let eM := chartAt E x.val
      have hcongr_x : (⟨e₂.symm ((e₁.symm.trans e₂) w), hu2⟩ : U) = x := Subtype.ext hsym_eq
      have hd1 : DifferentiableAt ℝ (eM ∘ e₂.symm) ((e₁.symm.trans e₂) w) :=
        ((realChartTransition_contDiffOn he₂ (chart_mem_atlas E x.val)).contDiffAt
          ((e₂.symm.trans eM).open_source.mem_nhds
            ⟨hw2, by change e₂.symm ((e₁.symm.trans e₂) w) ∈ eM.source; rw [hsym_eq]
                     exact mem_chart_source E x.val⟩)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
        ((realChartTransition_contDiffOn he₁ he₂).contDiffAt
          ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
      have hev : ((eM ∘ e₂.symm) ∘ (e₁.symm.trans e₂)) =ᶠ[𝓝 w] (eM ∘ e₁.symm) := by
        filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
        change eM (e₂.symm (e₂ (e₁.symm y))) = eM (e₁.symm y)
        rw [e₂.left_inv (show e₁.symm y ∈ e₂.source from hy.2)]
      have hchart := congrArg (fun t : U ↦
        α.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
          (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hcongr_x
      have hderiv_eq := congrArg (fun t : U ↦
        fderiv ℝ (chartAt E t.val ∘ e₂.symm) ((e₁.symm.trans e₂) w)) hcongr_x
      rw [compCLM_smul]
      refine congrArg₂ (· • ·) (by rw [hsym_eq]) ?_
      rw [compCLM_comp, hchart, hderiv_eq, ← fderiv_comp w hd1 hd2, hev.fderiv_eq]
    · have hu2 : e₂.symm ((e₁.symm.trans e₂) w) ∉ U := by rwa [hsym_eq]
      simp only [hu, hu2, ↓reduceDIte]
      ext _; simp

lemma realCInfPullbackForm_extendByZeroToM_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {U : Opens M} (ρ : M → ℝ)
    (hρ_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (hρ_supp : tsupport ρ ⊆ (U : Set M)) {k : ℕ} (α : RealCInfForm E U k) :
    ∀ (eU : OpenPartialHomeomorph U E) (heU : eU ∈ atlas E U) (w : E), w ∈ eU.target →
      (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k
        (extendByZeroToM ρ hρ_cd hρ_supp α)).inChart eU heU w =
        (ρ (eU.symm w).val : ℂ) • α.inChart eU heU w := by
  intro eU heU w hw
  let x : U := eU.symm w
  let eM := chartAt E x.val
  have heM : eM ∈ atlas E M := chart_mem_atlas E x.val
  have hx_src : x.val ∈ eM.source := mem_chart_source E x.val
  rw [realCInfPullbackForm_inChart_of_mem _ _ heU heM hw hx_src]
  change ((extendByZeroToM ρ hρ_cd hρ_supp α).inChart eM heM (eM x.val)).compContinuousLinearMap
      (fderiv ℝ (eM ∘ Subtype.val ∘ eU.symm) w) = _
  dsimp only [extendByZeroToM]
  have hx_tgt : eM x.val ∈ eM.target := eM.map_source hx_src
  have hsym : eM.symm (eM x.val) = x.val := eM.left_inv hx_src
  have hu : eM.symm (eM x.val) ∈ U := by rw [hsym]; exact x.prop
  simp only [hx_tgt, hu, ↓reduceDIte]
  rw [compCLM_smul]
  have hx_eq : (⟨eM.symm (eM x.val), hu⟩ : U) = x := Subtype.ext hsym
  refine congrArg₂ (· • ·) (by rw [hsym]) ?_
  let eU0 := eM.subtypeRestr ⟨x⟩
  have hcompat := α.pullback_compat eU heU eU0 (chart_mem_atlas E x) w ⟨hw, mem_chart_source E x⟩
  have hchart := congrArg (fun t : U ↦
    α.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
      (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hx_eq
  have hderiv_eq := congrArg (fun t : U ↦ fderiv ℝ (chartAt E t.val ∘ eM.symm) (eM x.val)) hx_eq
  have hev_id : (eM ∘ eM.symm) =ᶠ[𝓝 (eM x.val)] id := by
    filter_upwards [eM.open_target.mem_nhds hx_tgt] with z hz; exact eM.right_inv hz
  have hev : (eM ∘ Subtype.val ∘ eU.symm) =ᶠ[𝓝 w] (eU.symm.trans eU0) := by
    filter_upwards [eU.open_target.mem_nhds hw] with z _; rfl
  rw [← hcompat, compCLM_comp, hchart, hderiv_eq, hev_id.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_comp, hev.fderiv_eq]; rfl

lemma realCInfPullbackForm_extendByZeroToM_agree {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {U V : Opens M} (ρU : M → ℝ)
    (hρU_cd : ∀ e ∈ atlas E M, ContDiffOn ℝ ∞ (ρU ∘ e.symm) e.target)
    (hρU_supp : tsupport ρU ⊆ (U : Set M)) {k : ℕ}
    (α : RealCInfForm E U k) (β : RealCInfForm E V k)
    (hagree : realCInfPullbackForm (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U))
      k α = realCInfPullbackForm (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V))
      k β) :
    ∀ (eV : OpenPartialHomeomorph V E) (heV : eV ∈ atlas E V) (w : E), w ∈ eV.target →
      (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k
        (extendByZeroToM ρU hρU_cd hρU_supp α)).inChart eV heV w =
        (ρU (eV.symm w).val : ℂ) • β.inChart eV heV w := by
  intro eV heV w hw
  let x : V := eV.symm w
  let eM := chartAt E x.val
  have heM : eM ∈ atlas E M := chart_mem_atlas E x.val
  have hx_src : x.val ∈ eM.source := mem_chart_source E x.val
  rw [realCInfPullbackForm_inChart_of_mem _ _ heV heM hw hx_src]
  change ((extendByZeroToM ρU hρU_cd hρU_supp α).inChart eM heM (eM x.val)).compContinuousLinearMap
      (fderiv ℝ (eM ∘ Subtype.val ∘ eV.symm) w) = _
  dsimp only [extendByZeroToM]
  have hx_tgt : eM x.val ∈ eM.target := eM.map_source hx_src
  have hsym : eM.symm (eM x.val) = x.val := eM.left_inv hx_src
  by_cases hu : eM.symm (eM x.val) ∈ U
  · simp only [hx_tgt, hu, ↓reduceDIte]
    rw [compCLM_smul]
    have hxU : x.val ∈ U := by rwa [hsym] at hu
    let xU : U := ⟨x.val, hxU⟩
    let xy : (U ⊓ V : Opens M) := ⟨x.val, hxU, x.prop⟩
    have hx_eq : (⟨eM.symm (eM x.val), hu⟩ : U) = xU := Subtype.ext hsym
    refine congrArg₂ (· • ·) (by rw [hsym]) ?_
    let eU0 := eM.subtypeRestr ⟨xU⟩
    let eV0 := eM.subtypeRestr ⟨x⟩
    let eUV0 := eM.subtypeRestr ⟨xy⟩
    have heUV0 : eUV0 ∈ atlas E (U ⊓ V : Opens M) := chart_mem_atlas E xy
    have hwt : eUV0 xy ∈ eUV0.target := eUV0.map_source (mem_chart_source E xy)
    have hEq_pt := congrArg (fun η ↦ η.inChart eUV0 heUV0 (eUV0 xy)) hagree
    have hxU_src : xU ∈ eU0.source := mem_chart_source E xU
    have hxV_src : x ∈ eV0.source := mem_chart_source E x
    have hsym_xy : eUV0.symm (eUV0 xy) = xy := eUV0.left_inv (mem_chart_source E xy)
    rw [realCInfPullbackForm_inChart_of_mem _ _ heUV0 (chart_mem_atlas E xU) hwt
        (by change Set.inclusion inf_le_left (eUV0.symm (eUV0 xy)) ∈ eU0.source
            rw [hsym_xy]; exact hxU_src),
      realCInfPullbackForm_inChart_of_mem _ _ heUV0 (chart_mem_atlas E x) hwt
        (by change Set.inclusion inf_le_right (eUV0.symm (eUV0 xy)) ∈ eV0.source
            rw [hsym_xy]; exact hxV_src)] at hEq_pt
    have hevL : (chartAt E xU ∘
        (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)).toFun ∘
        eUV0.symm) =ᶠ[𝓝 (eUV0 xy)] id := by
      filter_upwards [eUV0.open_target.mem_nhds hwt] with z hz
      exact eUV0.right_inv hz
    have hevR : (chartAt E x ∘
        (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)).toFun ∘
        eUV0.symm) =ᶠ[𝓝 (eUV0 xy)] id := by
      filter_upwards [eUV0.open_target.mem_nhds hwt] with z hz
      exact eUV0.right_inv hz
    rw [hevL.fderiv_eq, hevR.fderiv_eq, fderiv_id, hsym_xy] at hEq_pt
    have hαβ : α.inChart eU0 (chart_mem_atlas E xU) (eU0 xU) =
        β.inChart eV0 (chart_mem_atlas E x) (eV0 x) := by
      change (α.inChart eU0 (chart_mem_atlas E xU) (eU0 xU)).compContinuousLinearMap
          (ContinuousLinearMap.id ℝ E) =
        (β.inChart eV0 (chart_mem_atlas E x) (eV0 x)).compContinuousLinearMap
          (ContinuousLinearMap.id ℝ E) at hEq_pt
      ext v; exact congrArg (fun f ↦ f v) hEq_pt
    have hchart := congrArg (fun t : U ↦
      α.inChart ((chartAt E t.val).subtypeRestr ⟨t⟩) (chart_mem_atlas E t)
        (((chartAt E t.val).subtypeRestr ⟨t⟩) t)) hx_eq
    have hderiv_eq := congrArg (fun t : U ↦ fderiv ℝ (chartAt E t.val ∘ eM.symm) (eM x.val)) hx_eq
    have hcompat := β.pullback_compat eV heV eV0 (chart_mem_atlas E x) w ⟨hw, hxV_src⟩
    have hev_id : (eM ∘ eM.symm) =ᶠ[𝓝 (eM x.val)] id := by
      filter_upwards [eM.open_target.mem_nhds hx_tgt] with z hz; exact eM.right_inv hz
    have hev : (eM ∘ Subtype.val ∘ eV.symm) =ᶠ[𝓝 w] (eV.symm.trans eV0) := by
      filter_upwards [eV.open_target.mem_nhds hw] with z _; rfl
    rw [← hcompat, compCLM_comp, hchart, hαβ, hderiv_eq, hev_id.fderiv_eq, fderiv_id,
      ContinuousLinearMap.id_comp, hev.fderiv_eq]; rfl
  · simp only [hx_tgt, hu, ↓reduceDIte]
    have hxU : x.val ∉ U := by rwa [hsym] at hu
    have hρ0 : ρU x.val = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hρU_supp h))
    ext v; simp [x, hρ0]

/-- The `C^∞` de Rham `SimpleCochainComplex ℂ` on a real `C^∞` manifold `M`. -/
def realCInfDeRhamComplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] : SimpleCochainComplex ℂ where
  obj k := RealCInfForm E M k
  d k := realCInfExtDeriv E M k
  d_comp_d _ ξ := realCInfExtDeriv_sq ξ

/-- Product of two `SimpleCochainComplex K`s. -/
def SimpleCochainComplex.prod {K : Type*} [Field K] (A B : SimpleCochainComplex K) :
    SimpleCochainComplex K where
  obj k := A.obj k × B.obj k
  d k := LinearMap.prodMap (A.d k) (B.d k)
  d_comp_d k x := Prod.ext (A.d_comp_d k x.1) (B.d_comp_d k x.2)

/-- Cohomology of a product cochain complex is canonically isomorphic to the product of
cohomologies! -/
def SimpleCochainComplex.prodCohomEquiv {K : Type*} [Field K]
    (A B : SimpleCochainComplex K) (k : ℕ) :
    (A.prod B).H k ≃ₗ[K] A.H k × B.H k :=
  let toZ : (A.prod B).Z k →ₗ[K] A.Z k × B.Z k :=
    { toFun := fun z ↦ (⟨z.val.1, congrArg Prod.fst z.prop⟩, ⟨z.val.2, congrArg Prod.snd z.prop⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fromZ : A.Z k × B.Z k →ₗ[K] (A.prod B).Z k :=
    { toFun := fun p ↦ ⟨(p.1.val, p.2.val), Prod.ext p.1.prop p.2.prop⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : (A.prod B).H k →ₗ[K] A.H k × B.H k :=
    Submodule.liftQ ((A.prod B).B k)
      ((LinearMap.prodMap (Submodule.mkQ (A.B k)) (Submodule.mkQ (B.B k))).comp toZ)
      (by
        intro z hz
        cases k with
        | zero =>
          rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz; simp
        | succ k' =>
          rcases hz with ⟨⟨y₁, y₂⟩, hy⟩
          refine Prod.ext ?_ ?_
          · change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨y₁, congrArg Prod.fst hy⟩
          · change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨y₂, congrArg Prod.snd hy⟩)
  let bwd : A.H k × B.H k →ₗ[K] (A.prod B).H k :=
    (Submodule.liftQ (A.B k)
      ((Submodule.mkQ ((A.prod B).B k)).comp (fromZ.comp (LinearMap.inl K (A.Z k) (B.Z k))))
      (by
        intro z hz
        cases k with
        | zero => rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz; simp
        | succ k' =>
          rcases hz with ⟨y₁, hy₁⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨(y₁, 0), Prod.ext hy₁ (map_zero (B.d k'))⟩)).coprod
    (Submodule.liftQ (B.B k)
      ((Submodule.mkQ ((A.prod B).B k)).comp (fromZ.comp (LinearMap.inr K (A.Z k) (B.Z k))))
      (by
        intro z hz
        cases k with
        | zero => rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz; simp
        | succ k' =>
          rcases hz with ⟨y₂, hy₂⟩
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨(0, y₂), Prod.ext (map_zero (A.d k')) hy₂⟩))
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; rintro ⟨x, y⟩
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (Submodule.Quotient.mk (z₁ + 0), Submodule.Quotient.mk (0 + z₂)) = _
      simp)
    (by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hz1 : A.d k z.val.1 = 0 :=
        congrArg Prod.fst (show ((A.prod B).d k) z.val = 0 from z.prop)
      have hz2 : B.d k z.val.2 = 0 :=
        congrArg Prod.snd (show ((A.prod B).d k) z.val = 0 from z.prop)
      let zL : (A.prod B).Z k := ⟨(z.val.1, 0), Prod.ext hz1 (map_zero (B.d k))⟩
      let zR : (A.prod B).Z k := ⟨(0, z.val.2), Prod.ext (map_zero (A.d k)) hz2⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [fwd, bwd, toZ, fromZ, Submodule.liftQ_apply, LinearMap.comp_apply,
        LinearMap.prodMap_apply, Submodule.mkQ_apply, LinearMap.coprod_apply,
        LinearMap.inl_apply, LinearMap.inr_apply]
      change Submodule.Quotient.mk zL + Submodule.Quotient.mk zR = Submodule.Quotient.mk z
      rw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext; exact Prod.ext (add_zero _) (zero_add _))

/-- **De Rham Mayer–Vietoris Short Exact Sequence** for `U ⊔ V = ⊤` on a Hausdorff σ-compact real
`C^∞` manifold `M`. -/
def deRhamMayerVietorisSES {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) :
    SimpleCochainSES (realCInfDeRhamComplex E M)
      ((realCInfDeRhamComplex E U).prod (realCInfDeRhamComplex E V))
      (realCInfDeRhamComplex E (U ⊓ V : Opens M)) :=
  let iHom : SimpleCochainHom (realCInfDeRhamComplex E M)
      ((realCInfDeRhamComplex E U).prod (realCInfDeRhamComplex E V)) :=
    { f := fun k ↦
        (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k).prod
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k)
      comm := fun k (ξ : RealCInfForm E M k) ↦ Prod.ext
        (realCInfExtDeriv_pullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k ξ)
        (realCInfExtDeriv_pullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k ξ) }
  let pHom : SimpleCochainHom
      ((realCInfDeRhamComplex E U).prod (realCInfDeRhamComplex E V))
      (realCInfDeRhamComplex E (U ⊓ V : Opens M)) :=
    { f := fun k ↦
        (realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k).comp
          (LinearMap.fst ℂ _ _) -
        (realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k).comp
          (LinearMap.snd ℂ _ _)
      comm := fun k (p : RealCInfForm E U k × RealCInfForm E V k) ↦ by
        change realCInfExtDeriv E (U ⊓ V : Opens M) k
            (realCInfPullbackForm _ k p.1 - realCInfPullbackForm _ k p.2) =
          realCInfPullbackForm _ (k + 1) (realCInfExtDeriv E U k p.1) -
          realCInfPullbackForm _ (k + 1) (realCInfExtDeriv E V k p.2)
        rw [map_sub, realCInfExtDeriv_pullbackForm, realCInfExtDeriv_pullbackForm] }
  { i := iHom
    p := pHom
    i_inj := fun k (ξ₁ ξ₂ : RealCInfForm E M k) hEq ↦ by
      have hU := congrArg Prod.fst hEq
      have hV := congrArg Prod.snd hEq
      apply RealCInfForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · have hmem : e.symm w ∈ (U ⊔ V : Opens M) := by rw [hUV]; trivial
        have hstep : ∀ (W : Opens M) (hxW : e.symm w ∈ W)
            (hW : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) W) k ξ₁ =
                  realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) W) k ξ₂),
            ξ₁.inChart e he w = ξ₂.inChart e he w := fun W hxW hW ↦ by
          let x : W := ⟨e.symm w, hxW⟩
          let eM := chartAt E x.val
          have heM : eM ∈ atlas E M := chart_mem_atlas E x.val
          let eW := eM.subtypeRestr ⟨x⟩
          have heW : eW ∈ atlas E W := chart_mem_atlas E x
          have hxW_src : x ∈ eW.source := mem_chart_source E x
          have hwW : eW x ∈ eW.target := eW.map_source hxW_src
          have hsym_x : eW.symm (eW x) = x := eW.left_inv hxW_src
          have h1 := congrArg (fun ξ ↦ ξ.inChart eW heW (eW x)) hW
          have hxM_src : (RealSmoothMap.opensSubtypeVal (E := E) W).toFun (eW.symm (eW x)) ∈
              eM.source := by
            change (eW.symm (eW x)).val ∈ eM.source; rw [hsym_x]; exact mem_chart_source E x.val
          rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal (E := E) W) ξ₁
              heW heM hwW hxM_src,
            realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal (E := E) W) ξ₂
              heW heM hwW hxM_src] at h1
          have hev : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := E) W).toFun ∘ eW.symm) =ᶠ[
              𝓝 (eW x)] id := by
            filter_upwards [eW.open_target.mem_nhds hwW] with z hz
            exact eW.right_inv hz
          rw [hev.fderiv_eq, fderiv_id, hsym_x] at h1
          have hpt_eq : ξ₁.inChart eM heM (eM x.val) = ξ₂.inChart eM heM (eM x.val) := by
            change (ξ₁.inChart eM heM (eM x.val)).compContinuousLinearMap
                (ContinuousLinearMap.id ℝ E) =
              (ξ₂.inChart eM heM (eM x.val)).compContinuousLinearMap
                (ContinuousLinearMap.id ℝ E) at h1
            ext v; exact congrArg (fun f ↦ f v) h1
          have htr_mem : w ∈ (e.symm.trans eM).source := ⟨hw, mem_chart_source E x.val⟩
          rw [← ξ₁.pullback_compat e he eM heM w htr_mem,
            ← ξ₂.pullback_compat e he eM heM w htr_mem]
          change (ξ₁.inChart eM heM (eM x.val)).compContinuousLinearMap _ =
            (ξ₂.inChart eM heM (eM x.val)).compContinuousLinearMap _
          rw [hpt_eq]
        rcases hmem with hxU | hxV
        · exact hstep U hxU hU
        · exact hstep V hxV hV
      · rw [ξ₁.zero_outside e he w hw, ξ₂.zero_outside e he w hw]
    p_surj := fun k (γ : RealCInfForm E (U ⊓ V : Opens M) k) ↦ by
      obtain ⟨ρU, ρV, hρU_cd, hρV_cd, hρU_supp, hρV_supp, hsum⟩ :=
        exists_two_smooth_partition_of_unity (E := E) hUV
      let α : RealCInfForm E U k := extendByZeroToLeft ρV hρV_cd hρV_supp γ
      let swap : RealSmoothMap E E (V ⊓ U : Opens M) (U ⊓ V : Opens M) :=
        RealSmoothMap.opensInclusion (E := E) (le_inf inf_le_right inf_le_left)
      let γ' : RealCInfForm E (V ⊓ U : Opens M) k := realCInfPullbackForm swap k γ
      let β : RealCInfForm E V k := -(extendByZeroToLeft ρU hρU_cd hρU_supp γ')
      refine ⟨(α, β), ?_⟩
      apply RealCInfForm.ext; intro eUV heUV w
      by_cases hw : w ∈ eUV.target
      · have hα_eq := realCInfPullbackForm_extendByZeroToLeft ρV hρV_cd hρV_supp γ eUV heUV w hw
        let swapInv : RealSmoothMap E E (U ⊓ V : Opens M) (V ⊓ U : Opens M) :=
          RealSmoothMap.opensInclusion (E := E) (le_inf inf_le_right inf_le_left)
        have hβ_eq :
            (realCInfPullbackForm
                (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k β).inChart
              eUV heUV w = -(ρU (eUV.symm w).val : ℂ) • γ.inChart eUV heUV w := by
          have hfac : RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V) =
              (RealSmoothMap.opensInclusion (E := E) (inf_le_left : V ⊓ U ≤ V)).comp swapInv := by
            apply RealSmoothMap.ext; intro _; rfl
          have hβ_neg : realCInfPullbackForm
              (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k β =
              -(realCInfPullbackForm swapInv k
                (realCInfPullbackForm
                  (RealSmoothMap.opensInclusion (E := E) (inf_le_left : V ⊓ U ≤ V)) k
                  (extendByZeroToLeft ρU hρU_cd hρU_supp γ'))) := by
            rw [hfac, realCInfPullbackForm_comp]
            dsimp only [β]
            rw [map_neg, map_neg]
          rw [hβ_neg]
          change -(realCInfPullbackForm swapInv k _).inChart eUV heUV w = _
          let x : (U ⊓ V : Opens M) := eUV.symm w
          let x' : (V ⊓ U : Opens M) := ⟨x.val, x.prop.2, x.prop.1⟩
          let eM := chartAt E x.val
          let eVU := eM.subtypeRestr ⟨x'⟩
          have heVU : eVU ∈ atlas E (V ⊓ U : Opens M) := chart_mem_atlas E x'
          have hx'_src : x' ∈ eVU.source := mem_chart_source E x'
          rw [realCInfPullbackForm_inChart_of_mem swapInv _ heUV heVU hw hx'_src]
          change -(((realCInfPullbackForm
                (RealSmoothMap.opensInclusion (E := E) (inf_le_left : V ⊓ U ≤ V)) k
                (extendByZeroToLeft ρU hρU_cd hρU_supp γ')).inChart eVU heVU
                  (eVU x')).compContinuousLinearMap
              (fderiv ℝ (eVU ∘ swapInv.toFun ∘ eUV.symm) w)) = _
          rw [realCInfPullbackForm_extendByZeroToLeft ρU hρU_cd hρU_supp γ' eVU heVU (eVU x')
              (eVU.map_source hx'_src)]
          have hsym_x' : eVU.symm (eVU x') = x' := eVU.left_inv hx'_src
          rw [hsym_x', compCLM_smul, neg_smul]
          congr 2
          have hcomp_id : (swap.comp swapInv) = RealSmoothMap.id E (U ⊓ V : Opens M) := by
            apply RealSmoothMap.ext; intro _; rfl
          have hback : (realCInfPullbackForm swapInv k (realCInfPullbackForm swap k γ)).inChart
              eUV heUV w = γ.inChart eUV heUV w := by
            rw [← realCInfPullbackForm_comp, hcomp_id, realCInfPullbackForm_id]
          rw [← hback, realCInfPullbackForm_inChart_of_mem swapInv _ heUV heVU hw hx'_src]; rfl
        change (realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k α).inChart
              eUV heUV w -
          (realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k β).inChart
              eUV heUV w =
          γ.inChart eUV heUV w
        rw [hα_eq, hβ_eq, neg_smul, sub_neg_eq_add, ← add_smul, ← Complex.ofReal_add,
          add_comm (ρV _), hsum, Complex.ofReal_one, one_smul]
      · change (realCInfPullbackForm _ k α).inChart eUV heUV w -
            (realCInfPullbackForm _ k β).inChart eUV heUV w = γ.inChart eUV heUV w
        rw [(realCInfPullbackForm _ k α).zero_outside eUV heUV w hw,
          (realCInfPullbackForm _ k β).zero_outside eUV heUV w hw,
          γ.zero_outside eUV heUV w hw, sub_self]
    exact := fun k (p : RealCInfForm E U k × RealCInfForm E V k) ↦ by
      rcases p with ⟨α, β⟩
      constructor
      · intro hEq
        have hagree : realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k α =
            realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k β :=
          sub_eq_zero.mp hEq
        obtain ⟨ρU, ρV, hρU_cd, hρV_cd, hρU_supp, hρV_supp, hsum⟩ :=
          exists_two_smooth_partition_of_unity (E := E) hUV
        let ξ : RealCInfForm E M k :=
          extendByZeroToM ρU hρU_cd hρU_supp α + extendByZeroToM ρV hρV_cd hρV_supp β
        have hagree_symm : realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : V ⊓ U ≤ V)) k β =
            realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : V ⊓ U ≤ U)) k α := by
          let swap : RealSmoothMap E E (V ⊓ U : Opens M) (U ⊓ V : Opens M) :=
            RealSmoothMap.opensInclusion (E := E) (le_inf inf_le_right inf_le_left)
          have hL : RealSmoothMap.opensInclusion (E := E) (inf_le_left : V ⊓ U ≤ V) =
              (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)).comp swap := by
            apply RealSmoothMap.ext; intro _; rfl
          have hR : RealSmoothMap.opensInclusion (E := E) (inf_le_right : V ⊓ U ≤ U) =
              (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)).comp swap := by
            apply RealSmoothMap.ext; intro _; rfl
          rw [hL, hR, realCInfPullbackForm_comp, realCInfPullbackForm_comp, hagree]
        refine ⟨ξ, Prod.ext ?_ ?_⟩
        · apply RealCInfForm.ext; intro eU heU w
          change (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k ξ).inChart
              eU heU w = α.inChart eU heU w
          by_cases hw : w ∈ eU.target
          · dsimp only [ξ]; rw [map_add]
            change (realCInfPullbackForm _ k (extendByZeroToM ρU hρU_cd hρU_supp α)).inChart
                eU heU w +
              (realCInfPullbackForm _ k (extendByZeroToM ρV hρV_cd hρV_supp β)).inChart
                eU heU w = α.inChart eU heU w
            rw [realCInfPullbackForm_extendByZeroToM_self ρU hρU_cd hρU_supp α eU heU w hw,
              realCInfPullbackForm_extendByZeroToM_agree ρV hρV_cd hρV_supp β α hagree_symm
                eU heU w hw,
              ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]
          · rw [(realCInfPullbackForm _ k ξ).zero_outside eU heU w hw, α.zero_outside eU heU w hw]
        · apply RealCInfForm.ext; intro eV heV w
          change (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k ξ).inChart
              eV heV w = β.inChart eV heV w
          by_cases hw : w ∈ eV.target
          · dsimp only [ξ]; rw [map_add]
            change (realCInfPullbackForm _ k (extendByZeroToM ρU hρU_cd hρU_supp α)).inChart
                eV heV w +
              (realCInfPullbackForm _ k (extendByZeroToM ρV hρV_cd hρV_supp β)).inChart
                eV heV w = β.inChart eV heV w
            rw [realCInfPullbackForm_extendByZeroToM_agree ρU hρU_cd hρU_supp α β hagree
                eV heV w hw,
              realCInfPullbackForm_extendByZeroToM_self ρV hρV_cd hρV_supp β eV heV w hw,
              ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]
          · rw [(realCInfPullbackForm _ k ξ).zero_outside eV heV w hw, β.zero_outside eV heV w hw]
      · rintro ⟨(ξ : RealCInfForm E M k), hξ⟩
        have hU : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U) k ξ = α :=
          congrArg Prod.fst hξ
        have hV : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V) k ξ = β :=
          congrArg Prod.snd hξ
        change realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k α -
          realCInfPullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k β = 0
        rw [← hU, ← hV, ← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
        have heq_maps : (RealSmoothMap.opensSubtypeVal (E := E) U).comp
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) =
            (RealSmoothMap.opensSubtypeVal (E := E) V).comp
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) := by
          apply RealSmoothMap.ext; intro _; rfl
        rw [heq_maps, sub_self] }

-- === SECTION 3C: Small Simplices Mayer–Vietoris SES and Five Lemma Comparison Theorems ===

/-- Restrict a `SimplexFamily M` to an open subset `U : Opens M`: a singular simplex in `U` belongs
to `F.restrictOpens U` iff its pushforward along `Subtype.val : U → M` belongs to `F`. -/
def SimplexFamily.restrictOpens {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (U : Opens M) : SimplexFamily U where
  isMem k σ :=
    F.isMem k ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
      (op ⦋k⦌) σ)
  affComp_mem {m k σ} hσ v := by
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
        (op ⦋k⦌) (affCompSimplex σ v) =
        affCompSimplex ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋m⦌) σ) v := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
      ext (z : StdSimplex ℝ (Fin (k + 1)))
      change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) (affCompSimplex σ v)) z).val =
        (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (affCompSimplex _ v)) z
      rw [affCompSimplex_apply, affCompSimplex_apply]; rfl
    rw [hEq]
    exact F.affComp_mem hσ v

/-- On an open subset `U : Opens M`, a singular simplex `σ : Δ^k → U` is smooth in `U` iff its
pushforward into `M` is smooth in `M`! -/
theorem isRealSmoothSimplex_opens_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U : Opens M) {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of U)) _⦋k⦌) :
    IsRealSmoothSimplex E U k σ ↔
      IsRealSmoothSimplex E M k
        ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
          (op ⦋k⦌) σ) := by
  constructor
  · intro hσ
    exact isRealSmoothSimplex_pushforward (RealSmoothMap.opensSubtypeVal (E := E) U) hσ
  · rintro ⟨W, g, hW, hsub, hg_cont, hagree, hg_cd⟩
    let W' : Set (Fin k → ℝ) := W ∩ g ⁻¹' (U : Set M)
    have hW'_open : IsOpen W' := hg_cont.isOpen_inter_preimage hW U.isOpen
    have hsub' : stdEuclideanSimplex k ⊆ W' := fun x hx ↦
      ⟨hsub hx, by
        have hEq := hagree x hx
        change g x = ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ)
          (simplexEmbedToStd k ⟨x, hx⟩)).val at hEq
        change g x ∈ (U : Set M)
        rw [hEq]; exact ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ) _).prop⟩
    open Classical in
    let g' : (Fin k → ℝ) → U := fun x ↦
      if hx : g x ∈ U then ⟨g x, hx⟩ else (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ)
        (StdSimplex.single 0)
    have hg'_cont : ContinuousOn g' W' := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun x : W' ↦ (⟨g x.val, x.prop.2⟩ : U)) :=
        (continuousOn_iff_continuous_domRestrict.mp
          (hg_cont.mono Set.inter_subset_left)).subtype_mk (fun x ↦ x.prop.2)
      exact h1.congr fun x ↦ by
        have hxU : g x.val ∈ U := x.prop.2
        simp only [Set.domRestrict_apply, g', hxU, ↓reduceDIte]
    refine ⟨W', g', hW'_open, hsub', hg'_cont, fun x hx ↦ ?_, fun eU heU x hx ↦ ?_⟩
    · apply Subtype.ext
      have hxU : g x ∈ U := (hsub' hx).2
      simp only [g', hxU, ↓reduceDIte]
      exact hagree x hx
    · let y : U := g' x
      have hy_val : y.val = g x := by
        have hxU : g x ∈ U := hx.1.2
        simp only [y, g', hxU, ↓reduceDIte]
      let eM := chartAt E y.val
      have heM : eM ∈ atlas E M := chart_mem_atlas E y.val
      let eMU := eM.subtypeRestr ⟨y⟩
      have heMU : eMU ∈ atlas E U := chart_mem_atlas E y
      have hopen_tr : IsOpen (W' ∩ g' ⁻¹' (eU.source ∩ eMU.source)) :=
        hg'_cont.isOpen_inter_preimage hW'_open (eU.open_source.inter eMU.open_source)
      have hx_mem : x ∈ W' ∩ g' ⁻¹' (eU.source ∩ eMU.source) :=
        ⟨hx.1, hx.2, mem_chart_source E y⟩
      have htr : ContDiffAt ℝ ∞ (eMU.symm.trans eU) (eMU y) :=
        (realChartTransition_contDiffOn heMU heU).contDiffAt
          ((eMU.symm.trans eU).open_source.mem_nhds
            ⟨eMU.map_source (mem_chart_source E y), by
              change eMU.symm (eMU y) ∈ eU.source
              rw [eMU.left_inv (mem_chart_source E y)]; exact hx.2⟩)
      have hgM : ContDiffAt ℝ ∞ (eM ∘ g) x := by
        have hopenM : IsOpen (W ∩ g ⁻¹' eM.source) :=
          hg_cont.isOpen_inter_preimage hW eM.open_source
        exact (hg_cd eM heM).contDiffAt (hopenM.mem_nhds ⟨hx.1.1, by
          change g x ∈ eM.source; rw [← hy_val]; exact mem_chart_source E y.val⟩)
      have hev : (eU ∘ g') =ᶠ[𝓝 x] ((eMU.symm.trans eU) ∘ (eM ∘ g)) := by
        filter_upwards [hopen_tr.mem_nhds hx_mem] with z hz
        have hzv : (g' z).val = g z := by
          have hzU : g z ∈ U := hz.1.2
          simp only [g', hzU, ↓reduceDIte]
        change eU (g' z) = eU (eMU.symm (eM (g z)))
        rw [← hzv]
        change eU (g' z) = eU (eMU.symm (eMU (g' z)))
        rw [eMU.left_inv hz.2.2]
      have hcd_at : ContDiffAt ℝ ∞ ((eMU.symm.trans eU) ∘ (eM ∘ g)) x := by
        have hpt : (eM ∘ g) x = eMU y := by change eM (g x) = eM y.val; rw [hy_val]
        rw [← hpt] at htr
        exact htr.comp x hgM
      exact (hcd_at.congr_of_eventuallyEq hev).contDiffWithinAt

/-- `SimpleCochainComplex K` associated to a `SimplexFamily M`. -/
def SimplexFamily.cochainComplex {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (K : Type*) [Field K] : SimpleCochainComplex K where
  obj k := F.Cochain K k
  d k := F.coboundary K k
  d_comp_d k φ := F.coboundary_sq K k φ

/-- `SimpleCochainComplex K` of `(U, V)`-small cochains on `F`. -/
def SimplexFamily.smallCochainComplex {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (K : Type*) [Field K] (U V : Opens M) : SimpleCochainComplex K where
  obj k := F.SmallCochain K U V k
  d k := F.smallCoboundary K U V k
  d_comp_d k φ := F.smallCoboundary_sq K U V k φ

/-- Helper: lift a continuous simplex `σ` of `M` whose image lies in `U` to a simplex of `U`. -/
def liftSimplexToOpens {M : Type u} [TopologicalSpace M] {U : Opens M} {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    (hσ : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) z ∈ U) :
    (TopCat.toSSet.obj (TopCat.of U)) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).symm
    ⟨fun z ↦ ⟨(TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) z, hσ z⟩,
      (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ).continuous.subtype_mk hσ⟩

lemma pushforward_liftSimplexToOpens {M : Type u} [TopologicalSpace M] {U : Opens M} {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    (hσ : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) z ∈ U) :
    (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
      (liftSimplexToOpens σ hσ) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
  ext (z : StdSimplex ℝ (Fin (k + 1)))
  change ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) (liftSimplexToOpens σ hσ)) z).val = _
  dsimp [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; rfl

lemma liftSimplexToOpens_pushforward {M : Type u} [TopologicalSpace M] {U : Opens M} {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of U)) _⦋k⦌)
    (hσ : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
      ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app
        (op ⦋k⦌) σ)) z ∈ U) :
    liftSimplexToOpens
      ((TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌) σ) hσ =
      σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
  ext (z : StdSimplex ℝ (Fin (k + 1)))
  dsimp [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; rfl

/-- Pushforward of simplices in `F.restrictOpens U` into `F.SmallSimplex U V`. -/
def SimplexFamily.pushLeftSmall {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (U V : Opens M) {k : ℕ} (σ : (F.restrictOpens U).Simplex k) : F.SmallSimplex U V k :=
  ⟨⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌) σ.val,
    σ.prop⟩, Or.inl fun z ↦ ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ.val) z).prop⟩

/-- Pushforward of simplices in `F.restrictOpens V` into `F.SmallSimplex U V`. -/
def SimplexFamily.pushRightSmall {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (U V : Opens M) {k : ℕ} (σ : (F.restrictOpens V).Simplex k) : F.SmallSimplex U V k :=
  ⟨⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌) σ.val,
    σ.prop⟩, Or.inr fun z ↦ ((TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌) σ.val) z).prop⟩

/-- Pushforward of simplices in `F.restrictOpens (U ⊓ V)` into `F.restrictOpens U`. -/
def SimplexFamily.pushInterLeft {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (U V : Opens M) {k : ℕ} (σ : (F.restrictOpens (U ⊓ V)).Simplex k) :
    (F.restrictOpens U).Simplex k :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion inf_le_left,
      continuous_inclusion inf_le_left⟩)).app (op ⦋k⦌) σ.val, by
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion (inf_le_left : U ⊓ V ≤ U),
          continuous_inclusion inf_le_left⟩)).app (op ⦋k⦌) σ.val) =
        (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
          σ.val := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
      ext _; rfl
    change F.isMem k _; rw [hEq]; exact σ.prop⟩

/-- Pushforward of simplices in `F.restrictOpens (U ⊓ V)` into `F.restrictOpens V`. -/
def SimplexFamily.pushInterRight {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (U V : Opens M) {k : ℕ} (σ : (F.restrictOpens (U ⊓ V)).Simplex k) :
    (F.restrictOpens V).Simplex k :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion inf_le_right,
      continuous_inclusion inf_le_right⟩)).app (op ⦋k⦌) σ.val, by
    have hEq : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion (inf_le_right : U ⊓ V ≤ V),
          continuous_inclusion inf_le_right⟩)).app (op ⦋k⦌) σ.val) =
        (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app (op ⦋k⦌)
          σ.val := by
      apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
      ext _; rfl
    change F.isMem k _; rw [hEq]; exact σ.prop⟩

/-- **Universal Small-Simplices Mayer–Vietoris Short Exact Sequence** for ANY `SimplexFamily F`,
ANY field `K`, and ANY open sets `U, V : Opens M`! -/
def SimplexFamily.smallMayerVietorisSES {M : Type u} [TopologicalSpace M] (F : SimplexFamily M)
    (K : Type*) [Field K] (U V : Opens M) :
    SimpleCochainSES (F.smallCochainComplex K U V)
      (((F.restrictOpens U).cochainComplex K).prod ((F.restrictOpens V).cochainComplex K))
      ((F.restrictOpens (U ⊓ V)).cochainComplex K) :=
  let iHom : SimpleCochainHom (F.smallCochainComplex K U V)
      (((F.restrictOpens U).cochainComplex K).prod ((F.restrictOpens V).cochainComplex K)) :=
    { f := fun k ↦
        { toFun := fun φ ↦
            (fun σ ↦ φ (F.pushLeftSmall U V σ), fun σ ↦ φ (F.pushRightSmall U V σ))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := fun k φ ↦ by
        refine Prod.ext (funext fun σ ↦ ?_) (funext fun σ ↦ ?_)
        · change (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
              φ (F.pushLeftSmall U V ((F.restrictOpens U).face i σ))) =
            ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F.smallFace i (F.pushLeftSmall U V σ))
          rfl
        · change (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
              φ (F.pushRightSmall U V ((F.restrictOpens V).face i σ))) =
            ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) * φ (F.smallFace i (F.pushRightSmall U V σ))
          rfl }
  let pHom : SimpleCochainHom
      (((F.restrictOpens U).cochainComplex K).prod ((F.restrictOpens V).cochainComplex K))
      ((F.restrictOpens (U ⊓ V)).cochainComplex K) :=
    { f := fun k ↦
        { toFun := fun ⟨ψU, ψV⟩ σ ↦
            ψU (F.pushInterLeft U V σ) - ψV (F.pushInterRight U V σ)
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ funext fun σ ↦ by
            change (a₁ (F.pushInterLeft U V σ) + a₂ (F.pushInterLeft U V σ)) -
              (b₁ (F.pushInterRight U V σ) + b₂ (F.pushInterRight U V σ)) =
              (a₁ (F.pushInterLeft U V σ) - b₁ (F.pushInterRight U V σ)) +
              (a₂ (F.pushInterLeft U V σ) - b₂ (F.pushInterRight U V σ))
            ring
          map_smul' := fun c ⟨a, b⟩ ↦ funext fun σ ↦ by
            change c * a (F.pushInterLeft U V σ) - c * b (F.pushInterRight U V σ) =
              c * (a (F.pushInterLeft U V σ) - b (F.pushInterRight U V σ))
            ring }
      comm := fun k ⟨ψU, ψV⟩ ↦ funext fun σ ↦ by
        change ∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            (ψU (F.pushInterLeft U V ((F.restrictOpens (U ⊓ V)).face i σ)) -
             ψV (F.pushInterRight U V ((F.restrictOpens (U ⊓ V)).face i σ))) =
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            ψU ((F.restrictOpens U).face i (F.pushInterLeft U V σ))) -
          (∑ i : Fin (k + 2), ((-1 : K) ^ i.val) *
            ψV ((F.restrictOpens V).face i (F.pushInterRight U V σ)))
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rfl }
  { i := iHom
    p := pHom
    i_inj := fun k φ₁ φ₂ hEq ↦ funext fun σ ↦ by
      have hU := congrArg Prod.fst hEq
      have hV := congrArg Prod.snd hEq
      rcases σ.prop with hσU | hσV
      · let τ : (F.restrictOpens U).Simplex k :=
          ⟨liftSimplexToOpens σ.val.val hσU, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
        have hpush : F.pushLeftSmall U V τ = σ :=
          Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val hσU))
        rw [← hpush]; exact congrFun hU τ
      · let τ : (F.restrictOpens V).Simplex k :=
          ⟨liftSimplexToOpens σ.val.val hσV, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
        have hpush : F.pushRightSmall U V τ = σ :=
          Subtype.ext (Subtype.ext (pushforward_liftSimplexToOpens σ.val.val hσV))
        rw [← hpush]; exact congrFun hV τ
    p_surj := fun k η ↦ by
      open Classical in
      let ψU : (F.restrictOpens U).Cochain K k := fun σ ↦
        if hV : ∀ z, ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ.val) z).val ∈ V then
          let hUVz : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
              (F.pushLeftSmall U V σ).val.val) z ∈ (U ⊓ V : Opens M) := fun z ↦
            Opens.mem_inf.mpr ⟨((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ.val) z).prop, hV z⟩
          η ⟨liftSimplexToOpens (F.pushLeftSmall U V σ).val.val hUVz, by
            change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.prop⟩
        else 0
      refine ⟨(ψU, 0), funext fun σ ↦ ?_⟩
      change ψU (F.pushInterLeft U V σ) - 0 = η σ
      rw [sub_zero]
      have hV : ∀ z, ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
          (F.pushInterLeft U V σ).val) z).val ∈ V := fun z ↦
        ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌) σ.val) z).prop.2
      dsimp only [ψU]
      rw [dite_eq_left_of_eq_true (eq_true hV)]
      refine congrArg η (Subtype.ext ?_)
      apply (TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌)).injective
      ext (z : StdSimplex ℝ (Fin (k + 1)))
      dsimp [liftSimplexToOpens]; rw [Equiv.apply_symm_apply]; rfl
    exact := fun k ⟨ψU, ψV⟩ ↦ by
      constructor
      · intro h0
        have hagree : ∀ σ : (F.restrictOpens (U ⊓ V)).Simplex k,
            ψU (F.pushInterLeft U V σ) = ψV (F.pushInterRight U V σ) := fun σ ↦
          sub_eq_zero.mp (congrFun h0 σ)
        open Classical in
        let φ : F.SmallCochain K U V k := fun σ ↦
          if hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ U then
            ψU ⟨liftSimplexToOpens σ.val.val hU, by
              change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
          else
            have hV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ.val.val) z ∈ V :=
              σ.prop.resolve_left hU
            ψV ⟨liftSimplexToOpens σ.val.val hV, by
              change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.val.prop⟩
        refine ⟨φ, Prod.ext (funext fun σ ↦ ?_) (funext fun σ ↦ ?_)⟩
        · have hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
              (F.pushLeftSmall U V σ).val.val) z ∈ U := fun z ↦
            ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌) σ.val) z).prop
          change φ (F.pushLeftSmall U V σ) = ψU σ
          dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hU)]
          exact congrArg ψU (Subtype.ext (liftSimplexToOpens_pushforward σ.val hU))
        · change φ (F.pushRightSmall U V σ) = ψV σ
          dsimp only [φ]
          by_cases hU : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
              (F.pushRightSmall U V σ).val.val) z ∈ U
          · rw [dite_eq_left_of_eq_true (eq_true hU)]
            have hV : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
                (F.pushRightSmall U V σ).val.val) z ∈ V := fun z ↦
              ((TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌) σ.val) z).prop
            have hUVz : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)
                (F.pushRightSmall U V σ).val.val) z ∈ (U ⊓ V : Opens M) := fun z ↦
              Opens.mem_inf.mpr ⟨hU z, hV z⟩
            let τ : (F.restrictOpens (U ⊓ V)).Simplex k :=
              ⟨liftSimplexToOpens (F.pushRightSmall U V σ).val.val hUVz, by
                change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.prop⟩
            have hL : F.pushInterLeft U V τ = ⟨liftSimplexToOpens _ hU, by
                change F.isMem k _; rw [pushforward_liftSimplexToOpens]; exact σ.prop⟩ := by
              apply Subtype.ext
              apply (TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)).injective
              ext (z : StdSimplex ℝ (Fin (k + 1)))
              change ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌) τ.val) z).val =
                ((TopCat.toSSetObjEquiv (TopCat.of U) (op ⦋k⦌)
                  (liftSimplexToOpens _ hU)) z).val
              dsimp only [τ, liftSimplexToOpens]
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
            have hR : F.pushInterRight U V τ = σ := by
              apply Subtype.ext
              apply (TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌)).injective
              ext (z : StdSimplex ℝ (Fin (k + 1)))
              change ((TopCat.toSSetObjEquiv (TopCat.of (U ⊓ V : Opens M)) (op ⦋k⦌) τ.val) z).val =
                ((TopCat.toSSetObjEquiv (TopCat.of V) (op ⦋k⦌) σ.val) z).val
              dsimp only [τ, liftSimplexToOpens]
              rw [Equiv.apply_symm_apply]; rfl
            rw [← hL, hagree τ, hR]
          · rw [dite_eq_right_of_eq_false (eq_false hU)]
            exact congrArg ψV (Subtype.ext (liftSimplexToOpens_pushforward σ.val _))
      · rintro ⟨φ, hφ⟩
        have hU : (fun σ ↦ φ (F.pushLeftSmall U V σ)) = ψU := congrArg Prod.fst hφ
        have hV : (fun σ ↦ φ (F.pushRightSmall U V σ)) = ψV := congrArg Prod.snd hφ
        funext σ
        change ψU (F.pushInterLeft U V σ) - ψV (F.pushInterRight U V σ) = 0
        rw [← hU, ← hV]
        have hEq : F.pushLeftSmall U V (F.pushInterLeft U V σ) =
            F.pushRightSmall U V (F.pushInterRight U V σ) := by
          apply Subtype.ext; apply Subtype.ext
          apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
          ext _; rfl
        dsimp only
        rw [hEq, sub_self] }

/-- Canonical identification of `((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ`
with `(smoothSimplexFamily E U).cochainComplex ℂ` (via `isRealSmoothSimplex_opens_iff`). -/
def smoothRestrictOpensEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U : Opens M) (k : ℕ) :
    ((smoothSimplexFamily E M).restrictOpens U).Simplex k ≃
      (smoothSimplexFamily E U).Simplex k where
  toFun σ := ⟨σ.val, (isRealSmoothSimplex_opens_iff U σ.val).mpr σ.prop⟩
  invFun σ := ⟨σ.val, (isRealSmoothSimplex_opens_iff U σ.val).mp σ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Induced `ℂ`-linear isomorphism on cohomology between `(smoothSimplexFamily E M).restrictOpens U`
and `RealSmoothSingularCohomology E U k`. -/
def smoothRestrictOpensCohomEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U : Opens M) (k : ℕ) :
    (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).H k ≃ₗ[ℂ]
      RealSmoothSingularCohomology E U k :=
  let toZ : (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).Z k ≃ₗ[ℂ]
      RealSmoothSingularCocycles E U k :=
    { toFun := fun φ ↦ ⟨fun σ ↦ φ.val ((smoothRestrictOpensEquiv U k).symm σ), by
        rw [RealSmoothSingularCocycles, LinearMap.mem_ker]
        funext σ
        exact congrFun (show ((smoothSimplexFamily E M).restrictOpens U).coboundary ℂ k φ.val = 0
          from φ.prop) ((smoothRestrictOpensEquiv U (k + 1)).symm σ)⟩
      invFun := fun ψ ↦ ⟨fun σ ↦ ψ.val (smoothRestrictOpensEquiv U k σ), by
        change (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).d k _ = 0
        funext σ
        exact congrFun (show realSmoothSingularCoboundary E U k ψ.val = 0 from ψ.prop)
          (smoothRestrictOpensEquiv U (k + 1) σ)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).H k →ₗ[ℂ]
      RealSmoothSingularCohomology E U k :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp toZ.toLinearMap) (by
      intro φ hφ
      cases k with
      | zero => rw [SimpleCochainComplex.B, Submodule.mem_bot] at hφ; subst hφ; simp
      | succ k' =>
        rcases hφ with ⟨η, hη⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨fun σ ↦ η ((smoothRestrictOpensEquiv U k').symm σ),
          funext fun σ ↦ congrFun hη ((smoothRestrictOpensEquiv U (k' + 1)).symm σ)⟩)
  let bwd : RealSmoothSingularCohomology E U k →ₗ[ℂ]
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).H k :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp toZ.symm.toLinearMap) (by
      intro ψ hψ
      cases k with
      | zero => rw [RealSmoothSingularCoboundaries, Submodule.mem_bot] at hψ; subst hψ; simp
      | succ k' =>
        rcases hψ with ⟨η, hη⟩
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨fun σ ↦ η (smoothRestrictOpensEquiv U k' σ),
          funext fun σ ↦ congrFun hη (smoothRestrictOpensEquiv U (k' + 1) σ)⟩)
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; intro y
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl)
    (by
      apply LinearMap.ext; intro x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl)

/-- **Mayer–Vietoris Five-Lemma Theorem for `C^∞` de Rham vs Smooth Singular Cohomology**:
if `U ⊔ V = ⊤` on a Hausdorff σ-compact real `C^∞` manifold `M`, and
`realCInfDeRhamToSmoothSingular` is bijective on `U`, `V`, and `U ⊓ V` in all degrees, then it is
bijective on `M` in all degrees! -/
theorem mayerVietoris_fiveLemma_cinfDeRham {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E M k) := by
  let S₁ := deRhamMayerVietorisSES (E := E) hUV
  let S₂ := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let intU (m : ℕ) : (realCInfDeRhamComplex E U).obj m →ₗ[ℂ]
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).obj m :=
    { toFun := fun ξ σ ↦ realCInfSimplexIntegral E U m (smoothRestrictOpensEquiv U m σ) ξ
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  let intV (m : ℕ) : (realCInfDeRhamComplex E V).obj m →ₗ[ℂ]
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ).obj m :=
    { toFun := fun ξ σ ↦ realCInfSimplexIntegral E V m (smoothRestrictOpensEquiv V m σ) ξ
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  let intUV (m : ℕ) : (realCInfDeRhamComplex E (U ⊓ V : Opens M)).obj m →ₗ[ℂ]
      (((smoothSimplexFamily E M).restrictOpens (U ⊓ V)).cochainComplex ℂ).obj m :=
    { toFun := fun ξ σ ↦
        realCInfSimplexIntegral E (U ⊓ V : Opens M) m (smoothRestrictOpensEquiv (U ⊓ V) m σ) ξ
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  let intM (m : ℕ) : (realCInfDeRhamComplex E M).obj m →ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).obj m :=
    { toFun := fun ξ σ ↦ realCInfSimplexIntegral E M m σ.val ξ
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  let mor : SimpleCochainSESMorphism S₁ S₂ :=
    { α :=
        { f := intM
          comm := fun m ξ ↦ funext fun σ ↦ realCInfSimplexIntegral_extDeriv σ.val ξ }
      β :=
        { f := fun m ↦ LinearMap.prodMap (intU m) (intV m)
          comm := fun m ⟨ξU, ξV⟩ ↦ Prod.ext
            (funext fun σ ↦ realCInfSimplexIntegral_extDeriv
              (smoothRestrictOpensEquiv U (m + 1) σ) ξU)
            (funext fun σ ↦ realCInfSimplexIntegral_extDeriv
              (smoothRestrictOpensEquiv V (m + 1) σ) ξV) }
      γ :=
        { f := intUV
          comm := fun m ξ ↦ funext fun σ ↦ realCInfSimplexIntegral_extDeriv
            (smoothRestrictOpensEquiv (U ⊓ V) (m + 1) σ) ξ }
      comm_i := fun m (ξ : RealCInfForm E M m) ↦ Prod.ext
        (funext fun σ ↦ by
          let σU : (RealSmoothSingularSet E U) _⦋m⦌ := smoothRestrictOpensEquiv U m σ
          have hσ : ((smoothSimplexFamily E M).pushLeftSmall U V σ).val =
              (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) U)).app (op ⦋m⦌)
                σU := Subtype.ext rfl
          change realCInfSimplexIntegral E M m
              ((smoothSimplexFamily E M).pushLeftSmall U V σ).val ξ = _
          rw [hσ]
          exact (realCInfSimplexIntegral_pullbackForm (RealSmoothMap.opensSubtypeVal (E := E) U)
            σU ξ).symm)
        (funext fun σ ↦ by
          let σV : (RealSmoothSingularSet E V) _⦋m⦌ := smoothRestrictOpensEquiv V m σ
          have hσ : ((smoothSimplexFamily E M).pushRightSmall U V σ).val =
              (realSmoothSingularSetMap (RealSmoothMap.opensSubtypeVal (E := E) V)).app (op ⦋m⦌)
                σV := Subtype.ext rfl
          change realCInfSimplexIntegral E M m
              ((smoothSimplexFamily E M).pushRightSmall U V σ).val ξ = _
          rw [hσ]
          exact (realCInfSimplexIntegral_pullbackForm (RealSmoothMap.opensSubtypeVal (E := E) V)
            σV ξ).symm)
      comm_p := fun m ⟨(ξU : RealCInfForm E U m), (ξV : RealCInfForm E V m)⟩ ↦ funext fun σ ↦ by
        let σUV : (RealSmoothSingularSet E (U ⊓ V : Opens M)) _⦋m⦌ :=
          smoothRestrictOpensEquiv (U ⊓ V) m σ
        change realCInfSimplexIntegral E U m
            (smoothRestrictOpensEquiv U m ((smoothSimplexFamily E M).pushInterLeft U V σ)) ξU -
          realCInfSimplexIntegral E V m
            (smoothRestrictOpensEquiv V m ((smoothSimplexFamily E M).pushInterRight U V σ)) ξV =
          realCInfSimplexIntegral E (U ⊓ V : Opens M) m σUV
            (realCInfPullbackForm
              (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) m ξU -
             realCInfPullbackForm
              (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) m ξV)
        rw [map_sub,
          realCInfSimplexIntegral_pullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) σUV ξU,
          realCInfSimplexIntegral_pullbackForm
            (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) σUV ξV]
        exact congrArg₂ (· - ·)
          (congrArg (fun τ ↦ realCInfSimplexIntegral E U m τ ξU) (Subtype.ext rfl))
          (congrArg (fun τ ↦ realCInfSimplexIntegral E V m τ ξV) (Subtype.ext rfl)) }
  have hγ_bij : ∀ m, Function.Bijective (mor.γ.cohom m) := fun m ↦ by
    have hcomp : (smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) m).toLinearMap.comp
        (mor.γ.cohom m) = realCInfDeRhamToSmoothSingular E (U ⊓ V : Opens M) m := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    have hbij_comp : Function.Bijective
        ((smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) m).toLinearMap.comp (mor.γ.cohom m)) := by
      rw [hcomp]; exact hUV_inter m
    exact (Function.Bijective.of_comp_iff'
      (smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) m).bijective _).mp hbij_comp
  have hβ_bij : ∀ m, Function.Bijective (mor.β.cohom m) := fun m ↦ by
    let eL := SimpleCochainComplex.prodCohomEquiv (realCInfDeRhamComplex E U)
      (realCInfDeRhamComplex E V) m
    let eR := (SimpleCochainComplex.prodCohomEquiv
        ((smoothSimplexFamily E M).restrictOpens U |>.cochainComplex ℂ)
        ((smoothSimplexFamily E M).restrictOpens V |>.cochainComplex ℂ) m).trans
      (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U m)
        (smoothRestrictOpensCohomEquiv (E := E) V m))
    have hcomp : (eR : _ → _) ∘ (mor.β.cohom m) ∘ (eL.symm : _ → _) =
        Prod.map (realCInfDeRhamToSmoothSingular E U m)
          (realCInfDeRhamToSmoothSingular E V m) := by
      ext ⟨xU, xV⟩
      · obtain ⟨zU, rfl⟩ := Submodule.Quotient.mk_surjective _ xU
        obtain ⟨zV, rfl⟩ := Submodule.Quotient.mk_surjective _ xV
        let αU : RealCInfForm E U m := zU.val
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; funext σ
        change realCInfSimplexIntegral E U m _ (αU + 0) =
          realCInfSimplexIntegral E U m _ αU
        rw [add_zero]; rfl
      · obtain ⟨zU, rfl⟩ := Submodule.Quotient.mk_surjective _ xU
        obtain ⟨zV, rfl⟩ := Submodule.Quotient.mk_surjective _ xV
        let αV : RealCInfForm E V m := zV.val
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; funext σ
        change realCInfSimplexIntegral E V m _ (0 + αV) =
          realCInfSimplexIntegral E V m _ αV
        rw [zero_add]; rfl
    have hprod_bij : Function.Bijective (Prod.map (realCInfDeRhamToSmoothSingular E U m)
        (realCInfDeRhamToSmoothSingular E V m)) :=
      Function.Bijective.prodMap (hU m) (hV m)
    rw [← hcomp] at hprod_bij
    have h1 := (Function.Bijective.of_comp_iff' eR.bijective _).mp hprod_bij
    exact (Function.Bijective.of_comp_iff _ eL.symm.bijective).mp h1
  have hα_bij := mor.bijective_of_sides hβ_bij hγ_bij k
  have hcomp_M : ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k).comp
      (realCInfDeRhamToSmoothSingular E M k) = mor.α.cohom k := by
    apply LinearMap.ext; intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
  have hres_bij := smoothSmallRestrictCohom_bijective (E := E) hUV k
  have hbij_comp : Function.Bijective
      (((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k).comp
        (realCInfDeRhamToSmoothSingular E M k)) := by
    rw [hcomp_M]; exact hα_bij
  exact (Function.Bijective.of_comp_iff' hres_bij _).mp hbij_comp

/-- **Mayer–Vietoris Five-Lemma Theorem for Rational vs Smooth Singular Cohomology**:
if `U ⊔ V = ⊤` on a real `C^∞` manifold `M`, and `realSingularToSmoothSingular` is bijective on
`U`, `V`, and `U ⊓ V` in all degrees, then it is bijective on `M` in all degrees! -/
theorem mayerVietoris_fiveLemma_singular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU : ∀ k, Function.Bijective (realSingularToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (realSingularToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (realSingularToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E M k) := by
  let S₁ := (contSimplexFamily M).smallMayerVietorisSES ℚ U V
  let S₂ := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let fA (m : ℕ) (φ : ((contSimplexFamily M).smallCochainComplex ℚ U V).obj m) :
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).obj m :=
    fun σ ↦ (φ ⟨⟨σ.val.val, trivial⟩, σ.prop⟩ : ℂ)
  let fU (m : ℕ) (φ : (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).obj m) :
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).obj m :=
    fun σ ↦ (φ ⟨σ.val, trivial⟩ : ℂ)
  let fV (m : ℕ) (φ : (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).obj m) :
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ).obj m :=
    fun σ ↦ (φ ⟨σ.val, trivial⟩ : ℂ)
  let fC (m : ℕ) (φ : (((contSimplexFamily M).restrictOpens (U ⊓ V)).cochainComplex ℚ).obj m) :
      (((smoothSimplexFamily E M).restrictOpens (U ⊓ V)).cochainComplex ℂ).obj m :=
    fun σ ↦ (φ ⟨σ.val, trivial⟩ : ℂ)
  let fB (m : ℕ)
      (p : ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).obj m) :
      ((((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).prod
        (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ)).obj m :=
    (fU m p.1, fV m p.2)
  have hfA_add : ∀ m x y, fA m (x + y) = fA m x + fA m y := fun _ x y ↦ funext fun σ ↦ by
    change ((x _ + y _ : ℚ) : ℂ) = (x _ : ℂ) + (y _ : ℂ); exact Rat.cast_add _ _
  have hfA_smul : ∀ m (q : ℚ) x, fA m (q • x) = (q : ℂ) • fA m x := fun _ q x ↦ funext fun σ ↦ by
    change ((q * x _ : ℚ) : ℂ) = (q : ℂ) * (x _ : ℂ); exact Rat.cast_mul _ _
  have hfU_add : ∀ m x y, fU m (x + y) = fU m x + fU m y := fun _ x y ↦ funext fun σ ↦ by
    change ((x _ + y _ : ℚ) : ℂ) = (x _ : ℂ) + (y _ : ℂ); exact Rat.cast_add _ _
  have hfU_smul : ∀ m (q : ℚ) x, fU m (q • x) = (q : ℂ) • fU m x := fun _ q x ↦ funext fun σ ↦ by
    change ((q * x _ : ℚ) : ℂ) = (q : ℂ) * (x _ : ℂ); exact Rat.cast_mul _ _
  have hfV_add : ∀ m x y, fV m (x + y) = fV m x + fV m y := fun _ x y ↦ funext fun σ ↦ by
    change ((x _ + y _ : ℚ) : ℂ) = (x _ : ℂ) + (y _ : ℂ); exact Rat.cast_add _ _
  have hfV_smul : ∀ m (q : ℚ) x, fV m (q • x) = (q : ℂ) • fV m x := fun _ q x ↦ funext fun σ ↦ by
    change ((q * x _ : ℚ) : ℂ) = (q : ℂ) * (x _ : ℂ); exact Rat.cast_mul _ _
  have hfC_add : ∀ m x y, fC m (x + y) = fC m x + fC m y := fun _ x y ↦ funext fun σ ↦ by
    change ((x _ + y _ : ℚ) : ℂ) = (x _ : ℂ) + (y _ : ℂ); exact Rat.cast_add _ _
  have hfC_smul : ∀ m (q : ℚ) x, fC m (q • x) = (q : ℂ) • fC m x := fun _ q x ↦ funext fun σ ↦ by
    change ((q * x _ : ℚ) : ℂ) = (q : ℂ) * (x _ : ℂ); exact Rat.cast_mul _ _
  have hfB_add : ∀ m x y, fB m (x + y) = fB m x + fB m y := fun m x y ↦
    Prod.ext (hfU_add m x.1 y.1) (hfV_add m x.2 y.2)
  have hfB_smul : ∀ m (q : ℚ) x, fB m (q • x) = (q : ℂ) • fB m x := fun m q x ↦
    Prod.ext (hfU_smul m q x.1) (hfV_smul m q x.2)
  have hfA0 : ∀ m, fA m 0 = 0 := fun m ↦ by have h := hfA_smul m 0 0; simpa using h
  have hfB0 : ∀ m, fB m 0 = 0 := fun m ↦ by have h := hfB_smul m 0 0; simpa using h
  have hfC0 : ∀ m, fC m 0 = 0 := fun m ↦ by have h := hfC_smul m 0 0; simpa using h
  have hdA : ∀ m φ, ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).d m (fA m φ) =
      fA (m + 1) (((contSimplexFamily M).smallCochainComplex ℚ U V).d m φ) := fun m φ ↦
    funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ ⟨⟨((smoothSimplexFamily E M).smallFace i σ).val.val, trivial⟩,
            ((smoothSimplexFamily E M).smallFace i σ).prop⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ ((contSimplexFamily M).smallFace i ⟨⟨σ.val.val, trivial⟩, σ.prop⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact congrArg₂ (· * ·) rfl
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext (Subtype.ext rfl))))
  have hdU : ∀ m φ, (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).d m (fU m φ) =
      fU (m + 1) ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).d m φ) := fun m φ ↦
    funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ ⟨(((smoothSimplexFamily E M).restrictOpens U).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ (((contSimplexFamily M).restrictOpens U).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact congrArg₂ (· * ·) rfl
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext rfl)))
  have hdV : ∀ m φ, (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ).d m (fV m φ) =
      fV (m + 1) ((((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).d m φ) := fun m φ ↦
    funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ ⟨(((smoothSimplexFamily E M).restrictOpens V).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ (((contSimplexFamily M).restrictOpens V).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact congrArg₂ (· * ·) rfl
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext rfl)))
  have hdB : ∀ m p,
      ((((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ).prod
        (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ)).d m (fB m p) =
      fB (m + 1) (((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
        (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).d m p) := fun m ⟨p1, p2⟩ ↦
    Prod.ext (hdU m p1) (hdV m p2)
  have hdC : ∀ m φ,
      (((smoothSimplexFamily E M).restrictOpens (U ⊓ V)).cochainComplex ℂ).d m (fC m φ) =
      fC (m + 1) ((((contSimplexFamily M).restrictOpens (U ⊓ V)).cochainComplex ℚ).d m φ) :=
    fun m φ ↦ funext fun σ ↦ by
      change (∑ i : Fin (m + 2), ((-1 : ℂ) ^ i.val) *
          (φ ⟨(((smoothSimplexFamily E M).restrictOpens (U ⊓ V)).face i σ).val, trivial⟩ : ℂ)) =
        Rat.cast (∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) *
          φ (((contSimplexFamily M).restrictOpens (U ⊓ V)).face i ⟨σ.val, trivial⟩))
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact congrArg₂ (· * ·) rfl
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext rfl)))
  -- Helper to lift an additive `ℚ`-semilinear cochain map to `ℂ ⊗_ℚ H^m(A₁) →ₗ[ℂ] H^m(A₂)`
  let liftC {A₁ : SimpleCochainComplex ℚ} {A₂ : SimpleCochainComplex ℂ}
      (g : ∀ m, A₁.obj m → A₂.obj m)
      (hg_add : ∀ m x y, g m (x + y) = g m x + g m y)
      (hg_smul : ∀ m (q : ℚ) x, g m (q • x) = (q : ℂ) • g m x)
      (hg : ∀ m x, A₂.d m (g m x) = g (m + 1) (A₁.d m x)) (m : ℕ) :
      Complexification (A₁.H m) →ₗ[ℂ] A₂.H m :=
    letI : Module ℚ (A₂.H m) := Module.compHom (A₂.H m) (algebraMap ℚ ℂ)
    letI : IsScalarTower ℚ ℂ (A₂.H m) :=
      { smul_assoc := fun q c v ↦ by
          rw [Algebra.smul_def]
          change (algebraMap ℚ ℂ q * c) • v = (algebraMap ℚ ℂ q) • (c • v)
          rw [mul_smul] }
    have hg0 : ∀ r, g r 0 = 0 := fun r ↦ by
      have h := hg_smul r 0 0; simpa using h
    let toQ : A₁.H m →ₗ[ℚ] A₂.H m :=
      let toZ : A₁.Z m →ₗ[ℚ] A₂.H m :=
        { toFun := fun z ↦ A₂.mkClass (g m z.val) (by
            rw [hg, show A₁.d m z.val = 0 from z.prop, hg0])
          map_add' := fun z₁ z₂ ↦ by
            change A₂.mkClass (g m (z₁.val + z₂.val)) _ = _
            simp_rw [hg_add]; rfl
          map_smul' := fun q z ↦ by
            change A₂.mkClass (g m (q • z.val)) _ = (algebraMap ℚ ℂ q) • A₂.mkClass (g m z.val) _
            simp_rw [hg_smul]; rfl }
      Submodule.liftQ (A₁.B m) toZ (by
        intro z hz
        cases m with
        | zero =>
          rw [SimpleCochainComplex.B, Submodule.mem_bot] at hz; subst hz
          change A₂.mkClass (g 0 0) (by rw [hg, map_zero, hg0]) = 0
          rw [A₂.mkClass_eq_zero_zero]; exact hg0 0
        | succ m' =>
          rcases hz with ⟨y, hy⟩
          change A₂.mkClass (g (m' + 1) z.val)
            (by rw [hg, show A₁.d (m' + 1) z.val = 0 from z.prop, hg0]) = 0
          rw [A₂.mkClass_eq_zero_succ]
          exact ⟨g m' y, by rw [hg, hy]; rfl⟩)
    let bilin : ℂ →ₗ[ℂ] (A₁.H m →ₗ[ℚ] A₂.H m) :=
      { toFun := fun c ↦
          { toFun := fun x ↦ c • toQ x
            map_add' := fun _ _ ↦ by rw [map_add, smul_add]
            map_smul' := fun q x ↦ by
              rw [map_smul, RingHom.id_apply]
              change c • ((algebraMap ℚ ℂ q) • toQ x) = (algebraMap ℚ ℂ q) • (c • toQ x)
              rw [smul_comm] }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_smul c₁ c₂ (toQ x)
        map_smul' := fun a c ↦ LinearMap.ext fun x ↦ by
          change (a * c) • toQ x = a • (c • toQ x); rw [mul_smul] }
    TensorProduct.AlgebraTensorModule.lift bilin
  have hlift_tmul : ∀ {A₁ : SimpleCochainComplex ℚ} {A₂ : SimpleCochainComplex ℂ}
      (g : ∀ m, A₁.obj m → A₂.obj m)
      (hg_add : ∀ m x y, g m (x + y) = g m x + g m y)
      (hg_smul : ∀ m (q : ℚ) x, g m (q • x) = (q : ℂ) • g m x)
      (hg : ∀ m x, A₂.d m (g m x) = g (m + 1) (A₁.d m x))
      (m : ℕ) (c : ℂ) (x : A₁.obj m) (hx : A₁.d m x = 0),
      liftC g hg_add hg_smul hg m (c ⊗ₜ[ℚ] A₁.mkClass x hx) =
        c • A₂.mkClass (g m x) (by rw [hg, hx, show g (m + 1) 0 = 0 from by
          have h := hg_smul (m + 1) 0 0; simpa using h]) := fun _ _ _ _ _ _ _ _ ↦ rfl
  let contOpensEquiv (W : Opens M) (m : ℕ) :
      (((contSimplexFamily M).restrictOpens W).cochainComplex ℚ).H m ≃ₗ[ℚ]
        RationalSingularCohomology (TopCat.of W) m :=
    (singularCohomologyGroupEquivFamily W m).symm.trans
      (singularCohomologyEquivRational (TopCat.of W) m)
  have hC_bij : ∀ m, Function.Bijective (liftC fC hfC_add hfC_smul hdC m) := fun m ↦ by
    let eL := LinearEquiv.baseChange ℚ ℂ _ _ (contOpensEquiv (U ⊓ V) m)
    let eR := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) m
    have hcomp : eR.toLinearMap.comp (liftC fC hfC_add hfC_smul hdC m) =
        (realSingularToSmoothSingular E (U ⊓ V : Opens M) m).comp eL.toLinearMap := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul c y =>
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change eR (liftC fC hfC_add hfC_smul hdC m
            (c ⊗ₜ[ℚ] (((contSimplexFamily M).restrictOpens (U ⊓ V)).cochainComplex ℚ).mkClass
              φ.val (LinearMap.mem_ker.mp φ.prop))) =
          realSingularToSmoothSingular E (U ⊓ V : Opens M) m
            (c ⊗ₜ[ℚ] (singularCohomologyEquivRational (TopCat.of (U ⊓ V : Opens M)) m)
              (Submodule.Quotient.mk ⟨fun σ ↦ φ.val ⟨σ, trivial⟩, by
                rw [singularCocycles, LinearMap.mem_ker]
                funext σ
                exact congrFun (show (((contSimplexFamily M).restrictOpens (U ⊓ V)).cochainComplex
                  ℚ).d m φ.val = 0 from φ.prop) ⟨σ, trivial⟩⟩))
        rw [hlift_tmul fC hfC_add hfC_smul hdC, map_smul, realSingularToSmoothSingular_mk]; rfl
    have hbij : Function.Bijective
        ((realSingularToSmoothSingular E (U ⊓ V : Opens M) m).comp eL.toLinearMap) :=
      (hUV_inter m).comp eL.bijective
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij
  have hU_bij : ∀ m, Function.Bijective (liftC fU hfU_add hfU_smul hdU m) := fun m ↦ by
    let eL := LinearEquiv.baseChange ℚ ℂ _ _ (contOpensEquiv U m)
    let eR := smoothRestrictOpensCohomEquiv (E := E) U m
    have hcomp : eR.toLinearMap.comp (liftC fU hfU_add hfU_smul hdU m) =
        (realSingularToSmoothSingular E U m).comp eL.toLinearMap := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul c y =>
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change eR (liftC fU hfU_add hfU_smul hdU m
            (c ⊗ₜ[ℚ] (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).mkClass
              φ.val (LinearMap.mem_ker.mp φ.prop))) =
          realSingularToSmoothSingular E U m
            (c ⊗ₜ[ℚ] (singularCohomologyEquivRational (TopCat.of U) m)
              (Submodule.Quotient.mk ⟨fun σ ↦ φ.val ⟨σ, trivial⟩, by
                rw [singularCocycles, LinearMap.mem_ker]
                funext σ
                exact congrFun (show (((contSimplexFamily M).restrictOpens U).cochainComplex
                  ℚ).d m φ.val = 0 from φ.prop) ⟨σ, trivial⟩⟩))
        rw [hlift_tmul fU hfU_add hfU_smul hdU, map_smul, realSingularToSmoothSingular_mk]; rfl
    have hbij : Function.Bijective ((realSingularToSmoothSingular E U m).comp eL.toLinearMap) :=
      (hU m).comp eL.bijective
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij
  have hV_bij : ∀ m, Function.Bijective (liftC fV hfV_add hfV_smul hdV m) := fun m ↦ by
    let eL := LinearEquiv.baseChange ℚ ℂ _ _ (contOpensEquiv V m)
    let eR := smoothRestrictOpensCohomEquiv (E := E) V m
    have hcomp : eR.toLinearMap.comp (liftC fV hfV_add hfV_smul hdV m) =
        (realSingularToSmoothSingular E V m).comp eL.toLinearMap := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul c y =>
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change eR (liftC fV hfV_add hfV_smul hdV m
            (c ⊗ₜ[ℚ] (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).mkClass
              φ.val (LinearMap.mem_ker.mp φ.prop))) =
          realSingularToSmoothSingular E V m
            (c ⊗ₜ[ℚ] (singularCohomologyEquivRational (TopCat.of V) m)
              (Submodule.Quotient.mk ⟨fun σ ↦ φ.val ⟨σ, trivial⟩, by
                rw [singularCocycles, LinearMap.mem_ker]
                funext σ
                exact congrFun (show (((contSimplexFamily M).restrictOpens V).cochainComplex
                  ℚ).d m φ.val = 0 from φ.prop) ⟨σ, trivial⟩⟩))
        rw [hlift_tmul fV hfV_add hfV_smul hdV, map_smul, realSingularToSmoothSingular_mk]; rfl
    have hbij : Function.Bijective ((realSingularToSmoothSingular E V m).comp eL.toLinearMap) :=
      (hV m).comp eL.bijective
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij
  have hB_bij : ∀ m, Function.Bijective (liftC fB hfB_add hfB_smul hdB m) := fun m ↦ by
    let eProdQ := SimpleCochainComplex.prodCohomEquiv
      (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ)
      (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ) m
    let eDist := TensorProduct.prodRight ℚ ℂ ℂ
      ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).H m)
      ((((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).H m)
    let eL := (LinearEquiv.baseChange ℚ ℂ _ _ eProdQ).trans eDist
    let eR := SimpleCochainComplex.prodCohomEquiv
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) m
    have hcomp : eR.toLinearMap.comp (liftC fB hfB_add hfB_smul hdB m) =
        (LinearMap.prodMap (liftC fU hfU_add hfU_smul hdU m)
          (liftC fV hfV_add hfV_smul hdV m)).comp eL.toLinearMap := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul c y =>
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hz : ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
            (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).d m z.val = 0 := z.prop
        have hz1 : (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).d m z.val.1 = 0 :=
          congrArg Prod.fst hz
        have hz2 : (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).d m z.val.2 = 0 :=
          congrArg Prod.snd hz
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change eR (liftC fB hfB_add hfB_smul hdB m
            (c ⊗ₜ[ℚ] ((((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).prod
              (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ)).mkClass z.val hz)) =
          (liftC fU hfU_add hfU_smul hdU m
              (c ⊗ₜ[ℚ] (((contSimplexFamily M).restrictOpens U).cochainComplex ℚ).mkClass
                z.val.1 hz1),
           liftC fV hfV_add hfV_smul hdV m
              (c ⊗ₜ[ℚ] (((contSimplexFamily M).restrictOpens V).cochainComplex ℚ).mkClass
                z.val.2 hz2))
        rw [hlift_tmul fB hfB_add hfB_smul hdB, hlift_tmul fU hfU_add hfU_smul hdU,
          hlift_tmul fV hfV_add hfV_smul hdV, map_smul]; rfl
    have hprod_bij : Function.Bijective
        ((LinearMap.prodMap (liftC fU hfU_add hfU_smul hdU m)
          (liftC fV hfV_add hfV_smul hdV m)).comp eL.toLinearMap) :=
      (Function.Bijective.prodMap (hU_bij m) (hV_bij m)).comp eL.bijective
    rw [← hcomp] at hprod_bij
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hprod_bij
  have hA_bij := complexified_SES_fiveLemma S₁ S₂ fA fB fC hfA0 hfB0 hfC0 hdA hdB hdC
    (fun _ φ ↦ Prod.ext
      (funext fun _ ↦ congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext (Subtype.ext rfl))))
      (funext fun _ ↦ congrArg (Rat.cast : ℚ → ℂ) (congrArg φ (Subtype.ext (Subtype.ext rfl)))))
    (fun _ ⟨φU, φV⟩ ↦ funext fun _ ↦ by
      change (φU _ : ℂ) - (φV _ : ℂ) = ((φU _ - φV _ : ℚ) : ℂ)
      rw [Rat.cast_sub]
      exact congrArg₂ (· - ·)
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φU (Subtype.ext rfl)))
        (congrArg (Rat.cast : ℚ → ℂ) (congrArg φV (Subtype.ext rfl))))
    (liftC fA hfA_add hfA_smul hdA) (liftC fB hfB_add hfB_smul hdB)
    (liftC fC hfC_add hfC_smul hdC)
    (hlift_tmul fA hfA_add hfA_smul hdA) (hlift_tmul fB hfB_add hfB_smul hdB)
    (hlift_tmul fC hfC_add hfC_smul hdC) hB_bij hC_bij k
  let eQ_M : RationalSingularCohomology (TopCat.of M) k ≃ₗ[ℚ]
      ((contSimplexFamily M).smallCochainComplex ℚ U V).H k :=
    (singularCohomologyEquivRational (TopCat.of M) k).symm.trans
      ((singularCohomologyGroupEquivFamily M k).trans
        (LinearEquiv.ofBijective ((contSimplexFamily M).smallRestrictCohom ℚ U V k)
          (contSmallRestrictCohom_bijective hUV k)))
  let eC_M := LinearEquiv.baseChange ℚ ℂ _ _ eQ_M
  let eS_M : RealSmoothSingularCohomology E M k ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H k :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k)
      (smoothSmallRestrictCohom_bijective (E := E) hUV k)
  have hcomp_M : eS_M.toLinearMap.comp (realSingularToSmoothSingular E M k) =
      (liftC fA hfA_add hfA_smul hdA k).comp eC_M.toLinearMap := by
    apply LinearMap.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul c y =>
      obtain ⟨y', rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) k).surjective y
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y'
      rw [LinearMap.comp_apply, LinearMap.comp_apply, realSingularToSmoothSingular_mk]
      have hφ_ker : ((contSimplexFamily M).smallCochainComplex ℚ U V).d k
          (fun σ ↦ φ.val σ.val.val) = 0 := by
        funext σ; exact congrFun (show singularCoboundary _ k φ.val = 0 from φ.prop) σ.val.val
      have htm := hlift_tmul fA hfA_add hfA_smul hdA k c (fun σ ↦ φ.val σ.val.val) hφ_ker
      have hsym : eC_M (c ⊗ₜ[ℚ] (singularCohomologyEquivRational (TopCat.of M) k)
          (Submodule.Quotient.mk φ)) =
          c ⊗ₜ[ℚ] ((contSimplexFamily M).smallCochainComplex ℚ U V).mkClass
            (fun σ ↦ φ.val σ.val.val) hφ_ker := by
        change c ⊗ₜ[ℚ] eQ_M ((singularCohomologyEquivRational (TopCat.of M) k)
          (Submodule.Quotient.mk φ)) = _
        congr 1
        dsimp only [eQ_M, LinearEquiv.trans_apply]
        rw [LinearEquiv.symm_apply_apply]; rfl
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hsym, htm, map_smul]; rfl
  have hRHS_bij : Function.Bijective ((liftC fA hfA_add hfA_smul hdA k).comp eC_M.toLinearMap) :=
    hA_bij.comp eC_M.bijective
  rw [← hcomp_M] at hRHS_bij
  exact (Function.Bijective.of_comp_iff' eS_M.bijective _).mp hRHS_bij

-- === SECTION 3D: Open Unions Mayer–Vietoris and Smooth Singular Exact Sequence Helpers ===

/-- Diffeomorphism between `U : Opens M` and `Subtype.val ⁻¹' U : Opens W` when `U ≤ W`. -/
def opensPullbackDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U W : Opens M} (hUW : U ≤ W) :
    RealSmoothHomotopyEquiv E E U
      (⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩ : Opens W) :=
  let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let fwd : RealSmoothMap E E U U' :=
    RealSmoothMap.ofLocalChart (fun x ↦ ⟨⟨x.val, hUW x.prop⟩, x.prop⟩)
      ((continuous_subtypeVal.subtype_mk (fun x ↦ hUW x.prop)).subtype_mk (fun x ↦ x.prop))
      fun x ↦ by
        let y : U' := ⟨⟨x.val, hUW x.prop⟩, x.prop⟩
        let eM := chartAt E x.val
        let eU := eM.subtypeRestr ⟨x⟩
        let eW := eM.subtypeRestr ⟨⟨x.val, hUW x.prop⟩⟩
        let eU' := eW.subtypeRestr ⟨y⟩
        refine ⟨eU, chart_mem_atlas E x, eU', chart_mem_atlas E y,
          mem_chart_source E x, mem_chart_source E y, ?_⟩
        have hev : (eU' ∘ (fun z : U ↦ (⟨⟨z.val, hUW z.prop⟩, z.prop⟩ : U')) ∘ eU.symm) =ᶠ[
            𝓝 (eU x)] _root_.id := by
          filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source E x))] with z hz
          exact eU.right_inv hz
        exact contDiffAt_id.congr_of_eventuallyEq hev
  let bwd : RealSmoothMap E E U' U :=
    RealSmoothMap.ofLocalChart (fun y ↦ ⟨y.val.val, y.prop⟩)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk (fun y ↦ y.prop))
      fun y ↦ by
        let x : U := ⟨y.val.val, y.prop⟩
        let eM := chartAt E x.val
        let eU := eM.subtypeRestr ⟨x⟩
        let eW := eM.subtypeRestr ⟨y.val⟩
        let eU' := eW.subtypeRestr ⟨y⟩
        refine ⟨eU', chart_mem_atlas E y, eU, chart_mem_atlas E x,
          mem_chart_source E y, mem_chart_source E x, ?_⟩
        have hev : (eU ∘ (fun z : U' ↦ (⟨z.val.val, z.prop⟩ : U)) ∘ eU'.symm) =ᶠ[
            𝓝 (eU' y)] _root_.id := by
          filter_upwards
            [eU'.open_target.mem_nhds (eU'.map_source (mem_chart_source E y))] with z hz
          exact eU'.right_inv hz
        exact contDiffAt_id.congr_of_eventuallyEq hev
  RealSmoothHomotopyEquiv.ofDiffeo fwd bwd (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Diffeomorphism between `M` and `⊤ : Opens M`. -/
def opensTopDiffeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    RealSmoothHomotopyEquiv E E M (⊤ : Opens M) :=
  let fwd : RealSmoothMap E E M (⊤ : Opens M) :=
    RealSmoothMap.ofLocalChart (fun x ↦ ⟨x, trivial⟩) (continuous_id.subtype_mk fun _ ↦ trivial)
      fun x ↦ by
        let y : (⊤ : Opens M) := ⟨x, trivial⟩
        let eM := chartAt E x
        let eT := eM.subtypeRestr ⟨y⟩
        refine ⟨eM, chart_mem_atlas E x, eT, chart_mem_atlas E y,
          mem_chart_source E x, mem_chart_source E y, ?_⟩
        have hev : (eT ∘ (fun z : M ↦ (⟨z, trivial⟩ : (⊤ : Opens M))) ∘ eM.symm) =ᶠ[
            𝓝 (eM x)] _root_.id := by
          filter_upwards [eM.open_target.mem_nhds (eM.map_source (mem_chart_source E x))] with z hz
          exact eM.right_inv hz
        exact contDiffAt_id.congr_of_eventuallyEq hev
  let bwd : RealSmoothMap E E (⊤ : Opens M) M := RealSmoothMap.opensSubtypeVal (E := E) ⊤
  RealSmoothHomotopyEquiv.ofDiffeo fwd bwd (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Diffeomorphism between two equal open subsets `U = V : Opens M`. -/
def opensEqDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (h : U = V) : RealSmoothHomotopyEquiv E E U V :=
  RealSmoothHomotopyEquiv.ofDiffeo
    (RealSmoothMap.opensInclusion (E := E) h.le)
    (RealSmoothMap.opensInclusion (E := E) h.symm.le)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Open-Union Mayer–Vietoris Five Lemma (`C^∞` de Rham)**: for any two open sets `U, V : Opens M`
on a Hausdorff σ-compact manifold `M`, bijectivity on `U`, `V`, and `U ⊓ V` implies bijectivity on
`U ⊔ V`! -/
theorem mayerVietoris_fiveLemma_cinfDeRham_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M}
    (hU : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E (U ⊔ V : Opens M) k) := by
  let W : Opens M := U ⊔ V
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : SecondCountableTopology W := inferInstance
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  have : SigmaCompactSpace W := inferInstance
  let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let V' : Opens W := ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtypeVal⟩
  have hcov : U' ⊔ V' = ⊤ := by
    ext ⟨x, hx⟩; simpa [U', V', W] using hx
  have hU' : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E U' m) := fun m ↦
    ((opensPullbackDiffeo (E := E) (le_sup_left : U ≤ W)).cinfDeRhamToSmoothSingular_bijective_iff
      m).mp (hU m)
  have hV' : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E V' m) := fun m ↦
    ((opensPullbackDiffeo (E := E) (le_sup_right : V ≤ W)).cinfDeRhamToSmoothSingular_bijective_iff
      m).mp (hV m)
  have hUV' : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E (U' ⊓ V' : Opens W) m) :=
    fun m ↦ by
      have hEq : (U' ⊓ V' : Opens W) =
          ⟨Subtype.val ⁻¹' ((U ⊓ V : Opens M) : Set M),
            (U ⊓ V).isOpen.preimage continuous_subtypeVal⟩ := by
        ext ⟨x, _⟩; rfl
      have h1 := ((opensPullbackDiffeo (E := E)
        (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).cinfDeRhamToSmoothSingular_bijective_iff m).mp
        (hUV_inter m)
      exact ((opensEqDiffeo (E := E) hEq).cinfDeRhamToSmoothSingular_bijective_iff m).mpr h1
  exact mayerVietoris_fiveLemma_cinfDeRham (E := E) hcov hU' hV' hUV' k

/-- **Open-Union Mayer–Vietoris Five Lemma (Rational vs Smooth Singular)**: for any two open sets
`U, V : Opens M`, bijectivity on `U`, `V`, and `U ⊓ V` implies bijectivity on `U ⊔ V`! -/
theorem mayerVietoris_fiveLemma_singular_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] {U V : Opens M}
    (hU : ∀ k, Function.Bijective (realSingularToSmoothSingular E U k))
    (hV : ∀ k, Function.Bijective (realSingularToSmoothSingular E V k))
    (hUV_inter : ∀ k, Function.Bijective (realSingularToSmoothSingular E (U ⊓ V : Opens M) k))
    (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E (U ⊔ V : Opens M) k) := by
  let W : Opens M := U ⊔ V
  let U' : Opens W := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩
  let V' : Opens W := ⟨Subtype.val ⁻¹' (V : Set M), V.isOpen.preimage continuous_subtypeVal⟩
  have hcov : U' ⊔ V' = ⊤ := by
    ext ⟨x, hx⟩; simpa [U', V', W] using hx
  have hU' : ∀ m, Function.Bijective (realSingularToSmoothSingular E U' m) := fun m ↦
    ((opensPullbackDiffeo (E := E) (le_sup_left : U ≤ W)).realSingularToSmoothSingular_bijective_iff
      m).mp (hU m)
  have hV' : ∀ m, Function.Bijective (realSingularToSmoothSingular E V' m) := fun m ↦
    ((opensPullbackDiffeo (E := E)
      (le_sup_right : V ≤ W)).realSingularToSmoothSingular_bijective_iff m).mp (hV m)
  have hUV' : ∀ m, Function.Bijective (realSingularToSmoothSingular E (U' ⊓ V' : Opens W) m) :=
    fun m ↦ by
      have hEq : (U' ⊓ V' : Opens W) =
          ⟨Subtype.val ⁻¹' ((U ⊓ V : Opens M) : Set M),
            (U ⊓ V).isOpen.preimage continuous_subtypeVal⟩ := by
        ext ⟨x, _⟩; rfl
      have h1 := ((opensPullbackDiffeo (E := E)
        (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).realSingularToSmoothSingular_bijective_iff
          m).mp (hUV_inter m)
      exact ((opensEqDiffeo (E := E) hEq).realSingularToSmoothSingular_bijective_iff m).mpr h1
  exact mayerVietoris_fiveLemma_singular (E := E) hcov hU' hV' hUV' k

/-- Smooth-singular Mayer–Vietoris restriction map
`i_k : H^k_{sm}(M) →ₗ[ℂ] H^k_{sm}(U) × H^k_{sm}(V)`. -/
def mvSmoothI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U V : Opens M) (k : ℕ) :
    RealSmoothSingularCohomology E M k →ₗ[ℂ]
      RealSmoothSingularCohomology E U k × RealSmoothSingularCohomology E V k :=
  (realSmoothSingularCohomologyPullback (RealSmoothMap.opensSubtypeVal (E := E) U) k).prod
    (realSmoothSingularCohomologyPullback (RealSmoothMap.opensSubtypeVal (E := E) V) k)

/-- Smooth-singular Mayer–Vietoris difference map
`p_k : H^k_{sm}(U) × H^k_{sm}(V) →ₗ[ℂ] H^k_{sm}(U ⊓ V)`. -/
def mvSmoothP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U V : Opens M) (k : ℕ) :
    RealSmoothSingularCohomology E U k × RealSmoothSingularCohomology E V k →ₗ[ℂ]
      RealSmoothSingularCohomology E (U ⊓ V : Opens M) k :=
  (realSmoothSingularCohomologyPullback
      (RealSmoothMap.opensInclusion (E := E) (inf_le_left : U ⊓ V ≤ U)) k).comp
    (LinearMap.fst ℂ _ _) -
  (realSmoothSingularCohomologyPullback
      (RealSmoothMap.opensInclusion (E := E) (inf_le_right : U ⊓ V ≤ V)) k).comp
    (LinearMap.snd ℂ _ _)

/-- Smooth-singular Mayer–Vietoris connecting homomorphism
`δ_k : H^k_{sm}(U ⊓ V) →ₗ[ℂ] H^{k+1}_{sm}(M)` for `U ⊔ V = ⊤`. -/
def mvSmoothDelta (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    RealSmoothSingularCohomology E (U ⊓ V : Opens M) k →ₗ[ℂ]
      RealSmoothSingularCohomology E M (k + 1) :=
  let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let eA : RealSmoothSingularCohomology E M (k + 1) ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H (k + 1) :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V (k + 1))
      (smoothSmallRestrictCohom_bijective (E := E) hUV (k + 1))
  let eC := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) k
  eA.symm.toLinearMap.comp ((S.δ k).comp eC.symm.toLinearMap)

private lemma mvSmoothI_eq_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) (x : RealSmoothSingularCohomology E M k) :
    let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
    let eA : RealSmoothSingularCohomology E M k ≃ₗ[ℂ]
        ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H k :=
      LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k)
        (smoothSmallRestrictCohom_bijective (E := E) hUV k)
    let eB := (SimpleCochainComplex.prodCohomEquiv
        (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
        (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) k).trans
      (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U k)
        (smoothRestrictOpensCohomEquiv (E := E) V k))
    eB (S.i.cohom k (eA x)) = mvSmoothI E U V k x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact Prod.ext
    (congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun _ ↦ congrArg z.val (Subtype.ext rfl))))
    (congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun _ ↦ congrArg z.val (Subtype.ext rfl))))

private lemma mvSmoothP_eq_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (U V : Opens M) (k : ℕ)
    (y : RealSmoothSingularCohomology E U k × RealSmoothSingularCohomology E V k) :
    let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
    let eB := (SimpleCochainComplex.prodCohomEquiv
        (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
        (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) k).trans
      (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U k)
        (smoothRestrictOpensCohomEquiv (E := E) V k))
    let eC := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) k
    eC (S.p.cohom k (eB.symm y)) = mvSmoothP E U V k y := by
  rcases y with ⟨yU, yV⟩
  obtain ⟨zU, rfl⟩ := Submodule.Quotient.mk_surjective _ yU
  obtain ⟨zV, rfl⟩ := Submodule.Quotient.mk_surjective _ yV
  dsimp only [mvSmoothP, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_sub]
  congr 1; apply Subtype.ext; funext σ
  change (zU.val _ + 0) - (0 + zV.val _) = zU.val _ - zV.val _
  rw [add_zero, zero_add]
  exact congrArg₂ (· - ·) (congrArg zU.val (Subtype.ext rfl)) (congrArg zV.val (Subtype.ext rfl))

theorem mvSmoothI_zero_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) :
    Function.Injective (mvSmoothI E U V 0) := by
  let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let eA : RealSmoothSingularCohomology E M 0 ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H 0 :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V 0)
      (smoothSmallRestrictCohom_bijective (E := E) hUV 0)
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) 0).trans
    (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U 0)
      (smoothRestrictOpensCohomEquiv (E := E) V 0))
  intro x₁ x₂ hEq
  rw [← mvSmoothI_eq_transport hUV 0 x₁, ← mvSmoothI_eq_transport hUV 0 x₂] at hEq
  exact eA.injective (S.i_cohom_zero_injective (eB.injective hEq))

theorem mvSmooth_exact_ip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvSmoothI E U V k) (mvSmoothP E U V k) := by
  let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let eA : RealSmoothSingularCohomology E M k ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H k :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V k)
      (smoothSmallRestrictCohom_bijective (E := E) hUV k)
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) k).trans
    (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U k)
      (smoothRestrictOpensCohomEquiv (E := E) V k))
  let eC := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) k
  intro y
  constructor
  · intro hp0
    rw [← mvSmoothP_eq_transport U V k y] at hp0
    have h0 : S.p.cohom k (eB.symm y) = 0 := eC.injective (by rwa [map_zero])
    obtain ⟨a, ha⟩ := (S.exact_i_p k (eB.symm y)).mp h0
    refine ⟨eA.symm a, ?_⟩
    rw [← mvSmoothI_eq_transport hUV k, eA.apply_symm_apply, ha, eB.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [← mvSmoothP_eq_transport U V k, ← mvSmoothI_eq_transport hUV k, eB.symm_apply_apply,
      (S.exact_i_p k _).mpr ⟨eA x, rfl⟩, map_zero]

theorem mvSmooth_exact_pδ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvSmoothP E U V k) (mvSmoothDelta E hUV k) := by
  let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let eA : RealSmoothSingularCohomology E M (k + 1) ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H (k + 1) :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V (k + 1))
      (smoothSmallRestrictCohom_bijective (E := E) hUV (k + 1))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) k).trans
    (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U k)
      (smoothRestrictOpensCohomEquiv (E := E) V k))
  let eC := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) k
  intro z
  constructor
  · intro hδ0
    have h0 : S.δ k (eC.symm z) = 0 := eA.symm.injective (by simpa [mvSmoothDelta] using hδ0)
    obtain ⟨b, hb⟩ := (S.exact_p_δ k (eC.symm z)).mp h0
    refine ⟨eB b, ?_⟩
    rw [← mvSmoothP_eq_transport U V k, eB.symm_apply_apply, hb, eC.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    rw [← mvSmoothP_eq_transport U V k]
    change eA.symm (S.δ k (eC.symm (eC (S.p.cohom k (eB.symm y))))) = 0
    rw [eC.symm_apply_apply, (S.exact_p_δ k _).mpr ⟨eB.symm y, rfl⟩, map_zero]

theorem mvSmooth_exact_δi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mvSmoothDelta E hUV k) (mvSmoothI E U V (k + 1)) := by
  let S := (smoothSimplexFamily E M).smallMayerVietorisSES ℂ U V
  let eA : RealSmoothSingularCohomology E M (k + 1) ≃ₗ[ℂ]
      ((smoothSimplexFamily E M).smallCochainComplex ℂ U V).H (k + 1) :=
    LinearEquiv.ofBijective ((smoothSimplexFamily E M).smallRestrictCohom ℂ U V (k + 1))
      (smoothSmallRestrictCohom_bijective (E := E) hUV (k + 1))
  let eB := (SimpleCochainComplex.prodCohomEquiv
      (((smoothSimplexFamily E M).restrictOpens U).cochainComplex ℂ)
      (((smoothSimplexFamily E M).restrictOpens V).cochainComplex ℂ) (k + 1)).trans
    (LinearEquiv.prodCongr (smoothRestrictOpensCohomEquiv (E := E) U (k + 1))
      (smoothRestrictOpensCohomEquiv (E := E) V (k + 1)))
  let eC := smoothRestrictOpensCohomEquiv (E := E) (U ⊓ V) k
  intro x
  constructor
  · intro hi0
    rw [← mvSmoothI_eq_transport hUV (k + 1) x] at hi0
    have h0 : S.i.cohom (k + 1) (eA x) = 0 := eB.injective (by rwa [map_zero])
    obtain ⟨c, hc⟩ := (S.exact_δ_i k (eA x)).mp h0
    refine ⟨eC c, ?_⟩
    change eA.symm (S.δ k (eC.symm (eC c))) = x
    rw [eC.symm_apply_apply, hc, eA.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    rw [← mvSmoothI_eq_transport hUV (k + 1)]
    change eB (S.i.cohom (k + 1) (eA (eA.symm (S.δ k (eC.symm z))))) = 0
    rw [eA.apply_symm_apply, (S.exact_δ_i k _).mpr ⟨eC.symm z, rfl⟩, map_zero]

/-- Linear algebra helper: in an exact sequence `A → B → C`, if `A` and `C` are subsingletons then
`B` is a subsingleton. -/
lemma subsingleton_of_exact {K : Type*} [Field K] {A B C : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} (hex : Function.Exact f g)
    [Subsingleton A] [Subsingleton C] : Subsingleton B := by
  refine ⟨fun x y ↦ ?_⟩
  have hxy : g (x - y) = 0 := Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := (hex (x - y)).mp hxy
  rw [Subsingleton.elim a 0, map_zero] at ha
  exact sub_eq_zero.mp ha.symm

/-- Linear algebra helper: in an exact sequence `A → B → C → D`, if `A` and `D` are subsingletons
then `g : B →ₗ[K] C` is a `K`-linear equivalence! -/
def linearEquiv_of_exact_subsingleton_sides {K : Type*} [Field K] {A B C D : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} {h : C →ₗ[K] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    [Subsingleton A] [Subsingleton D] : B ≃ₗ[K] C :=
  LinearEquiv.ofBijective g ⟨by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨a, ha⟩ := (hfg b).mp hb
    rw [Subsingleton.elim a 0, map_zero] at ha; exact ha.symm,
    fun c ↦ (hgh c).mp (Subsingleton.elim _ _)⟩

-- === SECTION 4: Good Cover Induction and General de Rham Isomorphism ===

/-- A finite open cover `U : Fin r → Opens M` is a **good cover** if `⋃ i, U i = M` and every
nonempty finite intersection `⋂_{i ∈ s} U i` (`s.Nonempty`) is smoothly contractible (`≃ PUnit`). -/
structure IsGoodCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (r : ℕ) (U : Fin r → Opens M) : Prop where
  covers : Finset.univ.sup U = ⊤
  inter_contractible : ∀ s : Finset (Fin r), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
    Nonempty (RealSmoothHomotopyEquiv E (Fin 0 → ℝ) (s.inf U : Opens M) PUnit.{u + 1})

private lemma opens_inf_finset_sup {M : Type*} [TopologicalSpace M] {ι : Type*}
    (s : Finset ι) (W : Opens M) (f : ι → Opens M) :
    W ⊓ s.sup f = s.sup (fun i ↦ W ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

private lemma opens_inf_finset_inf {M : Type*} [TopologicalSpace M] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (W : Opens M) (f : ι → Opens M) :
    W ⊓ s.inf f = s.inf (fun i ↦ W ⊓ f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ← ih, ← inf_assoc (W ⊓ f a) W,
      inf_right_comm W (f a) W, inf_idem, inf_assoc]

private lemma realCInfDeRhamToSmoothSingular_bijective_of_goodFamily {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (r : ℕ) :
    ∀ (U : Fin r → Opens M),
      (∀ s : Finset (Fin r), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
        Nonempty (RealSmoothHomotopyEquiv E (Fin 0 → ℝ) (s.inf U : Opens M) PUnit.{u + 1})) →
      ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular E (Finset.univ.sup U : Opens M) k) :=
  by
  induction r with
  | zero =>
    intro U _ k
    have hbot : Finset.univ.sup U = ⊥ := by simp
    have : IsEmpty (Finset.univ.sup U : Opens M) := by
      rw [hbot]; exact ⟨fun ⟨_, hx⟩ ↦ hx⟩
    exact realCInfDeRhamToSmoothSingular_bijective_of_isEmpty (E := E) k
  | succ r ih =>
    intro U hgood k
    let W₁ : Opens M := U 0
    let U' : Fin r → Opens M := fun i ↦ U i.succ
    let W₂ : Opens M := Finset.univ.sup U'
    have hsup : Finset.univ.sup U = W₁ ⊔ W₂ := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
    have hW₁ : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E W₁ m) := fun m ↦ by
      by_cases hne : (W₁ : Set M).Nonempty
      · have hs : ({0} : Finset (Fin (r + 1))).inf U = W₁ := by simp [W₁]
        have hne' : ((({0} : Finset (Fin (r + 1))).inf U : Opens M) : Set M).Nonempty := by
          rwa [hs]
        obtain ⟨e⟩ := hgood {0} (Finset.singleton_nonempty 0) hne'
        have h1 := (e.cinfDeRhamToSmoothSingular_bijective_iff m).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} m)
        exact ((opensEqDiffeo (E := E) hs).cinfDeRhamToSmoothSingular_bijective_iff m).mp h1
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty W₁ := ⟨fun ⟨x, hx⟩ ↦ by
          have : x ∈ (∅ : Set M) := hne ▸ hx
          exact this⟩
        exact realCInfDeRhamToSmoothSingular_bijective_of_isEmpty (E := E) m
    have hW₂ : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E W₂ m) :=
      ih U' fun s hs hne ↦ by
        have hEq : (s.image Fin.succ).inf U = s.inf U' := by
          rw [Finset.inf_image]; rfl
        have hne' : (((s.image Fin.succ).inf U : Opens M) : Set M).Nonempty := by rwa [hEq]
        obtain ⟨e⟩ := hgood (s.image Fin.succ) (hs.image Fin.succ) hne'
        exact ⟨hEq ▸ e⟩
    have hW₁₂ : ∀ m, Function.Bijective (realCInfDeRhamToSmoothSingular E (W₁ ⊓ W₂ : Opens M) m) :=
      fun m ↦ by
        let U'' : Fin r → Opens M := fun i ↦ W₁ ⊓ U' i
        have hdist : W₁ ⊓ W₂ = Finset.univ.sup U'' := opens_inf_finset_sup Finset.univ W₁ U'
        have hbij := ih U'' (fun s hs hne ↦ by
          have hEq : (insert 0 (s.image Fin.succ)).inf U = s.inf U'' := by
            rw [Finset.inf_insert, Finset.inf_image]
            exact opens_inf_finset_inf hs W₁ U'
          have hne' : (((insert 0 (s.image Fin.succ)).inf U : Opens M) : Set M).Nonempty := by
            rwa [hEq]
          obtain ⟨e⟩ := hgood (insert 0 (s.image Fin.succ)) (Finset.insert_nonempty _ _) hne'
          exact ⟨hEq ▸ e⟩) m
        exact ((opensEqDiffeo (E := E) hdist).cinfDeRhamToSmoothSingular_bijective_iff m).mpr hbij
    have hU12 := mayerVietoris_fiveLemma_cinfDeRham_opens (E := E) hW₁ hW₂ hW₁₂ k
    exact ((opensEqDiffeo (E := E) hsup).cinfDeRhamToSmoothSingular_bijective_iff k).mpr hU12

private lemma realSingularToSmoothSingular_bijective_of_goodFamily {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] (r : ℕ) :
    ∀ (U : Fin r → Opens M),
      (∀ s : Finset (Fin r), s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
        Nonempty (RealSmoothHomotopyEquiv E (Fin 0 → ℝ) (s.inf U : Opens M) PUnit.{u + 1})) →
      ∀ k, Function.Bijective (realSingularToSmoothSingular E (Finset.univ.sup U : Opens M) k) :=
  by
  induction r with
  | zero =>
    intro U _ k
    have hbot : Finset.univ.sup U = ⊥ := by simp
    have : IsEmpty (Finset.univ.sup U : Opens M) := by
      rw [hbot]; exact ⟨fun ⟨_, hx⟩ ↦ hx⟩
    exact realSingularToSmoothSingular_bijective_of_isEmpty (E := E) k
  | succ r ih =>
    intro U hgood k
    let W₁ : Opens M := U 0
    let U' : Fin r → Opens M := fun i ↦ U i.succ
    let W₂ : Opens M := Finset.univ.sup U'
    have hsup : Finset.univ.sup U = W₁ ⊔ W₂ := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
    have hW₁ : ∀ m, Function.Bijective (realSingularToSmoothSingular E W₁ m) := fun m ↦ by
      by_cases hne : (W₁ : Set M).Nonempty
      · have hs : ({0} : Finset (Fin (r + 1))).inf U = W₁ := by simp [W₁]
        have hne' : ((({0} : Finset (Fin (r + 1))).inf U : Opens M) : Set M).Nonempty := by
          rwa [hs]
        obtain ⟨e⟩ := hgood {0} (Finset.singleton_nonempty 0) hne'
        have h1 := (e.realSingularToSmoothSingular_bijective_iff m).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} m)
        exact ((opensEqDiffeo (E := E) hs).realSingularToSmoothSingular_bijective_iff m).mp h1
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : IsEmpty W₁ := ⟨fun ⟨x, hx⟩ ↦ by
          have : x ∈ (∅ : Set M) := hne ▸ hx
          exact this⟩
        exact realSingularToSmoothSingular_bijective_of_isEmpty (E := E) m
    have hW₂ : ∀ m, Function.Bijective (realSingularToSmoothSingular E W₂ m) :=
      ih U' fun s hs hne ↦ by
        have hEq : (s.image Fin.succ).inf U = s.inf U' := by
          rw [Finset.inf_image]; rfl
        have hne' : (((s.image Fin.succ).inf U : Opens M) : Set M).Nonempty := by rwa [hEq]
        obtain ⟨e⟩ := hgood (s.image Fin.succ) (hs.image Fin.succ) hne'
        exact ⟨hEq ▸ e⟩
    have hW₁₂ : ∀ m, Function.Bijective (realSingularToSmoothSingular E (W₁ ⊓ W₂ : Opens M) m) :=
      fun m ↦ by
        let U'' : Fin r → Opens M := fun i ↦ W₁ ⊓ U' i
        have hdist : W₁ ⊓ W₂ = Finset.univ.sup U'' := opens_inf_finset_sup Finset.univ W₁ U'
        have hbij := ih U'' (fun s hs hne ↦ by
          have hEq : (insert 0 (s.image Fin.succ)).inf U = s.inf U'' := by
            rw [Finset.inf_insert, Finset.inf_image]
            exact opens_inf_finset_inf hs W₁ U'
          have hne' : (((insert 0 (s.image Fin.succ)).inf U : Opens M) : Set M).Nonempty := by
            rwa [hEq]
          obtain ⟨e⟩ := hgood (insert 0 (s.image Fin.succ)) (Finset.insert_nonempty _ _) hne'
          exact ⟨hEq ▸ e⟩) m
        exact ((opensEqDiffeo (E := E) hdist).realSingularToSmoothSingular_bijective_iff m).mpr hbij
    have hU12 := mayerVietoris_fiveLemma_singular_opens (E := E) hW₁ hW₂ hW₁₂ k
    exact ((opensEqDiffeo (E := E) hsup).realSingularToSmoothSingular_bijective_iff k).mpr hU12

/-- **Good-Cover `C^∞` de Rham Comparison Theorem (Real Manifolds)**:
if `M` admits a finite good cover, then `realCInfDeRhamToSmoothSingular E M k` is bijective! -/
theorem realCInfDeRhamToSmoothSingular_bijective_of_goodCover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {U : Fin r → Opens M} (hgood : IsGoodCover E r U) (k : ℕ) :
    Function.Bijective (realCInfDeRhamToSmoothSingular E M k) := by
  have h1 := realCInfDeRhamToSmoothSingular_bijective_of_goodFamily r U hgood.inter_contractible k
  have htop := ((opensEqDiffeo (E := E) hgood.covers).cinfDeRhamToSmoothSingular_bijective_iff k).mp
    h1
  exact ((opensTopDiffeo E M).cinfDeRhamToSmoothSingular_bijective_iff k).mpr htop

/-- **Good-Cover Singular-to-Smooth-Singular Comparison Theorem (Real Manifolds)**:
if `M` admits a finite good cover, then `realSingularToSmoothSingular E M k` is bijective! -/
theorem realSingularToSmoothSingular_bijective_of_goodCover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] {r : ℕ} {U : Fin r → Opens M} (hgood : IsGoodCover E r U) (k : ℕ) :
    Function.Bijective (realSingularToSmoothSingular E M k) := by
  have h1 := realSingularToSmoothSingular_bijective_of_goodFamily r U hgood.inter_contractible k
  have htop := ((opensEqDiffeo (E := E) hgood.covers).realSingularToSmoothSingular_bijective_iff
    k).mp h1
  exact ((opensTopDiffeo E M).realSingularToSmoothSingular_bijective_iff k).mpr htop

/-- **Good-Cover `C^∞` de Rham Theorem (Complex Manifolds)**:
bridges `realCInfDeRhamToSmoothSingular` directly to `cinfDeRhamToSmoothSingular n M k`! -/
theorem cinfDeRhamToSmoothSingular_bijective_of_goodCover {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ} {U : Fin r → Opens M} (k : ℕ) :
    letI := isManifold_real_infty n M
    IsGoodCover (Fin n → ℂ) r U →
    Function.Bijective (cinfDeRhamToSmoothSingular n M k) := by
  have := isManifold_real_infty n M
  intro hgood
  have h1 := realCInfDeRhamToSmoothSingular_bijective_of_goodCover hgood k
  exact h1.comp (cinfDeRhamEquivReal n M k).bijective

/-- **Good-Cover Rational-to-Smooth Singular Comparison Theorem (Complex Manifolds)**:
bridges directly to `DeRhamSingularComparison.singularToSmoothSingular n M k`! -/
theorem singularToSmoothSingular_bijective_of_goodCover {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {r : ℕ} {U : Fin r → Opens M} (k : ℕ) :
    letI := isManifold_real_infty n M
    IsGoodCover (Fin n → ℂ) r U →
    Function.Bijective (singularToSmoothSingular n M k) := by
  have := isManifold_real_infty n M
  intro hgood
  rw [← realSingularToSmoothSingular_eq_complex n M k]
  exact realSingularToSmoothSingular_bijective_of_goodCover hgood k

/-- **FULL DE RHAM ISOMORPHISM FOR GOOD-COVER COMPLEX MANIFOLDS**:
canonical `ℂ`-linear isomorphism `H^k_{dR,C^∞}(M, ℂ) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_{sing}(M, ℚ)`! -/
def deRhamIsomorphism_of_goodCover {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ} {U : Fin r → Opens M} (k : ℕ) :
    letI := isManifold_real_infty n M
    IsGoodCover (Fin n → ℂ) r U →
    CInfDeRhamCohomology n M k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of M) k) :=
  letI := isManifold_real_infty n M
  fun hgood ↦
    (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular n M k)
      (cinfDeRhamToSmoothSingular_bijective_of_goodCover k hgood)).trans
    (LinearEquiv.ofBijective (singularToSmoothSingular n M k)
      (singularToSmoothSingular_bijective_of_goodCover k hgood)).symm

-- === SECTION 5: Punctured Euclidean Spaces ℝ^m \ {0} and Unconditional ℙ^N_ℂ(ℂ) (∀ N, k : ℕ) ===

-- === SECTION 5A: Universe-Lifted ULift E Manifold and Degree-0 Constant Cocycle Tool ===

/-- Global chart `ULift.{u} E ≃ₜ E` for the universe-lifted real normed space `ULift.{u} E`. -/
def uliftRealChart (E : Type) [TopologicalSpace E] :
    OpenPartialHomeomorph (ULift.{u} E) E :=
  Homeomorph.ulift.toOpenPartialHomeomorph

instance instChartedSpaceULift (E : Type) [TopologicalSpace E] :
    ChartedSpace E (ULift.{u} E) where
  atlas := {uliftRealChart.{u} E}
  chartAt _ := uliftRealChart.{u} E
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Set.mem_singleton _

instance instIsManifoldULift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsManifold (𝓘(ℝ, E)) ∞ (ULift.{u} E) := by
  have : HasGroupoid (ULift.{u} E) (contDiffGroupoid ∞ (𝓘(ℝ, E))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    have h1 : e₁ = uliftRealChart.{u} E := Set.mem_singleton_iff.mp he₁
    have h2 : e₂ = uliftRealChart.{u} E := Set.mem_singleton_iff.mp he₂
    subst h1; subst h2
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
      Set.inter_univ, Function.id_comp, Function.comp_id]
    exact ⟨contDiffOn_id, contDiffOn_id⟩
  exact ⟨⟩

lemma sigmaCompactSpace_ulift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SigmaCompactSpace (ULift.{u} E) := by
  refine ⟨⟨fun n ↦ ULift.up '' compactCovering E n,
    fun n ↦ (isCompact_compactCovering E n).image continuous_uliftUp, ?_⟩⟩
  ext ⟨x⟩
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  have hx : x ∈ ⋃ n, compactCovering E n := by rw [iUnion_compactCovering]; trivial
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  exact ⟨n, x, hn, rfl⟩

lemma sigmaCompactSpace_opens_ulift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Opens (ULift.{u} E)) : SigmaCompactSpace W := by
  have : SigmaCompactSpace (ULift.{u} E) := sigmaCompactSpace_ulift E
  have : SecondCountableTopology (ULift.{u} E) :=
    ChartedSpace.secondCountable_of_sigmaCompact E (ULift.{u} E)
  have : SecondCountableTopology W := inferInstance
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  infer_instance

/-- Build a `RealSmoothMap` between open subsets of `ULift.{u} E₁` and `ULift.{u} E₂` from a
`ContDiffOn ℝ ∞` map `f : E₁ → E₂`. -/
def RealSmoothMap.ofULiftOpen {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U : Opens (ULift.{u} E₁)} {V : Opens (ULift.{u} E₂)}
    (f : E₁ → E₂)
    (hmaps : ∀ x : U, ULift.up (f x.val.down) ∈ V)
    (hcd : ContDiffOn ℝ ∞ f (ULift.up ⁻¹' (U : Set (ULift.{u} E₁)))) :
    RealSmoothMap E₁ E₂ U V :=
  RealSmoothMap.ofLocalChart
    (fun x ↦ ⟨ULift.up (f x.val.down), hmaps x⟩)
    (Continuous.subtype_mk
      (continuous_uliftUp.comp
        (hcd.continuousOn.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
          fun x ↦ x.prop))
      hmaps)
    fun x ↦ by
      let y : V := ⟨ULift.up (f x.val.down), hmaps x⟩
      let e₁ := chartAt E₁ x
      let e₂ := chartAt E₂ y
      refine ⟨e₁, chart_mem_atlas E₁ x, e₂, chart_mem_atlas E₂ y,
        mem_chart_source E₁ x, mem_chart_source E₂ y, ?_⟩
      have hev : (e₂ ∘ (fun z : U ↦ (⟨ULift.up (f z.val.down), hmaps z⟩ : V)) ∘ e₁.symm) =ᶠ[
          𝓝 (e₁ x)] f := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source E₁ x))] with z hz
        have hsym : (e₁.symm z).val.down = z := e₁.right_inv hz
        change f (e₁.symm z).val.down = f z
        rw [hsym]
      have hopen : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{u} E₁))) :=
        U.isOpen.preimage continuous_uliftUp
      exact (hcd.contDiffAt (hopen.mem_nhds x.prop)).congr_of_eventuallyEq hev

/-- Build a `RealSmoothHomotopy` between open subsets of `ULift.{u} E₁` and `ULift.{u} E₂`. -/
def RealSmoothHomotopy.ofULiftOpen {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U : Opens (ULift.{u} E₁)} {V : Opens (ULift.{u} E₂)}
    {g₀ g₁ : RealSmoothMap E₁ E₂ U V}
    (H : ℝ → E₁ → E₂)
    (hmaps : ∀ (t : ℝ) (x : U), ULift.up (H t x.val.down) ∈ V)
    (hcd : ContDiffOn ℝ ∞ (Function.uncurry H)
      (Set.univ ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} E₁)))))
    (h0 : ∀ x : U, H 0 x.val.down = (g₀.toFun x).val.down)
    (h1 : ∀ x : U, H 1 x.val.down = (g₁.toFun x).val.down) :
    RealSmoothHomotopy g₀ g₁ where
  homotopy :=
    letI := realProdChartedSpace ℝ E₁ ℝ U
    letI := isManifold_real_prod ℝ E₁ ℝ U
    RealSmoothMap.ofLocalChart
      (fun p : ℝ × U ↦ ⟨ULift.up (H p.1 p.2.val.down), hmaps p.1 p.2⟩)
      (Continuous.subtype_mk
        (continuous_uliftUp.comp
          (hcd.continuousOn.comp_continuous
            (continuous_fst.prodMk (continuous_uliftDown.comp
              (continuous_subtypeVal.comp continuous_snd)))
            fun p ↦ ⟨Set.mem_univ p.1, p.2.prop⟩))
        fun p ↦ hmaps p.1 p.2)
      fun p ↦ by
        let y : V := ⟨ULift.up (H p.1 p.2.val.down), hmaps p.1 p.2⟩
        let e₁ := chartAt E₁ p.2
        let eP := (OpenPartialHomeomorph.refl ℝ).prod e₁
        let e₂ := chartAt E₂ y
        refine ⟨eP, prodChart_refl_mem_atlas (chart_mem_atlas E₁ p.2),
          e₂, chart_mem_atlas E₂ y,
          ⟨Set.mem_univ p.1, mem_chart_source E₁ p.2⟩, mem_chart_source E₂ y, ?_⟩
        have hev : (e₂ ∘ (fun q : ℝ × U ↦ (⟨ULift.up (H q.1 q.2.val.down), hmaps q.1 q.2⟩ :
            V)) ∘ eP.symm) =ᶠ[𝓝 (eP p)] Function.uncurry H := by
          filter_upwards [eP.open_target.mem_nhds (eP.map_source
            ⟨Set.mem_univ p.1, mem_chart_source E₁ p.2⟩)] with q hq
          have hsym : (e₁.symm q.2).val.down = q.2 := e₁.right_inv hq.2
          change H q.1 (e₁.symm q.2).val.down = H q.1 q.2
          rw [hsym]
        have hopen :
            IsOpen ((Set.univ : Set ℝ) ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} E₁)))) :=
          isOpen_univ.prod (U.isOpen.preimage continuous_uliftUp)
        have hmem : eP p ∈ (Set.univ : Set ℝ) ×ˢ (ULift.up ⁻¹' (U : Set (ULift.{u} E₁))) :=
          ⟨Set.mem_univ p.1, p.2.prop⟩
        exact (hcd.contDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq hev
  map_zero := fun x ↦ Subtype.ext (ULift.ext (h0 x))
  map_one := fun x ↦ Subtype.ext (ULift.ext (h1 x))

/-- Smooth contraction of a star-shaped open set `U ⊆ ULift.{u} E` to `PUnit.{u + 1}`. -/
def uliftStarShapedHomotopyEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens (ULift.{u} E)) (x₀ : E)
    (hstar : IsStarShaped ⟨ULift.up ⁻¹' (U : Set (ULift.{u} E)),
      U.isOpen.preimage continuous_uliftUp⟩ x₀) :
    RealSmoothHomotopyEquiv E (Fin 0 → ℝ) U PUnit.{u + 1} where
  toFun := RealSmoothMap.const PUnit.unit
  invFun := RealSmoothMap.const ⟨ULift.up x₀, hstar.1⟩
  left_inv := RealSmoothHomotopy.ofULiftOpen
    (fun t x ↦ x₀ + Real.smoothTransition t • (x - x₀))
    (fun t x ↦ hstar.2 x.val.down x.prop (Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
    (show ContDiff ℝ ∞ (fun p : ℝ × E ↦ x₀ + Real.smoothTransition p.1 • (p.2 - x₀)) from
      contDiff_const.add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          (contDiff_snd.sub contDiff_const))).contDiffOn
    (fun _ ↦ by
      change x₀ + Real.smoothTransition 0 • _ = x₀
      rw [Real.smoothTransition.zero, zero_smul, add_zero])
    (fun x ↦ by
      change x₀ + Real.smoothTransition 1 • (x.val.down - x₀) = x.val.down
      rw [Real.smoothTransition.one, one_smul, add_sub_cancel])
  right_inv :=
    { homotopy :=
        letI := realProdChartedSpace ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        letI := isManifold_real_prod ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
        RealSmoothMap.const PUnit.unit
      map_zero := fun _ ↦ rfl
      map_one := fun _ ↦ rfl }

/-- Universal degree-0 constant smooth-singular cocycle map `ℂ →ₗ[ℂ] H^0_{sm}(M, ℂ)`. -/
def constZeroSmoothCohom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] :
    ℂ →ₗ[ℂ] RealSmoothSingularCohomology E M 0 where
  toFun c := Submodule.Quotient.mk ⟨fun _ ↦ c, by
    rw [RealSmoothSingularCocycles, LinearMap.mem_ker]
    funext σ; dsimp [realSmoothSingularCoboundary]; rw [Fin.sum_univ_two]; norm_num⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma realSmoothSingularCohomologyPullback_constZero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (f : RealSmoothMap E₁ E₂ M₁ M₂) (c : ℂ) :
    realSmoothSingularCohomologyPullback f 0 (constZeroSmoothCohom E₂ M₂ c) =
      constZeroSmoothCohom E₁ M₁ c :=
  rfl

lemma constZeroSmoothCohom_punit_bijective :
    Function.Bijective (constZeroSmoothCohom (Fin 0 → ℝ) PUnit.{u + 1}) :=
  realSmoothSingularCohomology_punit_zero.{u}.symm.bijective

lemma constZeroSmoothCohom_bijective_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold (𝓘(ℝ, E₁)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold (𝓘(ℝ, E₂)) ∞ M₂]
    (e : RealSmoothHomotopyEquiv E₁ E₂ M₁ M₂) :
    Function.Bijective (constZeroSmoothCohom E₁ M₁) ↔
      Function.Bijective (constZeroSmoothCohom E₂ M₂) := by
  have hcomp : (e.smoothSingularEquiv 0 : _ → _) ∘ (constZeroSmoothCohom E₂ M₂) =
      constZeroSmoothCohom E₁ M₁ :=
    funext fun c ↦ realSmoothSingularCohomologyPullback_constZero e.toFun c
  rw [← hcomp]
  exact Function.Bijective.of_comp_iff' (e.smoothSingularEquiv 0).bijective _

lemma constZeroSmoothCohom_injective_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] [Nonempty M] :
    Function.Injective (constZeroSmoothCohom E M) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let f : RealSmoothMap (Fin 0 → ℝ) E PUnit.{u + 1} M := RealSmoothMap.const x₀
  intro c₁ c₂ hEq
  have h1 := congrArg (realSmoothSingularCohomologyPullback f 0) hEq
  rw [realSmoothSingularCohomologyPullback_constZero,
    realSmoothSingularCohomologyPullback_constZero] at h1
  exact constZeroSmoothCohom_punit_bijective.{u}.1 h1

lemma mvSmooth_constZero_bijective_of_nonempty_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU : Function.Bijective (constZeroSmoothCohom E U))
    (hV : Function.Bijective (constZeroSmoothCohom E V))
    [Nonempty (U ⊓ V : Opens M)] :
    Function.Bijective (constZeroSmoothCohom E M) := by
  have : Nonempty M := ⟨(Classical.arbitrary (U ⊓ V : Opens M)).val⟩
  refine ⟨constZeroSmoothCohom_injective_of_nonempty, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := hU.2 (mvSmoothI E U V 0 x).1
  obtain ⟨b, hb⟩ := hV.2 (mvSmoothI E U V 0 x).2
  have hp0 : mvSmoothP E U V 0 (constZeroSmoothCohom E U a, constZeroSmoothCohom E V b) = 0 := by
    have hxy : mvSmoothI E U V 0 x = (constZeroSmoothCohom E U a, constZeroSmoothCohom E V b) :=
      Prod.ext ha.symm hb.symm
    rw [← hxy]
    exact (mvSmooth_exact_ip hUV 0 _).mpr ⟨x, rfl⟩
  have hdiff : constZeroSmoothCohom E (U ⊓ V : Opens M) (a - b) = 0 := by
    rw [map_sub]
    exact hp0
  have hab : a = b := sub_eq_zero.mp
    (constZeroSmoothCohom_injective_of_nonempty (hdiff.trans (map_zero _).symm))
  subst hab
  refine ⟨a, mvSmoothI_zero_injective hUV ?_⟩
  exact Prod.ext ha hb

lemma mvSmoothDelta_zero_eq_zero_of_constZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hUV_0 : Function.Bijective (constZeroSmoothCohom E (U ⊓ V : Opens M))) :
    mvSmoothDelta E hUV 0 = 0 := by
  apply LinearMap.ext; intro z
  obtain ⟨c, rfl⟩ := hUV_0.2 z
  have hmem : constZeroSmoothCohom E (U ⊓ V : Opens M) c =
      mvSmoothP E U V 0 (constZeroSmoothCohom E U c, 0) := by
    change _ = constZeroSmoothCohom E (U ⊓ V : Opens M) c -
      realSmoothSingularCohomologyPullback _ 0 0
    rw [map_zero, sub_zero]
  rw [hmem]
  exact (mvSmooth_exact_pδ hUV 0 _).mpr ⟨(constZeroSmoothCohom E U c, 0), rfl⟩

lemma subsingleton_of_exact_zero_left {K : Type*} [Field K] {A B C : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} (hex : Function.Exact f g) (hf0 : f = 0)
    [Subsingleton C] : Subsingleton B := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, ha⟩ := (hex (x - y)).mp (Subsingleton.elim _ _)
  rw [hf0, LinearMap.zero_apply] at ha
  exact sub_eq_zero.mp ha.symm

lemma mvSmooth_H1_equiv_C_of_two_components {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {U V : Opens M} (hUV : U ⊔ V = ⊤)
    (hU0 : Function.Bijective (constZeroSmoothCohom E U))
    (hV0 : Function.Bijective (constZeroSmoothCohom E V))
    (eUV : RealSmoothSingularCohomology E (U ⊓ V : Opens M) 0 ≃ₗ[ℂ] ℂ × ℂ)
    (heUV_const : ∀ c, eUV (constZeroSmoothCohom E (U ⊓ V : Opens M) c) = (c, c))
    [Subsingleton (RealSmoothSingularCohomology E U 1)]
    [Subsingleton (RealSmoothSingularCohomology E V 1)] :
    Nonempty (RealSmoothSingularCohomology E M 1 ≃ₗ[ℂ] ℂ) := by
  let φ : ℂ →ₗ[ℂ] RealSmoothSingularCohomology E M 1 :=
    (mvSmoothDelta E hUV 0).comp
      (eUV.symm.toLinearMap.comp (LinearMap.inl ℂ ℂ ℂ))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨yU, yV⟩, hy⟩ := (mvSmooth_exact_pδ hUV 0 _).mp hc
    obtain ⟨a, rfl⟩ := hU0.2 yU
    obtain ⟨b, rfl⟩ := hV0.2 yV
    have hdiff : mvSmoothP E U V 0 (constZeroSmoothCohom E U a, constZeroSmoothCohom E V b) =
        constZeroSmoothCohom E (U ⊓ V : Opens M) (a - b) := by
      rw [map_sub]; rfl
    rw [hdiff] at hy
    have hpair := congrArg eUV hy
    rw [heUV_const] at hpair
    change (a - b, a - b) = eUV (eUV.symm (c, 0)) at hpair
    rw [eUV.apply_symm_apply] at hpair
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    exact h1.symm.trans h2
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨z, hz⟩ := (mvSmooth_exact_δi hUV 0 x).mp (Subsingleton.elim _ _)
    let u := (eUV z).1
    let v := (eUV z).2
    refine ⟨u - v, ?_⟩
    have hsub : z - eUV.symm (u - v, 0) = constZeroSmoothCohom E (U ⊓ V : Opens M) v := by
      apply eUV.injective
      rw [map_sub, eUV.apply_symm_apply, heUV_const]
      exact Prod.ext (by change u - (u - v) = v; ring) (by change v - 0 = v; ring)
    have hker : mvSmoothDelta E hUV 0 (z - eUV.symm (u - v, 0)) = 0 := by
      rw [hsub]
      have hmem : constZeroSmoothCohom E (U ⊓ V : Opens M) v =
          mvSmoothP E U V 0 (constZeroSmoothCohom E U v, 0) := by
        change _ = constZeroSmoothCohom E (U ⊓ V : Opens M) v -
          realSmoothSingularCohomologyPullback _ 0 0
        rw [map_zero, sub_zero]
      rw [hmem]
      exact (mvSmooth_exact_pδ hUV 0 _).mpr ⟨(constZeroSmoothCohom E U v, 0), rfl⟩
    rw [map_sub, sub_eq_zero, hz] at hker
    exact hker.symm
  exact ⟨(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

-- === SECTION 5B: Punctured Euclidean Spaces `puncturedRn m = ℝ^m \ {0}` (`m ≥ 1`) ===

/-- Punctured Euclidean space `ℝ^m \ {0}` lifted to `Type u` as an open subset of
`ULift.{u} (Fin m → ℝ)`. -/
def puncturedRn (m : ℕ) : Opens (ULift.{u} (Fin m → ℝ)) :=
  ⟨{x | x.down ≠ 0}, isClosed_singleton.isOpen_compl.preimage continuous_uliftDown⟩

private lemma puncturedRn_one_props :
    (∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 1 → ℝ) (puncturedRn.{u} 1) k)) ∧
    (∀ k, Function.Bijective (realSingularToSmoothSingular (Fin 1 → ℝ) (puncturedRn.{u} 1) k)) ∧
    (∃ e : RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) 0 ≃ₗ[ℂ] ℂ × ℂ,
      ∀ c, e (constZeroSmoothCohom (Fin 1 → ℝ) (puncturedRn.{u} 1) c) = (c, c)) ∧
    (∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) (k + 1))) := by
  have : SigmaCompactSpace (puncturedRn.{u} 1) := sigmaCompactSpace_opens_ulift (Fin 1 → ℝ) _
  let Um_amb : Opens (ULift.{u} (Fin 1 → ℝ)) :=
    ⟨{x | x.down 0 < 0}, isOpen_Iio.preimage ((continuous_apply 0).comp continuous_uliftDown)⟩
  let Up_amb : Opens (ULift.{u} (Fin 1 → ℝ)) :=
    ⟨{x | 0 < x.down 0}, isOpen_Ioi.preimage ((continuous_apply 0).comp continuous_uliftDown)⟩
  have hlem : Um_amb ≤ puncturedRn.{u} 1 := fun x hx h0 ↦ by
    have : x.down 0 = 0 := congrFun h0 0; linarith [show x.down 0 < 0 from hx]
  have hlep : Up_amb ≤ puncturedRn.{u} 1 := fun x hx h0 ↦ by
    have : x.down 0 = 0 := congrFun h0 0; linarith [show 0 < x.down 0 from hx]
  let Um : Opens (puncturedRn.{u} 1) :=
    ⟨Subtype.val ⁻¹' (Um_amb : Set _), Um_amb.isOpen.preimage continuous_subtypeVal⟩
  let Up : Opens (puncturedRn.{u} 1) :=
    ⟨Subtype.val ⁻¹' (Up_amb : Set _), Up_amb.isOpen.preimage continuous_subtypeVal⟩
  have hcov : Um ⊔ Up = ⊤ := by
    apply Opens.ext; ext ⟨x, hx⟩
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    have h0 : x.down 0 ≠ 0 := fun h ↦ hx (funext fun j ↦ by fin_cases j; exact h)
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have hEmpty : IsEmpty (Um ⊓ Up : Opens (puncturedRn.{u} 1)) :=
    ⟨fun ⟨⟨x, _⟩, h1, h2⟩ ↦ by linarith [show x.down 0 < 0 from h1, show 0 < x.down 0 from h2]⟩
  have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Um_amb : Set _),
      Um_amb.isOpen.preimage continuous_uliftUp⟩ (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    refine ⟨by change (-1 : ℝ) < 0; norm_num, fun x hx t ht ↦ ?_⟩
    change -1 + t * (x 0 - -1) < 0
    have hx0 : x 0 < 0 := hx
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · nlinarith [ht.2]
  have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Up_amb : Set _),
      Up_amb.isOpen.preimage continuous_uliftUp⟩ (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    refine ⟨by change (0 : ℝ) < 1; norm_num, fun x hx t ht ↦ ?_⟩
    change 0 < 1 + t * (x 0 - 1)
    have hx0 : 0 < x 0 := hx
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · nlinarith [ht.2]
  let em_amb := uliftStarShapedHomotopyEquiv.{u} Um_amb (fun _ : Fin 1 ↦ (-1 : ℝ)) hstarm
  let ep_amb := uliftStarShapedHomotopyEquiv.{u} Up_amb (fun _ : Fin 1 ↦ (1 : ℝ)) hstarp
  let dm := opensPullbackDiffeo (E := Fin 1 → ℝ) hlem
  let dp := opensPullbackDiffeo (E := Fin 1 → ℝ) hlep
  have hUm_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 1 → ℝ) Um k) :=
    fun k ↦ (dm.cinfDeRhamToSmoothSingular_bijective_iff k).mp
      ((em_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
  have hUp_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 1 → ℝ) Up k) :=
    fun k ↦ (dp.cinfDeRhamToSmoothSingular_bijective_iff k).mp
      ((ep_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
  have hUm_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin 1 → ℝ) Um k) :=
    fun k ↦ (dm.realSingularToSmoothSingular_bijective_iff k).mp
      ((em_amb.realSingularToSmoothSingular_bijective_iff k).mpr
        (realSingularToSmoothSingular_punit_bijective.{u} k))
  have hUp_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin 1 → ℝ) Up k) :=
    fun k ↦ (dp.realSingularToSmoothSingular_bijective_iff k).mp
      ((ep_amb.realSingularToSmoothSingular_bijective_iff k).mpr
        (realSingularToSmoothSingular_punit_bijective.{u} k))
  have hUm_0 : Function.Bijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) :=
    (constZeroSmoothCohom_bijective_iff dm).mp
      ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
  have hUp_0 : Function.Bijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) :=
    (constZeroSmoothCohom_bijective_iff dp).mp
      ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
  have hUm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) Um (k + 1)) :=
    fun k ↦ by
      have := realSmoothSingularCohomology_punit_succ.{u} k
      have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
      exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
  have hUp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ) Up (k + 1)) :=
    fun k ↦ by
      have := realSmoothSingularCohomology_punit_succ.{u} k
      have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
      exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
  have hI_dr : ∀ k, Function.Bijective
      (realCInfDeRhamToSmoothSingular (Fin 1 → ℝ) (Um ⊓ Up : Opens (puncturedRn.{u} 1)) k) :=
    fun k ↦ realCInfDeRhamToSmoothSingular_bijective_of_isEmpty (E := Fin 1 → ℝ) k
  have hI_sg : ∀ k, Function.Bijective
      (realSingularToSmoothSingular (Fin 1 → ℝ) (Um ⊓ Up : Opens (puncturedRn.{u} 1)) k) :=
    fun k ↦ realSingularToSmoothSingular_bijective_of_isEmpty (E := Fin 1 → ℝ) k
  refine ⟨fun k ↦ mayerVietoris_fiveLemma_cinfDeRham (E := Fin 1 → ℝ) hcov hUm_dr hUp_dr hI_dr k,
    fun k ↦ mayerVietoris_fiveLemma_singular (E := Fin 1 → ℝ) hcov hUm_sg hUp_sg hI_sg k, ?_, ?_⟩
  · have : Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ)
        (Um ⊓ Up : Opens (puncturedRn.{u} 1)) 0) :=
      realSmoothSingular_subsingleton_of_isEmpty (E := Fin 1 → ℝ) 0
    have hsurj : Function.Surjective (mvSmoothI (Fin 1 → ℝ) Um Up 0) := fun y ↦
      (mvSmooth_exact_ip hcov 0 y).mp (Subsingleton.elim _ _)
    let eI : RealSmoothSingularCohomology (Fin 1 → ℝ) (puncturedRn.{u} 1) 0 ≃ₗ[ℂ]
        RealSmoothSingularCohomology (Fin 1 → ℝ) Um 0 ×
        RealSmoothSingularCohomology (Fin 1 → ℝ) Up 0 :=
      LinearEquiv.ofBijective (mvSmoothI (Fin 1 → ℝ) Um Up 0) ⟨mvSmoothI_zero_injective hcov, hsurj⟩
    let em := (LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) hUm_0).symm
    let ep := (LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) hUp_0).symm
    refine ⟨eI.trans (em.prodCongr ep), fun c ↦ ?_⟩
    exact Prod.ext
      ((LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Um) hUm_0).symm_apply_apply c)
      ((LinearEquiv.ofBijective (constZeroSmoothCohom (Fin 1 → ℝ) Up) hUp_0).symm_apply_apply c)
  · intro k
    have := hUm_succ k
    have := hUp_succ k
    have : Subsingleton (RealSmoothSingularCohomology (Fin 1 → ℝ)
        (Um ⊓ Up : Opens (puncturedRn.{u} 1)) k) :=
      realSmoothSingular_subsingleton_of_isEmpty (E := Fin 1 → ℝ) k
    exact subsingleton_of_exact (mvSmooth_exact_δi hcov k)

private lemma puncturedRn_succ_succ_props (n : ℕ) :
    (∀ k, Function.Bijective
      (realCInfDeRhamToSmoothSingular (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2)) k)) ∧
    (∀ k, Function.Bijective
      (realSingularToSmoothSingular (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2)) k)) ∧
    Function.Bijective (constZeroSmoothCohom (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2))) ∧
    Nonempty (RealSmoothSingularCohomology (Fin (n + 2) → ℝ)
      (puncturedRn.{u} (n + 2)) (n + 1) ≃ₗ[ℂ] ℂ) ∧
    (∀ k, k ≠ 0 → k ≠ n + 1 →
      Subsingleton (RealSmoothSingularCohomology (Fin (n + 2) → ℝ)
        (puncturedRn.{u} (n + 2)) k)) := by
  induction n with
  | zero =>
    have : SigmaCompactSpace (puncturedRn.{u} 2) := sigmaCompactSpace_opens_ulift (Fin 2 → ℝ) _
    let Wp_amb : Opens (ULift.{u} (Fin 2 → ℝ)) :=
      ⟨{x | ¬ (x.down 0 ≤ 0 ∧ x.down 1 = 0)},
        ((isClosed_Iic.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage ((continuous_apply 1).comp
            continuous_uliftDown))).isOpen_compl⟩
    let Wm_amb : Opens (ULift.{u} (Fin 2 → ℝ)) :=
      ⟨{x | ¬ (0 ≤ x.down 0 ∧ x.down 1 = 0)},
        ((isClosed_Ici.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage ((continuous_apply 1).comp
            continuous_uliftDown))).isOpen_compl⟩
    have hlep : Wp_amb ≤ puncturedRn.{u} 2 := fun x hx h0 ↦ hx ⟨by rw [h0]; rfl, congrFun h0 1⟩
    have hlem : Wm_amb ≤ puncturedRn.{u} 2 := fun x hx h0 ↦ hx ⟨by rw [h0]; rfl, congrFun h0 1⟩
    let Wp : Opens (puncturedRn.{u} 2) :=
      ⟨Subtype.val ⁻¹' (Wp_amb : Set _), Wp_amb.isOpen.preimage continuous_subtypeVal⟩
    let Wm : Opens (puncturedRn.{u} 2) :=
      ⟨Subtype.val ⁻¹' (Wm_amb : Set _), Wm_amb.isOpen.preimage continuous_subtypeVal⟩
    have hcov : Wp ⊔ Wm = ⊤ := by
      apply Opens.ext; ext ⟨x, hx⟩
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      by_cases h1 : x.down 1 = 0
      · have h0 : x.down 0 ≠ 0 := fun h ↦ hx (funext fun j ↦ by fin_cases j <;> assumption)
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr fun h ↦ by linarith [h.1]
        · exact Or.inl fun h ↦ by linarith [h.1]
      · exact Or.inl fun h ↦ h1 h.2
    have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Wp_amb : Set _),
        Wp_amb.isOpen.preimage continuous_uliftUp⟩ (![(1 : ℝ), 0] : Fin 2 → ℝ) := by
      refine ⟨fun h ↦ by norm_num at h, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 1 + t * (x 0 - 1) ≤ 0 := hbad.1
      have h1 : t * x 1 = 0 := by
        have h2 : (0 : ℝ) + t * (x 1 - 0) = 0 := hbad.2; linarith
      rcases mul_eq_zero.mp h1 with rfl | hx1
      · linarith
      · have hx0 : 0 < x 0 := lt_of_not_ge fun hle ↦ hx ⟨hle, hx1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Wm_amb : Set _),
        Wm_amb.isOpen.preimage continuous_uliftUp⟩ (![(-1 : ℝ), 0] : Fin 2 → ℝ) := by
      refine ⟨fun h ↦ by norm_num at h, fun x hx t ht hbad ↦ ?_⟩
      have h0 : 0 ≤ -1 + t * (x 0 - -1) := hbad.1
      have h1 : t * x 1 = 0 := by
        have h2 : (0 : ℝ) + t * (x 1 - 0) = 0 := hbad.2; linarith
      rcases mul_eq_zero.mp h1 with rfl | hx1
      · linarith
      · have hx0 : x 0 < 0 := lt_of_not_ge fun hge ↦ hx ⟨hge, hx1⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    let ep_amb := uliftStarShapedHomotopyEquiv.{u} Wp_amb (![(1 : ℝ), 0] : Fin 2 → ℝ) hstarp
    let em_amb := uliftStarShapedHomotopyEquiv.{u} Wm_amb (![(-1 : ℝ), 0] : Fin 2 → ℝ) hstarm
    let dp := opensPullbackDiffeo (E := Fin 2 → ℝ) hlep
    let dm := opensPullbackDiffeo (E := Fin 2 → ℝ) hlem
    have hInter_ne : ∀ x : (Wp_amb ⊓ Wm_amb : Opens (ULift.{u} (Fin 2 → ℝ))), x.val.down 1 ≠ 0 := by
      intro x h1
      rcases le_total (x.val.down 0) 0 with hle | hge
      · exact x.prop.1 ⟨hle, h1⟩
      · exact x.prop.2 ⟨hge, h1⟩
    let toP1 : RealSmoothMap (Fin 2 → ℝ) (Fin 1 → ℝ) (Wp_amb ⊓ Wm_amb : Opens _)
        (puncturedRn.{u} 1) :=
      RealSmoothMap.ofULiftOpen (fun x : Fin 2 → ℝ ↦ ![x 1])
        (fun x h0 ↦ hInter_ne x (congrFun h0 0))
        (contDiff_pi.mpr fun j ↦ by
          fin_cases j
          exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
    let fromP1 : RealSmoothMap (Fin 1 → ℝ) (Fin 2 → ℝ) (puncturedRn.{u} 1)
        (Wp_amb ⊓ Wm_amb : Opens _) :=
      RealSmoothMap.ofULiftOpen (fun y : Fin 1 → ℝ ↦ ![0, y 0])
        (fun y ↦
          have hy0 : y.val.down 0 ≠ 0 := fun h ↦ y.prop (funext fun j ↦ by fin_cases j; exact h)
          ⟨fun h ↦ hy0 h.2, fun h ↦ hy0 h.2⟩)
        (contDiff_pi.mpr fun j ↦ by
          fin_cases j
          · exact contDiff_const
          · exact contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).contDiffOn
    let eInter_amb : RealSmoothHomotopyEquiv (Fin 2 → ℝ) (Fin 1 → ℝ)
        (Wp_amb ⊓ Wm_amb : Opens _) (puncturedRn.{u} 1) :=
      { toFun := toP1
        invFun := fromP1
        left_inv := RealSmoothHomotopy.ofULiftOpen
          (fun t (x : Fin 2 → ℝ) ↦ ![Real.smoothTransition t * x 0, x 1])
          (fun _ x ↦ ⟨fun h ↦ hInter_ne x h.2, fun h ↦ hInter_ne x h.2⟩)
          (contDiff_pi.mpr fun j ↦ by
            fin_cases j
            · change ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.smoothTransition p.1 * p.2 0)
              exact (Real.smoothTransition.contDiff.comp contDiff_fst).mul
                ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd)
            · change ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1)
              exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd).contDiffOn
          (fun x ↦ by
            funext j; fin_cases j
            · change Real.smoothTransition 0 * x.val.down 0 = 0
              rw [Real.smoothTransition.zero, zero_mul]
            · rfl)
          (fun x ↦ by
            funext j; fin_cases j
            · change Real.smoothTransition 1 * x.val.down 0 = x.val.down 0
              rw [Real.smoothTransition.one, one_mul]
            · rfl)
        right_inv := RealSmoothHomotopy.ofULiftOpen (fun _ y ↦ y) (fun _ y ↦ y.prop)
          contDiff_snd.contDiffOn
          (fun y ↦ funext fun j ↦ by fin_cases j; rfl) (fun _ ↦ rfl) }
    have hEq_inter : (Wp ⊓ Wm : Opens (puncturedRn.{u} 2)) =
        ⟨Subtype.val ⁻¹' ((Wp_amb ⊓ Wm_amb : Opens _) : Set _),
          (Wp_amb ⊓ Wm_amb).isOpen.preimage continuous_subtypeVal⟩ := by
      ext ⟨_, _⟩; rfl
    let dInter := opensPullbackDiffeo (E := Fin 2 → ℝ)
      (show Wp_amb ⊓ Wm_amb ≤ puncturedRn.{u} 2 from inf_le_left.trans hlep)
    let dEq := opensEqDiffeo (E := Fin 2 → ℝ) hEq_inter
    obtain ⟨hP1_dr, hP1_sg, ⟨eP1_0, heP1_0⟩, hP1_succ⟩ := puncturedRn_one_props.{u}
    have hWp_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 2 → ℝ) Wp k) :=
      fun k ↦ (dp.cinfDeRhamToSmoothSingular_bijective_iff k).mp
        ((ep_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
    have hWm_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin 2 → ℝ) Wm k) :=
      fun k ↦ (dm.cinfDeRhamToSmoothSingular_bijective_iff k).mp
        ((em_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
    have hI_dr : ∀ k, Function.Bijective
        (realCInfDeRhamToSmoothSingular (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) k) := fun k ↦
      (dEq.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        ((dInter.cinfDeRhamToSmoothSingular_bijective_iff k).mp
          ((eInter_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr (hP1_dr k)))
    have hWp_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin 2 → ℝ) Wp k) :=
      fun k ↦ (dp.realSingularToSmoothSingular_bijective_iff k).mp
        ((ep_amb.realSingularToSmoothSingular_bijective_iff k).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} k))
    have hWm_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin 2 → ℝ) Wm k) :=
      fun k ↦ (dm.realSingularToSmoothSingular_bijective_iff k).mp
        ((em_amb.realSingularToSmoothSingular_bijective_iff k).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} k))
    have hI_sg : ∀ k, Function.Bijective
        (realSingularToSmoothSingular (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) k) := fun k ↦
      (dEq.realSingularToSmoothSingular_bijective_iff k).mpr
        ((dInter.realSingularToSmoothSingular_bijective_iff k).mp
          ((eInter_amb.realSingularToSmoothSingular_bijective_iff k).mpr (hP1_sg k)))
    have hWp_0 : Function.Bijective (constZeroSmoothCohom (Fin 2 → ℝ) Wp) :=
      (constZeroSmoothCohom_bijective_iff dp).mp
        ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWm_0 : Function.Bijective (constZeroSmoothCohom (Fin 2 → ℝ) Wm) :=
      (constZeroSmoothCohom_bijective_iff dm).mp
        ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ) Wp (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
    have hWm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ) Wm (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
    have : Nonempty (Wp ⊓ Wm : Opens (puncturedRn.{u} 2)) :=
      ⟨⟨⟨ULift.up ![0, 1], fun h ↦ one_ne_zero (congrFun h 1)⟩,
        fun h ↦ one_ne_zero h.2, fun h ↦ one_ne_zero h.2⟩⟩
    let eI0 : RealSmoothSingularCohomology (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) 0 ≃ₗ[ℂ] ℂ × ℂ :=
      ((dEq.smoothSingularEquiv 0).symm.trans
        ((dInter.smoothSingularEquiv 0).trans (eInter_amb.smoothSingularEquiv 0).symm)).trans eP1_0
    have heI0_const : ∀ c, eI0 (constZeroSmoothCohom (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) c) = (c, c) :=
      fun c ↦ by
        have h1 : (dEq.smoothSingularEquiv 0).symm
            (constZeroSmoothCohom (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) c) =
            constZeroSmoothCohom (Fin 2 → ℝ) _ c := rfl
        have h2 : dInter.smoothSingularEquiv 0 (constZeroSmoothCohom (Fin 2 → ℝ) _ c) =
            constZeroSmoothCohom (Fin 2 → ℝ) (Wp_amb ⊓ Wm_amb : Opens _) c := rfl
        have h3 : (eInter_amb.smoothSingularEquiv 0).symm
            (constZeroSmoothCohom (Fin 2 → ℝ) (Wp_amb ⊓ Wm_amb : Opens _) c) =
            constZeroSmoothCohom (Fin 1 → ℝ) (puncturedRn.{u} 1) c := rfl
        change eP1_0 ((eInter_amb.smoothSingularEquiv 0).symm
          (dInter.smoothSingularEquiv 0 ((dEq.smoothSingularEquiv 0).symm
            (constZeroSmoothCohom (Fin 2 → ℝ) (Wp ⊓ Wm : Opens _) c)))) = (c, c)
        rw [h1, h2, h3, heP1_0]
    refine ⟨fun k ↦ mayerVietoris_fiveLemma_cinfDeRham (E := Fin 2 → ℝ) hcov hWp_dr hWm_dr hI_dr k,
      fun k ↦ mayerVietoris_fiveLemma_singular (E := Fin 2 → ℝ) hcov hWp_sg hWm_sg hI_sg k,
      mvSmooth_constZero_bijective_of_nonempty_inter hcov hWp_0 hWm_0, ?_, ?_⟩
    · have := hWp_succ 0
      have := hWm_succ 0
      exact mvSmooth_H1_equiv_C_of_two_components hcov hWp_0 hWm_0 eI0 heI0_const
    · intro k hk0 hk1
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        cases k' with
        | zero => exact absurd rfl hk1
        | succ m =>
          have := hWp_succ (m + 1)
          have := hWm_succ (m + 1)
          have := hP1_succ m
          have := (eInter_amb.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
          have := (dInter.smoothSingularEquiv (m + 1)).injective.subsingleton
          have : Subsingleton (RealSmoothSingularCohomology (Fin 2 → ℝ)
              (Wp ⊓ Wm : Opens _) (m + 1)) :=
            (dEq.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
          exact subsingleton_of_exact (mvSmooth_exact_δi hcov (m + 1))
  | succ n ih =>
    obtain ⟨ih_dr, ih_sg, ih_0, ⟨ih_top⟩, ih_sub⟩ := ih
    have : SigmaCompactSpace (puncturedRn.{u} (n + 3)) :=
      sigmaCompactSpace_opens_ulift (Fin (n + 3) → ℝ) _
    have hcont_tail : Continuous (fun x : ULift.{u} (Fin (n + 3) → ℝ) ↦ Fin.tail x.down) :=
      continuous_pi fun j ↦ (continuous_apply j.succ).comp continuous_uliftDown
    let Wp_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ)) :=
      ⟨{x | ¬ (x.down 0 ≤ 0 ∧ Fin.tail x.down = 0)},
        ((isClosed_Iic.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage hcont_tail)).isOpen_compl⟩
    let Wm_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ)) :=
      ⟨{x | ¬ (0 ≤ x.down 0 ∧ Fin.tail x.down = 0)},
        ((isClosed_Ici.preimage ((continuous_apply 0).comp continuous_uliftDown)).inter
          (isClosed_singleton.preimage hcont_tail)).isOpen_compl⟩
    have hlep : Wp_amb ≤ puncturedRn.{u} (n + 3) := fun x hx h0 ↦
      hx ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
    have hlem : Wm_amb ≤ puncturedRn.{u} (n + 3) := fun x hx h0 ↦
      hx ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
    let Wp : Opens (puncturedRn.{u} (n + 3)) :=
      ⟨Subtype.val ⁻¹' (Wp_amb : Set _), Wp_amb.isOpen.preimage continuous_subtypeVal⟩
    let Wm : Opens (puncturedRn.{u} (n + 3)) :=
      ⟨Subtype.val ⁻¹' (Wm_amb : Set _), Wm_amb.isOpen.preimage continuous_subtypeVal⟩
    have hcov : Wp ⊔ Wm = ⊤ := by
      apply Opens.ext; ext ⟨x, hx⟩
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      by_cases htail : Fin.tail x.down = 0
      · have h0 : x.down 0 ≠ 0 := fun h ↦ hx (by
          rw [← Fin.cons_self_tail x.down, h, htail]
          exact funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr fun h ↦ by linarith [h.1]
        · exact Or.inl fun h ↦ by linarith [h.1]
      · exact Or.inl fun h ↦ htail h.2
    let xp : Fin (n + 3) → ℝ := Pi.single (0 : Fin (n + 3)) (1 : ℝ)
    let xm : Fin (n + 3) → ℝ := Pi.single (0 : Fin (n + 3)) (-1 : ℝ)
    have hxp_tail : Fin.tail xp = 0 := funext fun j ↦ Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
    have hxm_tail : Fin.tail xm = 0 := funext fun j ↦ Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
    have hstarp : IsStarShaped ⟨ULift.up ⁻¹' (Wp_amb : Set _),
        Wp_amb.isOpen.preimage continuous_uliftUp⟩ xp := by
      refine ⟨fun h ↦ by
          have h0 : (1 : ℝ) ≤ 0 := by simpa [xp] using h.1
          linarith,
        fun x hx t ht hbad ↦ ?_⟩
      have h0 : 1 + t * (x 0 - 1) ≤ 0 := by simpa [xp] using hbad.1
      have h1 : t • Fin.tail x = 0 := by
        have hEq : Fin.tail (xp + t • (x - xp)) = t • Fin.tail x := by
          funext j; change xp j.succ + t * (x j.succ - xp j.succ) = t * x j.succ
          have : xp j.succ = 0 := congrFun hxp_tail j
          rw [this]; ring
        rw [← hEq]; exact hbad.2
      rcases smul_eq_zero.mp h1 with rfl | hxtail
      · linarith
      · have hx0 : 0 < x 0 := lt_of_not_ge fun hle ↦ hx ⟨hle, hxtail⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    have hstarm : IsStarShaped ⟨ULift.up ⁻¹' (Wm_amb : Set _),
        Wm_amb.isOpen.preimage continuous_uliftUp⟩ xm := by
      refine ⟨fun h ↦ by
          have h0 : (0 : ℝ) ≤ -1 := by simpa [xm] using h.1
          linarith,
        fun x hx t ht hbad ↦ ?_⟩
      have h0 : 0 ≤ -1 + t * (x 0 - -1) := by simpa [xm] using hbad.1
      have h1 : t • Fin.tail x = 0 := by
        have hEq : Fin.tail (xm + t • (x - xm)) = t • Fin.tail x := by
          funext j; change xm j.succ + t * (x j.succ - xm j.succ) = t * x j.succ
          have : xm j.succ = 0 := congrFun hxm_tail j
          rw [this]; ring
        rw [← hEq]; exact hbad.2
      rcases smul_eq_zero.mp h1 with rfl | hxtail
      · linarith
      · have hx0 : x 0 < 0 := lt_of_not_ge fun hge ↦ hx ⟨hge, hxtail⟩
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · linarith
        · nlinarith [ht.2]
    let ep_amb := uliftStarShapedHomotopyEquiv.{u} Wp_amb xp hstarp
    let em_amb := uliftStarShapedHomotopyEquiv.{u} Wm_amb xm hstarm
    let dp := opensPullbackDiffeo (E := Fin (n + 3) → ℝ) hlep
    let dm := opensPullbackDiffeo (E := Fin (n + 3) → ℝ) hlem
    have hInter_ne : ∀ x : (Wp_amb ⊓ Wm_amb : Opens (ULift.{u} (Fin (n + 3) → ℝ))),
        Fin.tail x.val.down ≠ 0 := by
      intro x ht
      rcases le_total (x.val.down 0) 0 with hle | hge
      · exact x.prop.1 ⟨hle, ht⟩
      · exact x.prop.2 ⟨hge, ht⟩
    let toPrev : RealSmoothMap (Fin (n + 3) → ℝ) (Fin (n + 2) → ℝ) (Wp_amb ⊓ Wm_amb : Opens _)
        (puncturedRn.{u} (n + 2)) :=
      RealSmoothMap.ofULiftOpen Fin.tail (fun x ↦ hInter_ne x)
        (contDiff_pi.mpr fun j : Fin (n + 2) ↦
          contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) j.succ).contDiffOn
    let fromPrev : RealSmoothMap (Fin (n + 2) → ℝ) (Fin (n + 3) → ℝ) (puncturedRn.{u} (n + 2))
        (Wp_amb ⊓ Wm_amb : Opens _) :=
      RealSmoothMap.ofULiftOpen (fun y : Fin (n + 2) → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y)
        (fun y ↦
          have hy : Fin.tail (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y.val.down) ≠ 0 := by
            rw [Fin.tail_cons]; exact y.prop
          ⟨fun h ↦ hy h.2, fun h ↦ hy h.2⟩)
        (contDiff_pi.mpr fun j ↦ by
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp only [Fin.cons_zero]; exact contDiff_const
          · simp only [Fin.cons_succ]
            exact contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) k).contDiffOn
    let eInter_amb : RealSmoothHomotopyEquiv (Fin (n + 3) → ℝ) (Fin (n + 2) → ℝ)
        (Wp_amb ⊓ Wm_amb : Opens _) (puncturedRn.{u} (n + 2)) :=
      { toFun := toPrev
        invFun := fromPrev
        left_inv := RealSmoothHomotopy.ofULiftOpen
          (fun t (x : Fin (n + 3) → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) (Real.smoothTransition t * x 0) (Fin.tail x))
          (fun _ x ↦
            have ht : Fin.tail (Fin.cons (α := fun _ ↦ ℝ) _ (Fin.tail x.val.down)) ≠ 0 := by
              rw [Fin.tail_cons]; exact hInter_ne x
            ⟨fun h ↦ ht h.2, fun h ↦ ht h.2⟩)
          (contDiff_pi.mpr fun j ↦ by
            refine Fin.cases ?_ (fun k ↦ ?_) j
            · have h0 : (fun q : ℝ × (Fin (n + 3) → ℝ) ↦
                  Function.uncurry (fun t (x : Fin (n + 3) → ℝ) ↦
                    Fin.cons (α := fun _ ↦ ℝ) (Real.smoothTransition t * x 0) (Fin.tail x)) q 0) =
                  fun q ↦ Real.smoothTransition q.1 * q.2 0 := by
                funext q; simp only [Function.uncurry, Fin.cons_zero]
              rw [h0]
              exact (Real.smoothTransition.contDiff.comp contDiff_fst).mul
                ((contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) 0).comp contDiff_snd)
            · have hs : (fun q : ℝ × (Fin (n + 3) → ℝ) ↦
                  Function.uncurry (fun t (x : Fin (n + 3) → ℝ) ↦
                    Fin.cons (α := fun _ ↦ ℝ) (Real.smoothTransition t * x 0) (Fin.tail x)) q
                    k.succ) =
                  fun q ↦ q.2 k.succ := by
                funext q; simp only [Function.uncurry, Fin.cons_succ, Fin.tail]
              rw [hs]
              exact (contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) k.succ).comp
                contDiff_snd).contDiffOn
          (fun x ↦ by
            change Fin.cons (Real.smoothTransition 0 * x.val.down 0) (Fin.tail x.val.down) =
              Fin.cons 0 (Fin.tail x.val.down)
            rw [Real.smoothTransition.zero, zero_mul])
          (fun x ↦ by
            change Fin.cons (Real.smoothTransition 1 * x.val.down 0) (Fin.tail x.val.down) =
              x.val.down
            rw [Real.smoothTransition.one, one_mul, Fin.cons_self_tail])
        right_inv := RealSmoothHomotopy.ofULiftOpen (fun _ y ↦ y) (fun _ y ↦ y.prop)
          contDiff_snd.contDiffOn
          (fun y ↦ by
            change y.val.down = Fin.tail (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y.val.down)
            exact (Fin.tail_cons (α := fun _ ↦ ℝ) (0 : ℝ) y.val.down).symm)
          (fun _ ↦ rfl) }
    have hEq_inter : (Wp ⊓ Wm : Opens (puncturedRn.{u} (n + 3))) =
        ⟨Subtype.val ⁻¹' ((Wp_amb ⊓ Wm_amb : Opens _) : Set _),
          (Wp_amb ⊓ Wm_amb).isOpen.preimage continuous_subtypeVal⟩ := by
      ext ⟨_, _⟩; rfl
    let dInter := opensPullbackDiffeo (E := Fin (n + 3) → ℝ)
      (show Wp_amb ⊓ Wm_amb ≤ puncturedRn.{u} (n + 3) from inf_le_left.trans hlep)
    let dEq := opensEqDiffeo (E := Fin (n + 3) → ℝ) hEq_inter
    have hWp_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin (n + 3) → ℝ) Wp k) :=
      fun k ↦ (dp.cinfDeRhamToSmoothSingular_bijective_iff k).mp
        ((ep_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
    have hWm_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin (n + 3) → ℝ) Wm k) :=
      fun k ↦ (dm.cinfDeRhamToSmoothSingular_bijective_iff k).mp
        ((em_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
    have hI_dr : ∀ k, Function.Bijective
        (realCInfDeRhamToSmoothSingular (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _) k) := fun k ↦
      (dEq.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        ((dInter.cinfDeRhamToSmoothSingular_bijective_iff k).mp
          ((eInter_amb.cinfDeRhamToSmoothSingular_bijective_iff k).mpr (ih_dr k)))
    have hWp_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin (n + 3) → ℝ) Wp k) :=
      fun k ↦ (dp.realSingularToSmoothSingular_bijective_iff k).mp
        ((ep_amb.realSingularToSmoothSingular_bijective_iff k).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} k))
    have hWm_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin (n + 3) → ℝ) Wm k) :=
      fun k ↦ (dm.realSingularToSmoothSingular_bijective_iff k).mp
        ((em_amb.realSingularToSmoothSingular_bijective_iff k).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} k))
    have hI_sg : ∀ k, Function.Bijective
        (realSingularToSmoothSingular (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _) k) := fun k ↦
      (dEq.realSingularToSmoothSingular_bijective_iff k).mpr
        ((dInter.realSingularToSmoothSingular_bijective_iff k).mp
          ((eInter_amb.realSingularToSmoothSingular_bijective_iff k).mpr (ih_sg k)))
    have hWp_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) Wp) :=
      (constZeroSmoothCohom_bijective_iff dp).mp
        ((constZeroSmoothCohom_bijective_iff ep_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hWm_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) Wm) :=
      (constZeroSmoothCohom_bijective_iff dm).mp
        ((constZeroSmoothCohom_bijective_iff em_amb).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hI_0 : Function.Bijective (constZeroSmoothCohom (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _)) :=
      (constZeroSmoothCohom_bijective_iff dEq).mpr
        ((constZeroSmoothCohom_bijective_iff dInter).mp
          ((constZeroSmoothCohom_bijective_iff eInter_amb).mpr ih_0))
    have hWp_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ) Wp (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (ep_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dp.smoothSingularEquiv (k + 1)).injective.subsingleton
    have hWm_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ) Wm (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (em_amb.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (dm.smoothSingularEquiv (k + 1)).injective.subsingleton
    have : Nonempty (Wp ⊓ Wm : Opens (puncturedRn.{u} (n + 3))) := by
      let y0 : Fin (n + 3) → ℝ := Pi.single (1 : Fin (n + 3)) (1 : ℝ)
      have hy0_tail : Fin.tail y0 ≠ 0 := fun h ↦ by
        have := congrFun h (0 : Fin (n + 2))
        simp [Fin.tail, y0] at this
      have hy0_ne : y0 ≠ 0 := fun h ↦ hy0_tail (by rw [h]; rfl)
      exact ⟨⟨⟨ULift.up y0, hy0_ne⟩, fun h ↦ hy0_tail h.2, fun h ↦ hy0_tail h.2⟩⟩
    have hδ0 : mvSmoothDelta (Fin (n + 3) → ℝ) hcov 0 = 0 :=
      mvSmoothDelta_zero_eq_zero_of_constZero hcov hI_0
    let eI_eq (m : ℕ) :
        RealSmoothSingularCohomology (Fin (n + 3) → ℝ) (Wp ⊓ Wm : Opens _) m ≃ₗ[ℂ]
          RealSmoothSingularCohomology (Fin (n + 2) → ℝ) (puncturedRn.{u} (n + 2)) m :=
      (dEq.smoothSingularEquiv m).symm.trans
        ((dInter.smoothSingularEquiv m).trans (eInter_amb.smoothSingularEquiv m).symm)
    refine ⟨fun k ↦ mayerVietoris_fiveLemma_cinfDeRham (E := Fin (n + 3) → ℝ) hcov hWp_dr hWm_dr
        hI_dr k,
      fun k ↦ mayerVietoris_fiveLemma_singular (E := Fin (n + 3) → ℝ) hcov hWp_sg hWm_sg hI_sg k,
      mvSmooth_constZero_bijective_of_nonempty_inter hcov hWp_0 hWm_0, ?_, ?_⟩
    · have := hWp_succ n
      have := hWm_succ n
      have := hWp_succ (n + 1)
      have := hWm_succ (n + 1)
      let eδ := linearEquiv_of_exact_subsingleton_sides
        (mvSmooth_exact_pδ (E := Fin (n + 3) → ℝ) hcov (n + 1))
        (mvSmooth_exact_δi (E := Fin (n + 3) → ℝ) hcov (n + 1))
      exact ⟨eδ.symm.trans ((eI_eq (n + 1)).trans ih_top)⟩
    · intro k hk0 hkTop
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        cases k' with
        | zero =>
          have := hWp_succ 0
          have := hWm_succ 0
          exact subsingleton_of_exact_zero_left (mvSmooth_exact_δi hcov 0) hδ0
        | succ m =>
          have := hWp_succ (m + 1)
          have := hWm_succ (m + 1)
          have := ih_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
          have : Subsingleton (RealSmoothSingularCohomology (Fin (n + 3) → ℝ)
              (Wp ⊓ Wm : Opens _) (m + 1)) := (eI_eq (m + 1)).injective.subsingleton
          exact subsingleton_of_exact (mvSmooth_exact_δi hcov (m + 1))

/-- **`C^∞` de Rham Comparison on Punctured `ℝ^{m+1} \ {0}` (`∀ m, k : ℕ`)**. -/
theorem puncturedRn_cinfDeRhamToSmoothSingular_bijective (m k : ℕ) :
    Function.Bijective
      (realCInfDeRhamToSmoothSingular (Fin (m + 1) → ℝ) (puncturedRn.{u} (m + 1)) k) := by
  cases m with
  | zero => exact puncturedRn_one_props.{u}.1 k
  | succ n => exact (puncturedRn_succ_succ_props.{u} n).1 k

/-- **Rational-to-Smooth Singular Comparison on Punctured `ℝ^{m+1} \ {0}` (`∀ m, k : ℕ`)**. -/
theorem puncturedRn_singularToSmoothSingular_bijective (m k : ℕ) :
    Function.Bijective
      (realSingularToSmoothSingular (Fin (m + 1) → ℝ) (puncturedRn.{u} (m + 1)) k) := by
  cases m with
  | zero => exact puncturedRn_one_props.{u}.2.1 k
  | succ n => exact (puncturedRn_succ_succ_props.{u} n).2.1 k

-- === SECTION 5C: Unconditional ℙ^N_ℂ(ℂ) Induction, Harmonic Comparison & Pure Hodge Structure ===

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma projSpace_fin_succAbove_succ {N : ℕ} (j : Fin (N + 1)) (r : Fin N) :
    (j.succAbove r).succ = j.succ.succAbove r.succ := by
  by_cases h : r.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt j r h,
      Fin.succAbove_of_castSucc_lt j.succ r.succ (by change r.val + 1 < j.val + 1; omega)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j r (by change j.val ≤ r.val; omega),
      Fin.succAbove_of_le_castSucc j.succ r.succ (by change j.val + 1 ≤ r.val + 1; omega)]

private lemma projSpace_fin_succAbove_zero {N : ℕ} (j : Fin (N + 1)) :
    j.succ.succAbove (0 : Fin (N + 1)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt j.succ (0 : Fin (N + 1)) (Fin.succ_pos j)]; rfl

private lemma projSpace_fin_insertNth_tail {N : ℕ} (j : Fin (N + 1)) (w : Fin (N + 1) → ℂ) :
    Fin.tail (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) =
      Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) (Fin.tail w) := by
  funext k
  change (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) k.succ = _
  refine Fin.succAboveCases j ?_ ?_ k
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · intro r
    rw [Fin.insertNth_apply_succAbove, projSpace_fin_succAbove_succ, Fin.insertNth_apply_succAbove]
    rfl

private lemma projSpace_fin_insertNth_cons {N : ℕ} (j : Fin (N + 1)) (u : Fin N → ℂ) :
    Fin.cons (0 : ℂ) (Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) u) =
      Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) (Fin.cons 0 u) := by
  funext k
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simp only [Fin.cons_zero]
    rw [← projSpace_fin_succAbove_zero j, Fin.insertNth_apply_succAbove]; rfl
  · simp only [Fin.cons_succ]
    refine Fin.succAboveCases j ?_ ?_ m
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · intro r
      rw [Fin.insertNth_apply_succAbove, projSpace_fin_succAbove_succ,
        Fin.insertNth_apply_succAbove]
      rfl

private lemma projSpace_fin_insertNth_scaleHead {N : ℕ} (j : Fin (N + 1)) (c : ℂ)
    (w : Fin (N + 1) → ℂ) :
    Fin.cons (c * (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) 0)
        (Fin.tail (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w)) =
      Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) (Fin.cons (c * w 0) (Fin.tail w)) := by
  have hw0 : (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w) 0 = w 0 := by
    rw [← projSpace_fin_succAbove_zero j, Fin.insertNth_apply_succAbove]
  rw [hw0, projSpace_fin_insertNth_tail]
  funext k
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · simp only [Fin.cons_zero]
    rw [← projSpace_fin_succAbove_zero j, Fin.insertNth_apply_succAbove]; rfl
  · simp only [Fin.cons_succ]
    refine Fin.succAboveCases j ?_ ?_ m
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · intro r
      rw [Fin.insertNth_apply_succAbove, projSpace_fin_succAbove_succ,
        Fin.insertNth_apply_succAbove]
      rfl

private lemma cpnToProj_mem_projChartSet_iff {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0)
    (i : Fin (N + 1)) :
    cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv) ∈ projChartSet.{u} N i ↔ v i ≠ 0 := by
  change (MvPolynomial.X i : ProjRing.{u} N) ∉
      (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv)).toSchemePoint.asHomogeneousIdeal ↔
    v i ≠ 0
  rw [mem_toSchemePoint_cpnToProj_iff v hv (mem_projGrading_X N i), evalProjRing_X]
  exact ⟨fun h h0 ↦ h (ULift.ext h0), fun h h0 ↦ h (congrArg ULift.down h0)⟩

private lemma projSpaceOpenChart_apply_cpn {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0)
    (i : Fin (N + 1)) (hvi : v i ≠ 0) :
    projSpaceOpenChart.{u} N i (cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv)) =
      fun k ↦ v (i.succAbove k) / v i := by
  let w : Fin N → ℂ := fun k ↦ v (i.succAbove k) / v i
  have hmk : Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) (by
      intro h0; have := congrFun h0 i; simp at this) = Projectivization.mk ℂ v hv := by
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(v i)⁻¹, funext fun m ↦ ?_⟩
    refine Fin.succAboveCases i ?_ ?_ m
    · rw [Fin.insertNth_apply_same]; simp [inv_mul_cancel₀ hvi]
    · intro k; rw [Fin.insertNth_apply_succAbove]; simp [w, div_eq_inv_mul]
  have hpt : cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ v hv) =
      (projSpaceOpenChart.{u} N i).symm w := by
    rw [projSpaceOpenChart_symm_apply, hmk]
  rw [hpt, (projSpaceOpenChart.{u} N i).right_inv (Set.mem_univ w)]

/-- Punctured projective space `ℙ^{N+1}_ℂ(ℂ) \ {[1 : 0 : ... : 0]}`. -/
private abbrev projPuncturedOpen (N : ℕ) :
    Opens (ComplexPoints (projSpaceToSpecC.{u} (N + 1))) :=
  ⟨{(projSpaceOpenChart.{u} (N + 1) 0).symm 0}ᶜ, isClosed_singleton.isOpen_compl⟩

private lemma projPuncturedOpen_charts (N : ℕ) (x : projPuncturedOpen.{u} N) :
    ∃ j : Fin (N + 1), x.val ∈ projChartSet.{u} (N + 1) j.succ := by
  have hx_eq : x.val =
      cpnToProjComplexPoints.{u} (N + 1) (projComplexPointsEquiv.{u} (N + 1) x.val) :=
    ((projComplexPointsEquiv.{u} (N + 1)).symm_apply_apply x.val).symm
  generalize projComplexPointsEquiv.{u} (N + 1) x.val = y at hx_eq
  induction y using Projectivization.ind with
  | h v hv =>
    by_contra hno
    push Not at hno
    have hv_tail : ∀ j : Fin (N + 1), v j.succ = 0 := fun j ↦ by
      by_contra hne
      exact hno j (hx_eq ▸ (cpnToProj_mem_projChartSet_iff v hv j.succ).mpr hne)
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun k ↦ Fin.cases h0 hv_tail k)
    have hmk : Projectivization.mk ℂ v hv =
        Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0) (by
          intro h0; have := congrFun h0 0; simp at this) := by
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, funext fun k ↦ Fin.cases (by simp) (fun j ↦ ?_) k⟩
      rw [hv_tail j]; simp
    apply x.prop
    change x.val = (projSpaceOpenChart.{u} (N + 1) 0).symm 0
    rw [hx_eq, hmk, ← projSpaceOpenChart_symm_apply]

private def projPuncturedIotaRaw (N : ℕ) (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    ComplexPoints (projSpaceToSpecC.{u} (N + 1)) :=
  cpnToProjComplexPoints.{u} (N + 1)
    (Projectivization.lift
      (fun v ↦ Projectivization.mk ℂ (Fin.cons (0 : ℂ) v.val) (fun h0 ↦
        v.prop (funext fun k ↦ congrFun h0 k.succ)))
      (fun a b t ht ↦ by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨t, funext fun k ↦ Fin.cases (by simp) (fun j ↦ ?_) k⟩
        simpa using (congrFun ht j).symm)
      (projComplexPointsEquiv.{u} N x))

private lemma projPuncturedIotaRaw_chart (N : ℕ) (j : Fin (N + 1)) (u : Fin N → ℂ) :
    projPuncturedIotaRaw.{u} N ((projSpaceOpenChart.{u} N j).symm u) =
      (projSpaceOpenChart.{u} (N + 1) j.succ).symm (Fin.cons 0 u) := by
  dsimp only [projPuncturedIotaRaw]
  rw [projSpaceOpenChart_symm_apply, projSpaceOpenChart_symm_apply]
  have hinv : projComplexPointsEquiv.{u} N
      (cpnToProjComplexPoints.{u} N
        (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) u) (by
          intro h0; have := congrFun h0 j; simp at this))) =
      Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) u) (by
        intro h0; have := congrFun h0 j; simp at this) :=
    (projComplexPointsEquiv.{u} N).apply_symm_apply _
  rw [hinv]
  change cpnToProjComplexPoints.{u} (N + 1)
    (Projectivization.mk ℂ
      (Fin.cons (0 : ℂ) (Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) u)) _) = _
  congr 1
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul]; exact (projSpace_fin_insertNth_cons j u).symm⟩

private lemma projPuncturedIotaRaw_mem (N : ℕ) (x : ComplexPoints (projSpaceToSpecC.{u} N)) :
    projPuncturedIotaRaw.{u} N x ∈ projPuncturedOpen.{u} N := by
  obtain ⟨j, hj⟩ := exists_chart_projComplexPoint x
  have hx : x = (projSpaceOpenChart.{u} N j).symm (projSpaceOpenChart.{u} N j x) :=
    ((projSpaceOpenChart.{u} N j).left_inv hj).symm
  intro hEq
  have hEq' : projPuncturedIotaRaw.{u} N x = (projSpaceOpenChart.{u} (N + 1) 0).symm 0 := hEq
  rw [hx, projPuncturedIotaRaw_chart N j, projSpaceOpenChart_symm_apply] at hEq'
  have hmem : cpnToProjComplexPoints.{u} (N + 1)
      (Projectivization.mk ℂ
        (Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ)
          (Fin.cons 0 (projSpaceOpenChart.{u} N j x)))
        (by intro h0; have := congrFun h0 j.succ; simp at this)) ∈
      projChartSet.{u} (N + 1) j.succ :=
    (cpnToProj_mem_projChartSet_iff _ _ j.succ).mpr (by
      rw [Fin.insertNth_apply_same]; exact one_ne_zero)
  rw [hEq'] at hmem
  have h0 := (cpnToProj_mem_projChartSet_iff
    (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0) _ j.succ).mp hmem
  have hzero : (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0) j.succ = 0 := by
    change (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0)
      ((0 : Fin (N + 2)).succAbove j) = 0
    rw [Fin.insertNth_apply_succAbove]; rfl
  exact h0 hzero

private lemma eventuallyEq_of_chart_eq {E₁ E₂ M₁ M₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [TopologicalSpace M₁] [TopologicalSpace M₂]
    {V₀ : Opens M₂} (e₁ : OpenPartialHomeomorph M₁ E₁) (eJ : OpenPartialHomeomorph M₂ E₂)
    (eM : OpenPartialHomeomorph M₂ E₂) (hV : Nonempty V₀)
    (f : M₁ → V₀) (g : E₁ → E₂) (x : M₁)
    (hf : ∀ u, (f (e₁.symm u)).val = eJ.symm (g u)) :
    ((eM.subtypeRestr hV) ∘ f ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] ((eJ.symm.trans eM) ∘ g) :=
  Filter.Eventually.of_forall fun u ↦ by
    change eM (f (e₁.symm u)).val = eM (eJ.symm (g u))
    rw [hf u]

private lemma continuousAt_projIota_local {N : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (eN : OpenPartialHomeomorph M₁ (Fin N → ℂ))
    (eJ : OpenPartialHomeomorph M₂ (Fin (N + 1) → ℂ))
    (f : M₁ → M₂) (x : M₁) (hj : x ∈ eN.source)
    (htgt : Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) (eN x) ∈ eJ.target)
    (hev : f =ᶠ[𝓝 x] (eJ.symm ∘ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) ∘ eN)) :
    ContinuousAt f x := by
  have hcons : Continuous (fun u : Fin N → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u) :=
    continuous_pi fun k ↦ by
      refine Fin.cases ?_ (fun m ↦ ?_) k
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; exact continuous_apply m
  have h1 : ContinuousAt (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) ∘ eN) x :=
    (hcons.continuousAt (x := eN x)).comp
      (eN.continuousOn_toFun.continuousAt (eN.open_source.mem_nhds hj))
  have h2 : ContinuousAt (eJ.symm ∘ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) ∘ eN) x :=
    ContinuousAt.comp (g := ⇑eJ.symm) (f := Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) ∘ eN) (x := x)
      (eJ.continuousOn_invFun.continuousAt (eJ.open_target.mem_nhds htgt)) h1
  exact h2.congr hev.symm

private lemma continuousAt_projH_local {N : ℕ} {M : Type*} [TopologicalSpace M] {V₀ : Opens M}
    (eJ : OpenPartialHomeomorph M (Fin (N + 1) → ℂ))
    (H_raw : ℝ × V₀ → M) (t : ℝ) (x : V₀) (hj : x.val ∈ eJ.source)
    (htgt : ∀ w, w ∈ eJ.target)
    (hev : H_raw =ᶠ[𝓝 (t, x)] fun p : ℝ × V₀ ↦
      eJ.symm (Fin.cons (α := fun _ ↦ ℂ)
        ((Real.smoothTransition p.1 : ℂ) * eJ p.2.val 0) (Fin.tail (eJ p.2.val)))) :
    ContinuousAt H_raw (t, x) := by
  have hmid : Continuous (fun q : ℝ × (Fin (N + 1) → ℂ) ↦
      Fin.cons (α := fun _ ↦ ℂ) ((Real.smoothTransition q.1 : ℂ) * q.2 0) (Fin.tail q.2)) :=
    continuous_pi fun k ↦ by
      refine Fin.cases ?_ (fun m ↦ ?_) k
      · simp only [Fin.cons_zero]
        exact (Complex.continuous_ofReal.comp
          (Real.smoothTransition.continuous.comp continuous_fst)).mul
          ((continuous_apply 0).comp continuous_snd)
      · simp only [Fin.cons_succ, Fin.tail]
        exact (continuous_apply m.succ).comp continuous_snd
  exact ((eJ.continuousOn_invFun.continuousAt (eJ.open_target.mem_nhds (htgt _))).comp
    (hmid.continuousAt.comp
      (continuous_fst.continuousAt.prodMk
        ((eJ.continuousOn_toFun.continuousAt (eJ.open_source.mem_nhds hj)).comp
          (x := (t, x))
          (continuous_subtypeVal.comp continuous_snd).continuousAt)))).congr hev.symm

private lemma projH_chart_apply_eq {N : ℕ} {M : Type*} [TopologicalSpace M] {V₀ : Opens M}
    (eM eJ eM2 : OpenPartialHomeomorph M (Fin (N + 1) → ℂ))
    (hx hH : Nonempty V₀) (H_fun : ℝ × V₀ → V₀)
    (mid : ℝ × (Fin (N + 1) → ℂ) → Fin (N + 1) → ℂ) (q : ℝ × (Fin (N + 1) → ℂ))
    (heq : (H_fun (q.1, (eM.subtypeRestr hx).symm q.2)).val =
      eJ.symm (mid (q.1, eJ (eM.symm q.2)))) :
    ((eM2.subtypeRestr hH) ∘ H_fun ∘
        ((OpenPartialHomeomorph.refl ℝ).prod (eM.subtypeRestr hx)).symm) q =
      (eJ.symm.trans eM2) (mid (q.1, (eM.symm.trans eJ) q.2)) := by
  change eM2 (H_fun (q.1, (eM.subtypeRestr hx).symm q.2)).val =
    eM2 (eJ.symm (mid (q.1, eJ (eM.symm q.2))))
  rw [heq]

private def projPuncturedIota (N : ℕ) :
    letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    RealSmoothMap (Fin N → ℂ) (Fin (N + 1) → ℂ)
      (ComplexPoints (projSpaceToSpecC.{u} N)) (projPuncturedOpen.{u} N) := by
  letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
  letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  let ι_fun : ComplexPoints (projSpaceToSpecC.{u} N) → projPuncturedOpen.{u} N :=
    fun x ↦ ⟨projPuncturedIotaRaw.{u} N x, projPuncturedIotaRaw_mem N x⟩
  have hraw_cont : Continuous (projPuncturedIotaRaw.{u} N) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨j, hj⟩ := exists_chart_projComplexPoint x
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    let eN := projSpaceOpenChart.{u} N j
    refine continuousAt_projIota_local eN eJ (projPuncturedIotaRaw.{u} N) x hj (Set.mem_univ _) ?_
    filter_upwards [eN.open_source.mem_nhds hj] with z hz
    change projPuncturedIotaRaw.{u} N z = eJ.symm (Fin.cons 0 (eN z))
    conv_lhs => rw [← eN.left_inv hz]
    exact projPuncturedIotaRaw_chart.{u} N j (eN z)
  have hι_cont : Continuous ι_fun := hraw_cont.subtype_mk _
  exact RealSmoothMap.ofLocalChart ι_fun hι_cont fun x ↦ by
    obtain ⟨j, hj⟩ := exists_chart_projComplexPoint x
    let e₁ := projSpaceOpenChart.{u} N j
    let eM := chartAt (Fin (N + 1) → ℂ) (ι_fun x).val
    let e₂ := eM.subtypeRestr ⟨ι_fun x⟩
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    have heJ : eJ ∈ atlas (Fin (N + 1) → ℂ) (ComplexPoints (projSpaceToSpecC.{u} (N + 1))) :=
      ⟨j.succ, rfl⟩
    have hmem_tr : Fin.cons 0 (e₁ x) ∈ (eJ.symm.trans eM).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change eJ.symm (Fin.cons 0 (e₁ x)) ∈ eM.source
      have hx : x = e₁.symm (e₁ x) := (e₁.left_inv hj).symm
      rw [← projPuncturedIotaRaw_chart.{u} N j (e₁ x), ← hx]
      exact mem_chart_source _ (ι_fun x).val
    refine ⟨e₁, ⟨j, rfl⟩, e₂, chart_mem_atlas _ (ι_fun x), hj, mem_chart_source _ (ι_fun x), ?_⟩
    have htr_cd : ContDiffAt ℝ ∞ (eJ.symm.trans eM) (Fin.cons 0 (e₁ x)) :=
      (realChartTransition_contDiffOn heJ (chart_mem_atlas _ (ι_fun x).val)).contDiffAt
        ((eJ.symm.trans eM).open_source.mem_nhds hmem_tr)
    have hcons_cd : ContDiff ℝ ∞ (fun u : Fin N → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u) :=
      contDiff_pi.mpr fun k ↦ by
        refine Fin.cases ?_ (fun m ↦ ?_) k
        · simp only [Fin.cons_zero]; exact contDiff_const
        · simp only [Fin.cons_succ]; exact contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) m
    have hev : (e₂ ∘ ι_fun ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
        ((eJ.symm.trans eM) ∘ Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ)) :=
      eventuallyEq_of_chart_eq e₁ eJ eM ⟨ι_fun x⟩ ι_fun
        (Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ)) x (projPuncturedIotaRaw_chart.{u} N j)
    exact (htr_cd.comp (e₁ x) hcons_cd.contDiffAt).congr_of_eventuallyEq hev

private def projPuncturedPiRaw (N : ℕ) (x : projPuncturedOpen.{u} N) :
    ComplexPoints (projSpaceToSpecC.{u} N) :=
  let j := (projPuncturedOpen_charts N x).choose
  (projSpaceOpenChart.{u} N j).symm (Fin.tail (projSpaceOpenChart.{u} (N + 1) j.succ x.val))

private lemma projPuncturedPiRaw_chart (N : ℕ) (j : Fin (N + 1)) (w : Fin (N + 1) → ℂ)
    (hx : (projSpaceOpenChart.{u} (N + 1) j.succ).symm w ∈ projPuncturedOpen.{u} N) :
    projPuncturedPiRaw.{u} N ⟨(projSpaceOpenChart.{u} (N + 1) j.succ).symm w, hx⟩ =
      (projSpaceOpenChart.{u} N j).symm (Fin.tail w) := by
  let x : projPuncturedOpen.{u} N := ⟨(projSpaceOpenChart.{u} (N + 1) j.succ).symm w, hx⟩
  let i := (projPuncturedOpen_charts N x).choose
  have hi : x.val ∈ projChartSet.{u} (N + 1) i.succ := (projPuncturedOpen_charts N x).choose_spec
  let v : Fin (N + 2) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w
  have hv : v ≠ 0 := fun h0 ↦ by have := congrFun h0 j.succ; simp [v] at this
  have hx_cpn : x.val = cpnToProjComplexPoints.{u} (N + 1) (Projectivization.mk ℂ v hv) :=
    projSpaceOpenChart_symm_apply (N + 1) j.succ w
  have hvi : v i.succ ≠ 0 := (cpnToProj_mem_projChartSet_iff v hv i.succ).mp (hx_cpn ▸ hi)
  have hchart_i : projSpaceOpenChart.{u} (N + 1) i.succ x.val =
      fun k ↦ v (i.succ.succAbove k) / v i.succ := by
    rw [hx_cpn]; exact projSpaceOpenChart_apply_cpn v hv i.succ hvi
  change (projSpaceOpenChart.{u} N i).symm
      (Fin.tail (projSpaceOpenChart.{u} (N + 1) i.succ x.val)) =
    (projSpaceOpenChart.{u} N j).symm (Fin.tail w)
  rw [hchart_i, projSpaceOpenChart_symm_apply, projSpaceOpenChart_symm_apply]
  congr 1
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(v i.succ)⁻¹, ?_⟩
  rw [← projSpace_fin_insertNth_tail j w]
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [Fin.insertNth_apply_same]; change (v i.succ)⁻¹ * v i.succ = 1; exact inv_mul_cancel₀ hvi
  · intro r
    rw [Fin.insertNth_apply_succAbove]
    change (v i.succ)⁻¹ * v (i.succAbove r).succ = v (i.succ.succAbove r.succ) / v i.succ
    rw [projSpace_fin_succAbove_succ, div_eq_inv_mul]

private def projPuncturedPi (N : ℕ) :
    letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    RealSmoothMap (Fin (N + 1) → ℂ) (Fin N → ℂ)
      (projPuncturedOpen.{u} N) (ComplexPoints (projSpaceToSpecC.{u} N)) := by
  letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
  letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  have hπ_cont : Continuous (projPuncturedPiRaw.{u} N) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    let eN := projSpaceOpenChart.{u} N j
    have hopen : IsOpen (Subtype.val ⁻¹' eJ.source : Set (projPuncturedOpen.{u} N)) :=
      eJ.open_source.preimage continuous_subtypeVal
    have hev : projPuncturedPiRaw.{u} N =ᶠ[𝓝 x]
        (fun z : projPuncturedOpen.{u} N ↦ eN.symm (Fin.tail (eJ z.val))) := by
      filter_upwards [hopen.mem_nhds hj] with z hz
      have hsub : z = ⟨eJ.symm (eJ z.val), by rw [eJ.left_inv hz]; exact z.prop⟩ :=
        Subtype.ext (eJ.left_inv hz).symm
      conv_lhs => rw [hsub]
      exact projPuncturedPiRaw_chart N j (eJ z.val) _
    have htail_cont : Continuous (Fin.tail : (Fin (N + 1) → ℂ) → (Fin N → ℂ)) :=
      continuous_pi fun m ↦ continuous_apply m.succ
    exact ((eN.continuousOn_invFun.continuousAt (eN.open_target.mem_nhds (Set.mem_univ _))).comp
      (htail_cont.continuousAt.comp
        ((eJ.continuousOn_toFun.continuousAt (eJ.open_source.mem_nhds hj)).comp
          continuous_subtypeVal.continuousAt))).congr hev.symm
  exact RealSmoothMap.ofLocalChart (projPuncturedPiRaw.{u} N) hπ_cont fun x ↦ by
    obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
    let eM := chartAt (Fin (N + 1) → ℂ) x.val
    let e₁ := eM.subtypeRestr ⟨x⟩
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    let e₂ := projSpaceOpenChart.{u} N j
    have heJ : eJ ∈ atlas (Fin (N + 1) → ℂ) (ComplexPoints (projSpaceToSpecC.{u} (N + 1))) :=
      ⟨j.succ, rfl⟩
    have hmem_tr : eM x.val ∈ (eM.symm.trans eJ).source :=
      ⟨eM.map_source (mem_chart_source _ x.val), by
        change eM.symm (eM x.val) ∈ eJ.source
        rw [eM.left_inv (mem_chart_source _ x.val)]; exact hj⟩
    have hπ_eq : projPuncturedPiRaw.{u} N x = e₂.symm (Fin.tail (eJ x.val)) := by
      have hx_eq : x = ⟨eJ.symm (eJ x.val), by rw [eJ.left_inv hj]; exact x.prop⟩ :=
        Subtype.ext (eJ.left_inv hj).symm
      conv_lhs => rw [hx_eq]
      exact projPuncturedPiRaw_chart N j (eJ x.val) _
    refine ⟨e₁, chart_mem_atlas _ x, e₂, ⟨j, rfl⟩, mem_chart_source _ x, by
      rw [hπ_eq]; exact e₂.map_target (Set.mem_univ _), ?_⟩
    have htr_cd : ContDiffAt ℝ ∞ (eM.symm.trans eJ) (eM x.val) :=
      (realChartTransition_contDiffOn (chart_mem_atlas _ x.val) heJ).contDiffAt
        ((eM.symm.trans eJ).open_source.mem_nhds hmem_tr)
    have htail_cd : ContDiff ℝ ∞ (Fin.tail : (Fin (N + 1) → ℂ) → (Fin N → ℂ)) :=
      contDiff_pi.mpr fun m ↦ contDiff_apply ℝ _ m.succ
    have hopen : IsOpen (e₁.target ∩ (eM.symm.trans eJ).source) :=
      e₁.open_target.inter (eM.symm.trans eJ).open_source
    have hev : (e₂ ∘ projPuncturedPiRaw.{u} N ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
        (Fin.tail ∘ (eM.symm.trans eJ)) := by
      filter_upwards [hopen.mem_nhds ⟨e₁.map_source (mem_chart_source _ x), hmem_tr⟩] with u hu
      have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu.1
      have hmemJ : (e₁.symm u).val ∈ eJ.source := hval.symm ▸ hu.2.2
      have hsub : e₁.symm u = ⟨eJ.symm (eJ (e₁.symm u).val), by
          rw [eJ.left_inv hmemJ]; exact (e₁.symm u).prop⟩ :=
        Subtype.ext (eJ.left_inv hmemJ).symm
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
      rw [hsub, projPuncturedPiRaw_chart N j, e₂.right_inv (Set.mem_univ _), hval]
    exact (htail_cd.contDiffAt.comp (e₁ x) htr_cd).congr_of_eventuallyEq hev

private def projPuncturedHRaw (N : ℕ) (p : ℝ × projPuncturedOpen.{u} N) :
    ComplexPoints (projSpaceToSpecC.{u} (N + 1)) :=
  let j := (projPuncturedOpen_charts N p.2).choose
  let w := projSpaceOpenChart.{u} (N + 1) j.succ p.2.val
  (projSpaceOpenChart.{u} (N + 1) j.succ).symm
    (Fin.cons ((Real.smoothTransition p.1 : ℂ) * w 0) (Fin.tail w))

private lemma projPuncturedHRaw_chart (N : ℕ) (t : ℝ) (j : Fin (N + 1)) (w : Fin (N + 1) → ℂ)
    (hx : (projSpaceOpenChart.{u} (N + 1) j.succ).symm w ∈ projPuncturedOpen.{u} N) :
    projPuncturedHRaw.{u} N (t, ⟨(projSpaceOpenChart.{u} (N + 1) j.succ).symm w, hx⟩) =
      (projSpaceOpenChart.{u} (N + 1) j.succ).symm
        (Fin.cons ((Real.smoothTransition t : ℂ) * w 0) (Fin.tail w)) := by
  let x : projPuncturedOpen.{u} N := ⟨(projSpaceOpenChart.{u} (N + 1) j.succ).symm w, hx⟩
  let i := (projPuncturedOpen_charts N x).choose
  have hi : x.val ∈ projChartSet.{u} (N + 1) i.succ := (projPuncturedOpen_charts N x).choose_spec
  let v : Fin (N + 2) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) j.succ (1 : ℂ) w
  have hv : v ≠ 0 := fun h0 ↦ by have := congrFun h0 j.succ; simp [v] at this
  have hx_cpn : x.val = cpnToProjComplexPoints.{u} (N + 1) (Projectivization.mk ℂ v hv) :=
    projSpaceOpenChart_symm_apply (N + 1) j.succ w
  have hvi : v i.succ ≠ 0 := (cpnToProj_mem_projChartSet_iff v hv i.succ).mp (hx_cpn ▸ hi)
  have hchart_i : projSpaceOpenChart.{u} (N + 1) i.succ x.val =
      fun k ↦ v (i.succ.succAbove k) / v i.succ := by
    rw [hx_cpn]; exact projSpaceOpenChart_apply_cpn v hv i.succ hvi
  change (projSpaceOpenChart.{u} (N + 1) i.succ).symm
      (Fin.cons ((Real.smoothTransition t : ℂ) * projSpaceOpenChart.{u} (N + 1) i.succ x.val 0)
        (Fin.tail (projSpaceOpenChart.{u} (N + 1) i.succ x.val))) =
    (projSpaceOpenChart.{u} (N + 1) j.succ).symm
      (Fin.cons ((Real.smoothTransition t : ℂ) * w 0) (Fin.tail w))
  rw [hchart_i, projSpaceOpenChart_symm_apply, projSpaceOpenChart_symm_apply]
  congr 1
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(v i.succ)⁻¹, ?_⟩
  rw [← projSpace_fin_insertNth_scaleHead j (Real.smoothTransition t : ℂ) w]
  funext k
  have h0i := projSpace_fin_succAbove_zero i
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · change (v i.succ)⁻¹ * ((Real.smoothTransition t : ℂ) * v 0) =
      (Fin.insertNth (α := fun _ ↦ ℂ) i.succ (1 : ℂ) _) 0
    rw [← h0i, Fin.insertNth_apply_succAbove]
    simp only [Fin.cons_zero, h0i]
    ring
  · change (v i.succ)⁻¹ * v m.succ =
      (Fin.insertNth (α := fun _ ↦ ℂ) i.succ (1 : ℂ) _) m.succ
    refine Fin.succAboveCases i ?_ ?_ m
    · rw [Fin.insertNth_apply_same]; exact inv_mul_cancel₀ hvi
    · intro r
      rw [projSpace_fin_succAbove_succ, Fin.insertNth_apply_succAbove]
      change (v i.succ)⁻¹ * v (i.succ.succAbove r.succ) = v (i.succ.succAbove r.succ) / v i.succ
      rw [div_eq_inv_mul]

private lemma projPuncturedHRaw_mem (N : ℕ) (p : ℝ × projPuncturedOpen.{u} N) :
    projPuncturedHRaw.{u} N p ∈ projPuncturedOpen.{u} N := by
  rcases p with ⟨t, x⟩
  let j := (projPuncturedOpen_charts N x).choose
  have hmem : projPuncturedHRaw.{u} N (t, x) ∈ projChartSet.{u} (N + 1) j.succ :=
    (projSpaceOpenChart.{u} (N + 1) j.succ).map_target (Set.mem_univ _)
  intro hEq
  have hEq' : projPuncturedHRaw.{u} N (t, x) = (projSpaceOpenChart.{u} (N + 1) 0).symm 0 := hEq
  rw [hEq'] at hmem
  have h0 := (cpnToProj_mem_projChartSet_iff
    (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0) _ j.succ).mp hmem
  have hzero : (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0) j.succ = 0 := by
    change (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 2)) (1 : ℂ) 0)
      ((0 : Fin (N + 2)).succAbove j) = 0
    rw [Fin.insertNth_apply_succAbove]; rfl
  exact h0 hzero

private def projPuncturedHMap (N : ℕ) :
    letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
    letI := realProdChartedSpace ℝ (Fin (N + 1) → ℂ) ℝ (projPuncturedOpen.{u} N)
    letI := isManifold_real_prod ℝ (Fin (N + 1) → ℂ) ℝ (projPuncturedOpen.{u} N)
    RealSmoothMap (ℝ × (Fin (N + 1) → ℂ)) (Fin (N + 1) → ℂ)
      (ℝ × projPuncturedOpen.{u} N) (projPuncturedOpen.{u} N) := by
  letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
  letI := realProdChartedSpace ℝ (Fin (N + 1) → ℂ) ℝ (projPuncturedOpen.{u} N)
  letI := isManifold_real_prod ℝ (Fin (N + 1) → ℂ) ℝ (projPuncturedOpen.{u} N)
  let M1 := ComplexPoints (projSpaceToSpecC.{u} (N + 1))
  let V₀ := projPuncturedOpen.{u} N
  let H_fun : ℝ × V₀ → V₀ := fun p ↦ ⟨projPuncturedHRaw.{u} N p, projPuncturedHRaw_mem N p⟩
  have hraw_cont : Continuous (projPuncturedHRaw.{u} N) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ (Subtype.val ⁻¹' eJ.source : Set V₀)) :=
      isOpen_univ.prod (eJ.open_source.preimage continuous_subtypeVal)
    refine continuousAt_projH_local eJ (projPuncturedHRaw.{u} N) t x hj (fun _ ↦ Set.mem_univ _) ?_
    filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t, hj⟩] with p hp
    have hsub : p.2 = ⟨eJ.symm (eJ p.2.val), by rw [eJ.left_inv hp.2]; exact p.2.prop⟩ :=
      Subtype.ext (eJ.left_inv hp.2).symm
    conv_lhs => rw [show p = (p.1, p.2) from rfl, hsub]
    exact projPuncturedHRaw_chart.{u} N p.1 j (eJ p.2.val) _
  have hH_cont : Continuous H_fun := hraw_cont.subtype_mk _
  exact RealSmoothMap.ofLocalChart H_fun hH_cont fun ⟨t, x⟩ ↦ by
    obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
    let eM := chartAt (Fin (N + 1) → ℂ) x.val
    let e₁ := eM.subtypeRestr ⟨x⟩
    let eP := (OpenPartialHomeomorph.refl ℝ).prod e₁
    let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
    have heJ : eJ ∈ atlas (Fin (N + 1) → ℂ) M1 := ⟨j.succ, rfl⟩
    let eM2 := chartAt (Fin (N + 1) → ℂ) (H_fun (t, x)).val
    let e₂ := eM2.subtypeRestr ⟨H_fun (t, x)⟩
    refine ⟨eP, prodChart_refl_mem_atlas (chart_mem_atlas _ x), e₂,
      chart_mem_atlas _ (H_fun (t, x)), ⟨Set.mem_univ t, mem_chart_source _ x⟩,
      mem_chart_source _ (H_fun (t, x)), ?_⟩
    have hmem1 : eM x.val ∈ (eM.symm.trans eJ).source :=
      ⟨eM.map_source (mem_chart_source _ x.val), by
        change eM.symm (eM x.val) ∈ eJ.source
        rw [eM.left_inv (mem_chart_source _ x.val)]; exact hj⟩
    let w0 : Fin (N + 1) → ℂ :=
      Fin.cons ((Real.smoothTransition t : ℂ) * eJ x.val 0) (Fin.tail (eJ x.val))
    have hH_eq : (H_fun (t, x)).val = eJ.symm w0 := by
      have hsub : x = ⟨eJ.symm (eJ x.val), by rw [eJ.left_inv hj]; exact x.prop⟩ :=
        Subtype.ext (eJ.left_inv hj).symm
      change projPuncturedHRaw.{u} N (t, x) = _
      conv_lhs => rw [hsub]
      exact projPuncturedHRaw_chart.{u} N t j (eJ x.val) _
    have hmem2 : w0 ∈ (eJ.symm.trans eM2).source :=
      ⟨Set.mem_univ w0, by
        change eJ.symm w0 ∈ eM2.source; rw [← hH_eq]; exact mem_chart_source _ (H_fun (t, x)).val⟩
    let mid : ℝ × (Fin (N + 1) → ℂ) → Fin (N + 1) → ℂ := fun q ↦
      Fin.cons ((Real.smoothTransition q.1 : ℂ) * q.2 0) (Fin.tail q.2)
    have hmid_cd : ContDiff ℝ ∞ mid :=
      contDiff_pi.mpr fun k ↦ by
        refine Fin.cases ?_ (fun m ↦ ?_) k
        · have h0 : (fun q : ℝ × (Fin (N + 1) → ℂ) ↦ mid q 0) =
              fun q ↦ Real.smoothTransition q.1 • q.2 0 := by
            funext q; simp only [mid, Fin.cons_zero, Complex.real_smul]
          rw [h0]
          exact (Real.smoothTransition.contDiff.comp contDiff_fst).smul
            ((contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℂ) 0).comp contDiff_snd)
        · have hs : (fun q : ℝ × (Fin (N + 1) → ℂ) ↦ mid q m.succ) =
              fun q ↦ q.2 m.succ := by
            funext q; simp only [mid, Fin.cons_succ, Fin.tail]
          rw [hs]
          exact (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℂ) m.succ).comp contDiff_snd
    have htr1 : ContDiffAt ℝ ∞ (eM.symm.trans eJ) (eM x.val) :=
      (realChartTransition_contDiffOn (chart_mem_atlas _ x.val) heJ).contDiffAt
        ((eM.symm.trans eJ).open_source.mem_nhds hmem1)
    have htr2 : ContDiffAt ℝ ∞ (eJ.symm.trans eM2) w0 :=
      (realChartTransition_contDiffOn heJ (chart_mem_atlas _ _)).contDiffAt
        ((eJ.symm.trans eM2).open_source.mem_nhds hmem2)
    have hw0_eq : mid (t, (eM.symm.trans eJ) (eM x.val)) = w0 := by
      change Fin.cons ((Real.smoothTransition t : ℂ) * eJ (eM.symm (eM x.val)) 0)
          (Fin.tail (eJ (eM.symm (eM x.val)))) =
        Fin.cons ((Real.smoothTransition t : ℂ) * eJ x.val 0) (Fin.tail (eJ x.val))
      rw [eM.left_inv (mem_chart_source _ x.val)]
    have htr2' :
        ContDiffAt ℝ ∞ (eJ.symm.trans eM2) (mid (t, (eM.symm.trans eJ) (eM x.val))) :=
      hw0_eq.symm ▸ htr2
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ (e₁.target ∩ (eM.symm.trans eJ).source)) :=
      isOpen_univ.prod (e₁.open_target.inter (eM.symm.trans eJ).open_source)
    have hev : (e₂ ∘ H_fun ∘ eP.symm) =ᶠ[𝓝 (eP (t, x))]
        (fun q : ℝ × (Fin (N + 1) → ℂ) ↦
          (eJ.symm.trans eM2) (mid (q.1, (eM.symm.trans eJ) q.2))) := by
      filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t, e₁.map_source (mem_chart_source _ x),
        hmem1⟩] with q hq
      have hval : (e₁.symm q.2).val = eM.symm q.2 := eM.subtypeRestr_symm_apply ⟨x⟩ hq.2.1
      have hmemJ : (e₁.symm q.2).val ∈ eJ.source := hval.symm ▸ hq.2.2.2
      have hsub : e₁.symm q.2 = ⟨eJ.symm (eJ (e₁.symm q.2).val), by
          rw [eJ.left_inv hmemJ]; exact (e₁.symm q.2).prop⟩ :=
        Subtype.ext (eJ.left_inv hmemJ).symm
      exact projH_chart_apply_eq eM eJ eM2 ⟨x⟩ ⟨H_fun (t, x)⟩ H_fun mid q (by
        change projPuncturedHRaw.{u} N (q.1, e₁.symm q.2) = _
        rw [hsub, projPuncturedHRaw_chart.{u} N q.1 j, hval])
    have hcomp_cd : ContDiffAt ℝ ∞
        (fun q : ℝ × (Fin (N + 1) → ℂ) ↦
          (eJ.symm.trans eM2) (mid (q.1, (eM.symm.trans eJ) q.2))) (eP (t, x)) :=
      htr2'.comp (eP (t, x))
        (hmid_cd.contDiffAt.comp (eP (t, x))
          (contDiffAt_fst.prodMk (htr1.comp (eP (t, x)) contDiffAt_snd)))
    exact hcomp_cd.congr_of_eventuallyEq hev

/-- Smooth deformation retraction of `ℙ^{N+1}_ℂ(ℂ) \ {p₀}` onto the hyperplane `ℙ^N_ℂ(ℂ)`. -/
private def projPuncturedHomotopyEquiv (N : ℕ) :
    letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    RealSmoothHomotopyEquiv (Fin (N + 1) → ℂ) (Fin N → ℂ)
      (projPuncturedOpen.{u} N) (ComplexPoints (projSpaceToSpecC.{u} N)) := by
  letI := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
  letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  let M0 := ComplexPoints (projSpaceToSpecC.{u} N)
  let V₀ := projPuncturedOpen.{u} N
  exact
    { toFun := projPuncturedPi.{u} N
      invFun := projPuncturedIota.{u} N
      left_inv :=
        { homotopy := projPuncturedHMap.{u} N
          map_zero := fun x ↦ by
            obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
            let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
            have hsub : x = ⟨eJ.symm (eJ x.val), by rw [eJ.left_inv hj]; exact x.prop⟩ :=
              Subtype.ext (eJ.left_inv hj).symm
            apply Subtype.ext
            change projPuncturedHRaw.{u} N (0, x) =
              projPuncturedIotaRaw.{u} N (projPuncturedPiRaw.{u} N x)
            conv_lhs => rw [hsub]
            conv_rhs => rw [hsub]
            rw [projPuncturedHRaw_chart.{u} N 0 j, projPuncturedPiRaw_chart.{u} N j,
              projPuncturedIotaRaw_chart.{u} N j, Real.smoothTransition.zero,
              Complex.ofReal_zero, zero_mul]
          map_one := fun x ↦ by
            obtain ⟨j, hj⟩ := projPuncturedOpen_charts N x
            let eJ := projSpaceOpenChart.{u} (N + 1) j.succ
            have hsub : x = ⟨eJ.symm (eJ x.val), by rw [eJ.left_inv hj]; exact x.prop⟩ :=
              Subtype.ext (eJ.left_inv hj).symm
            apply Subtype.ext
            change projPuncturedHRaw.{u} N (1, x) = x.val
            conv_lhs => rw [hsub]
            rw [projPuncturedHRaw_chart.{u} N 1 j, Real.smoothTransition.one, Complex.ofReal_one,
              one_mul, Fin.cons_self_tail, eJ.left_inv hj] }
      right_inv :=
        { homotopy :=
            letI := realProdChartedSpace ℝ (Fin N → ℂ) ℝ M0
            letI := isManifold_real_prod ℝ (Fin N → ℂ) ℝ M0
            RealSmoothMap.ofLocalChart Prod.snd continuous_snd fun p ↦ by
              let e := chartAt (Fin N → ℂ) p.2
              refine ⟨(OpenPartialHomeomorph.refl ℝ).prod e,
                prodChart_refl_mem_atlas (chart_mem_atlas _ p.2), e, chart_mem_atlas _ p.2,
                ⟨Set.mem_univ p.1, mem_chart_source _ p.2⟩, mem_chart_source _ p.2, ?_⟩
              have hev : (e ∘ Prod.snd ∘ ((OpenPartialHomeomorph.refl ℝ).prod e).symm) =ᶠ[
                  𝓝 ((OpenPartialHomeomorph.refl ℝ).prod e p)] Prod.snd := by
                filter_upwards [((OpenPartialHomeomorph.refl ℝ).prod e).open_target.mem_nhds
                  (((OpenPartialHomeomorph.refl ℝ).prod e).map_source
                    ⟨Set.mem_univ p.1, mem_chart_source _ p.2⟩)] with q hq
                exact e.right_inv hq.2
              exact contDiffAt_snd.congr_of_eventuallyEq hev
          map_zero := fun x ↦ by
            obtain ⟨j, hj⟩ := exists_chart_projComplexPoint x
            let eN := projSpaceOpenChart.{u} N j
            have hx : x = eN.symm (eN x) := (eN.left_inv hj).symm
            change x = projPuncturedPiRaw.{u} N
              ⟨projPuncturedIotaRaw.{u} N x, projPuncturedIotaRaw_mem N x⟩
            conv_rhs => rw [hx]
            have hι_eq : (⟨projPuncturedIotaRaw.{u} N (eN.symm (eN x)),
                  projPuncturedIotaRaw_mem N _⟩ : V₀) =
                ⟨(projSpaceOpenChart.{u} (N + 1) j.succ).symm (Fin.cons 0 (eN x)), by
                  rw [← projPuncturedIotaRaw_chart.{u} N j]; exact projPuncturedIotaRaw_mem N _⟩ :=
              Subtype.ext (projPuncturedIotaRaw_chart.{u} N j (eN x))
            rw [hι_eq, projPuncturedPiRaw_chart.{u} N j, Fin.tail_cons, eN.left_inv hj]
          map_one := fun _ ↦ rfl } }

/-- Master inductive theorem for `ℙ^N_ℂ(ℂ)` across ALL dimensions `N : ℕ` and ALL degrees `k : ℕ`:
proves simultaneously de Rham comparison, singular comparison, degree-0 constant cocycle
bijectivity, and exact Betti cohomology (`ℂ` in even degrees `≤ 2N`, `0` elsewhere)! -/
private theorem projSpace_master_induction (N : ℕ) :
    letI := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    let M := ComplexPoints (projSpaceToSpecC.{u} N)
    (∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin N → ℂ) M k)) ∧
    (∀ k, Function.Bijective (realSingularToSmoothSingular (Fin N → ℂ) M k)) ∧
    Function.Bijective (constZeroSmoothCohom (Fin N → ℂ) M) ∧
    (∀ k, (Even k ∧ k ≤ 2 * N → Nonempty (RealSmoothSingularCohomology (Fin N → ℂ) M k ≃ₗ[ℂ] ℂ)) ∧
      (¬ (Even k ∧ k ≤ 2 * N) → Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M k))) := by
  induction N with
  | zero =>
    have := isManifold_real_infty 0 (ComplexPoints (projSpaceToSpecC.{u} 0))
    let : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) := projSpaceZeroUnique.{u}
    let e0 : RealSmoothHomotopyEquiv (Fin 0 → ℂ) (Fin 0 → ℝ)
        (ComplexPoints (projSpaceToSpecC.{u} 0)) PUnit.{u + 1} :=
      RealSmoothHomotopyEquiv.ofDiffeo
        (RealSmoothMap.const PUnit.unit)
        (RealSmoothMap.const default)
        (fun x ↦ Subsingleton.elim _ x)
        (fun _ ↦ rfl)
    refine ⟨fun k ↦ (e0.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k),
      fun k ↦ (e0.realSingularToSmoothSingular_bijective_iff k).mpr
        (realSingularToSmoothSingular_punit_bijective.{u} k),
      (constZeroSmoothCohom_bijective_iff e0).mpr constZeroSmoothCohom_punit_bijective.{u},
      fun k ↦ ?_⟩
    cases k with
    | zero =>
      exact ⟨fun _ ↦ ⟨(e0.smoothSingularEquiv 0).symm.trans
        realSmoothSingularCohomology_punit_zero.{u}⟩,
        fun h ↦ absurd ⟨⟨0, rfl⟩, le_rfl⟩ h⟩
    | succ m =>
      have := realSmoothSingularCohomology_punit_succ.{u} m
      exact ⟨fun h ↦ by omega, fun _ ↦ (e0.smoothSingularEquiv (m + 1)).symm.injective.subsingleton⟩
  | succ N ih =>
    have := isManifold_real_infty (N + 1) (ComplexPoints (projSpaceToSpecC.{u} (N + 1)))
    have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    obtain ⟨ih_dr, ih_sg, ih_0, ih_betti⟩ := ih
    let M := ComplexPoints (projSpaceToSpecC.{u} (N + 1))
    let M0 := ComplexPoints (projSpaceToSpecC.{u} N)
    let e₀ := projSpaceOpenChart.{u} (N + 1) 0
    have he₀ : e₀ ∈ atlas (Fin (N + 1) → ℂ) M := ⟨0, rfl⟩
    let U₀ : Opens M := ⟨projChartSet.{u} (N + 1) 0, isOpen_projChartSet (N + 1) 0⟩
    let p₀ : M := e₀.symm 0
    let V₀ : Opens M := ⟨{p₀}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hcov : U₀ ⊔ V₀ = ⊤ := by
      apply Opens.ext; ext x
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      by_cases h : x = p₀
      · subst h; exact Or.inl (e₀.map_target (Set.mem_univ 0))
      · exact Or.inr h
    -- 1. `U₀` is diffeomorphic to `⊤ : Opens (ULift.{u} (Fin (N + 1) → ℂ))` (star-shaped!)
    let Tℂ : Opens (ULift.{u} (Fin (N + 1) → ℂ)) := ⊤
    let fwdU : RealSmoothMap (Fin (N + 1) → ℂ) (Fin (N + 1) → ℂ) U₀ Tℂ :=
      RealSmoothMap.ofLocalChart
        (fun x ↦ ⟨ULift.up (e₀ x.val), trivial⟩)
        (Continuous.subtype_mk
          (continuous_uliftUp.comp
            (e₀.continuousOn_toFun.comp_continuous continuous_subtypeVal fun x ↦ x.prop))
          fun _ ↦ trivial)
        fun x ↦ by
          let eM := chartAt (Fin (N + 1) → ℂ) x.val
          let e₁ := chartAt (Fin (N + 1) → ℂ) x
          let e₂ := chartAt (Fin (N + 1) → ℂ) (⟨ULift.up (e₀ x.val), trivial⟩ : Tℂ)
          refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ _,
            mem_chart_source _ x, mem_chart_source _ _, ?_⟩
          have hmem : eM x.val ∈ (eM.symm.trans e₀).source :=
            ⟨eM.map_source (mem_chart_source _ x.val), by
              change eM.symm (eM x.val) ∈ e₀.source
              rw [eM.left_inv (mem_chart_source _ x.val)]; exact x.prop⟩
          have hev : (e₂ ∘ (fun z : U₀ ↦ (⟨ULift.up (e₀ z.val), trivial⟩ : Tℂ)) ∘ e₁.symm) =ᶠ[
              𝓝 (e₁ x)] (eM.symm.trans e₀) := by
            filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))] with
              u hu
            have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu
            change e₀ (e₁.symm u).val = e₀ (eM.symm u)
            rw [hval]
          exact ((realChartTransition_contDiffOn (chart_mem_atlas _ x.val) he₀).contDiffAt
            ((eM.symm.trans e₀).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
    let bwdU : RealSmoothMap (Fin (N + 1) → ℂ) (Fin (N + 1) → ℂ) Tℂ U₀ :=
      RealSmoothMap.ofLocalChart
        (fun y ↦ ⟨e₀.symm y.val.down, e₀.map_target (Set.mem_univ _)⟩)
        (Continuous.subtype_mk
          (e₀.continuousOn_invFun.comp_continuous (continuous_uliftDown.comp continuous_subtypeVal)
            fun _ ↦ Set.mem_univ _)
          fun _ ↦ e₀.map_target (Set.mem_univ _))
        fun y ↦ by
          let x : U₀ := ⟨e₀.symm y.val.down, e₀.map_target (Set.mem_univ _)⟩
          let e₁ := chartAt (Fin (N + 1) → ℂ) y
          let eM := chartAt (Fin (N + 1) → ℂ) x.val
          let e₂ := chartAt (Fin (N + 1) → ℂ) x
          refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ x,
            mem_chart_source _ y, mem_chart_source _ x, ?_⟩
          have hmem : y.val.down ∈ (e₀.symm.trans eM).source :=
            ⟨Set.mem_univ _, by
              change e₀.symm y.val.down ∈ eM.source; exact mem_chart_source _ x.val⟩
          have hev : (e₂ ∘ (fun z : Tℂ ↦ (⟨e₀.symm z.val.down, e₀.map_target (Set.mem_univ _)⟩ :
              U₀)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ y)] (e₀.symm.trans eM) := by
            filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with
              u hu
            have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
            change eM (e₀.symm (e₁.symm u).val.down) = eM (e₀.symm u)
            rw [hsym]
          exact ((realChartTransition_contDiffOn he₀ (chart_mem_atlas _ x.val)).contDiffAt
            ((e₀.symm.trans eM).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
    let eU_T : RealSmoothHomotopyEquiv (Fin (N + 1) → ℂ) (Fin (N + 1) → ℂ) U₀ Tℂ :=
      RealSmoothHomotopyEquiv.ofDiffeo fwdU bwdU
        (fun x ↦ Subtype.ext (e₀.left_inv x.prop))
        (fun y ↦ Subtype.ext (ULift.ext (e₀.right_inv (Set.mem_univ _))))
    let eT_pt := uliftStarShapedHomotopyEquiv.{u} Tℂ (0 : Fin (N + 1) → ℂ)
      ⟨trivial, fun _ _ _ _ ↦ trivial⟩
    have hU_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin (N + 1) → ℂ) U₀ k) :=
      fun k ↦ (eU_T.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
        ((eT_pt.cinfDeRhamToSmoothSingular_bijective_iff k).mpr
          (realCInfDeRhamToSmoothSingular_punit_bijective.{u} k))
    have hU_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin (N + 1) → ℂ) U₀ k) :=
      fun k ↦ (eU_T.realSingularToSmoothSingular_bijective_iff k).mpr
        ((eT_pt.realSingularToSmoothSingular_bijective_iff k).mpr
          (realSingularToSmoothSingular_punit_bijective.{u} k))
    have hU_0 : Function.Bijective (constZeroSmoothCohom (Fin (N + 1) → ℂ) U₀) :=
      (constZeroSmoothCohom_bijective_iff eU_T).mpr
        ((constZeroSmoothCohom_bijective_iff eT_pt).mpr constZeroSmoothCohom_punit_bijective.{u})
    have hU_succ : ∀ k, Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) U₀ (k + 1)) :=
      fun k ↦ by
        have := realSmoothSingularCohomology_punit_succ.{u} k
        have := (eT_pt.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
        exact (eU_T.smoothSingularEquiv (k + 1)).symm.injective.subsingleton
    -- 2. `V₀ ≃ M0` via `projPuncturedHomotopyEquiv N`
    let eV := projPuncturedHomotopyEquiv.{u} N
    have hV_dr : ∀ k, Function.Bijective (realCInfDeRhamToSmoothSingular (Fin (N + 1) → ℂ) V₀ k) :=
      fun k ↦ (eV.cinfDeRhamToSmoothSingular_bijective_iff k).mpr (ih_dr k)
    have hV_sg : ∀ k, Function.Bijective (realSingularToSmoothSingular (Fin (N + 1) → ℂ) V₀ k) :=
      fun k ↦ (eV.realSingularToSmoothSingular_bijective_iff k).mpr (ih_sg k)
    have hV_0 : Function.Bijective (constZeroSmoothCohom (Fin (N + 1) → ℂ) V₀) :=
      (constZeroSmoothCohom_bijective_iff eV).mpr ih_0
    -- 3. `U₀ ⊓ V₀` is diffeomorphic to `puncturedRn.{u} (2 * N + 2)`!
    let e2N : (Fin (2 * N + 2) → ℝ) ≃L[ℝ] (Fin (2 * (N + 1)) → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ
        (finCongr (by omega : 2 * (N + 1) = 2 * N + 2))).toContinuousLinearEquiv
    let rc : (Fin (2 * N + 2) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℂ) := e2N.trans (realCoordEquiv (N + 1))
    have hUV_ne : ∀ x : (U₀ ⊓ V₀ : Opens M), rc.symm (e₀ x.val) ≠ 0 := fun x h0 ↦ by
      have hz : e₀ x.val = 0 := by simpa using congrArg rc h0
      apply x.prop.2
      change x.val = e₀.symm 0
      rw [← hz, e₀.left_inv x.prop.1]
    let fwdI : RealSmoothMap (Fin (N + 1) → ℂ) (Fin (2 * N + 2) → ℝ)
        (U₀ ⊓ V₀ : Opens M) (puncturedRn.{u} (2 * N + 2)) :=
      RealSmoothMap.ofLocalChart
        (fun x ↦ ⟨ULift.up (rc.symm (e₀ x.val)), hUV_ne x⟩)
        (Continuous.subtype_mk
          (continuous_uliftUp.comp
            (rc.symm.continuous.comp
              (e₀.continuousOn_toFun.comp_continuous continuous_subtypeVal fun x ↦ x.prop.1)))
          hUV_ne)
        fun x ↦ by
          let eM := chartAt (Fin (N + 1) → ℂ) x.val
          let e₁ := chartAt (Fin (N + 1) → ℂ) x
          let e₂ := chartAt (Fin (2 * N + 2) → ℝ)
            (⟨ULift.up (rc.symm (e₀ x.val)), hUV_ne x⟩ : puncturedRn.{u} (2 * N + 2))
          refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ _,
            mem_chart_source _ x, mem_chart_source _ _, ?_⟩
          have hmem : eM x.val ∈ (eM.symm.trans e₀).source :=
            ⟨eM.map_source (mem_chart_source _ x.val), by
              change eM.symm (eM x.val) ∈ e₀.source
              rw [eM.left_inv (mem_chart_source _ x.val)]; exact x.prop.1⟩
          have hev : (e₂ ∘ (fun z : (U₀ ⊓ V₀ : Opens M) ↦
              (⟨ULift.up (rc.symm (e₀ z.val)), hUV_ne z⟩ : puncturedRn.{u} (2 * N + 2))) ∘
              e₁.symm) =ᶠ[𝓝 (e₁ x)] (rc.symm ∘ (eM.symm.trans e₀)) := by
            filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))] with
              u hu
            have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu
            change rc.symm (e₀ (e₁.symm u).val) = rc.symm (e₀ (eM.symm u))
            rw [hval]
          exact (rc.symm.contDiff.contDiffAt.comp (e₁ x)
            ((realChartTransition_contDiffOn (chart_mem_atlas _ x.val) he₀).contDiffAt
              ((eM.symm.trans e₀).open_source.mem_nhds hmem))).congr_of_eventuallyEq hev
    have hP_mem : ∀ y : puncturedRn.{u} (2 * N + 2),
        e₀.symm (rc y.val.down) ∈ (U₀ ⊓ V₀ : Opens M) := fun y ↦
      ⟨e₀.map_target (Set.mem_univ _), fun hEq ↦ by
        have h0 := congrArg e₀ hEq
        rw [e₀.right_inv (Set.mem_univ _), e₀.right_inv (Set.mem_univ _)] at h0
        exact y.prop (by simpa using congrArg rc.symm h0)⟩
    let bwdI : RealSmoothMap (Fin (2 * N + 2) → ℝ) (Fin (N + 1) → ℂ)
        (puncturedRn.{u} (2 * N + 2)) (U₀ ⊓ V₀ : Opens M) :=
      RealSmoothMap.ofLocalChart
        (fun y ↦ ⟨e₀.symm (rc y.val.down), hP_mem y⟩)
        (Continuous.subtype_mk
          (e₀.continuousOn_invFun.comp_continuous
            (rc.continuous.comp (continuous_uliftDown.comp continuous_subtypeVal))
            fun _ ↦ Set.mem_univ _)
          hP_mem)
        fun y ↦ by
          let x : (U₀ ⊓ V₀ : Opens M) := ⟨e₀.symm (rc y.val.down), hP_mem y⟩
          let e₁ := chartAt (Fin (2 * N + 2) → ℝ) y
          let eM := chartAt (Fin (N + 1) → ℂ) x.val
          let e₂ := chartAt (Fin (N + 1) → ℂ) x
          refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ x,
            mem_chart_source _ y, mem_chart_source _ x, ?_⟩
          have hmem : rc y.val.down ∈ (e₀.symm.trans eM).source :=
            ⟨Set.mem_univ _, by
              change e₀.symm (rc y.val.down) ∈ eM.source; exact mem_chart_source _ x.val⟩
          have hev : (e₂ ∘ (fun z : puncturedRn.{u} (2 * N + 2) ↦
              (⟨e₀.symm (rc z.val.down), hP_mem z⟩ : (U₀ ⊓ V₀ : Opens M))) ∘ e₁.symm) =ᶠ[
              𝓝 (e₁ y)] ((e₀.symm.trans eM) ∘ rc) := by
            filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))] with
              u hu
            have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
            change eM (e₀.symm (rc (e₁.symm u).val.down)) = eM (e₀.symm (rc u))
            rw [hsym]
          exact (((realChartTransition_contDiffOn he₀ (chart_mem_atlas _ x.val)).contDiffAt
            ((e₀.symm.trans eM).open_source.mem_nhds hmem)).comp (e₁ y)
              rc.contDiff.contDiffAt).congr_of_eventuallyEq hev
    let eI : RealSmoothHomotopyEquiv (Fin (N + 1) → ℂ) (Fin (2 * N + 2) → ℝ)
        (U₀ ⊓ V₀ : Opens M) (puncturedRn.{u} (2 * N + 2)) :=
      RealSmoothHomotopyEquiv.ofDiffeo fwdI bwdI
        (fun x ↦ Subtype.ext (by
          change e₀.symm (rc (rc.symm (e₀ x.val))) = x.val
          rw [rc.apply_symm_apply, e₀.left_inv x.prop.1]))
        (fun y ↦ Subtype.ext (ULift.ext (by
          change rc.symm (e₀ (e₀.symm (rc y.val.down))) = y.val.down
          rw [e₀.right_inv (Set.mem_univ _), rc.symm_apply_apply])))
    obtain ⟨hP_dr, hP_sg, hP_0, ⟨hP_top⟩, hP_sub⟩ := puncturedRn_succ_succ_props.{u} (2 * N)
    have hI_dr : ∀ k, Function.Bijective
        (realCInfDeRhamToSmoothSingular (Fin (N + 1) → ℂ) (U₀ ⊓ V₀ : Opens M) k) := fun k ↦
      (eI.cinfDeRhamToSmoothSingular_bijective_iff k).mpr (hP_dr k)
    have hI_sg : ∀ k, Function.Bijective
        (realSingularToSmoothSingular (Fin (N + 1) → ℂ) (U₀ ⊓ V₀ : Opens M) k) := fun k ↦
      (eI.realSingularToSmoothSingular_bijective_iff k).mpr (hP_sg k)
    have hI_0 : Function.Bijective (constZeroSmoothCohom (Fin (N + 1) → ℂ) (U₀ ⊓ V₀ : Opens M)) :=
      (constZeroSmoothCohom_bijective_iff eI).mpr hP_0
    have : Nonempty (U₀ ⊓ V₀ : Opens M) :=
      ⟨⟨e₀.symm (rc (Pi.single 0 1)), hP_mem ⟨ULift.up (Pi.single 0 1), fun h ↦ by
        have := congrFun h 0; simp at this⟩⟩⟩
    have hδ0 : mvSmoothDelta (Fin (N + 1) → ℂ) hcov 0 = 0 :=
      mvSmoothDelta_zero_eq_zero_of_constZero hcov hI_0
    have hM_0 : Function.Bijective (constZeroSmoothCohom (Fin (N + 1) → ℂ) M) :=
      mvSmooth_constZero_bijective_of_nonempty_inter hcov hU_0 hV_0
    refine ⟨fun k ↦ mayerVietoris_fiveLemma_cinfDeRham (E := Fin (N + 1) → ℂ) hcov hU_dr hV_dr
        hI_dr k,
      fun k ↦ mayerVietoris_fiveLemma_singular (E := Fin (N + 1) → ℂ) hcov hU_sg hV_sg hI_sg k,
      hM_0, fun k ↦ ?_⟩
    cases k with
    | zero =>
      exact ⟨fun _ ↦ ⟨(LinearEquiv.ofBijective _ hM_0).symm⟩,
        fun h ↦ absurd ⟨⟨0, rfl⟩, Nat.zero_le _⟩ h⟩
    | succ k' =>
      cases k' with
      | zero =>
        have := hU_succ 0
        have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 1) :=
          (ih_betti 1).2 (fun h ↦ by rcases h.1 with ⟨t, ht⟩; omega)
        have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ 1) :=
          (eV.smoothSingularEquiv 1).symm.injective.subsingleton
        exact ⟨fun h ↦ by rcases h.1 with ⟨t, ht⟩; omega,
          fun _ ↦ subsingleton_of_exact_zero_left (mvSmooth_exact_δi hcov 0) hδ0⟩
      | succ m =>
        -- Degree `m + 2`: analyze cases `m + 2 ≤ 2 * N`, `m + 2 = 2 * N + 1`,
        -- `m + 2 = 2 * N + 2`, `m + 2 > 2 * N + 2`!
        by_cases hle : m + 2 ≤ 2 * N
        · have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ)
              (U₀ ⊓ V₀ : Opens M) (m + 1)) := by
            have := hP_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
            exact (eI.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
          have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ)
              (U₀ ⊓ V₀ : Opens M) (m + 2)) := by
            have := hP_sub (m + 2) (Nat.succ_ne_zero _) (by omega)
            exact (eI.smoothSingularEquiv (m + 2)).symm.injective.subsingleton
          have := hU_succ (m + 1)
          let eMV := linearEquiv_of_exact_subsingleton_sides
            (mvSmooth_exact_δi (E := Fin (N + 1) → ℂ) hcov (m + 1))
            (mvSmooth_exact_ip (E := Fin (N + 1) → ℂ) hcov (m + 2))
          let eProd : (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) U₀ (m + 2) ×
              RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2)) ≃ₗ[ℂ]
              RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2) :=
            LinearEquiv.ofBijective
              (LinearMap.snd ℂ (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) U₀ (m + 2))
                (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2)))
              ⟨fun p q hEq ↦ Prod.ext (Subsingleton.elim _ _) hEq, fun y ↦ ⟨(0, y), rfl⟩⟩
          let eTot : RealSmoothSingularCohomology (Fin (N + 1) → ℂ) M (m + 2) ≃ₗ[ℂ]
              RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 2) :=
            eMV.trans (eProd.trans (eV.smoothSingularEquiv (m + 2)).symm)
          constructor
          · intro hEv
            obtain ⟨eC⟩ := (ih_betti (m + 2)).1 ⟨hEv.1, hle⟩
            exact ⟨eTot.trans eC⟩
          · intro hNot
            have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 2)) :=
              (ih_betti (m + 2)).2 fun h ↦ hNot ⟨h.1, by omega⟩
            exact eTot.injective.subsingleton
        · by_cases hodd : m + 2 = 2 * N + 1
          · have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ)
                (U₀ ⊓ V₀ : Opens M) (m + 1)) := by
              have := hP_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
              exact (eI.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
            have := hU_succ (m + 1)
            have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 2)) :=
              (ih_betti (m + 2)).2 fun h ↦ by omega
            have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2)) :=
              (eV.smoothSingularEquiv (m + 2)).symm.injective.subsingleton
            exact ⟨fun h ↦ by rcases h.1 with ⟨t, ht⟩; omega,
              fun _ ↦ subsingleton_of_exact (mvSmooth_exact_δi (E := Fin (N + 1) → ℂ) hcov (m + 1))⟩
          · by_cases htop : m + 2 = 2 * N + 2
            · have := hU_succ m
              have := hU_succ (m + 1)
              have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 1)) :=
                (ih_betti (m + 1)).2 fun h ↦ by omega
              have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 1)) :=
                (eV.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
              have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 2)) :=
                (ih_betti (m + 2)).2 fun h ↦ by omega
              have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2)) :=
                (eV.smoothSingularEquiv (m + 2)).symm.injective.subsingleton
              let eδ := linearEquiv_of_exact_subsingleton_sides
                (mvSmooth_exact_pδ (E := Fin (N + 1) → ℂ) hcov (m + 1))
                (mvSmooth_exact_δi (E := Fin (N + 1) → ℂ) hcov (m + 1))
              have hm1 : m + 1 = 2 * N + 1 := by omega
              have hI_top : Nonempty (RealSmoothSingularCohomology (Fin (N + 1) → ℂ)
                  (U₀ ⊓ V₀ : Opens M) (m + 1) ≃ₗ[ℂ] ℂ) := by
                have hP_top' : Nonempty (RealSmoothSingularCohomology (Fin (2 * N + 2) → ℝ)
                    (puncturedRn.{u} (2 * N + 2)) (m + 1) ≃ₗ[ℂ] ℂ) := by
                  rw [hm1]; exact ⟨hP_top⟩
                obtain ⟨eC⟩ := hP_top'
                exact ⟨(eI.smoothSingularEquiv (m + 1)).symm.trans eC⟩
              obtain ⟨eC⟩ := hI_top
              exact ⟨fun _ ↦ ⟨eδ.symm.trans eC⟩,
                fun h ↦ absurd ⟨⟨N + 1, by omega⟩, by omega⟩ h⟩
            · have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ)
                  (U₀ ⊓ V₀ : Opens M) (m + 1)) := by
                have := hP_sub (m + 1) (Nat.succ_ne_zero m) (by omega)
                exact (eI.smoothSingularEquiv (m + 1)).symm.injective.subsingleton
              have := hU_succ (m + 1)
              have : Subsingleton (RealSmoothSingularCohomology (Fin N → ℂ) M0 (m + 2)) :=
                (ih_betti (m + 2)).2 fun h ↦ by omega
              have : Subsingleton (RealSmoothSingularCohomology (Fin (N + 1) → ℂ) V₀ (m + 2)) :=
                (eV.smoothSingularEquiv (m + 2)).symm.injective.subsingleton
              exact ⟨fun h ↦ by omega,
                fun _ ↦ subsingleton_of_exact
                  (mvSmooth_exact_δi (E := Fin (N + 1) → ℂ) hcov (m + 1))⟩

/-- **UNCONDITIONAL `C^∞` DE RHAM ISOMORPHISM ON `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**. -/
theorem projSpace_cinfDeRhamToSmoothSingular_bijective (N k : ℕ) :
    Function.Bijective
      (cinfDeRhamToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) k) := by
  have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  exact (projSpace_master_induction.{u} N).1 k |>.comp (cinfDeRhamEquivReal N _ k).bijective

/-- **UNCONDITIONAL RATIONAL-TO-SMOOTH SINGULAR COMPARISON ON `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**. -/
theorem projSpace_singularToSmoothSingular_bijective (N k : ℕ) :
    Function.Bijective
      (singularToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) k) := by
  have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  rw [← realSingularToSmoothSingular_eq_complex N _ k]
  exact (projSpace_master_induction.{u} N).2.1 k

/-- **EXACT BETTI NUMBERS OF `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**:
`dim_ℂ H^k_{sm}(ℙ^N_ℂ(ℂ), ℂ) = 1` for even `k ≤ 2N` and `0` otherwise! -/
theorem projSpace_smoothSingularCohomology_finrank (N k : ℕ) :
    Module.finrank ℂ (SmoothSingularCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) k) =
      if Even k ∧ k ≤ 2 * N then 1 else 0 := by
  have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  have hbetti := (projSpace_master_induction.{u} N).2.2.2 k
  split_ifs with h
  · obtain ⟨e⟩ := hbetti.1 h
    exact e.finrank_eq.trans (Module.finrank_self ℂ)
  · have : Subsingleton (SmoothSingularCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) k) :=
      hbetti.2 h
    exact Module.finrank_zero_of_subsingleton

/-- **UNCONDITIONAL HARMONIC–SINGULAR COMPARISON ISOMORPHISM ON `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**:
ZERO elliptic PDEs, ZERO `sorry`, ZERO custom axioms — proved unconditionally from
`harmonicToCInfDeRham_injective`, `projSpace_cinfDeRhamToSmoothSingular_bijective`,
`fubiniStudyPower_harmonic`, and `kahlerPower_deRhamClass_ne_zero`! -/
theorem projSpace_harmonicSingularComparisonIso (N k : ℕ) :
    HarmonicSingularComparisonIso (fubiniStudyKahlerMetric.{u} N) k where
  harmonic_bijective := by
    have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
    have hinj : Function.Injective (harmonicToSmoothSingular (fubiniStudyKahlerMetric.{u} N) k) :=
      harmonicToSmoothSingular_injective_of_cinfDeRham_injective (fubiniStudyKahlerMetric.{u} N)
        (projSpace_cinfDeRhamToSmoothSingular_bijective.{u} N k).1
    refine ⟨hinj, fun y ↦ ?_⟩
    have hbetti := (projSpace_master_induction.{u} N).2.2.2 k
    by_cases h : Even k ∧ k ≤ 2 * N
    · obtain ⟨m, hm_eq⟩ := h.1
      have hk_eq : k = 2 * m := by omega
      subst hk_eq
      have hm : m ≤ N := by omega
      obtain ⟨e⟩ := hbetti.1 h
      let α : HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} N) (2 * m) :=
        ⟨fubiniStudyPower.{u} N m, fubiniStudyPower_harmonic.{u} hm⟩
      have hα_ne : α ≠ 0 := by
        intro h0
        have hcls := kahlerPower_deRhamClass_ne_zero hm (fubiniStudyKahlerMetric.{u} N)
        apply hcls
        have hval : fubiniStudyPower.{u} N m = 0 := congrArg Subtype.val h0
        change deRhamClass (fubiniStudyPower.{u} N m) _ = 0
        simp_rw [hval]; rfl
      let v : RealSmoothSingularCohomology (Fin N → ℂ)
          (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * m) :=
        harmonicToSmoothSingular (fubiniStudyKahlerMetric.{u} N) (2 * m) α
      have hv_ne : v ≠ 0 :=
        fun h0 ↦ hα_ne (hinj (h0.trans (map_zero _).symm))
      have hev_ne : e v ≠ 0 :=
        fun h0 ↦ hv_ne (e.injective (h0.trans (map_zero e).symm))
      let c : ℂ := e y * (e v)⁻¹
      refine ⟨c • α, e.injective ?_⟩
      rw [map_smul]
      change e (c • v) = e y
      rw [map_smul, smul_eq_mul]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hev_ne, mul_one]
    · have : Subsingleton (SmoothSingularCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) k) :=
        hbetti.2 h
      exact ⟨0, Subsingleton.elim _ y⟩
  singular_bijective := projSpace_singularToSmoothSingular_bijective.{u} N k

private lemma module_finite_of_complexification_finite {V : Type u} [AddCommGroup V] [Module ℚ V]
    (hfin : Module.Finite ℂ (Complexification V)) : Module.Finite ℚ V := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℂ) (M := Complexification V)
  -- Each element of `Complexification V` lies in `ℂ ⊗_ℚ (span ℚ T)` for some finite `T ⊆ V`.
  have hex_fin : ∀ x : Complexification V, ∃ T : Finset V,
      ∀ (f : V →ₗ[ℚ] ℚ), (∀ v ∈ T, f v = 0) →
        TensorProduct.AlgebraTensorModule.lift
          { toFun := fun c : ℂ ↦
              { toFun := fun v : V ↦ c * (f v : ℂ)
                map_add' := fun a b ↦ by rw [map_add, Rat.cast_add, mul_add]
                map_smul' := fun q a ↦ by
                  rw [map_smul, RingHom.id_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
                  ring }
            map_add' := fun c₁ c₂ ↦ LinearMap.ext fun v ↦ add_mul c₁ c₂ _
            map_smul' := fun a c ↦ LinearMap.ext fun v ↦ by
              change (a * c) * (f v : ℂ) = a * (c * (f v : ℂ)); ring } x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      refine ⟨{v}, fun f hf ↦ ?_⟩
      simp [hf v (Finset.mem_singleton_self v)]
    | add a b ha hb =>
      obtain ⟨Ta, hTa⟩ := ha
      obtain ⟨Tb, hTb⟩ := hb
      refine ⟨Ta ∪ Tb, fun f hf ↦ ?_⟩
      rw [map_add, hTa f fun v hv ↦ hf v (Finset.mem_union_left Tb hv),
        hTb f fun v hv ↦ hf v (Finset.mem_union_right Ta hv), add_zero]
  let T : Finset V := S.biUnion fun s ↦ (hex_fin s).choose
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  by_contra hv
  let W : Submodule ℚ V := Submodule.span ℚ (T : Set V)
  let q : V ⧸ W := Submodule.Quotient.mk v
  have hq_ne : q ≠ 0 := fun h0 ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace ℚ (V ⧸ W)
  have hcoord : ∃ i, b.repr q i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hq_ne
    exact b.repr.injective (Finsupp.ext fun i ↦ by rw [hall i, map_zero, Finsupp.zero_apply])
  obtain ⟨i, hi⟩ := hcoord
  let f : V →ₗ[ℚ] ℚ := (b.coord i).comp (Submodule.mkQ W)
  have hfT : ∀ t ∈ T, f t = 0 := fun t ht ↦ by
    change b.coord i (Submodule.Quotient.mk t) = 0
    have hmem : t ∈ W := Submodule.subset_span ht
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
  let F : Complexification V →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : ℂ ↦
          { toFun := fun u : V ↦ c * (f u : ℂ)
            map_add' := fun a b ↦ by rw [map_add, Rat.cast_add, mul_add]
            map_smul' := fun r a ↦ by
              rw [map_smul, RingHom.id_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
              ring }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun u ↦ add_mul c₁ c₂ _
        map_smul' := fun a c ↦ LinearMap.ext fun u ↦ by
          change (a * c) * (f u : ℂ) = a * (c * (f u : ℂ)); ring }
  have hFS : ∀ s ∈ S, F s = 0 := fun s hs ↦
    (hex_fin s).choose_spec f fun t ht ↦ hfT t (Finset.mem_biUnion.mpr ⟨s, hs, ht⟩)
  have hF0 : F ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := by
    have hmem : ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ Submodule.span ℂ (S : Set (Complexification V)) := by
      rw [hS]; trivial
    exact Submodule.span_induction hFS (map_zero F)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem
  have hf0 : (f v : ℂ) = 0 := by simpa [F] using hF0
  exact hi (Rat.cast_eq_zero.mp hf0)

/-- **Finite-Dimensionality of `H^k_{sing}(ℙ^N_ℂ(ℂ), ℚ)` (`∀ N, k : ℕ`)**. -/
theorem projSpace_rationalSingularCohomology_finite (N k : ℕ) :
    Module.Finite ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) k) := by
  have := isManifold_real_infty N (ComplexPoints (projSpaceToSpecC.{u} N))
  let eS := LinearEquiv.ofBijective
    (singularToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) k)
    (projSpace_singularToSmoothSingular_bijective.{u} N k)
  have hbetti := (projSpace_master_induction.{u} N).2.2.2 k
  have hfin_sm :
      Module.Finite ℂ (SmoothSingularCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) k) := by
    by_cases h : Even k ∧ k ≤ 2 * N
    · obtain ⟨e⟩ := hbetti.1 h
      exact Module.Finite.equiv e.symm
    · have : Subsingleton (SmoothSingularCohomology N
          (ComplexPoints (projSpaceToSpecC.{u} N)) k) := hbetti.2 h
      infer_instance
  exact module_finite_of_complexification_finite (Module.Finite.equiv eS.symm)

/-- **UNCONDITIONAL CANONICAL PURE `ℚ`-HODGE STRUCTURE ON `ℙ^N_ℂ(ℂ)` (`∀ N, k : ℕ`)**:
instantiates `HodgeConjecture.PureHodgeStructure k` on `H^k_{sing}(ℙ^N_ℂ(ℂ), ℚ)` using the
unconditional harmonic–singular comparison isomorphism! -/
def projSpace_canonicalPureHodgeStructure (N k : ℕ) : PureHodgeStructure (k : ℤ) :=
  letI := projSpace_rationalSingularCohomology_finite.{u} N k
  canonicalPureHodgeStructureOfHarmonics (fubiniStudyKahlerMetric.{u} N) k
    (projSpace_harmonicSingularComparisonIso.{u} N k)

/-- **UNCONDITIONAL CANONICAL ORIENTATION TRACE ON `ℙ^N_ℂ(ℂ)` (`∀ N : ℕ`)**:
`ℂ ⊗_ℚ H^{2N}_{sing}(ℙ^N_ℂ(ℂ), ℚ) →ₗ[ℂ] ℂ`, defined via `deRhamTraceTop` composed with the
canonical harmonic–singular comparison isomorphism! -/
def projSpace_canonicalTraceTopC (N : ℕ) :
    Complexification (RationalSingularCohomology
      (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (2 * N)) →ₗ[ℂ] ℂ :=
  (deRhamTraceTop N (ComplexPoints (projSpaceToSpecC.{u} N))).comp
    (complexSingularToDeRhamOfHarmonics (fubiniStudyKahlerMetric.{u} N) (2 * N)
      (projSpace_harmonicSingularComparisonIso.{u} N (2 * N)))

/-- **NON-VANISHING OF THE CANONICAL ORIENTATION TRACE ON `ℙ^N_ℂ(ℂ)` (`∀ N : ℕ`)**! -/
theorem projSpace_canonicalTraceTopC_ne_zero (N : ℕ) :
    projSpace_canonicalTraceTopC.{u} N ≠ 0 := by
  intro h0
  let vol : HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} N) (2 * N) :=
    ⟨fubiniStudyVolumeForm.{u} N, fubiniStudyVolumeForm_harmonic.{u} N⟩
  let x := harmonicToComplexSingularEquiv (fubiniStudyKahlerMetric.{u} N) (2 * N)
    (projSpace_harmonicSingularComparisonIso.{u} N (2 * N)) vol
  have hval := LinearMap.congr_fun h0 x
  simp only [projSpace_canonicalTraceTopC, LinearMap.comp_apply, LinearMap.zero_apply,
    complexSingularToDeRhamOfHarmonics, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, x] at hval
  have htr : deRhamTraceTop N (ComplexPoints (projSpaceToSpecC.{u} N))
      (harmonicToDeRham (fubiniStudyKahlerMetric.{u} N) (2 * N) vol) =
      smoothManifoldIntegral N (ComplexPoints (projSpaceToSpecC.{u} N))
        (fubiniStudyVolumeForm.{u} N) :=
    deRhamTraceTop_deRhamClass (fubiniStudyVolumeForm.{u} N) _
  rw [htr] at hval
  have hpos := fubiniStudyVolumeForm_integral_pos.{u} N
  rw [hval, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end HodgeConjecture.Cohomology
