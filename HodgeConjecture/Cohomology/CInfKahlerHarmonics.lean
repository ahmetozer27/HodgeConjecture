/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FiniteCohomologyAndPoincare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Phase 22, Module 22A: `C^∞` Kähler Identities, Harmonic Hodge Decomposition,
# Local Elliptic Weitzenböck Symbol & Canonical Pure `ℚ`-Hodge Structure Bridge

This module lifts the complete Kähler differential-geometric toolkit from real-analytic `C^ω`
forms (`SmoothDifferentialForm`) to smooth `C^∞` differential forms (`CInfDifferentialForm`)
and provides the exact local Euclidean elliptic PDE interface for Modules 22B and 22C:

1. **`C^∞` Bidegree Splitting, `∂, ∂̄`, `⋆`, `L²`, and Formal Adjoints `d*, ∂*, ∂̄*`**:
   - Conjugation (`cinfConjForm`), `(p, q)`-bidegree projections `cinfBidegreeProj` and internal
     direct sum `isInternal_cinfBidegreeForms`, Dolbeault differentials `cinfDel`, `cinfDbar`
     (`d = ∂ + ∂̄`, `∂² = 0`, `∂̄² = 0`, `∂ ∂̄ + ∂̄ ∂ = 0`).
   - Global `C^∞` Hodge star `cinfHodgeStar`, Hermitian `L²` inner product `cinfFormL2Inner`
     with strict positive-definiteness `cinfFormL2Inner_self_pos`, and formal adjoints
     `cinfDStar`, `cinfDelStar`, `cinfDbarStar` satisfying exact Stokes integration-by-parts
     (`cinfFormL2Inner_extDeriv_left`, `cinfFormL2Inner_del_left`, `cinfFormL2Inner_dbar_left`).
2. **`C^∞` Kähler Identities, `Δ_d = 2 Δ_{∂̄}`, and `C^∞` Harmonic Hodge Decomposition**:
   - Lefschetz operators `cinfLefschetz`, `cinfDualLefschetz`, global `C^∞` Kähler identities
     (`[Λ, ∂̄] = -i ∂*`, `[Λ, ∂] = i ∂̄*`), `Δ_∂ = Δ_{∂̄}`, `Δ_d = 2 Δ_{∂̄} = 2 Δ_∂`.
   - `CInfHarmonicForms`, internal bidegree decomposition `isInternal_cinfHarmonicBidegree`,
     conjugation symmetry `cinfConjForm_mem_cinfHarmonicBidegree`, and injectivity into
     `CInfDeRhamCohomology` (`cinfHarmonicToCInfDeRham_injective`).
3. **Local Euclidean Coordinate Representation & Scalar-Principal-Symbol Weitzenböck Formula**:
   - `eucRealCoordEquiv`, `AltFiber`, `altCoordEquiv`, `eucPartialDeriv`, `eucSecondPartialDeriv`,
     and `cinfFormInEucChart`.
   - **`cinfLaplacianDeRham_inChart_elliptic`**: exact scalar-principal-symbol Weitzenböck PDE
     formula with smooth strictly positive-definite symmetric inverse Gram matrix `Ginv`,
     proved via the pointwise Clifford anticommutator without coordinate Christoffel symbols.
   - Chart-local `L²` metric weight operator `cinfChartMetricOp` and exact Euclidean integral
     identity `cinfFormL2Inner_eq_eucIntegral_of_support_subset`.
4. **`C^∞` Harmonic Surjectivity → Canonical Pure `ℚ`-Hodge Structure Bridge**:
   - `canonicalHodgePieceOfCInfHarmonics`, `canonicalHodgePieceOfCInfHarmonics_isInternal`,
     `canonicalHodgePieceOfCInfHarmonics_symmetry`, `canonicalPureHodgeStructureOfCInfHarmonics`,
     and `cinfHarmonicBidegree_mem_canonicalHodgePiece`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum InnerProductSpace
open MeasureTheory Set Filter Function HodgeConjecture.Cycles

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: C^∞ Conjugation, (p, q)-Bidegree Decomposition, ∂/∂̄, ⋆, L², and Formal Adjoints ===

section CInfBasic

variable {n k : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]

@[simp]
lemma cinfConjForm_inChart (α : CInfDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (cinfConjForm n M k α).inChart e he w = conjAltForm (α.inChart e he w) :=
  rfl

@[simp]
lemma CInfDifferentialForm.inChart_castDeg {a b : ℕ} (h : a = b)
    (α : CInfDifferentialForm n M a)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (CInfDifferentialForm.castDeg h α).inChart e he w = altDomCast h (α.inChart e he w) :=
  rfl

lemma cinfCastDeg_rfl (α : CInfDifferentialForm n M k) :
    CInfDifferentialForm.castDeg rfl α = α := by
  ext e he w v
  rw [CInfDifferentialForm.inChart_castDeg, altDomCast_rfl]

lemma cinfCastDeg_castDeg {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (α : CInfDifferentialForm n M a) :
    CInfDifferentialForm.castDeg h2 (CInfDifferentialForm.castDeg h1 α) =
      CInfDifferentialForm.castDeg (h1.trans h2) α := by
  ext e he w v
  rfl

lemma cinfConjForm_involutive (α : CInfDifferentialForm n M k) :
    cinfConjForm n M k (cinfConjForm n M k α) = α := by
  ext e he w v
  simp

lemma cinfConjForm_smul_complex (c : ℂ) (α : CInfDifferentialForm n M k) :
    cinfConjForm n M k (c • α) = star c • cinfConjForm n M k α := by
  ext e he w v
  exact congrArg (fun f ↦ f v) (conjAltForm_smul_complex c (α.inChart e he w))

lemma cinfConjForm_castDeg {a b : ℕ} (h : a = b) (α : CInfDifferentialForm n M a) :
    cinfConjForm n M b (CInfDifferentialForm.castDeg h α) =
      CInfDifferentialForm.castDeg h (cinfConjForm n M a α) := by
  ext e he w v
  rfl

/-- Every `C^∞` `k`-form on a complex `n`-manifold vanishes identically when `2 * n < k`. -/
lemma cinfDifferentialForm_eq_zero_of_gt (hk : 2 * n < k) (α : CInfDifferentialForm n M k) :
    α = 0 := by
  ext e he w v
  rw [alt_eq_zero_of_gt_two_mul hk (α.inChart e he w)]
  rfl

/-- Exterior derivative commutes with conjugation on `C^∞` forms: `d(conj α) = conj(d α)`. -/
theorem cinfExtDeriv_conjForm (α : CInfDifferentialForm n M k) :
    cinfExtDeriv n M k (cinfConjForm n M k α) =
      cinfConjForm n M (k + 1) (cinfExtDeriv n M k α) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [cinfExtDeriv_inChart_of_mem _ e he hw, cinfConjForm_inChart,
      cinfExtDeriv_inChart_of_mem _ e he hw]
    have hα : DifferentiableAt ℝ (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    have hconjα : DifferentiableAt ℝ ((cinfConjForm n M k α).inChart e he) w :=
      (((cinfConjForm n M k α).contDiffOn e he).contDiffAt
        (e.open_target.mem_nhds hw)).differentiableAt (by simp)
    rw [extDeriv_apply hconjα, conjAltForm_apply, extDeriv_apply hα, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : DifferentiableAt ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (i.removeNth v)).differentiableAt.comp w hα
    have hcomp :
        (fun y ↦ (cinfConjForm n M k α).inChart e he y (i.removeNth v)) =
          Complex.conjCLE.toContinuousLinearMap ∘ (fun y ↦ α.inChart e he y (i.removeNth v)) := rfl
    rw [hcomp, (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w hdi.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, zsmul_eq_mul, star_mul', Complex.star_def, map_intCast]
  · rw [(cinfExtDeriv n M k (cinfConjForm n M k α)).zero_outside e he w hw,
      (cinfConjForm n M (k + 1) (cinfExtDeriv n M k α)).zero_outside e he w hw]

/-- Nilpotency of the `C^∞` exterior derivative: `d(d α) = 0`. -/
theorem cinfExtDeriv_sq (α : CInfDifferentialForm n M k) :
    cinfExtDeriv n M (k + 1) (cinfExtDeriv n M k α) = 0 := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [cinfExtDeriv_inChart_of_mem _ e he hw]
    have hev : (cinfExtDeriv n M k α).inChart e he =ᶠ[𝓝 w] extDeriv (α.inChart e he) := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      exact cinfExtDeriv_inChart_of_mem α e he hy
    rw [hev.extDeriv_eq]
    have hcd2 : ContDiffAt ℝ 2 (α.inChart e he) w :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).of_le (by simp)
    rw [extDeriv_extDeriv_apply hcd2 (by simp)]
    rfl
  · rw [(cinfExtDeriv n M (k + 1) (cinfExtDeriv n M k α)).zero_outside e he w hw]
    rfl

end CInfBasic

/-- **Global `C^∞` `(p, k - p)`-Bidegree Projection** `π_{p, k-p}` on `CInfDifferentialForm`. -/
def cinfBidegreeProj (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k p : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M k where
  toFun α :=
    { inChart := fun e he w ↦ pointwiseBidegreeProj n k p (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, map_zero]
      contDiffOn := fun e he ↦
        (pointwiseBidegreeProj n k p).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [pointwiseBidegreeProj_compCLM _ _ (chartTransition_fderiv_real_I_smul he₁ he₂ hw),
          α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  map_add' α β := by
    ext e he w v
    exact congrArg (fun f ↦ f v)
      (map_add (pointwiseBidegreeProj n k p) (α.inChart e he w) (β.inChart e he w))
  map_smul' c _ := by
    ext e he w v
    exact congrArg (fun f ↦ f v) (pointwiseBidegreeProj_smul_complex c _)

@[simp]
lemma cinfBidegreeProj_inChart {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (cinfBidegreeProj n M k p α).inChart e he w =
      pointwiseBidegreeProj n k p (α.inChart e he w) :=
  rfl

theorem cinfBidegreeProj_comp {n k p₁ p₂ : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfBidegreeProj n M k p₁ (cinfBidegreeProj n M k p₂ α) =
      if p₁ = p₂ then cinfBidegreeProj n M k p₁ α else 0 := by
  ext e he w v
  have h := congrArg (fun f ↦ f v)
    (pointwiseBidegreeProj_comp (p₁ := p₁) (p₂ := p₂) (α.inChart e he w))
  split_ifs at h ⊢ <;> exact h

theorem cinfBidegreeProj_idem {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfBidegreeProj n M k p (cinfBidegreeProj n M k p α) = cinfBidegreeProj n M k p α := by
  simpa using cinfBidegreeProj_comp (p₁ := p) (p₂ := p) α

theorem sum_cinfBidegreeProj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    ∑ p ∈ Finset.range (k + 1), cinfBidegreeProj n M k p α = α := by
  ext e he w v
  rw [CInfDifferentialForm.inChart_sum]
  exact congrArg (fun f ↦ f v) (sum_pointwiseBidegreeProj (α.inChart e he w))

/-- Submodule **`Ω^{p, k - p}_{C^∞}(M) ≤ Ω^k_{C^∞}(M)`** of `C^∞` `(p, k - p)`-forms on `M`. -/
def CInfBidegreeForms (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k p : ℕ) : Submodule ℂ (CInfDifferentialForm n M k) :=
  LinearMap.range (cinfBidegreeProj n M k p)

lemma mem_cinfBidegreeForms_iff_proj_eq {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {α : CInfDifferentialForm n M k} :
    α ∈ CInfBidegreeForms n M k p ↔ cinfBidegreeProj n M k p α = α := by
  constructor
  · rintro ⟨β, rfl⟩
    exact cinfBidegreeProj_idem β
  · intro h
    exact ⟨α, h⟩

theorem mem_cinfBidegreeForms_iff_z_smul {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp : p ≤ k) {α : CInfDifferentialForm n M k} :
    α ∈ CInfBidegreeForms n M k p ↔
      ∀ e he w (z : ℂ) (v : Fin k → Fin n → ℂ),
        α.inChart e he w (fun j ↦ z • v j) = z ^ p * (star z) ^ (k - p) * α.inChart e he w v := by
  rw [mem_cinfBidegreeForms_iff_proj_eq]
  constructor
  · intro h e he w z v
    have h1 := congrArg (fun β ↦ β.inChart e he w) h
    exact (pointwiseBidegreeProj_eq_self_iff hp (α.inChart e he w)).mp h1 z v
  · intro h
    ext e he w v
    exact congrArg (fun f ↦ f v)
      ((pointwiseBidegreeProj_eq_self_iff hp (α.inChart e he w)).mpr (h e he w))

lemma cinfBidegreeForms_eq_bot_of_gt {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hgt : n < p ∨ n < k - p) :
    CInfBidegreeForms n M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨α, rfl⟩
  ext e he w v
  exact congrArg (fun f ↦ f v) (pointwiseBidegreeProj_eq_zero_of_gt hgt (α.inChart e he w))

lemma cinfBidegreeForms_eq_bot_of_deg_lt {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hkp : k < p) :
    CInfBidegreeForms n M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨α, rfl⟩
  ext e he w v
  have hemp : Finset.powersetCard p (Finset.univ : Finset (Fin k)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hkp)
  change ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin k)),
    slotProjVal S (α.inChart e he w) v = 0
  rw [hemp, Finset.sum_empty]

lemma cinfCastDeg_mem_bidegreeForms {n a b p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) {α : CInfDifferentialForm n M a} (hα : α ∈ CInfBidegreeForms n M a p) :
    CInfDifferentialForm.castDeg h α ∈ CInfBidegreeForms n M b p := by
  subst h
  rwa [cinfCastDeg_rfl]

/-- **Global `C^∞` `(p, q)`-Bidegree Internal Direct Sum**:
`Ω^k_{C^∞}(M) = ⨁_{p : ℕ} Ω^{p, k - p}_{C^∞}(M)` (with terms `p > k` vanishing). -/
theorem isInternal_cinfBidegreeForms (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    DirectSum.IsInternal (CInfBidegreeForms n M k) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro p
    rw [Submodule.disjoint_def]
    intro α hαp hαsup
    have hfix : cinfBidegreeProj n M k p α = α := mem_cinfBidegreeForms_iff_proj_eq.mp hαp
    have hkill : cinfBidegreeProj n M k p α = 0 := by
      have hle : (⨆ (j : ℕ) (_ : j ≠ p), CInfBidegreeForms n M k j) ≤
          LinearMap.ker (cinfBidegreeProj n M k p) := by
        refine iSup₂_le fun j hjp ↦ ?_
        rintro _ ⟨β, rfl⟩
        rw [LinearMap.mem_ker, cinfBidegreeProj_comp]
        simp [Ne.symm hjp]
      exact hle hαsup
    exact hfix.symm.trans hkill
  · rw [eq_top_iff]
    intro α _
    rw [← sum_cinfBidegreeProj α]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.mem_iSup_of_mem p ⟨α, rfl⟩

/-- Complex conjugation swaps `C^∞` bidegrees `(p, k - p)` and `(k - p, p)`. -/
theorem cinfConjForm_mem_bidegreeForms {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp : p ≤ k) {α : CInfDifferentialForm n M k} (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfConjForm n M k α ∈ CInfBidegreeForms n M k (k - p) := by
  rw [mem_cinfBidegreeForms_iff_z_smul (Nat.sub_le k p)]
  have hα' := (mem_cinfBidegreeForms_iff_z_smul hp).mp hα
  intro e he w z v
  rw [cinfConjForm_inChart, conjAltForm_apply, conjAltForm_apply, hα' e he w z v]
  have hexp : k - (k - p) = p := Nat.sub_sub_self hp
  rw [hexp]
  simp only [star_mul', star_pow, star_star]
  ring

/-- `C^∞` wedge product preserves `(p, q)`-bidegrees. -/
theorem cinfWedge_mem_bidegreeForms {n k₁ k₂ p₁ p₂ : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp₁ : p₁ ≤ k₁) (hp₂ : p₂ ≤ k₂)
    {α : CInfDifferentialForm n M k₁} {β : CInfDifferentialForm n M k₂}
    (hα : α ∈ CInfBidegreeForms n M k₁ p₁) (hβ : β ∈ CInfBidegreeForms n M k₂ p₂) :
    cinfWedge n M k₁ k₂ α β ∈ CInfBidegreeForms n M (k₁ + k₂) (p₁ + p₂) := by
  rw [mem_cinfBidegreeForms_iff_z_smul (Nat.add_le_add hp₁ hp₂)]
  have hα' := (mem_cinfBidegreeForms_iff_z_smul hp₁).mp hα
  have hβ' := (mem_cinfBidegreeForms_iff_z_smul hp₂).mp hβ
  have hden : ((k₁.factorial * k₂.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k₁) (Nat.factorial_ne_zero k₂)
  intro e he w z v
  apply mul_left_cancel₀ hden
  rw [cinfWedge_inChart, altWedge_eq_perm_sum, ← mul_assoc,
    mul_comm ((k₁.factorial * k₂.factorial : ℕ) : ℂ), mul_assoc, altWedge_eq_perm_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 := hα' e he w z (fun i ↦ v (τ (Fin.castAdd k₂ i)))
  have h2 := hβ' e he w z (fun j ↦ v (τ (Fin.natAdd k₁ j)))
  rw [h1, h2]
  have hexp : k₁ + k₂ - (p₁ + p₂) = (k₁ - p₁) + (k₂ - p₂) := by omega
  rw [hexp, pow_add, pow_add]
  simp only [zsmul_eq_mul]
  ring

/-- `C^∞` integrability lemma: `d(Ω^{p,q}_{C^∞}) ⊆ Ω^{p+1,q}_{C^∞} ⊕ Ω^{p,q+1}_{C^∞}`. -/
theorem cinfExtDeriv_bidegree_decomp {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp : p ≤ k) {α : CInfDifferentialForm n M k} (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfExtDeriv n M k α =
      cinfBidegreeProj n M (k + 1) (p + 1) (cinfExtDeriv n M k α) +
      cinfBidegreeProj n M (k + 1) p (cinfExtDeriv n M k α) := by
  have hαz := (mem_cinfBidegreeForms_iff_z_smul hp).mp hα
  have hvan : ∀ r ∈ Finset.range (k + 2), r ≠ p + 1 → r ≠ p →
      cinfBidegreeProj n M (k + 1) r (cinfExtDeriv n M k α) = 0 := by
    intro r hr hr1 hr0
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [cinfBidegreeProj_inChart, cinfExtDeriv_inChart_of_mem α e he hw]
      have hdiff : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      let A : ℂ := ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
         (Complex.I / 2 : ℂ) *
           fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))
      let B : ℂ := ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
         (Complex.I / 2 : ℂ) *
           fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))
      have hd_z : ∀ z : ℂ,
          extDeriv (α.inChart e he) w (fun j ↦ z • v j) =
            A * (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) +
            B * (z ^ p * (star z) ^ (k + 1 - p)) := by
        intro z
        rw [extDeriv_apply hdiff]
        have hterm : ∀ i : Fin (k + 1),
            (-1 : ℤ) ^ i.val •
              fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth (fun j ↦ z • v j))) w (z • v i) =
            (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) *
              ((-1 : ℤ) ^ i.val •
                ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
                 (Complex.I / 2 : ℂ) *
                   fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))) +
            (z ^ p * (star z) ^ (k + 1 - p)) *
              ((-1 : ℤ) ^ i.val •
                ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                 (Complex.I / 2 : ℂ) *
                   fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i))) := by
          intro i
          have hrem : i.removeNth (fun j ↦ z • v j) = fun j ↦ z • (i.removeNth v j) := rfl
          have hfun : (fun y ↦ α.inChart e he y (i.removeNth (fun j ↦ z • v j))) =
              fun y ↦ (z ^ p * (star z) ^ (k - p)) * α.inChart e he y (i.removeNth v) := by
            ext y
            rw [hrem, hαz e he y z (i.removeNth v)]
          have hdi : DifferentiableAt ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w :=
            (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (i.removeNth v)).differentiableAt.comp
              w hdiff
          rw [hfun, (hdi.hasFDerivAt.const_mul (z ^ p * (star z) ^ (k - p))).fderiv]
          have hz_split : z • v i = z.re • v i + z.im • (Complex.I • v i) := by
            ext m
            change z * v i m = (z.re : ℂ) * v i m + (z.im : ℂ) * (Complex.I * v i m)
            conv_lhs => rw [(Complex.re_add_im z).symm]
            ring
          change (-1 : ℤ) ^ i.val • ((z ^ p * (star z) ^ (k - p)) *
            fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (z • v i)) = _
          rw [hz_split, map_add, map_smul, map_smul]
          have he1 : k + 1 - (p + 1) = k - p := by omega
          have he2 : k + 1 - p = (k - p) + 1 := by omega
          rw [he1, he2, pow_succ, pow_succ]
          simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          have hadd_z : z + star z = 2 * (z.re : ℂ) :=
            Complex.ext (by simp; ring) (by simp)
          have hsub_z : z - star z = 2 * (z.im : ℂ) * Complex.I :=
            Complex.ext (by simp) (by simp; ring)
          have hlin :
              z * ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) -
                (Complex.I / 2 : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i)) +
              star z * ((1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                (Complex.I / 2 : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i)) =
              (z.re : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) +
                (z.im : ℂ) *
                  fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) := by
            linear_combination
              (1 / 2 : ℂ) * fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (v i) * hadd_z -
              (Complex.I / 2 : ℂ) *
                fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) * hsub_z -
              (z.im : ℂ) *
                fderiv ℝ (fun y ↦ α.inChart e he y (i.removeNth v)) w (Complex.I • v i) * hI2
          linear_combination -((-1 : ℂ) ^ i.val * (z ^ p * (star z) ^ (k - p))) * hlin
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [A, B]
        ring
      let c : ℕ → ℂ := fun m ↦
        pointwiseBidegreeProj n (k + 1) m (extDeriv (α.inChart e he) w) v -
          (if m = p + 1 then A else 0) - (if m = p then B else 0)
      have hc0 : ∀ z : ℂ,
          ∑ m ∈ Finset.range (k + 2), c m * (z ^ m * (star z) ^ (k + 1 - m)) = 0 := by
        intro z
        have hsum_all :
            ∑ m ∈ Finset.range (k + 2),
              pointwiseBidegreeProj n (k + 1) m (extDeriv (α.inChart e he) w) v *
                (z ^ m * (star z) ^ (k + 1 - m)) =
            extDeriv (α.inChart e he) w (fun j ↦ z • v j) := by
          have h1 := congrArg (fun f ↦ f (fun j ↦ z • v j))
            (sum_pointwiseBidegreeProj (extDeriv (α.inChart e he) w))
          rw [ContinuousAlternatingMap.sum_apply] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pointwiseBidegreeProj_z_smul]
          ring
        have hp1_mem : p + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        have hp0_mem : p ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        have hexp :
            ∑ m ∈ Finset.range (k + 2), c m * (z ^ m * (star z) ^ (k + 1 - m)) =
              (∑ m ∈ Finset.range (k + 2),
                pointwiseBidegreeProj n (k + 1) m (extDeriv (α.inChart e he) w) v *
                  (z ^ m * (star z) ^ (k + 1 - m))) -
              (∑ m ∈ Finset.range (k + 2),
                (if m = p + 1 then A else 0) * (z ^ m * (star z) ^ (k + 1 - m))) -
              (∑ m ∈ Finset.range (k + 2),
                (if m = p then B else 0) * (z ^ m * (star z) ^ (k + 1 - m))) := by
          simp only [c, sub_mul, Finset.sum_sub_distrib]
        rw [hexp, hsum_all, hd_z z]
        have hs1 : ∑ m ∈ Finset.range (k + 2),
            (if m = p + 1 then A else 0) * (z ^ m * (star z) ^ (k + 1 - m)) =
            A * (z ^ (p + 1) * (star z) ^ (k + 1 - (p + 1))) := by
          simp [Finset.sum_ite_eq', hp1_mem]
        have hs2 : ∑ m ∈ Finset.range (k + 2),
            (if m = p then B else 0) * (z ^ m * (star z) ^ (k + 1 - m)) =
            B * (z ^ p * (star z) ^ (k + 1 - p)) := by
          simp [Finset.sum_ite_eq', hp0_mem]
        rw [hs1, hs2]
        ring
      have hcr := complex_bidegree_coeff_eq_zero c hc0 r hr
      simpa [c, hr1, hr0] using hcr
    · rw [(cinfBidegreeProj n M (k + 1) r (cinfExtDeriv n M k α)).zero_outside e he w hw]
      rfl
  have hsum := sum_cinfBidegreeProj (cinfExtDeriv n M k α)
  have hp1_mem : p + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  have hp0_mem : p ∈ (Finset.range (k + 2)).erase (p + 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hp0_mem] at hsum
  have hrest :
      ∑ r ∈ ((Finset.range (k + 2)).erase (p + 1)).erase p,
        cinfBidegreeProj n M (k + 1) r (cinfExtDeriv n M k α) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr0 : r ≠ p := Finset.ne_of_mem_erase hr
    have hr' := Finset.mem_of_mem_erase hr
    have hr1 : r ≠ p + 1 := Finset.ne_of_mem_erase hr'
    exact hvan r (Finset.mem_of_mem_erase hr') hr1 hr0
  rw [hrest, add_zero] at hsum
  exact hsum.symm

/-- **Global `C^∞` Holomorphic Differential `∂ : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{k+1}_{C^∞}(M)`**. -/
def cinfDel (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M (k + 1) :=
  ∑ p ∈ Finset.range (k + 1),
    ((cinfBidegreeProj n M (k + 1) (p + 1)).comp (cinfExtDeriv n M k)).comp
      (cinfBidegreeProj n M k p)

/-- **Global `C^∞` Antiholomorphic Differential `∂̄ : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{k+1}_{C^∞}(M)`**. -/
def cinfDbar (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M (k + 1) :=
  ∑ p ∈ Finset.range (k + 1),
    ((cinfBidegreeProj n M (k + 1) p).comp (cinfExtDeriv n M k)).comp
      (cinfBidegreeProj n M k p)

lemma cinfDel_apply_bidegree {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp : p ≤ k) {α : CInfDifferentialForm n M k} (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfDel n M k α = cinfBidegreeProj n M (k + 1) (p + 1) (cinfExtDeriv n M k α) := by
  have hfix : cinfBidegreeProj n M k p α = α := mem_cinfBidegreeForms_iff_proj_eq.mp hα
  dsimp [cinfDel]
  rw [LinearMap.sum_apply]
  have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
  rw [← Finset.add_sum_erase _ _ hp_mem]
  have hrest : ∑ r ∈ (Finset.range (k + 1)).erase p,
      cinfBidegreeProj n M (k + 1) (r + 1)
        (cinfExtDeriv n M k (cinfBidegreeProj n M k r α)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr
    rw [← hfix, cinfBidegreeProj_comp, ite_eq_right hrp, map_zero, map_zero]
  simp only [LinearMap.comp_apply, hfix, hrest, add_zero]

lemma cinfDbar_apply_bidegree {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (hp : p ≤ k) {α : CInfDifferentialForm n M k} (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfDbar n M k α = cinfBidegreeProj n M (k + 1) p (cinfExtDeriv n M k α) := by
  have hfix : cinfBidegreeProj n M k p α = α := mem_cinfBidegreeForms_iff_proj_eq.mp hα
  dsimp [cinfDbar]
  rw [LinearMap.sum_apply]
  have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
  rw [← Finset.add_sum_erase _ _ hp_mem]
  have hrest : ∑ r ∈ (Finset.range (k + 1)).erase p,
      cinfBidegreeProj n M (k + 1) r
        (cinfExtDeriv n M k (cinfBidegreeProj n M k r α)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr
    rw [← hfix, cinfBidegreeProj_comp, ite_eq_right hrp, map_zero, map_zero]
  simp only [LinearMap.comp_apply, hfix, hrest, add_zero]

lemma cinfDel_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : CInfDifferentialForm n M a) :
    cinfDel n M b (CInfDifferentialForm.castDeg h α) =
      CInfDifferentialForm.castDeg (congrArg (· + 1) h) (cinfDel n M a α) := by
  subst h
  rw [cinfCastDeg_rfl, cinfCastDeg_rfl]

lemma cinfDbar_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : CInfDifferentialForm n M a) :
    cinfDbar n M b (CInfDifferentialForm.castDeg h α) =
      CInfDifferentialForm.castDeg (congrArg (· + 1) h) (cinfDbar n M a α) := by
  subst h
  rw [cinfCastDeg_rfl, cinfCastDeg_rfl]

lemma cinfDbar_inChart_of_mem {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k)
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (cinfDbar n M k α).inChart e he w = localDbar (α.inChart e he) w := by
  dsimp only [cinfDbar, localDbar]
  rw [LinearMap.sum_apply, CInfDifferentialForm.inChart_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [LinearMap.comp_apply, cinfBidegreeProj_inChart,
    cinfExtDeriv_inChart_of_mem _ e he hw]
  rfl

/-- **`C^∞` Global Decomposition `d = ∂ + ∂̄`** in every degree `k`. -/
theorem cinfExtDeriv_eq_del_add_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfExtDeriv n M k α = cinfDel n M k α + cinfDbar n M k α := by
  conv_lhs => rw [← sum_cinfBidegreeProj α]
  rw [map_sum]
  dsimp [cinfDel, cinfDbar]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  exact cinfExtDeriv_bidegree_decomp hple ⟨α, rfl⟩

/-- **`C^∞` Dolbeault Double Complex Identities** (`∂² = 0`, `∂̄² = 0`, `∂ ∂̄ + ∂̄ ∂ = 0`). -/
theorem cinfDolbeault_identities {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfDel n M (k + 1) (cinfDel n M k α) = 0 ∧
    cinfDbar n M (k + 1) (cinfDbar n M k α) = 0 ∧
    cinfDel n M (k + 1) (cinfDbar n M k α) + cinfDbar n M (k + 1) (cinfDel n M k α) = 0 := by
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := cinfBidegreeProj n M k p α
      cinfDel n M (k + 1) (cinfDel n M k β) = 0 ∧
      cinfDbar n M (k + 1) (cinfDbar n M k β) = 0 ∧
      cinfDel n M (k + 1) (cinfDbar n M k β) + cinfDbar n M (k + 1) (cinfDel n M k β) = 0 := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ CInfBidegreeForms n M k p := ⟨α, rfl⟩
    have hdβ : cinfDel n M k β ∈ CInfBidegreeForms n M (k + 1) (p + 1) := by
      rw [cinfDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : cinfDbar n M k β ∈ CInfBidegreeForms n M (k + 1) p := by
      rw [cinfDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hdd : cinfDel n M (k + 1) (cinfDel n M k β) ∈ CInfBidegreeForms n M (k + 2) (p + 2) := by
      rw [cinfDel_apply_bidegree (Nat.add_le_add_right hple 1) hdβ]; exact ⟨_, rfl⟩
    have hbb : cinfDbar n M (k + 1) (cinfDbar n M k β) ∈ CInfBidegreeForms n M (k + 2) p := by
      rw [cinfDbar_apply_bidegree (Nat.le_succ_of_le hple) hbβ]; exact ⟨_, rfl⟩
    have hdb : cinfDel n M (k + 1) (cinfDbar n M k β) ∈ CInfBidegreeForms n M (k + 2) (p + 1) := by
      rw [cinfDel_apply_bidegree (Nat.le_succ_of_le hple) hbβ]; exact ⟨_, rfl⟩
    have hbd : cinfDbar n M (k + 1) (cinfDel n M k β) ∈ CInfBidegreeForms n M (k + 2) (p + 1) := by
      rw [cinfDbar_apply_bidegree (Nat.add_le_add_right hple 1) hdβ]; exact ⟨_, rfl⟩
    have hsum0 :
        cinfDel n M (k + 1) (cinfDel n M k β) +
        (cinfDel n M (k + 1) (cinfDbar n M k β) + cinfDbar n M (k + 1) (cinfDel n M k β)) +
        cinfDbar n M (k + 1) (cinfDbar n M k β) = 0 := by
      have hsq := cinfExtDeriv_sq β
      rw [cinfExtDeriv_eq_del_add_dbar β, map_add,
        cinfExtDeriv_eq_del_add_dbar (cinfDel n M k β),
        cinfExtDeriv_eq_del_add_dbar (cinfDbar n M k β)] at hsq
      rw [← hsq]
      abel
    have hproj : ∀ q : ℕ,
        cinfBidegreeProj n M (k + 2) q (cinfDel n M (k + 1) (cinfDel n M k β)) +
        cinfBidegreeProj n M (k + 2) q
          (cinfDel n M (k + 1) (cinfDbar n M k β) + cinfDbar n M (k + 1) (cinfDel n M k β)) +
        cinfBidegreeProj n M (k + 2) q (cinfDbar n M (k + 1) (cinfDbar n M k β)) = 0 := by
      intro q
      simpa only [map_add, map_zero] using congrArg (cinfBidegreeProj n M (k + 2) q) hsum0
    have hkill : ∀ {q r : ℕ} {γ : CInfDifferentialForm n M (k + 2)},
        γ ∈ CInfBidegreeForms n M (k + 2) r → q ≠ r → cinfBidegreeProj n M (k + 2) q γ = 0 := by
      intro q r γ hγ hqr
      rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hγ, cinfBidegreeProj_comp, ite_eq_right hqr]
    have h1 : cinfDel n M (k + 1) (cinfDel n M k β) = 0 := by
      have hp2 := hproj (p + 2)
      rw [mem_cinfBidegreeForms_iff_proj_eq.mp hdd,
        hkill (Submodule.add_mem _ hdb hbd) (by omega),
        hkill hbb (by omega), add_zero, add_zero] at hp2
      exact hp2
    have h2 : cinfDbar n M (k + 1) (cinfDbar n M k β) = 0 := by
      have hp0 := hproj p
      rw [hkill hdd (by omega), hkill (Submodule.add_mem _ hdb hbd) (by omega),
        mem_cinfBidegreeForms_iff_proj_eq.mp hbb, zero_add, zero_add] at hp0
      exact hp0
    have h3 : cinfDel n M (k + 1) (cinfDbar n M k β) +
        cinfDbar n M (k + 1) (cinfDel n M k β) = 0 := by
      rw [h1, h2, zero_add, add_zero] at hsum0
      exact hsum0
    exact ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← sum_cinfBidegreeProj α]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).1
  · conv_lhs => rw [← sum_cinfBidegreeProj α]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).2.1
  · conv_lhs => rw [← sum_cinfBidegreeProj α]
    simp only [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p hp ↦ (hcomp p hp).2.2

theorem cinfDel_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfDel n M (k + 1) (cinfDel n M k α) = 0 :=
  (cinfDolbeault_identities α).1

theorem cinfDbar_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfDbar n M (k + 1) (cinfDbar n M k α) = 0 :=
  (cinfDolbeault_identities α).2.1

theorem cinfDel_dbar_add_dbar_del {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfDel n M (k + 1) (cinfDbar n M k α) + cinfDbar n M (k + 1) (cinfDel n M k α) = 0 :=
  (cinfDolbeault_identities α).2.2

theorem cinfConjForm_del {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfConjForm n M (k + 1) (cinfDel n M k α) = cinfDbar n M k (cinfConjForm n M k α) := by
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := cinfBidegreeProj n M k p α
      cinfConjForm n M (k + 1) (cinfDel n M k β) = cinfDbar n M k (cinfConjForm n M k β) := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ CInfBidegreeForms n M k p := ⟨α, rfl⟩
    have hconjβ : cinfConjForm n M k β ∈ CInfBidegreeForms n M k (k - p) :=
      cinfConjForm_mem_bidegreeForms hple hβ
    have hdβ : cinfDel n M k β ∈ CInfBidegreeForms n M (k + 1) (p + 1) := by
      rw [cinfDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : cinfDbar n M k β ∈ CInfBidegreeForms n M (k + 1) p := by
      rw [cinfDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have h1 : cinfConjForm n M (k + 1) (cinfDel n M k β) ∈
        CInfBidegreeForms n M (k + 1) (k - p) := by
      have hsub : k + 1 - (p + 1) = k - p := by omega
      simpa [hsub] using cinfConjForm_mem_bidegreeForms (Nat.add_le_add_right hple 1) hdβ
    have h2 : cinfConjForm n M (k + 1) (cinfDbar n M k β) ∈
        CInfBidegreeForms n M (k + 1) (k - p + 1) := by
      have hsub : k + 1 - p = k - p + 1 := by omega
      simpa [hsub] using cinfConjForm_mem_bidegreeForms (Nat.le_succ_of_le hple) hbβ
    have htot : cinfConjForm n M (k + 1) (cinfDel n M k β) +
        cinfConjForm n M (k + 1) (cinfDbar n M k β) =
        cinfExtDeriv n M k (cinfConjForm n M k β) := by
      rw [← map_add, ← cinfExtDeriv_eq_del_add_dbar β, ← cinfExtDeriv_conjForm β]
    rw [cinfDbar_apply_bidegree (Nat.sub_le k p) hconjβ, ← htot, map_add,
      mem_cinfBidegreeForms_iff_proj_eq.mp h1,
      ← mem_cinfBidegreeForms_iff_proj_eq.mp h2, cinfBidegreeProj_comp,
      ite_eq_right (by omega : k - p ≠ k - p + 1), add_zero]
  conv_lhs => rw [← sum_cinfBidegreeProj α]
  conv_rhs => rw [← sum_cinfBidegreeProj α]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun p hp ↦ hcomp p hp

theorem cinfConjForm_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) :
    cinfConjForm n M (k + 1) (cinfDbar n M k α) = cinfDel n M k (cinfConjForm n M k α) := by
  have h := congrArg (cinfConjForm n M (k + 1)) (cinfConjForm_del (cinfConjForm n M k α))
  rw [cinfConjForm_involutive, cinfConjForm_involutive] at h
  exact h.symm

/-- **Global `C^∞` Hodge Star `⋆ : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{2n - k}_{C^∞}(M)`** on any Kähler
manifold `(M, g)`. -/
def cinfHodgeStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M (2 * n - k) := by
  classical
  exact if hk : k ≤ 2 * n then
    { toFun := fun β ↦
        { inChart := fun e he w ↦
            if w ∈ e.target then altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart e he w)
            else 0
          zero_outside := fun _ _ _ hw ↦ by simp [hw]
          contDiffOn := fun e he ↦ by
            have hω := g.kahlerForm.contDiffOn e he
            have hβ := β.contDiffOn e he
            have hvol_cd :
                ContDiffOn ℝ ∞ (fun w ↦ volForm (g.kahlerForm.inChart e he w)) e.target := by
              have hfun : ∀ w ∈ e.target, volForm (g.kahlerForm.inChart e he w) =
                  (((n.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm n).inChart e he w := by
                intro w hw
                dsimp [volForm]
                rw [globalTwoFormPower_inChart_of_mem _ n e he hw]
              exact (((((n.factorial : ℂ)⁻¹) •
                  globalTwoFormPower g.kahlerForm n).contDiffOn e he).of_le (by simp)).congr hfun
            have hdet_ne : ∀ w ∈ e.target, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
              fun w hw ↦
                (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).ne'
            have hraw : ContDiffOn ℝ ∞
                (fun w ↦ altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart e he w))
                e.target := by
              let smulBilin : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) →L[ℝ]
                  ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
                LinearMap.mkContinuous₂
                  { toFun := fun c ↦
                      { toFun := fun η ↦ c • η
                        map_add' := fun _ _ ↦ smul_add c _ _
                        map_smul' := fun r η ↦ by ext v; simp [Complex.real_smul]; ring }
                    map_add' := fun c₁ c₂ ↦ by ext η v; simp [add_mul]
                    map_smul' := fun r c ↦ by ext η v; simp [Complex.real_smul, mul_assoc] }
                  1
                  fun c η ↦ by
                    rw [one_mul]
                    exact ContinuousAlternatingMap.opNorm_le_bound _
                      (mul_nonneg (norm_nonneg c) (norm_nonneg η)) fun v ↦ by
                        simpa [mul_assoc] using
                          mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg c)
              have heq :
                  (fun w ↦ altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart e he w)) =
                  fun w ↦ (smulBilin ((k.factorial : ℂ)⁻¹))
                    (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                      (smulBilin
                        ((((∏ r : Fin k,
                          (gramMatrix (g.kahlerForm.inChart e he w))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                          (β.inChart e he w (stdRealBasis n ∘ I))))
                        (altFixFirstCLM hk (stdRealBasis n ∘ J)
                          (volForm (g.kahlerForm.inChart e he w)))) := rfl
              rw [heq]
              refine (smulBilin ((k.factorial : ℂ)⁻¹)).contDiff.comp_contDiffOn ?_
              refine ContDiffOn.sum fun I _ ↦ ContDiffOn.sum fun J _ ↦ ?_
              have hsc : ContDiffOn ℝ ∞
                  (fun w ↦ (((∏ r : Fin k,
                      (gramMatrix (g.kahlerForm.inChart e he w))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                      (β.inChart e he w (stdRealBasis n ∘ I))) e.target := by
                refine ContDiffOn.mul ?_ ?_
                · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
                    (contDiffOn_prod (t := Finset.univ) fun r _ ↦
                      (contDiffOn_gramMatrix_inv_entry hω hdet_ne (I r) (J r)).of_le (by simp))
                · exact (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
                    (stdRealBasis n ∘ I)).contDiff.comp_contDiffOn hβ
              have hff : ContDiffOn ℝ ∞
                  (fun w ↦ altFixFirstCLM hk (stdRealBasis n ∘ J)
                    (volForm (g.kahlerForm.inChart e he w))) e.target :=
                (altFixFirstCLM hk (stdRealBasis n ∘ J)).contDiff.comp_contDiffOn hvol_cd
              exact (smulBilin.contDiff.comp_contDiffOn hsc).clm_apply hff
            exact hraw.congr fun w hw ↦ by simp [hw]
          pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
            have hw1 : w ∈ e₁.target := hw.1
            have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
            simp only [hw1, hw2, ↓reduceIte]
            have hG₀ :
                (gramMatrix (g.kahlerForm.inChart e₂ he₂ ((e₁.symm.trans e₂) w))).det ≠ 0 :=
              (det_gramMatrix_pos _ (g.real e₂ he₂ _) (g.oneOne e₂ he₂ _) (g.pos e₂ he₂ hw2)).ne'
            have hL_I : ∀ v, fderiv ℝ (e₁.symm.trans e₂) w (Complex.I • v) =
                Complex.I • fderiv ℝ (e₁.symm.trans e₂) w v :=
              chartTransition_fderiv_real_I_smul he₁ he₂ hw
            have hL_det : LinearMap.det (fderiv ℝ (e₁.symm.trans e₂) w).toLinearMap ≠ 0 :=
              (det_chartTransition_pos he₁ he₂ hw).ne'
            rw [← altHodgeStar_compCLM hk _ hG₀ _ hL_I hL_det,
              g.kahlerForm.pullback_compat e₁ he₁ e₂ he₂ w hw,
              β.pullback_compat e₁ he₁ e₂ he₂ w hw] }
      map_add' := fun β₁ β₂ ↦ by
        ext e he w v
        by_cases hw : w ∈ e.target <;> simp [hw]
      map_smul' := fun c β ↦ by
        ext e he w v
        by_cases hw : w ∈ e.target <;> simp [hw] }
  else 0

lemma cinfHodgeStar_inChart_of_mem {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (cinfHodgeStar g k β).inChart e he w =
      altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart e he w) := by
  classical
  dsimp only [cinfHodgeStar]
  simp only [hk, ↓reduceDIte]
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

lemma cinfHodgeStar_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (α : CInfDifferentialForm n M a) :
    cinfHodgeStar g b (CInfDifferentialForm.castDeg h α) =
      CInfDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - b) (cinfHodgeStar g a α) := by
  subst h
  rw [cinfCastDeg_rfl, cinfCastDeg_rfl]

theorem cinfHodgeStar_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M k) :
    cinfHodgeStar g k (cinfConjForm n M k β) =
      cinfConjForm n M (2 * n - k) (cinfHodgeStar g k β) := by
  by_cases hk : k ≤ 2 * n
  · ext e he w v
    by_cases hw : w ∈ e.target
    · rw [cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart, cinfConjForm_inChart,
        cinfHodgeStar_inChart_of_mem hk g β e he hw, altHodgeStar_conj hk _ (g.real e he w)]
    · rw [(cinfHodgeStar g k (cinfConjForm n M k β)).zero_outside e he w hw,
        (cinfConjForm n M (2 * n - k) (cinfHodgeStar g k β)).zero_outside e he w hw]
  · have hgt : 2 * n < k := by omega
    rw [cinfDifferentialForm_eq_zero_of_gt hgt β, map_zero, map_zero, map_zero]

theorem cinfHodgeStar_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M k) :
    CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)
        (cinfHodgeStar g (2 * n - k) (cinfHodgeStar g k β)) =
      ((-1 : ℂ) ^ k) • β := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_smul,
      cinfHodgeStar_inChart_of_mem (Nat.sub_le (2 * n) k) g _ e he hw,
      cinfHodgeStar_inChart_of_mem hk g β e he hw,
      altHodgeStar_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
  · rw [(CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
      (((-1 : ℂ) ^ k) • β).zero_outside e he w hw]

theorem cinfHodgeStar_mem_bidegreeForms {n k p : ℕ} (hk : k ≤ 2 * n) (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : CInfDifferentialForm n M k}
    (hβ : β ∈ CInfBidegreeForms n M k p) :
    cinfHodgeStar g k β ∈ CInfBidegreeForms n M (2 * n - k) (n - (k - p)) := by
  by_cases hbound : p ≤ n ∧ k - p ≤ n
  · rw [mem_cinfBidegreeForms_iff_z_smul (by omega : n - (k - p) ≤ 2 * n - k)]
    have hβz := (mem_cinfBidegreeForms_iff_z_smul hp).mp hβ
    intro e he w z v
    by_cases hw : w ∈ e.target
    · rw [cinfHodgeStar_inChart_of_mem hk g β e he hw]
      have hexp : 2 * n - k - (n - (k - p)) = n - p := by omega
      rw [hexp]
      exact altHodgeStar_bidegree_z_smul hk hp hbound.1 hbound.2
        (g.kahlerForm.inChart e he w) (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
        (β.inChart e he w) (hβz e he w) z v
    · rw [(cinfHodgeStar g k β).zero_outside e he w hw]
      simp
  · have hgt : n < p ∨ n < k - p := by omega
    have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k) (p := p) hgt
    rw [hbot, Submodule.mem_bot] at hβ
    rw [hβ, map_zero]
    exact Submodule.zero_mem _

/-- **Global `C^∞` Hermitian `L²` Inner Product** `⟨α, β⟩_{L²} := ∫_M α ∧ ⋆(conj β)`. -/
def cinfFormL2Inner {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : CInfDifferentialForm n M k) : ℂ :=
  if hk : k ≤ 2 * n then
    manifoldIntegral n M
      (CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k β))))
  else 0

lemma cinfFormL2Inner_of_le {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α β =
      manifoldIntegral n M
        (CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
          (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k β)))) := by
  simp only [cinfFormL2Inner, hk, ↓reduceDIte]

lemma cinfFormL2Inner_add_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α₁ α₂ β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k (α₁ + α₂) β =
      cinfFormL2Inner g k α₁ β + cinfFormL2Inner g k α₂ β := by
  dsimp only [cinfFormL2Inner]
  split_ifs
  · rw [cinfWedge_add_left, map_add, map_add]
  · simp

lemma cinfFormL2Inner_smul_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (c : ℂ) (α β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k (c • α) β = c * cinfFormL2Inner g k α β := by
  dsimp only [cinfFormL2Inner]
  split_ifs
  · rw [cinfWedge_smul_left, map_smul, map_smul, smul_eq_mul]
  · simp

lemma cinfFormL2Inner_add_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β₁ β₂ : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α (β₁ + β₂) =
      cinfFormL2Inner g k α β₁ + cinfFormL2Inner g k α β₂ := by
  dsimp only [cinfFormL2Inner]
  split_ifs
  · rw [map_add, map_add, cinfWedge_add_right, map_add, map_add]
  · simp

lemma cinfFormL2Inner_smul_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (c : ℂ) (α β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α (c • β) = star c * cinfFormL2Inner g k α β := by
  dsimp only [cinfFormL2Inner]
  split_ifs
  · rw [cinfConjForm_smul_complex, map_smul, cinfWedge_smul_right, map_smul, map_smul, smul_eq_mul]
  · simp

@[simp]
lemma cinfFormL2Inner_zero_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k 0 β = 0 := by
  simpa using cinfFormL2Inner_smul_left g 0 0 β

@[simp]
lemma cinfFormL2Inner_zero_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α 0 = 0 := by
  simpa using cinfFormL2Inner_smul_right g 0 α 0

lemma cinfFormL2Inner_sum_left {n k : ℕ} {ι : Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (s : Finset ι) (f : ι → CInfDifferentialForm n M k)
    (β : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k (∑ i ∈ s, f i) β = ∑ i ∈ s, cinfFormL2Inner g k (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cinfFormL2Inner_add_left, ih]

lemma cinfFormL2Inner_sum_right {n k : ℕ} {ι : Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k)
    (s : Finset ι) (f : ι → CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α (∑ i ∈ s, f i) = ∑ i ∈ s, cinfFormL2Inner g k α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cinfFormL2Inner_add_right, ih]

/-- **Hermitian Symmetry of the `C^∞` `L²` Inner Product**: `star ⟨β, α⟩_{L²} = ⟨α, β⟩_{L²}`. -/
theorem cinfFormL2Inner_conj_symm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β : CInfDifferentialForm n M k) :
    star (cinfFormL2Inner g k β α) = cinfFormL2Inner g k α β := by
  by_cases hk : k ≤ 2 * n
  · rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk, ← manifoldIntegral_conj]
    congr 1
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [cinfConjForm_inChart, CInfDifferentialForm.inChart_castDeg,
        CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart, cinfConjForm_inChart]
      have h1 := altWedge_hodgeStar hk (g.kahlerForm.inChart e he w) (g.real e he w)
        (g.oneOne e he w) (g.pos e he hw) (β.inChart e he w) (conjAltForm (α.inChart e he w))
      have h2 := altWedge_hodgeStar hk (g.kahlerForm.inChart e he w) (g.real e he w)
        (g.oneOne e he w) (g.pos e he hw) (α.inChart e he w) (conjAltForm (β.inChart e he w))
      have hconj_in : star (altInner (g.kahlerForm.inChart e he w) k
            (β.inChart e he w) (conjAltForm (α.inChart e he w))) =
          altInner (g.kahlerForm.inChart e he w) k
            (α.inChart e he w) (conjAltForm (β.inChart e he w)) := by
        rw [altInner_symm _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
          (α.inChart e he w) (conjAltForm (β.inChart e he w))]
        dsimp only [altInner]
        rw [star_mul', star_sum]
        have hfact : star ((k.factorial : ℂ)⁻¹) = (k.factorial : ℂ)⁻¹ := by simp
        rw [hfact]; congr 1
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [star_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        simp only [star_mul', conjAltForm_apply, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_conj]
      change (conjAltForm (altDomCast (by omega : k + (2 * n - k) = 2 * n)
          (altWedge (β.inChart e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w)))))) v =
        (altDomCast (by omega : k + (2 * n - k) = 2 * n)
          (altWedge (α.inChart e he w)
            (altHodgeStar hk (g.kahlerForm.inChart e he w) (conjAltForm (β.inChart e he w))))) v
      rw [h1, h2, conjAltForm_smul_complex, volForm_conj _ (g.real e he w), hconj_in]
    · rw [(cinfConjForm n M (2 * n) _).zero_outside e he w hw,
        (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
  · simp [cinfFormL2Inner, hk]

/-- **Strict Positive-Definiteness of `cinfFormL2Inner`**: `α ≠ 0 → 0 < (⟨α, α⟩_{L²}).re`. -/
theorem cinfFormL2Inner_self_pos {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k} (hα : α ≠ 0) :
    0 < (cinfFormL2Inner g k α α).re := by
  have hk : k ≤ 2 * n := by
    by_contra hlt
    exact hα (cinfDifferentialForm_eq_zero_of_gt (by omega) α)
  rw [cinfFormL2Inner_of_le hk]
  let Ω : CInfDifferentialForm n M (2 * n) :=
    CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
      (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k α)))
  have hΩ_eval : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      {w : Fin n → ℂ} (hw : w ∈ e.target),
      (Ω.inChart e he w (stdRealBasis n)).re =
        (altInner (g.kahlerForm.inChart e he w) k (α.inChart e he w)
          (conjAltForm (α.inChart e he w))).re *
        volVal (g.kahlerForm.inChart e he w) := by
    intro e he w hw
    dsimp only [Ω]
    rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
      cinfHodgeStar_inChart_of_mem hk g _ e he hw, cinfConjForm_inChart,
      altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.mul_re]
    have him1 := (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
      (α.inChart e he w)).1
    rw [him1, zero_mul, sub_zero]
    rfl
  have hnonneg : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target → 0 ≤ (Ω.inChart e he w (stdRealBasis n)).re := by
    intro e he w hw
    rw [hΩ_eval e he hw]
    exact mul_nonneg
      (altInner_self_nonneg_and_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw) _).2.1
      (le_of_lt (kahlerTwoForm_volume_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).2)
  have hex : ∃ (e₀ : OpenPartialHomeomorph M (Fin n → ℂ)) (he₀ : e₀ ∈ atlas (Fin n → ℂ) M)
      (w₀ : Fin n → ℂ), w₀ ∈ e₀.target ∧ α.inChart e₀ he₀ w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hα
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [hall e he w hw]; rfl
    · rw [α.zero_outside e he w hw]; rfl
  obtain ⟨e₀, he₀, w₀, hw₀, hne₀⟩ := hex
  have hpos₀ : 0 < (Ω.inChart e₀ he₀ w₀ (stdRealBasis n)).re := by
    rw [hΩ_eval e₀ he₀ hw₀]
    exact mul_pos
      ((altInner_self_nonneg_and_pos _ (g.real e₀ he₀ w₀) (g.oneOne e₀ he₀ w₀) (g.pos e₀ he₀ hw₀)
        _).2.2 hne₀)
      (kahlerTwoForm_volume_pos _ (g.real e₀ he₀ w₀) (g.oneOne e₀ he₀ w₀) (g.pos e₀ he₀ hw₀)).2
  exact manifoldIntegral_pos_of_pos Ω hnonneg he₀ hw₀ hpos₀

lemma cinfFormL2Inner_self_nonneg {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    0 ≤ (cinfFormL2Inner g k α α).re := by
  by_cases hα : α = 0
  · subst hα; simp
  · exact le_of_lt (cinfFormL2Inner_self_pos g hα)

theorem cinfFormL2Inner_self_eq_zero_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfFormL2Inner g k α α = 0 ↔ α = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos := cinfFormL2Inner_self_pos g hne
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl; exact cinfFormL2Inner_zero_left g 0

/-- **`C^∞` `L²`-Orthogonality of Distinct Bidegrees**. -/
theorem cinfFormL2Inner_bidegree_eq_zero {n k p₁ p₂ : ℕ} (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k)
    (hne : p₁ ≠ p₂) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α β : CInfDifferentialForm n M k}
    (hα : α ∈ CInfBidegreeForms n M k p₁) (hβ : β ∈ CInfBidegreeForms n M k p₂) :
    cinfFormL2Inner g k α β = 0 := by
  by_cases hk : k ≤ 2 * n
  · by_cases hbound : p₁ ≤ n ∧ k - p₁ ≤ n ∧ p₂ ≤ n ∧ k - p₂ ≤ n
    · rw [cinfFormL2Inner_of_le hk]
      have hconjβ : cinfConjForm n M k β ∈ CInfBidegreeForms n M k (k - p₂) :=
        cinfConjForm_mem_bidegreeForms hp₂ hβ
      have hstarβ : cinfHodgeStar g k (cinfConjForm n M k β) ∈
          CInfBidegreeForms n M (2 * n - k) (n - p₂) := by
        have hsub : k - (k - p₂) = p₂ := Nat.sub_sub_self hp₂
        simpa [hsub] using cinfHodgeStar_mem_bidegreeForms hk (Nat.sub_le k p₂) g hconjβ
      have hwedge :
          cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k β)) ∈
            CInfBidegreeForms n M (k + (2 * n - k)) (p₁ + (n - p₂)) :=
        cinfWedge_mem_bidegreeForms hp₁ (by omega : n - p₂ ≤ 2 * n - k) hα hstarβ
      have hgt : n < p₁ + (n - p₂) ∨ n < k + (2 * n - k) - (p₁ + (n - p₂)) := by omega
      have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M)
        (k := k + (2 * n - k)) (p := p₁ + (n - p₂)) hgt
      rw [hbot, Submodule.mem_bot] at hwedge
      rw [hwedge, map_zero, map_zero]
    · have hcases : (n < p₁ ∨ n < k - p₁) ∨ (n < p₂ ∨ n < k - p₂) := by omega
      rcases hcases with h1 | h2
      · have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k) (p := p₁) h1
        rw [hbot, Submodule.mem_bot] at hα; rw [hα, cinfFormL2Inner_zero_left]
      · have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k) (p := p₂) h2
        rw [hbot, Submodule.mem_bot] at hβ; rw [hβ, cinfFormL2Inner_zero_right]
  · simp [cinfFormL2Inner, hk]

/-- **Global `C^∞` Formal Adjoint `d* = -⋆ ∘ d ∘ ⋆`**. -/
def cinfDStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M (k + 1) →ₗ[ℂ] CInfDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((CInfDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (cinfHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((cinfExtDeriv n M (2 * n - (k + 1))).comp (cinfHodgeStar g (k + 1))))
  else 0

/-- **Global `C^∞` Holomorphic Formal Adjoint `∂* = -⋆ ∘ ∂̄ ∘ ⋆`**. -/
def cinfDelStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M (k + 1) →ₗ[ℂ] CInfDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((CInfDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (cinfHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((cinfDbar n M (2 * n - (k + 1))).comp (cinfHodgeStar g (k + 1))))
  else 0

/-- **Global `C^∞` Antiholomorphic Formal Adjoint `∂̄* = -⋆ ∘ ∂ ∘ ⋆`**. -/
def cinfDbarStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M (k + 1) →ₗ[ℂ] CInfDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((CInfDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (cinfHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((cinfDel n M (2 * n - (k + 1))).comp (cinfHodgeStar g (k + 1))))
  else 0

theorem cinfDStar_eq_delStar_add_dbarStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 1)) :
    cinfDStar g k β = cinfDelStar g k β + cinfDbarStar g k β := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [cinfDStar, cinfDelStar, cinfDbarStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [cinfExtDeriv_eq_del_add_dbar, map_add, map_add, neg_add, add_comm]
  · simp [cinfDStar, cinfDelStar, cinfDbarStar, hk]

private lemma cinfHodgeStar_castDeg_hodgeStar_helper {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ha : a ≤ 2 * n) (hab : 2 * n - a = b) (g : KahlerManifoldMetric n M)
    (ζ : CInfDifferentialForm n M a) :
    cinfHodgeStar g b (CInfDifferentialForm.castDeg hab (cinfHodgeStar g a ζ)) =
      ((-1 : ℂ) ^ a) • CInfDifferentialForm.castDeg (by omega : a = 2 * n - b) ζ := by
  subst hab
  have hinv := cinfHodgeStar_hodgeStar ha g ζ
  ext e he w v
  have hpt := congrArg (fun f : CInfDifferentialForm n M a ↦
      f.inChart e he w (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a)))) hinv
  have hfc :
      (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a))) ∘
        finCongr (by omega : 2 * n - (2 * n - a) = a) = v := by funext i; rfl
  simpa only [cinfCastDeg_rfl, CInfDifferentialForm.inChart_castDeg,
    CInfDifferentialForm.inChart_smul, altDomCast_apply,
    ContinuousAlternatingMap.smul_apply, hfc] using hpt

theorem cinfDStar_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2)) :
    cinfDStar g k (cinfDStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [cinfDStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      map_smul, cinfExtDeriv_castDeg, cinfExtDeriv_sq, map_zero, smul_zero, map_zero, map_zero]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero, map_zero]

theorem cinfDelStar_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2)) :
    cinfDelStar g k (cinfDelStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [cinfDelStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      map_smul, cinfDbar_castDeg, cinfDbar_sq, map_zero, smul_zero, map_zero, map_zero]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero, map_zero]

theorem cinfDbarStar_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2)) :
    cinfDbarStar g k (cinfDbarStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [cinfDbarStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      map_smul, cinfDel_castDeg, cinfDel_sq, map_zero, smul_zero, map_zero, map_zero]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero, map_zero]

theorem cinfDelStar_dbarStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2)) :
    cinfDelStar g k (cinfDbarStar g (k + 1) β) +
      cinfDbarStar g k (cinfDelStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [cinfDelStar, cinfDbarStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add,
      ← map_add, ← map_add, cinfDbar_castDeg, cinfDel_castDeg, ← map_add]
    have hanti :
        cinfDbar n M (2 * n - (k + 2) + 1)
            (cinfDel n M (2 * n - (k + 2)) (cinfHodgeStar g (k + 2) β)) +
          cinfDel n M (2 * n - (k + 2) + 1)
            (cinfDbar n M (2 * n - (k + 2)) (cinfHodgeStar g (k + 2) β)) = 0 :=
      (add_comm _ _).trans (cinfDel_dbar_add_dbar_del (cinfHodgeStar g (k + 2) β))
    rw [hanti, map_zero, map_zero, map_zero, smul_zero]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero, map_zero, map_zero, map_zero,
      add_zero]

lemma cinfConjForm_dStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    cinfConjForm n M k (cinfDStar g k α) = cinfDStar g k (cinfConjForm n M (k + 1) α) := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [cinfDStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg]
    rw [cinfConjForm_castDeg, ← cinfHodgeStar_conj, ← cinfExtDeriv_conjForm,
      ← cinfHodgeStar_conj]
  · simp [cinfDStar, hk]

lemma cinfConjForm_delStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    cinfConjForm n M k (cinfDelStar g k α) = cinfDbarStar g k (cinfConjForm n M (k + 1) α) := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [cinfDelStar, cinfDbarStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg]
    rw [cinfConjForm_castDeg, ← cinfHodgeStar_conj, cinfConjForm_dbar, ← cinfHodgeStar_conj]
  · simp [cinfDelStar, cinfDbarStar, hk]

/-- **Global `C^∞` Stokes Adjoint Theorem for `d`**:
`⟨d α, β⟩_{L²} = ⟨α, d* β⟩_{L²}` directly via `manifoldIntegral_cinfExtDeriv_eq_zero`! -/
theorem cinfFormL2Inner_extDeriv_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : CInfDifferentialForm n M k) (β : CInfDifferentialForm n M (k + 1)) :
    cinfFormL2Inner g (k + 1) (cinfExtDeriv n M k α) β =
      cinfFormL2Inner g k α (cinfDStar g k β) := by
  by_cases hk : k + 1 ≤ 2 * n
  · have hk0 : k ≤ 2 * n := by omega
    have hn1 : 1 ≤ n := by omega
    rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk0]
    let γ : CInfDifferentialForm n M (2 * n - (k + 1)) :=
      cinfHodgeStar g (k + 1) (cinfConjForm n M (k + 1) β)
    let η : CInfDifferentialForm n M (2 * n - 1) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1)) = 2 * n - 1)
        (cinfWedge n M k (2 * n - (k + 1)) α γ)
    have hstokes := manifoldIntegral_cinfExtDeriv_eq_zero hn1 η
    have hdη :
        CInfDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
            (cinfExtDeriv n M (2 * n - 1) η) =
          CInfDifferentialForm.castDeg (by omega : (k + 1) + (2 * n - (k + 1)) = 2 * n)
            (cinfWedge n M (k + 1) (2 * n - (k + 1)) (cinfExtDeriv n M k α) γ) +
          ((-1 : ℂ) ^ k) •
            CInfDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1) + 1) = 2 * n)
              (cinfWedge n M k (2 * n - (k + 1) + 1) α
                (cinfExtDeriv n M (2 * n - (k + 1)) γ)) := by
      dsimp only [η]
      rw [cinfExtDeriv_castDeg, cinfExtDeriv_wedge α γ]
      ext e he w v
      simp only [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_add,
        CInfDifferentialForm.inChart_smul, altDomCast_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply]
      congr 1
    rw [hdη, map_add, map_smul, smul_eq_mul] at hstokes
    have hstar_dstar :
        CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
            (cinfWedge n M k (2 * n - k) α
              (cinfHodgeStar g k (cinfConjForm n M k (cinfDStar g k β)))) =
          (-((-1 : ℂ) ^ k)) •
            CInfDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1) + 1) = 2 * n)
              (cinfWedge n M k (2 * n - (k + 1) + 1) α
                (cinfExtDeriv n M (2 * n - (k + 1)) γ)) := by
      have hconj_dstar :
          cinfConjForm n M k (cinfDStar g k β) =
            -(CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
              (cinfHodgeStar g (2 * n - (k + 1) + 1)
                (cinfExtDeriv n M (2 * n - (k + 1)) γ))) := by
        dsimp only [cinfDStar, γ]
        simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, map_neg]
        congr 1
        rw [cinfConjForm_castDeg, ← cinfHodgeStar_conj, ← cinfExtDeriv_conjForm,
          ← cinfHodgeStar_conj]
      rw [hconj_dstar, map_neg,
        cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g]
      have hpow_eq : (-1 : ℂ) ^ (2 * n - (k + 1) + 1) = (-1 : ℂ) ^ k := by
        have heven : Even ((2 * n - (k + 1) + 1) + k) := ⟨n, by omega⟩
        have h1 : (-1 : ℂ) ^ (2 * n - (k + 1) + 1) * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add]; exact heven.neg_one_pow
        have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℂ) ^ (2 * n - (k + 1) + 1)
            = (-1 : ℂ) ^ (2 * n - (k + 1) + 1) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
                rw [hsq, mul_one]
          _ = ((-1 : ℂ) ^ (2 * n - (k + 1) + 1) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
          _ = (-1 : ℂ) ^ k := by rw [h1, one_mul]
      rw [hpow_eq, ← neg_smul, cinfWedge_smul_right, map_smul]
      congr 1
      ext e he w v
      simp only [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart, altDomCast_apply]
      have hden_k : ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (2 * n - k))
      apply mul_left_cancel₀ hden_k
      have hfac : ((k.factorial * (2 * n - (k + 1) + 1).factorial : ℕ) : ℂ) =
          ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) := by
        have h1 : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
        rw [h1]
      rw [altWedge_eq_perm_sum, ← hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr
          (finCongr (by omega : k + (2 * n - k) = k + (2 * n - (k + 1) + 1)))) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    rw [hstar_dstar, map_smul, smul_eq_mul]
    linear_combination hstokes
  · have hgt : 2 * n < k + 1 := by omega
    rw [cinfDifferentialForm_eq_zero_of_gt hgt β, cinfFormL2Inner_zero_right, map_zero,
      cinfFormL2Inner_zero_right]

lemma cinfDelStar_mem_bidegreeForms {n k r : ℕ} (hr : r ≤ k + 1) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : CInfDifferentialForm n M (k + 1)}
    (hβ : β ∈ CInfBidegreeForms n M (k + 1) r) :
    (r = 0 → cinfDelStar g k β = 0) ∧
    (1 ≤ r → cinfDelStar g k β ∈ CInfBidegreeForms n M k (r - 1)) := by
  by_cases hk : k + 1 ≤ 2 * n
  · by_cases hbound : r ≤ n ∧ k + 1 - r ≤ n
    · have hstar : cinfHodgeStar g (k + 1) β ∈
          CInfBidegreeForms n M (2 * n - (k + 1)) (n - (k + 1 - r)) :=
        cinfHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdbar : cinfDbar n M (2 * n - (k + 1)) (cinfHodgeStar g (k + 1) β) ∈
          CInfBidegreeForms n M (2 * n - (k + 1) + 1) (n - (k + 1 - r)) := by
        rw [cinfDbar_apply_bidegree (by omega) hstar]; exact ⟨_, rfl⟩
      constructor
      · intro hr0
        subst hr0
        have hgt : n < (2 * n - (k + 1) + 1) - (n - (k + 1 - 0)) := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M)
          (k := 2 * n - (k + 1) + 1) (p := n - (k + 1 - 0)) (Or.inr hgt)
        rw [hbot, Submodule.mem_bot] at hdbar
        dsimp only [cinfDelStar]; simp only [hk, ↓reduceDIte]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, hdbar, map_zero, neg_zero]
      · intro hr1
        have hstar2 := cinfHodgeStar_mem_bidegreeForms
          (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (by omega) g hdbar
        have hsub : n - (2 * n - (k + 1) + 1 - (n - (k + 1 - r))) = r - 1 := by omega
        rw [hsub] at hstar2
        dsimp only [cinfDelStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (cinfCastDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : n < r ∨ n < k + 1 - r := by omega
      have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k + 1) (p := r) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

lemma cinfDbarStar_mem_bidegreeForms {n k r : ℕ} (hr : r ≤ k + 1) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : CInfDifferentialForm n M (k + 1)}
    (hβ : β ∈ CInfBidegreeForms n M (k + 1) r) :
    (r = k + 1 → cinfDbarStar g k β = 0) ∧
    (r ≤ k → cinfDbarStar g k β ∈ CInfBidegreeForms n M k r) := by
  by_cases hk : k + 1 ≤ 2 * n
  · by_cases hbound : r ≤ n ∧ k + 1 - r ≤ n
    · have hstar : cinfHodgeStar g (k + 1) β ∈
          CInfBidegreeForms n M (2 * n - (k + 1)) (n - (k + 1 - r)) :=
        cinfHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdel : cinfDel n M (2 * n - (k + 1)) (cinfHodgeStar g (k + 1) β) ∈
          CInfBidegreeForms n M (2 * n - (k + 1) + 1) (n - (k + 1 - r) + 1) := by
        rw [cinfDel_apply_bidegree (by omega) hstar]; exact ⟨_, rfl⟩
      constructor
      · intro hrk
        subst hrk
        have hgt : n < n - (k + 1 - (k + 1)) + 1 := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M)
          (k := 2 * n - (k + 1) + 1) (p := n - (k + 1 - (k + 1)) + 1) (Or.inl hgt)
        rw [hbot, Submodule.mem_bot] at hdel
        dsimp only [cinfDbarStar]; simp only [hk, ↓reduceDIte]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, hdel, map_zero, neg_zero]
      · intro hrk
        have hstar2 := cinfHodgeStar_mem_bidegreeForms
          (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (by omega) g hdel
        have hsub : n - (2 * n - (k + 1) + 1 - (n - (k + 1 - r) + 1)) = r := by omega
        rw [hsub] at hstar2
        dsimp only [cinfDbarStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (cinfCastDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : n < r ∨ n < k + 1 - r := by omega
      have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k + 1) (p := r) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

/-- **Global `C^∞` Stokes Adjoint Theorem for `∂`**: `⟨∂ α, β⟩_{L²} = ⟨α, ∂* β⟩_{L²}`. -/
theorem cinfFormL2Inner_del_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : CInfDifferentialForm n M k) (β : CInfDifferentialForm n M (k + 1)) :
    cinfFormL2Inner g (k + 1) (cinfDel n M k α) β =
      cinfFormL2Inner g k α (cinfDelStar g k β) := by
  have hpure : ∀ (p r : ℕ), p ≤ k → r ≤ k + 1 →
      ∀ (a : CInfDifferentialForm n M k) (b : CInfDifferentialForm n M (k + 1)),
        a ∈ CInfBidegreeForms n M k p → b ∈ CInfBidegreeForms n M (k + 1) r →
        cinfFormL2Inner g (k + 1) (cinfDel n M k a) b =
          cinfFormL2Inner g k a (cinfDelStar g k b) := by
    intro p r hp hr a b ha hb
    have hdel_a : cinfDel n M k a ∈ CInfBidegreeForms n M (k + 1) (p + 1) := by
      rw [cinfDel_apply_bidegree hp ha]; exact ⟨_, rfl⟩
    have hdbar_a : cinfDbar n M k a ∈ CInfBidegreeForms n M (k + 1) p := by
      rw [cinfDbar_apply_bidegree hp ha]; exact ⟨_, rfl⟩
    by_cases hEq : r = p + 1
    · subst hEq
      have h1 : cinfFormL2Inner g (k + 1) (cinfDbar n M k a) b = 0 :=
        cinfFormL2Inner_bidegree_eq_zero (by omega) hr (by omega) g hdbar_a hb
      have h2 : cinfFormL2Inner g k a (cinfDbarStar g k b) = 0 := by
        by_cases hpk : p + 1 ≤ k
        · exact cinfFormL2Inner_bidegree_eq_zero hp hpk (by omega) g ha
            ((cinfDbarStar_mem_bidegreeForms hr g hb).2 hpk)
        · have htop : p + 1 = k + 1 := by omega
          rw [(cinfDbarStar_mem_bidegreeForms hr g hb).1 htop, cinfFormL2Inner_zero_right]
      have htot := cinfFormL2Inner_extDeriv_left g a b
      rw [cinfExtDeriv_eq_del_add_dbar, cinfFormL2Inner_add_left, h1, add_zero,
        cinfDStar_eq_delStar_add_dbarStar, cinfFormL2Inner_add_right, h2, add_zero] at htot
      exact htot
    · have hL : cinfFormL2Inner g (k + 1) (cinfDel n M k a) b = 0 :=
        cinfFormL2Inner_bidegree_eq_zero (by omega) hr (by omega) g hdel_a hb
      have hR : cinfFormL2Inner g k a (cinfDelStar g k b) = 0 := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · rw [(cinfDelStar_mem_bidegreeForms hr g hb).1 rfl, cinfFormL2Inner_zero_right]
        · exact cinfFormL2Inner_bidegree_eq_zero hp (by omega) (by omega) g ha
            ((cinfDelStar_mem_bidegreeForms hr g hb).2 hrpos)
      rw [hL, hR]
  conv_lhs => rw [← sum_cinfBidegreeProj α, ← sum_cinfBidegreeProj β]
  conv_rhs => rw [← sum_cinfBidegreeProj α, ← sum_cinfBidegreeProj β]
  simp_rw [map_sum, cinfFormL2Inner_sum_left, cinfFormL2Inner_sum_right]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  exact hpure p r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _ _ ⟨α, rfl⟩ ⟨β, rfl⟩

/-- **Global `C^∞` Stokes Adjoint Theorem for `∂̄`**: `⟨∂̄ α, β⟩_{L²} = ⟨α, ∂̄* β⟩_{L²}`. -/
theorem cinfFormL2Inner_dbar_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : CInfDifferentialForm n M k) (β : CInfDifferentialForm n M (k + 1)) :
    cinfFormL2Inner g (k + 1) (cinfDbar n M k α) β =
      cinfFormL2Inner g k α (cinfDbarStar g k β) := by
  have htot := cinfFormL2Inner_extDeriv_left g α β
  have hdel := cinfFormL2Inner_del_left g α β
  rw [cinfExtDeriv_eq_del_add_dbar, cinfFormL2Inner_add_left,
    cinfDStar_eq_delStar_add_dbarStar, cinfFormL2Inner_add_right] at htot
  linear_combination htot - hdel

-- === SECTION 2: C^∞ Kähler Identities, Δ_d = 2 Δ_{∂̄}, and C^∞ Harmonic Hodge Decomposition ===

private lemma kahlerForm_toCInf_mem_bidegree {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    SmoothDifferentialForm.toCInf 2 g.kahlerForm ∈ CInfBidegreeForms n M 2 1 := by
  rw [mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
  intro e he w z v
  exact altTwoForm_oneOne_z_smul (g.kahlerForm.inChart e he w) (g.oneOne e he w) z v

/-- **Global `C^∞` Lefschetz Operator `L : Ω^k_{C^∞}(M) →ₗ[ℂ] Ω^{k+2}_{C^∞}(M)`** (`α ↦ ω ∧ α`). -/
def cinfLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M (k + 2) where
  toFun α := CInfDifferentialForm.castDeg (by omega : 2 + k = k + 2)
    (cinfWedge n M 2 k (SmoothDifferentialForm.toCInf 2 g.kahlerForm) α)
  map_add' α₁ α₂ := by rw [cinfWedge_add_right, map_add]
  map_smul' c α := by rw [cinfWedge_smul_right, map_smul]; rfl

lemma cinfLefschetz_inChart {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (cinfLefschetz g k α).inChart e he w =
      altLefschetz (g.kahlerForm.inChart e he w) k (α.inChart e he w) :=
  rfl

/-- **Global `C^∞` Dual Lefschetz Operator `Λ : Ω^{k+2}_{C^∞}(M) →ₗ[ℂ] Ω^k_{C^∞}(M)`**
(`β ↦ (-1)^k • ⋆(ω ∧ ⋆β)`). -/
def cinfDualLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfDifferentialForm n M (k + 2) →ₗ[ℂ] CInfDifferentialForm n M k :=
  if hk : k + 2 ≤ 2 * n then
    ((-1 : ℂ) ^ k) •
      (((CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)).toLinearMap.comp
        (cinfHodgeStar g (2 * n - k))).comp
        (((CInfDifferentialForm.castDeg
            (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)).toLinearMap.comp
          ((CInfDifferentialForm.castDeg (by omega : 2 * n - (k + 2) + 2 = 2 + (2 * n - (k + 2)))
            ).toLinearMap.comp (cinfLefschetz g (2 * n - (k + 2))))).comp
          (cinfHodgeStar g (k + 2))))
  else 0

lemma cinfDualLefschetz_inChart_of_mem {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2))
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (cinfDualLefschetz g k β).inChart e he w =
      altDualLefschetz (g.kahlerForm.inChart e he w) k (β.inChart e he w) := by
  by_cases hk : k + 2 ≤ 2 * n
  · dsimp only [cinfDualLefschetz]
    simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [CInfDifferentialForm.inChart_smul, CInfDifferentialForm.inChart_castDeg,
      cinfHodgeStar_inChart_of_mem (by omega : 2 * n - k ≤ 2 * n) g _ e he hw,
      CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
      cinfLefschetz_inChart, cinfHodgeStar_inChart_of_mem hk g β e he hw,
      altDualLefschetz_of_le hk]
    congr 2
  · simp [cinfDualLefschetz, altDualLefschetz, hk]

theorem cinfLefschetz_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLefschetz g k (cinfConjForm n M k α) =
      cinfConjForm n M (k + 2) (cinfLefschetz g k α) := by
  ext e he w v
  rw [cinfLefschetz_inChart, cinfConjForm_inChart, cinfConjForm_inChart, cinfLefschetz_inChart,
    altLefschetz_apply, altLefschetz_apply]
  change altDomCast (by omega : 2 + k = k + 2)
      (altWedge (g.kahlerForm.inChart e he w) (conjAltForm (α.inChart e he w))) v =
    conjAltForm (altDomCast (by omega : 2 + k = k + 2)
      (altWedge (g.kahlerForm.inChart e he w) (α.inChart e he w))) v
  rw [conjAltForm_apply, altDomCast_apply, altDomCast_apply, ← conjAltForm_apply,
    conjAltForm_altWedge, conjAltForm_eq_self_of_real _ (g.real e he w)]

theorem cinfDualLefschetz_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 2)) :
    cinfDualLefschetz g k (cinfConjForm n M (k + 2) β) =
      cinfConjForm n M k (cinfDualLefschetz g k β) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [cinfDualLefschetz_inChart_of_mem g _ e he hw, cinfConjForm_inChart, cinfConjForm_inChart,
      cinfDualLefschetz_inChart_of_mem g β e he hw, altDualLefschetz_conj _ (g.real e he w)]
  · rw [(cinfDualLefschetz g k (cinfConjForm n M (k + 2) β)).zero_outside e he w hw,
      (cinfConjForm n M k (cinfDualLefschetz g k β)).zero_outside e he w hw]

theorem cinfLefschetz_mem_bidegreeForms {n k p : ℕ} (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfBidegreeForms n M k p) :
    cinfLefschetz g k α ∈ CInfBidegreeForms n M (k + 2) (p + 1) := by
  have hw := cinfWedge_mem_bidegreeForms (by omega : 1 ≤ 2) hp
    (kahlerForm_toCInf_mem_bidegree g) hα
  rw [Nat.add_comm 1 p] at hw
  exact cinfCastDeg_mem_bidegreeForms (by omega : 2 + k = k + 2) hw

theorem cinfDualLefschetz_mem_bidegreeForms {n k p : ℕ} (hp : p ≤ k + 2) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : CInfDifferentialForm n M (k + 2)}
    (hβ : β ∈ CInfBidegreeForms n M (k + 2) p) :
    (p = 0 → cinfDualLefschetz g k β = 0) ∧
    (p = k + 2 → cinfDualLefschetz g k β = 0) ∧
    (1 ≤ p → p ≤ k + 1 → cinfDualLefschetz g k β ∈ CInfBidegreeForms n M k (p - 1)) := by
  by_cases hk : k + 2 ≤ 2 * n
  · by_cases hbound : p ≤ n ∧ k + 2 - p ≤ n
    · have hstar : cinfHodgeStar g (k + 2) β ∈
          CInfBidegreeForms n M (2 * n - (k + 2)) (n - (k + 2 - p)) :=
        cinfHodgeStar_mem_bidegreeForms hk hp g hβ
      have hL : cinfLefschetz g (2 * n - (k + 2)) (cinfHodgeStar g (k + 2) β) ∈
          CInfBidegreeForms n M (2 * n - (k + 2) + 2) (n - (k + 2 - p) + 1) :=
        cinfLefschetz_mem_bidegreeForms (by omega) g hstar
      refine ⟨?_, ?_, ?_⟩
      · intro hp0
        subst hp0
        have hgt : n < (2 * n - (k + 2) + 2) - (n - (k + 2 - 0) + 1) := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M)
          (k := 2 * n - (k + 2) + 2) (p := n - (k + 2 - 0) + 1) (Or.inr hgt)
        rw [hbot, Submodule.mem_bot] at hL
        dsimp only [cinfDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          hL, map_zero, smul_zero]
      · intro hptop
        subst hptop
        have hgt : n < n - (k + 2 - (k + 2)) + 1 := by omega
        have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M)
          (k := 2 * n - (k + 2) + 2) (p := n - (k + 2 - (k + 2)) + 1) (Or.inl hgt)
        rw [hbot, Submodule.mem_bot] at hL
        dsimp only [cinfDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          hL, map_zero, smul_zero]
      · intro hp1 hp2
        have hcast := cinfCastDeg_mem_bidegreeForms
          (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
          (cinfCastDeg_mem_bidegreeForms
            (by omega : 2 * n - (k + 2) + 2 = 2 + (2 * n - (k + 2))) hL)
        have hstar2 := cinfHodgeStar_mem_bidegreeForms (by omega : 2 * n - k ≤ 2 * n)
          (by omega : n - (k + 2 - p) + 1 ≤ 2 * n - k) g hcast
        have hidx : n - (2 * n - k - (n - (k + 2 - p) + 1)) = p - 1 := by omega
        rw [hidx] at hstar2
        dsimp only [cinfDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        exact Submodule.smul_mem _ _ (cinfCastDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : n < p ∨ n < k + 2 - p := by omega
      have hbot := cinfBidegreeForms_eq_bot_of_gt (n := n) (M := M) (k := k + 2) (p := p) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Submodule.zero_mem _⟩
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Submodule.zero_mem _⟩

theorem cinfFormL2Inner_lefschetz_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : CInfDifferentialForm n M k) (β : CInfDifferentialForm n M (k + 2)) :
    cinfFormL2Inner g (k + 2) (cinfLefschetz g k α) β =
      cinfFormL2Inner g k α (cinfDualLefschetz g k β) := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk0 : k ≤ 2 * n := by omega
    rw [cinfFormL2Inner_of_le hk, cinfFormL2Inner_of_le hk0]
    congr 1
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_castDeg, CInfDifferentialForm.inChart_castDeg,
        cinfWedge_inChart, cinfWedge_inChart, cinfLefschetz_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hw,
        cinfHodgeStar_inChart_of_mem hk0 g _ e he hw,
        cinfConjForm_inChart, cinfConjForm_inChart,
        cinfDualLefschetz_inChart_of_mem g β e he hw,
        altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        altWedge_hodgeStar hk0 _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        ← altDualLefschetz_conj _ (g.real e he w),
        altInner_lefschetz_left _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
    · rw [(CInfDifferentialForm.castDeg _ _).zero_outside e he w hw,
        (CInfDifferentialForm.castDeg _ _).zero_outside e he w hw]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, cinfFormL2Inner_zero_right, map_zero,
      cinfFormL2Inner_zero_right]

theorem cinfExtDeriv_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfExtDeriv n M (k + 2) (cinfLefschetz g k α) =
      cinfLefschetz g (k + 1) (cinfExtDeriv n M k α) := by
  dsimp only [cinfLefschetz, LinearMap.coe_mk, AddHom.coe_mk]
  have hclosed : cinfExtDeriv n M 2 (SmoothDifferentialForm.toCInf 2 g.kahlerForm) = 0 := by
    rw [← toCInf_globalExtDeriv, g.closed, map_zero]
  rw [cinfExtDeriv_castDeg, cinfExtDeriv_wedge, hclosed, cinfWedge_zero_left, map_zero, zero_add]
  have hsq : (-1 : ℂ) ^ (2 : ℕ) = 1 := by norm_num
  rw [hsq, one_smul]

theorem cinfDel_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfDel n M (k + 2) (cinfLefschetz g k α) =
      cinfLefschetz g (k + 1) (cinfDel n M k α) := by
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := cinfBidegreeProj n M k p α
      cinfDel n M (k + 2) (cinfLefschetz g k β) =
        cinfLefschetz g (k + 1) (cinfDel n M k β) := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ CInfBidegreeForms n M k p := ⟨α, rfl⟩
    have hLβ : cinfLefschetz g k β ∈ CInfBidegreeForms n M (k + 2) (p + 1) :=
      cinfLefschetz_mem_bidegreeForms hple g hβ
    have hdβ : cinfDel n M k β ∈ CInfBidegreeForms n M (k + 1) (p + 1) := by
      rw [cinfDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : cinfDbar n M k β ∈ CInfBidegreeForms n M (k + 1) p := by
      rw [cinfDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hLd : cinfLefschetz g (k + 1) (cinfDel n M k β) ∈
        CInfBidegreeForms n M (k + 3) (p + 2) :=
      cinfLefschetz_mem_bidegreeForms (by omega) g hdβ
    have hLb : cinfLefschetz g (k + 1) (cinfDbar n M k β) ∈
        CInfBidegreeForms n M (k + 3) (p + 1) :=
      cinfLefschetz_mem_bidegreeForms (by omega) g hbβ
    rw [cinfDel_apply_bidegree (by omega) hLβ, cinfExtDeriv_lefschetz g β,
      cinfExtDeriv_eq_del_add_dbar β, map_add, map_add,
      mem_cinfBidegreeForms_iff_proj_eq.mp hLd, ← mem_cinfBidegreeForms_iff_proj_eq.mp hLb,
      cinfBidegreeProj_comp, ite_eq_right (by omega), add_zero]
  conv_lhs => rw [← sum_cinfBidegreeProj α]
  conv_rhs => rw [← sum_cinfBidegreeProj α]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun p hp ↦ hcomp p hp

theorem cinfDbar_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfDbar n M (k + 2) (cinfLefschetz g k α) =
      cinfLefschetz g (k + 1) (cinfDbar n M k α) := by
  have h1 := cinfExtDeriv_lefschetz g α
  rw [cinfExtDeriv_eq_del_add_dbar, cinfExtDeriv_eq_del_add_dbar, map_add,
    cinfDel_lefschetz g α] at h1
  exact add_left_cancel h1

theorem cinfDualLefschetz_dbarStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M (k + 3)) :
    cinfDualLefschetz g k (cinfDbarStar g (k + 2) β) =
      cinfDbarStar g k (cinfDualLefschetz g (k + 1) β) := by
  by_cases hk : k + 3 ≤ 2 * n
  · have hk2 : k + 2 ≤ 2 * n := by omega
    have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [cinfDualLefschetz, cinfDbarStar]
    simp only [hk, hk2, hk1, ↓reduceDIte, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_neg, map_smul, smul_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g,
      map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      smul_smul, smul_smul]
    have hsignL : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * n - (k + 3) + 1) = 1 := by
      have hev : Even (k + (2 * n - (k + 3) + 1)) := ⟨n - 1, by omega⟩
      rw [← pow_add]; exact hev.neg_one_pow
    have hsignR : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (2 * n - (k + 1)) = 1 := by
      have hev : Even ((k + 1) + (2 * n - (k + 1))) := ⟨n, by omega⟩
      rw [← pow_add]; exact hev.neg_one_pow
    rw [hsignL, hsignR, one_smul, one_smul]
    congr 1
    simp only [cinfCastDeg_castDeg]
    rw [cinfDel_castDeg, cinfDel_lefschetz g (cinfHodgeStar g (k + 3) β)]
    have hmid :
        CInfDifferentialForm.castDeg (by omega : 2 * n - k = 2 * n - (k + 1) + 1)
          (CInfDifferentialForm.castDeg (by omega : 2 * n - (k + 2) + 2 = 2 * n - k)
            (cinfLefschetz g (2 * n - (k + 2))
              (CInfDifferentialForm.castDeg (by omega : 2 * n - (k + 3) + 1 = 2 * n - (k + 2))
                (cinfDel n M (2 * n - (k + 3)) (cinfHodgeStar g (k + 3) β))))) =
          CInfDifferentialForm.castDeg
            (by omega : 2 * n - (k + 3) + 2 + 1 = 2 * n - (k + 1) + 1)
            (cinfLefschetz g (2 * n - (k + 3) + 1)
              (cinfDel n M (2 * n - (k + 3)) (cinfHodgeStar g (k + 3) β))) := by
      ext e he w v
      simp only [CInfDifferentialForm.inChart_castDeg, cinfLefschetz_inChart, altLefschetz_apply,
        altDomCast_apply]
      have hden : (((2 : ℕ).factorial * (2 * n - (k + 2)).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2)
          (Nat.factorial_ne_zero (2 * n - (k + 2)))
      apply mul_left_cancel₀ hden
      have hfac : (((2 : ℕ).factorial * (2 * n - (k + 3) + 1).factorial : ℕ) : ℂ) =
          (((2 : ℕ).factorial * (2 * n - (k + 2)).factorial : ℕ) : ℂ) := by
        have h1 : 2 * n - (k + 3) + 1 = 2 * n - (k + 2) := by omega
        rw [h1]
      rw [altWedge_eq_perm_sum, ← hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr
          (finCongr (by omega : 2 + (2 * n - (k + 2)) = 2 + (2 * n - (k + 3) + 1)))) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    rw [← hmid, cinfHodgeStar_castDeg g, cinfHodgeStar_castDeg g, cinfHodgeStar_castDeg g]
    simp only [cinfCastDeg_castDeg]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) β, map_zero, map_zero, map_zero, map_zero]

/-- **Global `C^∞` Hodge–de Rham Laplacian `Δ_d = d d* + d* d`**. -/
def cinfLaplacianDeRham {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M k
  | 0 => (cinfDStar g 0).comp (cinfExtDeriv n M 0)
  | k + 1 =>
      (cinfExtDeriv n M k).comp (cinfDStar g k) +
        (cinfDStar g (k + 1)).comp (cinfExtDeriv n M (k + 1))

/-- **Global `C^∞` `∂`-Laplacian `Δ_∂ = ∂ ∂* + ∂* ∂`**. -/
def cinfLaplacianDel {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M k
  | 0 => (cinfDelStar g 0).comp (cinfDel n M 0)
  | k + 1 =>
      (cinfDel n M k).comp (cinfDelStar g k) +
        (cinfDelStar g (k + 1)).comp (cinfDel n M (k + 1))

/-- **Global `C^∞` Dolbeault `∂̄`-Laplacian `Δ_{∂̄} = ∂̄ ∂̄* + ∂̄* ∂̄`**. -/
def cinfLaplacianDbar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → CInfDifferentialForm n M k →ₗ[ℂ] CInfDifferentialForm n M k
  | 0 => (cinfDbarStar g 0).comp (cinfDbar n M 0)
  | k + 1 =>
      (cinfDbar n M k).comp (cinfDbarStar g k) +
        (cinfDbarStar g (k + 1)).comp (cinfDbar n M (k + 1))

lemma cinfLaplacianDeRham_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (η : CInfDifferentialForm n M a) :
    cinfLaplacianDeRham g b (CInfDifferentialForm.castDeg h η) =
      CInfDifferentialForm.castDeg h (cinfLaplacianDeRham g a η) := by
  subst h
  rw [cinfCastDeg_rfl, cinfCastDeg_rfl]

/-- **Global `C^∞` Analytic Kähler Identity (degree `1 → 0`)**: `Λ(∂̄ α) = (-i) • ∂* α`. -/
theorem cinf_kahler_identity_dbar_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 1) :
    cinfDualLefschetz g 0 (cinfDbar n M 1 α) = (-Complex.I) • cinfDelStar g 0 α := by
  ext e he w₀ v
  by_cases hw₀ : w₀ ∈ e.target
  · have hclosed : extDeriv (g.kahlerForm.inChart e he) w₀ = 0 := by
      rw [← globalExtDeriv_inChart_of_mem g.kahlerForm e he hw₀, g.closed]; rfl
    obtain ⟨Φ, V, hΦ_cdC, hV_open, h0_V, hΦ_0, hV_sub, hV_detR, hΦ_I, hωt_0, hωt_fd0⟩ :=
      exists_kahler_normal_quadratic e.open_target hw₀ (g.kahlerForm.contDiffOn e he)
        (fun w _ ↦ g.real e he w) (fun w _ ↦ g.oneOne e he w) (g.pos e he hw₀) hclosed
    let ωt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
      fun z ↦ (g.kahlerForm.inChart e he (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)
    let αt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      fun z ↦ (α.inChart e he (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)
    have hα_diff : DifferentiableAt ℝ (α.inChart e he) w₀ :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
    have hΦ_cdR : ContDiff ℝ ω Φ := hΦ_cdC.restrict_scalars ℝ
    have hαt_diff : DifferentiableAt ℝ αt 0 :=
      differentiableAt_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt
    suffices hEq :
        ((cinfDualLefschetz g 0 (cinfDbar n M 1 α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (((-Complex.I) • cinfDelStar g 0 α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) by
      exact congrArg (fun f : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ ↦ f v)
        (compContinuousLinearMap_injective_of_det_ne_zero (hV_detR 0 h0_V) hEq)
    have hdetG0 : (gramMatrix (g.kahlerForm.inChart e he w₀)).det ≠ 0 :=
      (det_gramMatrix_pos _ (g.real e he w₀) (g.oneOne e he w₀) (g.pos e he hw₀)).ne'
    have hLHS :
        ((cinfDualLefschetz g 0 (cinfDbar n M 1 α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        altDualLefschetz (stdKahlerAltForm n) 0 (localDbar αt 0) := by
      rw [cinfDualLefschetz_inChart_of_mem g _ e he hw₀,
        cinfDbar_inChart_of_mem α he hw₀,
        ← altDualLefschetz_compCLM _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V),
        ← hΦ_0, hωt_0, ← localDbar_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt hΦ_I]
    have hRHS :
        (((-Complex.I) • cinfDelStar g 0 α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (-Complex.I) • localDelStarStd αt 0 := by
      rw [CInfDifferentialForm.inChart_smul]
      have hsmul_comp : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
          (c • η).compContinuousLinearMap (fderiv ℝ Φ 0) =
            c • (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ _ ↦ by ext _; rfl
      rw [hsmul_comp]
      congr 1
      by_cases hn : 1 ≤ 2 * n
      · dsimp only [cinfDelStar, localDelStarStd]
        simp only [hn, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hin_neg : ∀ (γ : CInfDifferentialForm n M 0),
            (-γ).inChart e he w₀ = -(γ.inChart e he w₀) := fun _ ↦ rfl
        rw [hin_neg, CInfDifferentialForm.inChart_castDeg]
        have hneg_comp : ∀ (η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
            (-η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              -(η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ ↦ by ext _; rfl
        rw [hneg_comp, altDomCast_compCLM]
        congr 1; congr 1
        rw [cinfHodgeStar_inChart_of_mem (by omega : 2 * n - 1 + 1 ≤ 2 * n) g _ e he hw₀,
          cinfDbar_inChart_of_mem _ he hw₀,
          ← altHodgeStar_compCLM (by omega) _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V)]
        have hstar_diff : DifferentiableAt ℝ ((cinfHodgeStar g 1 α).inChart e he) w₀ :=
          (((cinfHodgeStar g 1 α).contDiffOn e he).contDiffAt
            (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
        rw [← hΦ_0, hωt_0,
          ← localDbar_pullback (by simpa [hΦ_0] using hstar_diff) hΦ_cdR.contDiffAt hΦ_I]
        have hev_star :
            (fun z ↦ ((cinfHodgeStar g 1 α).inChart e he (Φ z)).compContinuousLinearMap
              (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
            fun z ↦ altHodgeStar hn (ωt z) (αt z) := by
          filter_upwards [hV_open.mem_nhds h0_V] with z hz
          have hzU : Φ z ∈ e.target := hV_sub z hz
          have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
            (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
              (g.pos e he hzU)).ne'
          rw [cinfHodgeStar_inChart_of_mem hn g α e he hzU,
            ← altHodgeStar_compCLM hn _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
        rw [localDbar_eq_of_eventuallyEq hev_star,
          (extDeriv_altHodgeStar_eq_const_of_fderiv_zero hn hωt_0 hωt_fd0 hαt_diff).2]
      · dsimp only [cinfDelStar, localDelStarStd]
        simp only [hn, ↓reduceDIte]
        ext _; rfl
    rw [hLHS, hRHS]
    exact flat_kahler_identity_dbar_zero hαt_diff
  · rw [(cinfDualLefschetz g 0 (cinfDbar n M 1 α)).zero_outside e he w₀ hw₀,
      ((-Complex.I) • cinfDelStar g 0 α).zero_outside e he w₀ hw₀]

/-- **Global `C^∞` Analytic Kähler Identity (degree `m + 2 → m + 1`)**:
`[Λ, ∂̄] α = (-i) • ∂* α`. -/
theorem cinf_kahler_identity_dbar_succ {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (m + 2)) :
    cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α) -
      cinfDbar n M m (cinfDualLefschetz g m α) =
      (-Complex.I) • cinfDelStar g (m + 1) α := by
  ext e he w₀ v
  by_cases hw₀ : w₀ ∈ e.target
  · have hclosed : extDeriv (g.kahlerForm.inChart e he) w₀ = 0 := by
      rw [← globalExtDeriv_inChart_of_mem g.kahlerForm e he hw₀, g.closed]; rfl
    obtain ⟨Φ, V, hΦ_cdC, hV_open, h0_V, hΦ_0, hV_sub, hV_detR, hΦ_I, hωt_0, hωt_fd0⟩ :=
      exists_kahler_normal_quadratic e.open_target hw₀ (g.kahlerForm.contDiffOn e he)
        (fun w _ ↦ g.real e he w) (fun w _ ↦ g.oneOne e he w) (g.pos e he hw₀) hclosed
    let ωt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
      fun z ↦ (g.kahlerForm.inChart e he (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)
    let αt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ) :=
      fun z ↦ (α.inChart e he (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)
    have hα_diff : DifferentiableAt ℝ (α.inChart e he) w₀ :=
      ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
    have hΦ_cdR : ContDiff ℝ ω Φ := hΦ_cdC.restrict_scalars ℝ
    have hαt_diff : DifferentiableAt ℝ αt 0 :=
      differentiableAt_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt
    suffices hEq :
        ((cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α) -
          cinfDbar n M m (cinfDualLefschetz g m α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (((-Complex.I) • cinfDelStar g (m + 1) α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) by
      exact congrArg (fun f : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ f v)
        (compContinuousLinearMap_injective_of_det_ne_zero (hV_detR 0 h0_V) hEq)
    have hdetG0 : (gramMatrix (g.kahlerForm.inChart e he w₀)).det ≠ 0 :=
      (det_gramMatrix_pos _ (g.real e he w₀) (g.oneOne e he w₀) (g.pos e he hw₀)).ne'
    have hsub_comp : ∀ (η₁ η₂ : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
        (η₁ - η₂).compContinuousLinearMap (fderiv ℝ Φ 0) =
          η₁.compContinuousLinearMap (fderiv ℝ Φ 0) -
          η₂.compContinuousLinearMap (fderiv ℝ Φ 0) := fun _ _ ↦ by ext _; rfl
    have hLHS1 :
        ((cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α)).inChart e he w₀
          ).compContinuousLinearMap (fderiv ℝ Φ 0) =
        altDualLefschetz (stdKahlerAltForm n) (m + 1) (localDbar αt 0) := by
      rw [cinfDualLefschetz_inChart_of_mem g _ e he hw₀,
        cinfDbar_inChart_of_mem α he hw₀,
        ← altDualLefschetz_compCLM _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V),
        ← hΦ_0, hωt_0, ← localDbar_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt hΦ_I]
    have hLHS2 :
        ((cinfDbar n M m (cinfDualLefschetz g m α)).inChart e he w₀
          ).compContinuousLinearMap (fderiv ℝ Φ 0) =
        localDbar (fun z ↦ altDualLefschetz (stdKahlerAltForm n) m (αt z)) 0 := by
      have hlam_diff : DifferentiableAt ℝ ((cinfDualLefschetz g m α).inChart e he) w₀ :=
        (((cinfDualLefschetz g m α).contDiffOn e he).contDiffAt
          (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
      rw [cinfDbar_inChart_of_mem _ he hw₀, ← hΦ_0,
        ← localDbar_pullback (by simpa [hΦ_0] using hlam_diff) hΦ_cdR.contDiffAt hΦ_I]
      have hev_lam :
          (fun z ↦ ((cinfDualLefschetz g m α).inChart e he (Φ z)).compContinuousLinearMap
            (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
          fun z ↦ altDualLefschetz (ωt z) m (αt z) := by
        filter_upwards [hV_open.mem_nhds h0_V] with z hz
        have hzU : Φ z ∈ e.target := hV_sub z hz
        have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
          (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
            (g.pos e he hzU)).ne'
        rw [cinfDualLefschetz_inChart_of_mem g α e he hzU,
          ← altDualLefschetz_compCLM _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
      rw [localDbar_eq_of_eventuallyEq hev_lam,
        localDbar_altDualLefschetz_eq_const_of_fderiv_zero hωt_0 hωt_fd0 hαt_diff]
    have hRHS :
        (((-Complex.I) • cinfDelStar g (m + 1) α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (-Complex.I) • localDelStarStd αt 0 := by
      rw [CInfDifferentialForm.inChart_smul]
      have hsmul_comp : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
          (c • η).compContinuousLinearMap (fderiv ℝ Φ 0) =
            c • (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ _ ↦ by ext _; rfl
      rw [hsmul_comp]
      congr 1
      by_cases hm : m + 2 ≤ 2 * n
      · dsimp only [cinfDelStar, localDelStarStd]
        simp only [hm, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hin_neg : ∀ (γ : CInfDifferentialForm n M (m + 1)),
            (-γ).inChart e he w₀ = -(γ.inChart e he w₀) := fun _ ↦ rfl
        rw [hin_neg, CInfDifferentialForm.inChart_castDeg]
        have hneg_comp : ∀ (η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
            (-η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              -(η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ ↦ by ext _; rfl
        rw [hneg_comp, altDomCast_compCLM]
        congr 1; congr 1
        rw [cinfHodgeStar_inChart_of_mem (by omega : 2 * n - (m + 2) + 1 ≤ 2 * n) g _ e he hw₀,
          cinfDbar_inChart_of_mem _ he hw₀,
          ← altHodgeStar_compCLM (by omega) _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V)]
        have hstar_diff : DifferentiableAt ℝ ((cinfHodgeStar g (m + 2) α).inChart e he) w₀ :=
          (((cinfHodgeStar g (m + 2) α).contDiffOn e he).contDiffAt
            (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
        rw [← hΦ_0, hωt_0,
          ← localDbar_pullback (by simpa [hΦ_0] using hstar_diff) hΦ_cdR.contDiffAt hΦ_I]
        have hev_star :
            (fun z ↦ ((cinfHodgeStar g (m + 2) α).inChart e he (Φ z)).compContinuousLinearMap
              (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
            fun z ↦ altHodgeStar hm (ωt z) (αt z) := by
          filter_upwards [hV_open.mem_nhds h0_V] with z hz
          have hzU : Φ z ∈ e.target := hV_sub z hz
          have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
            (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
              (g.pos e he hzU)).ne'
          rw [cinfHodgeStar_inChart_of_mem hm g α e he hzU,
            ← altHodgeStar_compCLM hm _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
        rw [localDbar_eq_of_eventuallyEq hev_star,
          (extDeriv_altHodgeStar_eq_const_of_fderiv_zero hm hωt_0 hωt_fd0 hαt_diff).2]
      · dsimp only [cinfDelStar, localDelStarStd]
        simp only [hm, ↓reduceDIte]
        ext _; rfl
    have hin_sub : ∀ (γ₁ γ₂ : CInfDifferentialForm n M (m + 1)),
        (γ₁ - γ₂).inChart e he w₀ = γ₁.inChart e he w₀ - γ₂.inChart e he w₀ := fun _ _ ↦ rfl
    rw [hin_sub, hsub_comp, hLHS1, hLHS2, hRHS]
    exact flat_kahler_identity_dbar_succ hαt_diff
  · rw [(cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α) -
      cinfDbar n M m (cinfDualLefschetz g m α)).zero_outside e he w₀ hw₀,
      ((-Complex.I) • cinfDelStar g (m + 1) α).zero_outside e he w₀ hw₀]

/-- **Conjugate Global `C^∞` Analytic Kähler Identity (degree `1 → 0`)**:
`Λ(∂ α) = i • ∂̄* α`. -/
theorem cinf_kahler_identity_del_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 1) :
    cinfDualLefschetz g 0 (cinfDel n M 1 α) = Complex.I • cinfDbarStar g 0 α := by
  have h := congrArg (cinfConjForm n M 0)
    (cinf_kahler_identity_dbar_zero g (cinfConjForm n M 1 α))
  rw [← cinfDualLefschetz_conj, cinfConjForm_dbar, cinfConjForm_involutive,
    cinfConjForm_smul_complex, cinfConjForm_delStar, cinfConjForm_involutive] at h
  simpa using h

/-- **Conjugate Global `C^∞` Analytic Kähler Identity (degree `m + 2 → m + 1`)**:
`[Λ, ∂] α = i • ∂̄* α`. -/
theorem cinf_kahler_identity_del_succ {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (m + 2)) :
    cinfDualLefschetz g (m + 1) (cinfDel n M (m + 2) α) -
      cinfDel n M m (cinfDualLefschetz g m α) =
      Complex.I • cinfDbarStar g (m + 1) α := by
  have h := congrArg (cinfConjForm n M (m + 1))
    (cinf_kahler_identity_dbar_succ g (cinfConjForm n M (m + 2) α))
  rw [map_sub, ← cinfDualLefschetz_conj, cinfConjForm_dbar, cinfConjForm_dbar,
    ← cinfDualLefschetz_conj, cinfConjForm_involutive, cinfConjForm_smul_complex,
    cinfConjForm_delStar, cinfConjForm_involutive] at h
  simpa using h

theorem cinfDbar_delStar_anticomm_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 0) :
    cinfDelStar g 0 (cinfDbar n M 0 α) = 0 := by
  have h := cinf_kahler_identity_dbar_zero g (cinfDbar n M 0 α)
  rw [cinfDbar_sq α, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem cinfDbar_delStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    cinfDbar n M k (cinfDelStar g k α) + cinfDelStar g (k + 1) (cinfDbar n M (k + 1) α) = 0 := by
  suffices h : (-Complex.I) •
      (cinfDbar n M k (cinfDelStar g k α) + cinfDelStar g (k + 1) (cinfDbar n M (k + 1) α)) = 0 from
    (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [smul_add, ← map_smul]
  cases k with
  | zero =>
    rw [← cinf_kahler_identity_dbar_zero g α, ← cinf_kahler_identity_dbar_succ g (cinfDbar n M 1 α),
      cinfDbar_sq α, map_zero]
    abel
  | succ m =>
    rw [← cinf_kahler_identity_dbar_succ g α,
      ← cinf_kahler_identity_dbar_succ g (cinfDbar n M (m + 2) α),
      cinfDbar_sq α, map_zero, map_sub, cinfDbar_sq (cinfDualLefschetz g m α)]
    abel

theorem cinfDel_dbarStar_anticomm_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 0) :
    cinfDbarStar g 0 (cinfDel n M 0 α) = 0 := by
  have h := cinf_kahler_identity_del_zero g (cinfDel n M 0 α)
  rw [cinfDel_sq α, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

theorem cinfDel_dbarStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    cinfDel n M k (cinfDbarStar g k α) + cinfDbarStar g (k + 1) (cinfDel n M (k + 1) α) = 0 := by
  suffices h : Complex.I •
      (cinfDel n M k (cinfDbarStar g k α) + cinfDbarStar g (k + 1) (cinfDel n M (k + 1) α)) = 0 from
    (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [smul_add, ← map_smul]
  cases k with
  | zero =>
    rw [← cinf_kahler_identity_del_zero g α, ← cinf_kahler_identity_del_succ g (cinfDel n M 1 α),
      cinfDel_sq α, map_zero]
    abel
  | succ m =>
    rw [← cinf_kahler_identity_del_succ g α,
      ← cinf_kahler_identity_del_succ g (cinfDel n M (m + 2) α),
      cinfDel_sq α, map_zero, map_sub, cinfDel_sq (cinfDualLefschetz g m α)]
    abel

/-- **Fundamental `C^∞` Kähler Laplacian Equality (`Δ_∂ = Δ_{∂̄}`)** in every degree `k`. -/
theorem cinfLaplacianDel_eq_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLaplacianDel g k α = cinfLaplacianDbar g k α := by
  apply sub_eq_zero.mp
  suffices h : (-Complex.I) • (cinfLaplacianDel g k α - cinfLaplacianDbar g k α) = 0 from
    (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hnegI_sub : ∀ x y : CInfDifferentialForm n M k,
      (-Complex.I) • (x - y) = (-Complex.I) • x + Complex.I • y := fun x y ↦ by
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  rw [hnegI_sub]
  match k with
  | 0 =>
    dsimp only [cinfLaplacianDel, cinfLaplacianDbar, LinearMap.comp_apply]
    have hanti : cinfDbar n M 1 (cinfDel n M 0 α) + cinfDel n M 1 (cinfDbar n M 0 α) = 0 :=
      (add_comm _ _).trans (cinfDel_dbar_add_dbar_del α)
    rw [← cinf_kahler_identity_dbar_zero g (cinfDel n M 0 α),
      ← cinf_kahler_identity_del_zero g (cinfDbar n M 0 α), ← map_add, hanti, map_zero]
  | 1 =>
    dsimp only [cinfLaplacianDel, cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [smul_add, smul_add,
      ← map_smul (cinfDel n M 0) (-Complex.I) (cinfDelStar g 0 α),
      ← map_smul (cinfDbar n M 0) Complex.I (cinfDbarStar g 0 α),
      ← cinf_kahler_identity_dbar_zero g α,
      ← cinf_kahler_identity_dbar_succ g (cinfDel n M 1 α),
      ← cinf_kahler_identity_del_zero g α,
      ← cinf_kahler_identity_del_succ g (cinfDbar n M 1 α)]
    have hsum :
        cinfDel n M 0 (cinfDualLefschetz g 0 (cinfDbar n M 1 α)) +
        (cinfDualLefschetz g 1 (cinfDbar n M 2 (cinfDel n M 1 α)) -
          cinfDbar n M 0 (cinfDualLefschetz g 0 (cinfDel n M 1 α))) +
        (cinfDbar n M 0 (cinfDualLefschetz g 0 (cinfDel n M 1 α)) +
        (cinfDualLefschetz g 1 (cinfDel n M 2 (cinfDbar n M 1 α)) -
          cinfDel n M 0 (cinfDualLefschetz g 0 (cinfDbar n M 1 α)))) =
        cinfDualLefschetz g 1
          (cinfDel n M 2 (cinfDbar n M 1 α) + cinfDbar n M 2 (cinfDel n M 1 α)) := by
      rw [map_add]; abel
    rw [hsum, cinfDel_dbar_add_dbar_del α, map_zero]
  | m + 2 =>
    dsimp only [cinfLaplacianDel, cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [smul_add, smul_add,
      ← map_smul (cinfDel n M (m + 1)) (-Complex.I) (cinfDelStar g (m + 1) α),
      ← map_smul (cinfDbar n M (m + 1)) Complex.I (cinfDbarStar g (m + 1) α),
      ← cinf_kahler_identity_dbar_succ g α,
      ← cinf_kahler_identity_dbar_succ g (cinfDel n M (m + 2) α),
      ← cinf_kahler_identity_del_succ g α,
      ← cinf_kahler_identity_del_succ g (cinfDbar n M (m + 2) α),
      map_sub, map_sub]
    have hsum :
        cinfDel n M (m + 1) (cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α)) -
          cinfDel n M (m + 1) (cinfDbar n M m (cinfDualLefschetz g m α)) +
        (cinfDualLefschetz g (m + 2) (cinfDbar n M (m + 3) (cinfDel n M (m + 2) α)) -
          cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) (cinfDel n M (m + 2) α))) +
        (cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) (cinfDel n M (m + 2) α)) -
          cinfDbar n M (m + 1) (cinfDel n M m (cinfDualLefschetz g m α)) +
        (cinfDualLefschetz g (m + 2) (cinfDel n M (m + 3) (cinfDbar n M (m + 2) α)) -
          cinfDel n M (m + 1) (cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) α)))) =
        cinfDualLefschetz g (m + 2)
          (cinfDel n M (m + 3) (cinfDbar n M (m + 2) α) +
            cinfDbar n M (m + 3) (cinfDel n M (m + 2) α)) -
        (cinfDel n M (m + 1) (cinfDbar n M m (cinfDualLefschetz g m α)) +
          cinfDbar n M (m + 1) (cinfDel n M m (cinfDualLefschetz g m α))) := by
      rw [map_add]; abel
    rw [hsum, cinfDel_dbar_add_dbar_del α,
      cinfDel_dbar_add_dbar_del (cinfDualLefschetz g m α), map_zero, sub_self]

/-- **Fundamental `C^∞` Kähler Laplacian Theorem (`Δ_d = Δ_∂ + Δ_{∂̄} = 2 Δ_{∂̄} = 2 Δ_∂`)**. -/
theorem cinfLaplacianDeRham_eq_two_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLaplacianDeRham g k α = cinfLaplacianDel g k α + cinfLaplacianDbar g k α ∧
    cinfLaplacianDeRham g k α = (2 : ℂ) • cinfLaplacianDbar g k α ∧
    cinfLaplacianDeRham g k α = (2 : ℂ) • cinfLaplacianDel g k α := by
  have hsum : cinfLaplacianDeRham g k α =
      cinfLaplacianDel g k α + cinfLaplacianDbar g k α := by
    cases k with
    | zero =>
      dsimp only [cinfLaplacianDeRham, cinfLaplacianDel, cinfLaplacianDbar, LinearMap.comp_apply]
      rw [cinfExtDeriv_eq_del_add_dbar, cinfDStar_eq_delStar_add_dbarStar, map_add, map_add,
        cinfDbar_delStar_anticomm_zero g α, cinfDel_dbarStar_anticomm_zero g α, add_zero,
        zero_add (cinfDbarStar g 0 (cinfDbar n M 0 α))]
    | succ k =>
      dsimp only [cinfLaplacianDeRham, cinfLaplacianDel, cinfLaplacianDbar,
        LinearMap.add_apply, LinearMap.comp_apply]
      rw [cinfDStar_eq_delStar_add_dbarStar, cinfExtDeriv_eq_del_add_dbar, map_add, map_add,
        cinfExtDeriv_eq_del_add_dbar, cinfDStar_eq_delStar_add_dbarStar, map_add, map_add]
      have hrearr :
          (cinfDel n M k (cinfDelStar g k α) + cinfDel n M k (cinfDbarStar g k α) +
            (cinfDbar n M k (cinfDelStar g k α) + cinfDbar n M k (cinfDbarStar g k α))) +
          (cinfDelStar g (k + 1) (cinfDel n M (k + 1) α) +
            cinfDelStar g (k + 1) (cinfDbar n M (k + 1) α) +
            (cinfDbarStar g (k + 1) (cinfDel n M (k + 1) α) +
              cinfDbarStar g (k + 1) (cinfDbar n M (k + 1) α))) =
          (cinfDel n M k (cinfDelStar g k α) +
            cinfDelStar g (k + 1) (cinfDel n M (k + 1) α)) +
          (cinfDbar n M k (cinfDbarStar g k α) +
            cinfDbarStar g (k + 1) (cinfDbar n M (k + 1) α)) +
          (cinfDel n M k (cinfDbarStar g k α) +
            cinfDbarStar g (k + 1) (cinfDel n M (k + 1) α)) +
          (cinfDbar n M k (cinfDelStar g k α) +
            cinfDelStar g (k + 1) (cinfDbar n M (k + 1) α)) := by
        abel
      rw [hrearr, cinfDel_dbarStar_anticomm g α, cinfDbar_delStar_anticomm g α,
        add_zero, add_zero]
  have hEq := cinfLaplacianDel_eq_dbar g α
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, hEq, ← two_smul ℂ]
  · rw [hsum, ← hEq, ← two_smul ℂ]

/-- `Δ_{∂̄}` preserves `(p, k - p)`-bidegree and commutes with `cinfBidegreeProj`. -/
theorem cinfLaplacianDbar_comm_bidegreeProj {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfBidegreeProj n M k p (cinfLaplacianDbar g k α) =
      cinfLaplacianDbar g k (cinfBidegreeProj n M k p α) := by
  have hmem : ∀ (r : ℕ), r ≤ k → ∀ {β : CInfDifferentialForm n M k},
      β ∈ CInfBidegreeForms n M k r →
      cinfLaplacianDbar g k β ∈ CInfBidegreeForms n M k r := by
    intro r hr β hβ
    have h2 : cinfDbarStar g k (cinfDbar n M k β) ∈ CInfBidegreeForms n M k r := by
      have hd : cinfDbar n M k β ∈ CInfBidegreeForms n M (k + 1) r := by
        rw [cinfDbar_apply_bidegree hr hβ]; exact ⟨_, rfl⟩
      exact (cinfDbarStar_mem_bidegreeForms (by omega) g hd).2 hr
    cases k with
    | zero => exact h2
    | succ m =>
      have h1 : cinfDbar n M m (cinfDbarStar g m β) ∈ CInfBidegreeForms n M (m + 1) r := by
        by_cases hrm : r ≤ m
        · have hs := (cinfDbarStar_mem_bidegreeForms hr g hβ).2 hrm
          rw [cinfDbar_apply_bidegree hrm hs]; exact ⟨_, rfl⟩
        · have htop : r = m + 1 := by omega
          rw [(cinfDbarStar_mem_bidegreeForms hr g hβ).1 htop, map_zero]
          exact Submodule.zero_mem _
      exact Submodule.add_mem _ h1 h2
  have hpure : ∀ r ∈ Finset.range (k + 1),
      cinfBidegreeProj n M k p (cinfLaplacianDbar g k (cinfBidegreeProj n M k r α)) =
        cinfLaplacianDbar g k (cinfBidegreeProj n M k p (cinfBidegreeProj n M k r α)) := by
    intro r hr
    have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hL : cinfLaplacianDbar g k (cinfBidegreeProj n M k r α) ∈ CInfBidegreeForms n M k r :=
      hmem r hle ⟨α, rfl⟩
    rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hL, cinfBidegreeProj_comp, cinfBidegreeProj_comp]
    by_cases hpr : p = r
    · subst hpr; simp [mem_cinfBidegreeForms_iff_proj_eq.mp hL]
    · simp [hpr]
  conv_lhs => rw [← sum_cinfBidegreeProj α]
  conv_rhs => rw [← sum_cinfBidegreeProj α]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun r hr ↦ hpure r hr

/-- `Δ_d` commutes with `cinfBidegreeProj`. -/
theorem cinfLaplacianDeRham_comm_bidegreeProj {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfBidegreeProj n M k p (cinfLaplacianDeRham g k α) =
      cinfLaplacianDeRham g k (cinfBidegreeProj n M k p α) := by
  rw [(cinfLaplacianDeRham_eq_two_dbar g _).2.1, (cinfLaplacianDeRham_eq_two_dbar g _).2.1,
    map_smul, cinfLaplacianDbar_comm_bidegreeProj g α]

theorem cinfLaplacianDbar_comm_dualLefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 2)) :
    cinfDualLefschetz g k (cinfLaplacianDbar g (k + 2) α) =
      cinfLaplacianDbar g k (cinfDualLefschetz g k α) := by
  cases k with
  | zero =>
    dsimp only [cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [map_add, cinf_kahler_identity_dbar_zero g (cinfDbarStar g 1 α),
      cinfDualLefschetz_dbarStar g (cinfDbar n M 2 α)]
    have h2' : cinfDualLefschetz g 1 (cinfDbar n M 2 α) =
        cinfDbar n M 0 (cinfDualLefschetz g 0 α) + (-Complex.I) • cinfDelStar g 1 α :=
      eq_add_of_sub_eq' (cinf_kahler_identity_dbar_succ g α)
    rw [h2', map_add, map_smul]
    have hanti := cinfDelStar_dbarStar_anticomm g α
    calc
      (-Complex.I) • cinfDelStar g 0 (cinfDbarStar g 1 α) +
        (cinfDbarStar g 0 (cinfDbar n M 0 (cinfDualLefschetz g 0 α)) +
          (-Complex.I) • cinfDbarStar g 0 (cinfDelStar g 1 α))
        = cinfDbarStar g 0 (cinfDbar n M 0 (cinfDualLefschetz g 0 α)) +
          (-Complex.I) • (cinfDelStar g 0 (cinfDbarStar g 1 α) +
            cinfDbarStar g 0 (cinfDelStar g 1 α)) := by rw [smul_add]; abel
      _ = cinfDbarStar g 0 (cinfDbar n M 0 (cinfDualLefschetz g 0 α)) := by
          rw [hanti, smul_zero, add_zero]
  | succ m =>
    dsimp only [cinfLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [map_add, cinfDualLefschetz_dbarStar g (cinfDbar n M (m + 3) α)]
    have h1' : cinfDualLefschetz g (m + 1) (cinfDbar n M (m + 2) (cinfDbarStar g (m + 2) α)) =
        cinfDbar n M m (cinfDualLefschetz g m (cinfDbarStar g (m + 2) α)) +
          (-Complex.I) • cinfDelStar g (m + 1) (cinfDbarStar g (m + 2) α) :=
      eq_add_of_sub_eq' (cinf_kahler_identity_dbar_succ g (cinfDbarStar g (m + 2) α))
    have h2' : cinfDualLefschetz g (m + 2) (cinfDbar n M (m + 3) α) =
        cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) α) +
          (-Complex.I) • cinfDelStar g (m + 2) α :=
      eq_add_of_sub_eq' (cinf_kahler_identity_dbar_succ g α)
    rw [h1', cinfDualLefschetz_dbarStar g α, h2', map_add, map_smul]
    have hanti := cinfDelStar_dbarStar_anticomm g α
    calc
      cinfDbar n M m (cinfDbarStar g m (cinfDualLefschetz g (m + 1) α)) +
        (-Complex.I) • cinfDelStar g (m + 1) (cinfDbarStar g (m + 2) α) +
        (cinfDbarStar g (m + 1) (cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) α)) +
          (-Complex.I) • cinfDbarStar g (m + 1) (cinfDelStar g (m + 2) α))
        = (cinfDbar n M m (cinfDbarStar g m (cinfDualLefschetz g (m + 1) α)) +
            cinfDbarStar g (m + 1) (cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) α))) +
          (-Complex.I) • (cinfDelStar g (m + 1) (cinfDbarStar g (m + 2) α) +
            cinfDbarStar g (m + 1) (cinfDelStar g (m + 2) α)) := by rw [smul_add]; abel
      _ = cinfDbar n M m (cinfDbarStar g m (cinfDualLefschetz g (m + 1) α)) +
          cinfDbarStar g (m + 1) (cinfDbar n M (m + 1) (cinfDualLefschetz g (m + 1) α)) := by
          rw [hanti, smul_zero, add_zero]

theorem cinfLaplacianDeRham_comm_dualLefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 2)) :
    cinfDualLefschetz g k (cinfLaplacianDeRham g (k + 2) α) =
      cinfLaplacianDeRham g k (cinfDualLefschetz g k α) := by
  rw [(cinfLaplacianDeRham_eq_two_dbar g _).2.1, (cinfLaplacianDeRham_eq_two_dbar g _).2.1,
    map_smul, cinfLaplacianDbar_comm_dualLefschetz g α]

private lemma cinfDStar_extDeriv_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (η : CInfDifferentialForm n M a) :
    CInfDifferentialForm.castDeg h.symm
      (cinfDStar g b (cinfExtDeriv n M b (CInfDifferentialForm.castDeg h η))) =
      cinfDStar g a (cinfExtDeriv n M a η) := by
  subst h
  rw [cinfCastDeg_rfl, cinfCastDeg_rfl]

theorem cinfHodgeStar_laplacianDeRham {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfHodgeStar g k (cinfLaplacianDeRham g k α) =
      cinfLaplacianDeRham g (2 * n - k) (cinfHodgeStar g k α) := by
  have hpow_compl : ∀ m : ℕ, m ≤ 2 * n → (-1 : ℂ) ^ (2 * n - m) = (-1 : ℂ) ^ m := by
    intro m hm
    have hev : Even ((2 * n - m) + m) := ⟨n, by omega⟩
    have h1 : (-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m = 1 := by rw [← pow_add]; exact hev.neg_one_pow
    have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : ℂ) ^ (2 * n - m) = (-1 : ℂ) ^ (2 * n - m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) := by
        rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ (2 * n - m) * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ m := by ring
      _ = (-1 : ℂ) ^ m := by rw [h1, one_mul]
  have hstar_dstar : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (β : CInfDifferentialForm n M (a + 1)),
      cinfHodgeStar g a (cinfDStar g a β) =
        (-((-1 : ℂ) ^ a)) •
          CInfDifferentialForm.castDeg (by omega : 2 * n - (a + 1) + 1 = 2 * n - a)
            (cinfExtDeriv n M (2 * n - (a + 1)) (cinfHodgeStar g (a + 1) β)) := by
    intro a ha β
    dsimp only [cinfDStar]
    simp only [ha, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g, ← neg_smul]
    have hsign : (-1 : ℂ) ^ (2 * n - (a + 1) + 1) = (-1 : ℂ) ^ a := by
      have h1 : 2 * n - (a + 1) + 1 = 2 * n - a := by omega
      rw [h1, hpow_compl a (by omega)]
    rw [hsign]
  have hdstar_star : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (γ : CInfDifferentialForm n M a),
      cinfDStar g (2 * n - (a + 1))
          (CInfDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - (a + 1) + 1)
            (cinfHodgeStar g a γ)) =
        (-((-1 : ℂ) ^ a)) •
          CInfDifferentialForm.castDeg (by omega : 2 * n - (a + 1) = 2 * n - (a + 1))
            (cinfHodgeStar g (a + 1) (cinfExtDeriv n M a γ)) := by
    intro a ha γ
    have ha' : 2 * n - (a + 1) + 1 ≤ 2 * n := by omega
    dsimp only [cinfDStar]
    simp only [ha', ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega) (by omega) g γ, map_smul,
      cinfExtDeriv_castDeg, map_smul, cinfHodgeStar_castDeg g, map_smul, ← neg_smul,
      cinfCastDeg_castDeg]
  have hpart1 : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (γ : CInfDifferentialForm n M a),
      cinfHodgeStar g a (cinfDStar g a (cinfExtDeriv n M a γ)) =
        CInfDifferentialForm.castDeg (by omega : 2 * n - (a + 1) + 1 = 2 * n - a)
          (cinfExtDeriv n M (2 * n - (a + 1))
            (cinfDStar g (2 * n - (a + 1))
              (CInfDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - (a + 1) + 1)
                (cinfHodgeStar g a γ)))) := by
    intro a ha γ
    rw [hstar_dstar a ha (cinfExtDeriv n M a γ), hdstar_star a ha γ, map_smul, map_smul,
      cinfExtDeriv_castDeg, cinfCastDeg_castDeg]
  have hpart2 : ∀ (b : ℕ) (hb : b + 1 ≤ 2 * n) (γ : CInfDifferentialForm n M (b + 1)),
      cinfHodgeStar g (b + 1) (cinfExtDeriv n M b (cinfDStar g b γ)) =
        cinfDStar g (2 * n - (b + 1))
          (cinfExtDeriv n M (2 * n - (b + 1)) (cinfHodgeStar g (b + 1) γ)) := by
    intro b hb γ
    have hc_ne : (-((-1 : ℂ) ^ b)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero b (by norm_num))
    have h1 := hdstar_star b hb (cinfDStar g b γ)
    rw [hstar_dstar b hb γ, map_smul, map_smul] at h1
    rw [cinfCastDeg_castDeg, cinfCastDeg_rfl, cinfCastDeg_rfl] at h1
    exact (smul_right_injective _ hc_ne h1).symm
  cases k with
  | zero =>
    by_cases hn : 1 ≤ 2 * n
    · have h2n : 2 * n - 0 = (2 * n - 1) + 1 := by omega
      have hcast_lap := cinfLaplacianDeRham_castDeg g h2n (cinfHodgeStar g 0 α)
      have hLHS : cinfHodgeStar g 0 (cinfLaplacianDeRham g 0 α) =
          CInfDifferentialForm.castDeg h2n.symm
            (cinfExtDeriv n M (2 * n - 1)
              (cinfDStar g (2 * n - 1)
                (CInfDifferentialForm.castDeg h2n (cinfHodgeStar g 0 α)))) :=
        hpart1 0 hn α
      have htop0 : cinfExtDeriv n M ((2 * n - 1) + 1)
          (CInfDifferentialForm.castDeg h2n (cinfHodgeStar g 0 α)) = 0 :=
        cinfDifferentialForm_eq_zero_of_gt (by omega) _
      have hRHS_cast : cinfLaplacianDeRham g ((2 * n - 1) + 1)
          (CInfDifferentialForm.castDeg h2n (cinfHodgeStar g 0 α)) =
          cinfExtDeriv n M (2 * n - 1)
            (cinfDStar g (2 * n - 1)
              (CInfDifferentialForm.castDeg h2n (cinfHodgeStar g 0 α))) := by
        dsimp only [cinfLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
        rw [htop0, map_zero, add_zero]
      rw [hRHS_cast] at hcast_lap
      have hfinal := congrArg (CInfDifferentialForm.castDeg h2n.symm) hcast_lap
      rw [cinfCastDeg_castDeg, cinfCastDeg_rfl] at hfinal
      rw [hLHS, hfinal]
    · have hn0 : n = 0 := by omega
      subst hn0
      change cinfHodgeStar g 0 (cinfDStar g 0 (cinfExtDeriv 0 M 0 α)) =
        cinfDStar g 0 (cinfExtDeriv 0 M 0 (cinfHodgeStar g 0 α))
      have h0 : cinfExtDeriv 0 M 0 α = 0 := cinfDifferentialForm_eq_zero_of_gt (by omega) _
      have h0' : cinfExtDeriv 0 M 0 (cinfHodgeStar g 0 α) = 0 :=
        cinfDifferentialForm_eq_zero_of_gt (by omega) _
      rw [h0, h0', map_zero, map_zero]
  | succ b =>
    by_cases htop : b + 1 = 2 * n
    · have h0 : cinfExtDeriv n M (b + 1) α = 0 :=
        cinfDifferentialForm_eq_zero_of_gt (by omega) _
      have hsub0 : 2 * n - (b + 1) = 0 := by omega
      conv_lhs => dsimp only [cinfLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [h0, map_zero, add_zero, hpart2 b hk α]
      have hlap_eq := cinfLaplacianDeRham_castDeg g hsub0 (cinfHodgeStar g (b + 1) α)
      have h1 := cinfDStar_extDeriv_castDeg g hsub0 (cinfHodgeStar g (b + 1) α)
      rw [← h1]
      change CInfDifferentialForm.castDeg hsub0.symm
          (cinfLaplacianDeRham g 0
            (CInfDifferentialForm.castDeg hsub0 (cinfHodgeStar g (b + 1) α))) = _
      rw [hlap_eq, cinfCastDeg_castDeg, cinfCastDeg_rfl]
    · have hb2 : (b + 1) + 1 ≤ 2 * n := by omega
      have hsub : 2 * n - (b + 1) = (2 * n - (b + 2)) + 1 := by omega
      conv_lhs => dsimp only [cinfLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [map_add, hpart2 b hk α, hpart1 (b + 1) hb2 α]
      have hlap_cast := cinfLaplacianDeRham_castDeg g hsub (cinfHodgeStar g (b + 1) α)
      have hfinal := congrArg (CInfDifferentialForm.castDeg hsub.symm) hlap_cast
      rw [cinfCastDeg_castDeg, cinfCastDeg_rfl] at hfinal
      rw [← hfinal]
      dsimp only [cinfLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [map_add]
      refine Eq.trans ?_ (add_comm _ _)
      congr 1
      exact (cinfDStar_extDeriv_castDeg g hsub (cinfHodgeStar g (b + 1) α)).symm

private lemma cinfLefschetz_eq_star_dualLefschetz_star {n k : ℕ} (hk : k + 2 ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : CInfDifferentialForm n M k) :
    cinfLefschetz g k β =
      ((-1 : ℂ) ^ k) •
        CInfDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 2)) = k + 2)
          (cinfHodgeStar g (2 * n - (k + 2))
            (cinfDualLefschetz g (2 * n - (k + 2))
              (CInfDifferentialForm.castDeg (by omega : 2 * n - k = (2 * n - (k + 2)) + 2)
                (cinfHodgeStar g k β)))) := by
  have hk' : (2 * n - (k + 2)) + 2 ≤ 2 * n := by omega
  dsimp only [cinfDualLefschetz]
  simp only [hk', ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, map_smul]
  rw [cinfHodgeStar_castDeg_hodgeStar_helper (by omega : k ≤ 2 * n) (by omega) g β]
  have hcast_w :
      CInfDifferentialForm.castDeg
          (by omega : 2 + (2 * n - (2 * n - (k + 2) + 2)) = 2 * n - (2 * n - (k + 2)))
          (CInfDifferentialForm.castDeg
            (by omega : 2 * n - (2 * n - (k + 2) + 2) + 2 = 2 + (2 * n - (2 * n - (k + 2) + 2)))
            (cinfLefschetz g (2 * n - (2 * n - (k + 2) + 2))
              (((-1 : ℂ) ^ k) • CInfDifferentialForm.castDeg
                (by omega : k = 2 * n - (2 * n - (k + 2) + 2)) β))) =
      ((-1 : ℂ) ^ k) •
        CInfDifferentialForm.castDeg (by omega : k + 2 = 2 * n - (2 * n - (k + 2)))
          (cinfLefschetz g k β) := by
    rw [map_smul, map_smul, map_smul]
    congr 1
    ext e he w v
    simp only [CInfDifferentialForm.inChart_castDeg, cinfLefschetz_inChart, altLefschetz_apply,
      altDomCast_apply]
    have hden : (((2 : ℕ).factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2) (Nat.factorial_ne_zero k)
    apply mul_left_cancel₀ hden
    have hfac : (((2 : ℕ).factorial * (2 * n - (2 * n - (k + 2) + 2)).factorial : ℕ) : ℂ) =
        (((2 : ℕ).factorial * k.factorial : ℕ) : ℂ) := by
      have hk1 : 2 * n - (2 * n - (k + 2) + 2) = k := by omega
      rw [hk1]
    rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
    refine Fintype.sum_equiv (Equiv.permCongr
        (finCongr (by omega : 2 + (2 * n - (2 * n - (k + 2) + 2)) = 2 + k))) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
  rw [hcast_w, map_smul, map_smul, map_smul, map_smul,
    cinfHodgeStar_castDeg g (by omega : k + 2 = 2 * n - (2 * n - (k + 2))) (cinfLefschetz g k β),
    cinfCastDeg_castDeg, cinfCastDeg_rfl, cinfHodgeStar_hodgeStar hk g (cinfLefschetz g k β),
    smul_smul, smul_smul, smul_smul]
  have hsign :
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * n - (k + 2)) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 2) = 1 := by
    have hev : Even (k + (2 * n - (k + 2)) + k + (k + 2)) := ⟨n + k, by omega⟩
    rw [← pow_add, ← pow_add, ← pow_add]
    exact hev.neg_one_pow
  rw [hsign, one_smul]

theorem cinfLaplacianDeRham_comm_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M k) :
    cinfLefschetz g k (cinfLaplacianDeRham g k α) =
      cinfLaplacianDeRham g (k + 2) (cinfLefschetz g k α) := by
  by_cases hk : k + 2 ≤ 2 * n
  · rw [cinfLefschetz_eq_star_dualLefschetz_star hk g (cinfLaplacianDeRham g k α),
      cinfLefschetz_eq_star_dualLefschetz_star hk g α,
      cinfHodgeStar_laplacianDeRham (by omega : k ≤ 2 * n) g α,
      ← cinfLaplacianDeRham_castDeg g (by omega : 2 * n - k = (2 * n - (k + 2)) + 2),
      cinfLaplacianDeRham_comm_dualLefschetz g _,
      cinfHodgeStar_laplacianDeRham (by omega : 2 * n - (k + 2) ≤ 2 * n) g _,
      ← cinfLaplacianDeRham_castDeg g (by omega : 2 * n - (2 * n - (k + 2)) = k + 2),
      map_smul]
  · rw [cinfDifferentialForm_eq_zero_of_gt (by omega) (cinfLefschetz g k _),
      cinfDifferentialForm_eq_zero_of_gt (by omega) (cinfLaplacianDeRham g (k + 2) _)]

/-- **Space of Global `C^∞` Harmonic `k`-Forms `ℋ^k_{C^∞}(M, g) = ker Δ_d`**. -/
def CInfHarmonicForms {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) : Submodule ℂ (CInfDifferentialForm n M k) :=
  LinearMap.ker (cinfLaplacianDeRham g k)

theorem cinfFormL2Inner_laplacianDeRham_self_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 0) :
    cinfFormL2Inner g 0 (cinfLaplacianDeRham g 0 α) α =
      cinfFormL2Inner g 1 (cinfExtDeriv n M 0 α) (cinfExtDeriv n M 0 α) := by
  dsimp [cinfLaplacianDeRham]
  rw [← cinfFormL2Inner_conj_symm g _ α, ← cinfFormL2Inner_extDeriv_left g α _,
    cinfFormL2Inner_conj_symm]

theorem cinfFormL2Inner_laplacianDeRham_self_succ {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    cinfFormL2Inner g (k + 1) (cinfLaplacianDeRham g (k + 1) α) α =
      cinfFormL2Inner g k (cinfDStar g k α) (cinfDStar g k α) +
      cinfFormL2Inner g (k + 2) (cinfExtDeriv n M (k + 1) α) (cinfExtDeriv n M (k + 1) α) := by
  dsimp [cinfLaplacianDeRham]
  rw [cinfFormL2Inner_add_left, cinfFormL2Inner_extDeriv_left g (cinfDStar g k α) α]
  congr 1
  rw [← cinfFormL2Inner_conj_symm g _ α, ← cinfFormL2Inner_extDeriv_left g α _,
    cinfFormL2Inner_conj_symm]

theorem cinfHarmonicDeRham_zero_iff {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M 0) :
    α ∈ CInfHarmonicForms g 0 ↔ cinfExtDeriv n M 0 α = 0 := by
  rw [CInfHarmonicForms, LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := cinfFormL2Inner_laplacianDeRham_self_zero g α
    rw [h, cinfFormL2Inner_zero_left] at h0
    exact (cinfFormL2Inner_self_eq_zero_iff g (cinfExtDeriv n M 0 α)).mp h0.symm
  · intro h
    dsimp [cinfLaplacianDeRham]
    rw [h, map_zero]

theorem cinfHarmonicDeRham_succ_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : CInfDifferentialForm n M (k + 1)) :
    α ∈ CInfHarmonicForms g (k + 1) ↔
      cinfExtDeriv n M (k + 1) α = 0 ∧ cinfDStar g k α = 0 := by
  rw [CInfHarmonicForms, LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := congrArg Complex.re (cinfFormL2Inner_laplacianDeRham_self_succ g α)
    rw [h, cinfFormL2Inner_zero_left, Complex.zero_re, Complex.add_re] at h0
    have hn1 := cinfFormL2Inner_self_nonneg g (cinfDStar g k α)
    have hn2 := cinfFormL2Inner_self_nonneg g (cinfExtDeriv n M (k + 1) α)
    refine ⟨?_, ?_⟩
    · by_contra hne; linarith [cinfFormL2Inner_self_pos g hne]
    · by_contra hne; linarith [cinfFormL2Inner_self_pos g hne]
  · rintro ⟨hd, hdstar⟩
    dsimp [cinfLaplacianDeRham]
    rw [hd, hdstar, map_zero, map_zero, add_zero]

lemma cinfHarmonicDeRham_closed {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfExtDeriv n M k α = 0 := by
  cases k with
  | zero => exact (cinfHarmonicDeRham_zero_iff g α).mp hα
  | succ k => exact ((cinfHarmonicDeRham_succ_iff g α).mp hα).1

theorem cinfHarmonicDeRham_eq_harmonicDbar_and_del {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    CInfHarmonicForms g k = LinearMap.ker (cinfLaplacianDbar g k) ∧
    CInfHarmonicForms g k = LinearMap.ker (cinfLaplacianDel g k) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  constructor
  · ext α
    simp only [CInfHarmonicForms, LinearMap.mem_ker,
      (cinfLaplacianDeRham_eq_two_dbar g α).2.1, smul_eq_zero, h2, false_or]
  · ext α
    simp only [CInfHarmonicForms, LinearMap.mem_ker,
      (cinfLaplacianDeRham_eq_two_dbar g α).2.2, smul_eq_zero, h2, false_or]

lemma cinfBidegreeProj_mem_cinfHarmonicForms {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfBidegreeProj n M k p α ∈ CInfHarmonicForms g k := by
  rw [CInfHarmonicForms, LinearMap.mem_ker, ← cinfLaplacianDeRham_comm_bidegreeProj g α,
    show cinfLaplacianDeRham g k α = 0 from hα, map_zero]

/-- **Harmonic `(p, k - p)`-Submodule `ℋ^{p, k - p}_{C^∞}(M, g) ≤ ℋ^k_{C^∞}(M, g)`**. -/
def CInfHarmonicBidegree {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k p : ℕ) :
    Submodule ℂ (CInfHarmonicForms g k) :=
  (CInfBidegreeForms n M k p).comap (CInfHarmonicForms g k).subtype

/-- **`C^∞` Harmonic Hodge Decomposition**:
`ℋ^k_{C^∞}(M, g) = ⨁_{p : ℕ} ℋ^{p, k - p}_{C^∞}(M, g)`! -/
theorem isInternal_cinfHarmonicBidegree {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    DirectSum.IsInternal (CInfHarmonicBidegree g k) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro p
    rw [Submodule.disjoint_def]
    intro α hαp hαsup
    apply Subtype.ext
    have hfix : cinfBidegreeProj n M k p α.val = α.val :=
      mem_cinfBidegreeForms_iff_proj_eq.mp hαp
    have hkill : cinfBidegreeProj n M k p α.val = 0 := by
      have hle : (⨆ (j : ℕ) (_ : j ≠ p), CInfHarmonicBidegree g k j) ≤
          LinearMap.ker ((cinfBidegreeProj n M k p).comp (CInfHarmonicForms g k).subtype) := by
        refine iSup₂_le fun j hjp ↦ ?_
        intro β hβ
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        change cinfBidegreeProj n M k p β.val = 0
        have hβ' : β.val ∈ CInfBidegreeForms n M k j := hβ
        rw [← mem_cinfBidegreeForms_iff_proj_eq.mp hβ', cinfBidegreeProj_comp]
        simp [Ne.symm hjp]
      exact hle hαsup
    exact hfix.symm.trans hkill
  · rw [eq_top_iff]
    intro α _
    let comp : ℕ → CInfHarmonicForms g k := fun p ↦
      ⟨cinfBidegreeProj n M k p α.val, cinfBidegreeProj_mem_cinfHarmonicForms g α.prop⟩
    have hsum : ∑ p ∈ Finset.range (k + 1), comp p = α := by
      apply Subtype.ext
      have hval : (∑ p ∈ Finset.range (k + 1), comp p).val =
          ∑ p ∈ Finset.range (k + 1), cinfBidegreeProj n M k p α.val :=
        map_sum (CInfHarmonicForms g k).subtype comp (Finset.range (k + 1))
      rw [hval, sum_cinfBidegreeProj α.val]
    rw [← hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.mem_iSup_of_mem p (show (comp p).val ∈ CInfBidegreeForms n M k p from ⟨α.val, rfl⟩)

theorem cinfConjForm_mem_cinfHarmonicForms {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfConjForm n M k α ∈ CInfHarmonicForms g k := by
  rw [CInfHarmonicForms, LinearMap.mem_ker] at hα ⊢
  cases k with
  | zero =>
    dsimp only [cinfLaplacianDeRham, LinearMap.comp_apply] at hα ⊢
    rw [cinfExtDeriv_conjForm, ← cinfConjForm_dStar, hα, map_zero]
  | succ k =>
    dsimp only [cinfLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply] at hα ⊢
    rw [← cinfConjForm_dStar, cinfExtDeriv_conjForm, cinfExtDeriv_conjForm, ← cinfConjForm_dStar,
      ← map_add, hα, map_zero]

/-- **Hodge Conjugation Symmetry on `C^∞` Harmonic Forms**: `conj(ℋ^{p, k - p}) ⊆ ℋ^{k - p, p}`. -/
theorem cinfConjForm_mem_cinfHarmonicBidegree {n k p : ℕ} (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfHarmonicForms g k}
    (hα : α ∈ CInfHarmonicBidegree g k p) :
    (⟨cinfConjForm n M k α.val, cinfConjForm_mem_cinfHarmonicForms g α.prop⟩ :
        CInfHarmonicForms g k) ∈ CInfHarmonicBidegree g k (k - p) :=
  cinfConjForm_mem_bidegreeForms hp hα

/-- Canonical `ℂ`-linear map `ℋ^k_{C^∞}(M, g) →ₗ[ℂ] H^k_{dR,C^∞}(M, ℂ)`. -/
def cinfHarmonicToCInfDeRham {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    CInfHarmonicForms g k →ₗ[ℂ] CInfDeRhamCohomology n M k where
  toFun α := cinfDeRhamClass α.val (cinfHarmonicDeRham_closed g α.prop)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Injectivity of `ℋ^k_{C^∞}(M, g) ↪ H^k_{dR,C^∞}(M, ℂ)`** (every cohomology class has at most
one `C^∞` harmonic representative). -/
theorem cinfHarmonicToCInfDeRham_injective {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    Function.Injective (cinfHarmonicToCInfDeRham g k) := by
  rw [injective_iff_map_eq_zero]
  intro α h0
  cases k with
  | zero =>
    change (Submodule.Quotient.mk _ : CInfDeRhamCohomology n M 0) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero, CInfExactForms, Submodule.mem_bot] at h0
    have hv : α.val = 0 := congrArg Subtype.val h0
    exact Subtype.ext hv
  | succ k =>
    change (Submodule.Quotient.mk _ : CInfDeRhamCohomology n M (k + 1)) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨η, hη⟩ := h0
    have hdstar : cinfDStar g k α.val = 0 := ((cinfHarmonicDeRham_succ_iff g α.val).mp α.prop).2
    have hinner : cinfFormL2Inner g (k + 1) α.val α.val = 0 := by
      have hEq : cinfExtDeriv n M k η = α.val := hη
      calc
        cinfFormL2Inner g (k + 1) α.val α.val
          = cinfFormL2Inner g (k + 1) (cinfExtDeriv n M k η) α.val := by rw [hEq]
        _ = cinfFormL2Inner g k η (cinfDStar g k α.val) := cinfFormL2Inner_extDeriv_left g η α.val
        _ = 0 := by rw [hdstar, cinfFormL2Inner_zero_right]
    exact Subtype.ext ((cinfFormL2Inner_self_eq_zero_iff g α.val).mp hinner)

theorem cinfLefschetz_mem_cinfHarmonicDeRham {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M k}
    (hα : α ∈ CInfHarmonicForms g k) :
    cinfLefschetz g k α ∈ CInfHarmonicForms g (k + 2) := by
  rw [CInfHarmonicForms, LinearMap.mem_ker, ← cinfLaplacianDeRham_comm_lefschetz g α,
    show cinfLaplacianDeRham g k α = 0 from hα, map_zero]

theorem cinfDualLefschetz_mem_cinfHarmonicDeRham {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : CInfDifferentialForm n M (k + 2)}
    (hα : α ∈ CInfHarmonicForms g (k + 2)) :
    cinfDualLefschetz g k α ∈ CInfHarmonicForms g k := by
  rw [CInfHarmonicForms, LinearMap.mem_ker, ← cinfLaplacianDeRham_comm_dualLefschetz g α,
    show cinfLaplacianDeRham g (k + 2) α = 0 from hα, map_zero]

-- === SECTION 3: Local Euclidean Coordinate Representation and Scalar-Principal-Symbol Weitzenböck Formula ===

/-- Canonical `ℝ`-linear homeomorphism `EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ)`
identifying `(x_0, y_0, …, x_{n-1}, y_{n-1})` with `(x_0 + i y_0, …, x_{n-1} + i y_{n-1})`. -/
def eucRealCoordEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ) :=
  (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).toContinuousLinearEquiv.trans (realCoordEquiv n)

lemma eucRealCoordEquiv_single (n : ℕ) (a : Fin (2 * n)) :
    eucRealCoordEquiv n (EuclideanSpace.single a (1 : ℝ)) = stdRealBasis n a := by
  change realCoordEquiv n (EuclideanSpace.single a (1 : ℝ)).ofLp = stdRealBasis n a
  rw [stdRealBasis_eq_realCoordEquiv_single]
  congr 1

/-- `eucRealCoordEquiv n` preserves Lebesgue volume with exact constant `1`. -/
theorem measurePreserving_eucRealCoordEquiv (n : ℕ) :
    MeasurePreserving (eucRealCoordEquiv n) volume volume :=
  (measurePreserving_realCoordEquiv n).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 * n)))

/-- Finite-dimensional complex Hilbert space `ℂ^{\binom{2n}{k}}` indexing alternating `k`-forms
on `Fin n → ℂ` by strictly increasing `k`-tuples `Fin k ↪o Fin (2 * n)`. -/
abbrev AltFiber (n k : ℕ) := EuclideanSpace ℂ (Fin k ↪o Fin (2 * n))

/-- Standard real basis alternating `k`-form `e^{I_0} ∧ ⋯ ∧ e^{I_{k-1}}` dual to `I`. -/
def altBasisForm (n k : ℕ) (I : Fin k ↪o Fin (2 * n)) : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  exteriorPowerToAlt n k
    ((Pi.basisFun ℝ (Fin (2 * n))).exteriorPower k (Set.powersetCard.ofFinEmbEquiv I))

lemma altBasisForm_conj (n k : ℕ) (I : Fin k ↪o Fin (2 * n)) :
    conjAltForm (altBasisForm n k I) = altBasisForm n k I :=
  conjAltForm_exteriorPowerToAlt _

open Classical in
lemma altBasisForm_apply_orderEmb (n k : ℕ) (I J : Fin k ↪o Fin (2 * n)) :
    altBasisForm n k I (stdRealBasis n ∘ J) = if I = J then 1 else 0 := by
  dsimp only [altBasisForm]
  rw [exteriorPowerToAlt_basis_apply, Equiv.symm_apply_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hex : ∃ σ : Equiv.Perm (Fin k),
        (I : Fin k → Fin (2 * n)) = (I : Fin k → Fin (2 * n)) ∘ σ :=
      ⟨1, rfl⟩
    simp only [hex, ↓reduceDIte, ↓reduceIte]
    have h1 : hex.choose = 1 := by
      apply Equiv.ext; intro r
      exact I.injective (congrFun hex.choose_spec r).symm
    rw [h1]; simp
  · have hnot : ¬ ∃ σ : Equiv.Perm (Fin k),
        (J : Fin k → Fin (2 * n)) = (I : Fin k → Fin (2 * n)) ∘ σ := by
      rintro ⟨σ, hσ⟩
      apply hIJ
      have hset : Set.powersetCard.ofFinEmbEquiv I = Set.powersetCard.ofFinEmbEquiv J := by
        apply Subtype.ext
        ext a
        have hI_mem := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (Set.powersetCard.ofFinEmbEquiv I) a
        have hJ_mem := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (Set.powersetCard.ofFinEmbEquiv J) a
        rw [Equiv.symm_apply_apply] at hI_mem hJ_mem
        change a ∈ Set.powersetCard.ofFinEmbEquiv I ↔ a ∈ Set.powersetCard.ofFinEmbEquiv J
        rw [← hI_mem, ← hJ_mem]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨σ.symm r, by simp [hσ]⟩
        · rintro ⟨r, rfl⟩; exact ⟨σ r, by simp [hσ]⟩
      exact Set.powersetCard.ofFinEmbEquiv.injective hset
    simp [hnot, hIJ]

lemma alt_eq_sum_altBasisForm {n k : ℕ} (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    η = ∑ I : Fin k ↪o Fin (2 * n), η (stdRealBasis n ∘ I) • altBasisForm n k I := by
  apply alt_ext_on_stdRealBasis
  intro J
  rw [ContinuousAlternatingMap.sum_apply]
  by_cases hinj : Function.Injective J
  · let sJ : Set.powersetCard (Fin (2 * n)) k :=
      ⟨Finset.univ.image J, by
        change (Finset.univ.image J).card = k
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    let I₀ : Fin k ↪o Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm sJ
    have hex : ∃ σ : Equiv.Perm (Fin k), J = I₀ ∘ σ := by
      have hmem : ∀ i : Fin k, J i ∈ Set.range I₀ :=
        fun i ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sJ (J i)).mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      let g : Fin k → Fin k := fun i ↦ (hmem i).choose
      have hg_spec : ∀ i, I₀ (g i) = J i := fun i ↦ (hmem i).choose_spec
      have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
        hinj ((hg_spec i₁).symm.trans (congrArg I₀ h |>.trans (hg_spec i₂)))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
        funext fun i ↦ (hg_spec i).symm⟩
    obtain ⟨σ, hσ⟩ := hex
    rw [Finset.sum_eq_single I₀]
    · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altBasisForm,
        exteriorPowerToAlt_basis_apply, Equiv.symm_apply_apply]
      have hex' : ∃ τ : Equiv.Perm (Fin k), J = (I₀ : Fin k → Fin (2 * n)) ∘ τ := ⟨σ, hσ⟩
      simp only [hex', ↓reduceDIte]
      have hch : hex'.choose = σ := by
        apply Equiv.ext; intro r
        exact I₀.injective ((congrFun hex'.choose_spec r).symm.trans (congrFun hσ r))
      rw [hch]
      have hJ : stdRealBasis n ∘ J = (stdRealBasis n ∘ I₀) ∘ σ := by
        funext r; exact congrArg (stdRealBasis n) (congrFun hσ r)
      rw [hJ]
      change η.toAlternatingMap ((stdRealBasis n ∘ I₀) ∘ σ) =
        η (stdRealBasis n ∘ I₀) * ((Equiv.Perm.sign σ : ℤ) : ℂ)
      rw [η.toAlternatingMap.map_perm _ σ, Units.smul_def, zsmul_eq_mul, mul_comm]
      rfl
    · intro I _ hne
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altBasisForm,
        exteriorPowerToAlt_basis_apply, Equiv.symm_apply_apply]
      have hnot : ¬ ∃ τ : Equiv.Perm (Fin k), J = (I : Fin k → Fin (2 * n)) ∘ τ := by
        rintro ⟨τ, hτ⟩
        apply hne
        have hset : Set.powersetCard.ofFinEmbEquiv I = sJ := by
          apply Subtype.ext
          ext a
          have hI_mem := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (Set.powersetCard.ofFinEmbEquiv I) a
          rw [Equiv.symm_apply_apply] at hI_mem
          change a ∈ Set.powersetCard.ofFinEmbEquiv I ↔ a ∈ sJ
          rw [← hI_mem]
          change a ∈ Set.range I ↔ a ∈ Finset.univ.image J
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, rfl⟩; exact ⟨τ.symm r, by simp [hτ]⟩
          · rintro ⟨r, rfl⟩; exact ⟨τ r, by simp [hτ]⟩
        exact Set.powersetCard.ofFinEmbEquiv.injective
          (hset.trans (Equiv.apply_symm_apply _ _).symm)
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_univ I₀)).elim
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin k, J i = J j ∧ i ≠ j := by
      by_contra hall; push Not at hall; exact hinj hall
    rw [η.map_eq_zero_of_eq (stdRealBasis n ∘ J) (congrArg (stdRealBasis n) hij) hne]
    symm
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      (altBasisForm n k I).map_eq_zero_of_eq (stdRealBasis n ∘ J)
        (congrArg (stdRealBasis n) hij) hne, mul_zero]

/-- **Canonical `ℂ`-Linear Hilbert Coordinate Isomorphism**
`((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) ≃L[ℂ] AltFiber n k`, sending `η` to its basis coefficients
`I ↦ η (stdRealBasis n ∘ I)` on strictly increasing `k`-tuples `I : Fin k ↪o Fin (2 * n)`. -/
def altCoordEquiv (n k : ℕ) : ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) ≃L[ℂ] AltFiber n k where
  toFun η := (WithLp.equiv 2 (Fin k ↪o Fin (2 * n) → ℂ)).symm
    (fun I : Fin k ↪o Fin (2 * n) ↦ η (fun j ↦ stdRealBasis n (I j)))
  invFun c := ∑ I : Fin k ↪o Fin (2 * n), c.ofLp I • altBasisForm n k I
  map_add' _ _ := by ext I; rfl
  map_smul' _ _ := by ext I; rfl
  left_inv η := (alt_eq_sum_altBasisForm η).symm
  right_inv c := by
    classical
    ext I
    change (∑ J : Fin k ↪o Fin (2 * n), c.ofLp J • altBasisForm n k J) (stdRealBasis n ∘ I) =
      c.ofLp I
    rw [ContinuousAlternatingMap.sum_apply]
    rw [Finset.sum_eq_single I]
    · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altBasisForm_apply_orderEmb]
      simp
    · intro J _ hJI
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altBasisForm_apply_orderEmb,
        ite_eq_right hJI, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ I)).elim
  continuous_toFun :=
    (WithLp.linearEquiv 2 ℂ (Fin k ↪o Fin (2 * n) → ℂ)).toContinuousLinearEquiv.symm.continuous.comp
      (continuous_pi fun I ↦
        (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (fun j ↦ stdRealBasis n (I j))).continuous)
  continuous_invFun := by
    let invL : AltFiber n k →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
      { toFun := fun c ↦ ∑ I : Fin k ↪o Fin (2 * n), c.ofLp I • altBasisForm n k I
        map_add' := fun c₁ c₂ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ add_smul (c₁.ofLp I) (c₂.ofLp I) _
        map_smul' := fun r c ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun I _ ↦ mul_smul r (c.ofLp I) _ }
    exact invL.continuous_of_finiteDimensional

@[simp]
lemma altCoordEquiv_apply {n k : ℕ} (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (I : Fin k ↪o Fin (2 * n)) :
    (altCoordEquiv n k η).ofLp I = η (fun j ↦ stdRealBasis n (I j)) :=
  rfl

lemma altCoordEquiv_symm_apply {n k : ℕ} (c : AltFiber n k) :
    (altCoordEquiv n k).symm c = ∑ I : Fin k ↪o Fin (2 * n), c.ofLp I • altBasisForm n k I :=
  rfl

/-- First Euclidean partial derivative `∂_a u(x) = D u(x)(e_a)` on `EuclideanSpace ℝ (Fin m)`. -/
def eucPartialDeriv {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Fin m) (u : EuclideanSpace ℝ (Fin m) → V) (x : EuclideanSpace ℝ (Fin m)) : V :=
  fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))

/-- Second Euclidean partial derivative `∂_a ∂_b u(x)` on `EuclideanSpace ℝ (Fin m)`. -/
def eucSecondPartialDeriv {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : Fin m) (u : EuclideanSpace ℝ (Fin m) → V) (x : EuclideanSpace ℝ (Fin m)) : V :=
  eucPartialDeriv a (eucPartialDeriv b u) x

/-- Local Euclidean coordinate representation of a `C^∞` `k`-form in a holomorphic chart `e`. -/
def cinfFormInEucChart (n k : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (α : CInfDifferentialForm n M k) : EuclideanSpace ℝ (Fin (2 * n)) → AltFiber n k :=
  fun x ↦ altCoordEquiv n k (α.inChart e he (eucRealCoordEquiv n x))

section EucCalcHelpers

/-- Continuous `ℝ`-bilinear evaluation `(A, v) ↦ A v` for `ℂ`-linear CLMs. -/
private def clmEvalR (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] :
    (V →L[ℂ] W) →L[ℝ] V →L[ℝ] W :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦ A.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1
    fun A v ↦ by simpa using A.le_opNorm v

/-- Bounded `ℝ`-bilinear composition `(A, B) ↦ A.comp B` for `ℂ`-linear CLMs. -/
private lemma isBoundedBilinearMap_clmComp {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] :
    IsBoundedBilinearMap ℝ (fun p : (V →L[ℂ] W) × (U →L[ℂ] V) ↦ p.1.comp p.2) where
  add_left _ _ _ := by ext u; simp
  smul_left _ _ _ := by ext u; simp
  add_right _ _ _ := by ext u; simp
  smul_right _ _ _ := by ext u; simp
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using A.opNorm_comp_le B⟩

private lemma contDiffOn_clm_comp {E U V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : Set E} {f : E → (V →L[ℂ] W)} {g : E → (U →L[ℂ] V)}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x).comp (g x)) s :=
  (isBoundedBilinearMap_clmComp (U := U) (V := V) (W := W)).contDiff.comp_contDiffOn
    (hf.prodMk hg)

private lemma differentiableAt_clm_apply {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : E → (V →L[ℂ] W)} {u : E → V} {x : E}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ A y (u y)) x := by
  have hcomp : (fun y ↦ A y (u y)) =
      (fun p : (V →L[ℂ] W) × V ↦ clmEvalR V W p.1 p.2) ∘ fun y ↦ (A y, u y) := rfl
  rw [hcomp]
  exact (((clmEvalR V W).isBoundedBilinearMap.hasFDerivAt (A x, u x)).comp x
    (hA.hasFDerivAt.prodMk hu.hasFDerivAt)).differentiableAt

private lemma eucPartialDeriv_contDiffOn {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin m) → V} (hu : ContDiffOn ℝ ∞ u U) (a : Fin m) :
    ContDiffOn ℝ ∞ (eucPartialDeriv a u) U := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ u U) U := hu.fderivWithin hU.uniqueDiffOn (by simp)
  have hev : ContDiffOn ℝ ∞
      (fun x ↦ (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single a (1 : ℝ)))
        (fderivWithin ℝ u U x)) U :=
    (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd
  exact hev.congr fun x hx ↦ by
    change eucPartialDeriv a u x = fderivWithin ℝ u U x (EuclideanSpace.single a (1 : ℝ))
    rw [eucPartialDeriv, fderivWithin_of_isOpen hU hx]

private lemma eucPartialDeriv_congr_of_eventuallyEq {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : EuclideanSpace ℝ (Fin m) → V}
    {x : EuclideanSpace ℝ (Fin m)} (h : u =ᶠ[𝓝 x] v) (a : Fin m) :
    eucPartialDeriv a u x = eucPartialDeriv a v x := by
  dsimp only [eucPartialDeriv]
  rw [h.fderiv_eq]

private lemma eucPartialDeriv_add {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : EuclideanSpace ℝ (Fin m) → V}
    {x : EuclideanSpace ℝ (Fin m)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (a : Fin m) :
    eucPartialDeriv a (fun y ↦ u y + v y) x = eucPartialDeriv a u x + eucPartialDeriv a v x := by
  dsimp only [eucPartialDeriv]
  change (fderiv ℝ (u + v) x) (EuclideanSpace.single a (1 : ℝ)) = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply]

private lemma eucPartialDeriv_sum {m : ℕ} {ι : Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin m) → V} {x : EuclideanSpace ℝ (Fin m)}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) (a : Fin m) :
    eucPartialDeriv a (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, eucPartialDeriv a (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [eucPartialDeriv]
  | insert i s hi ih =>
    have hfun : (fun y ↦ ∑ j ∈ insert i s, u j y) = fun y ↦ u i y + ∑ j ∈ s, u j y :=
      funext fun y ↦ Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi, eucPartialDeriv_add
      (hu i (Finset.mem_insert_self i s))
      (DifferentiableAt.fun_sum fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

private lemma eucPartialDeriv_const_clm {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {u : EuclideanSpace ℝ (Fin m) → V} {x : EuclideanSpace ℝ (Fin m)}
    (hu : DifferentiableAt ℝ u x) (a : Fin m) :
    eucPartialDeriv a (fun y ↦ L (u y)) x = L (eucPartialDeriv a u x) := by
  dsimp only [eucPartialDeriv]
  change (fderiv ℝ (⇑L ∘ u) x) (EuclideanSpace.single a (1 : ℝ)) = _
  rw [(L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma eucPartialDeriv_clm_apply {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : EuclideanSpace ℝ (Fin m) → (V →L[ℂ] W)} {u : EuclideanSpace ℝ (Fin m) → V}
    {x : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x)
    (a : Fin m) :
    eucPartialDeriv a (fun y ↦ A y (u y)) x =
      (eucPartialDeriv a A x) (u x) + A x (eucPartialDeriv a u x) := by
  have hcomp : (fun y ↦ A y (u y)) =
      (fun p : (V →L[ℂ] W) × V ↦ clmEvalR V W p.1 p.2) ∘ fun y ↦ (A y, u y) := rfl
  have hhas := ((clmEvalR V W).isBoundedBilinearMap.hasFDerivAt (A x, u x)).comp x
    (hA.hasFDerivAt.prodMk hu.hasFDerivAt)
  dsimp only [eucPartialDeriv]
  rw [hcomp, hhas.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, clmEvalR, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact add_comm _ _

/-- **Schwarz Symmetry of Euclidean Second Partial Derivatives** for `C^2` functions. -/
theorem eucSecondPartialDeriv_comm {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : EuclideanSpace ℝ (Fin m) → V}
    {x : EuclideanSpace ℝ (Fin m)} (hu : ContDiffAt ℝ 2 u x) (a b : Fin m) :
    eucSecondPartialDeriv a b u x = eucSecondPartialDeriv b a u x := by
  have hsym := hu.isSymmSndFDerivAt (by simp)
  have hfd_cd : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x := hfd_cd.differentiableAt (by simp)
  have h1 : eucSecondPartialDeriv a b u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single b (1 : ℝ)) := by
    dsimp only [eucSecondPartialDeriv, eucPartialDeriv]
    have hev := ((ContinuousLinearMap.apply ℝ V (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
      x hfd_diff.hasFDerivAt).fderiv
    exact congrArg (fun L ↦ L (EuclideanSpace.single a (1 : ℝ))) hev
  have h2 : eucSecondPartialDeriv b a u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single b (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ)) := by
    dsimp only [eucSecondPartialDeriv, eucPartialDeriv]
    have hev := ((ContinuousLinearMap.apply ℝ V (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp
      x hfd_diff.hasFDerivAt).fderiv
    exact congrArg (fun L ↦ L (EuclideanSpace.single b (1 : ℝ))) hev
  rw [h1, h2]
  exact hsym.eq (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))

end EucCalcHelpers

/-- Constant `ℂ`-linear wedge operator `E_a : AltFiber n k →L[ℂ] AltFiber n (k + 1)`
representing `η ↦ dx_a ∧ η` in Euclidean fiber coordinates. -/
private def altWedgeRealCoordCLM (n k : ℕ) (a : Fin (2 * n)) :
    AltFiber n k →L[ℂ] AltFiber n (k + 1) :=
  let L : AltFiber n k →ₗ[ℂ] AltFiber n (k + 1) :=
    { toFun := fun u ↦ altCoordEquiv n (k + 1)
        (altDomCast (by omega : 1 + k = k + 1)
          (altWedge (realCoordOneForm a) ((altCoordEquiv n k).symm u)))
      map_add' := fun u₁ u₂ ↦ by rw [map_add, altWedge_add_right, map_add, map_add]
      map_smul' := fun c u ↦ by
        rw [map_smul, altWedge_smul_right, altDomCast_smul_complex, map_smul]; rfl }
  L.toContinuousLinearMap

private lemma altWedgeRealCoordCLM_apply (n k : ℕ) (a : Fin (2 * n))
    (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altWedgeRealCoordCLM n k a (altCoordEquiv n k η) =
      altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
        (altWedge (realCoordOneForm a) η)) := by
  change altCoordEquiv n (k + 1) (altDomCast (by omega : 1 + k = k + 1)
      (altWedge (realCoordOneForm a) ((altCoordEquiv n k).symm (altCoordEquiv n k η)))) = _
  rw [(altCoordEquiv n k).symm_apply_apply]

/-- Pointwise `ℂ`-linear Hodge star operator `S_k(ω₀) : AltFiber n k →L[ℂ] AltFiber n (2 * n - k)`
for `k ≤ 2 * n`. -/
private def altHodgeStarFiberCLM (n k : ℕ) (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    AltFiber n k →L[ℂ] AltFiber n (2 * n - k) :=
  let L : AltFiber n k →ₗ[ℂ] AltFiber n (2 * n - k) :=
    { toFun := fun u ↦ altCoordEquiv n (2 * n - k)
        (altHodgeStar hk ω₀ ((altCoordEquiv n k).symm u))
      map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c u ↦ by rw [map_smul, map_smul, map_smul]; rfl }
  L.toContinuousLinearMap

private lemma altHodgeStarFiberCLM_apply (n k : ℕ) (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altHodgeStarFiberCLM n k hk ω₀ (altCoordEquiv n k η) =
      altCoordEquiv n (2 * n - k) (altHodgeStar hk ω₀ η) := by
  change altCoordEquiv n (2 * n - k)
      (altHodgeStar hk ω₀ ((altCoordEquiv n k).symm (altCoordEquiv n k η))) = _
  rw [(altCoordEquiv n k).symm_apply_apply]

/-- Degree-cast `ℂ`-linear equivalence on `AltFiber`. -/
private def altFiberCastCLM {n a b : ℕ} (h : a = b) :
    AltFiber n a →L[ℂ] AltFiber n b :=
  let L : AltFiber n a →ₗ[ℂ] AltFiber n b :=
    { toFun := fun u ↦ altCoordEquiv n b (altDomCast h ((altCoordEquiv n a).symm u))
      map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c u ↦ by rw [map_smul, altDomCast_smul_complex, map_smul]; rfl }
  L.toContinuousLinearMap

private lemma altFiberCastCLM_apply {n a b : ℕ} (h : a = b)
    (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altFiberCastCLM h (altCoordEquiv n a η) = altCoordEquiv n b (altDomCast h η) := by
  change altCoordEquiv n b (altDomCast h ((altCoordEquiv n a).symm (altCoordEquiv n a η))) = _
  rw [(altCoordEquiv n a).symm_apply_apply]

/-- Smoothness of `x ↦ altHodgeStarFiberCLM n k hk (ω_e(x))` on `U_e`. -/
private lemma contDiffOn_altHodgeStarFiberCLM {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) :
    ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
        altHodgeStarFiberCLM n k hk (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)))
      ((eucRealCoordEquiv n) ⁻¹' e.target) := by
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) := (eucRealCoordEquiv n) ⁻¹' e.target
  let ωf : EuclideanSpace ℝ (Fin (2 * n)) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    fun x ↦ g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  have hω_cd : ContDiffOn ℝ ω (g.kahlerForm.inChart e he) e.target := g.kahlerForm.contDiffOn e he
  have hdet_ne : ∀ w ∈ e.target, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
    fun w hw ↦ (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).ne'
  have hvol_cd : ContDiffOn ℝ ∞ (fun x ↦ volForm (ωf x)) U := by
    have hvol_w : ContDiffOn ℝ ∞ (fun w ↦ volForm (g.kahlerForm.inChart e he w)) e.target := by
      have hfun : ∀ w ∈ e.target, volForm (g.kahlerForm.inChart e he w) =
          (((n.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm n).inChart e he w := by
        intro w hw
        dsimp [volForm]
        rw [globalTwoFormPower_inChart_of_mem _ n e he hw]
      exact (((((n.factorial : ℂ)⁻¹) •
          globalTwoFormPower g.kahlerForm n).contDiffOn e he).of_le (by simp)).congr hfun
    exact hvol_w.comp (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hx ↦ hx
  -- Express `altHodgeStarFiberCLM` as a finite sum of rank-1 CLMs `coord_I ⊗ (x ↦ S(x)(e_I))`:
  let projCLM : (Fin k ↪o Fin (2 * n)) → (AltFiber n k →L[ℂ] ℂ) := fun I ↦
    (ContinuousLinearMap.proj (R := ℂ) I).comp
      (WithLp.linearEquiv 2 ℂ (Fin k ↪o Fin (2 * n) → ℂ)
        ).toContinuousLinearEquiv.toContinuousLinearMap
  let rankOneCLM : (Fin k ↪o Fin (2 * n)) → AltFiber n (2 * n - k) →L[ℝ]
      (AltFiber n k →L[ℂ] AltFiber n (2 * n - k)) := fun I ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ (projCLM I).smulRight v
        map_add' := fun v₁ v₂ ↦ by ext u; simp [smul_add]
        map_smul' := fun r v ↦ by ext u i; simp [Complex.real_smul]; ring }
      ‖projCLM I‖
      fun v ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fun u ↦ ?_
        change ‖projCLM I u • v‖ ≤ ‖projCLM I‖ * ‖v‖ * ‖u‖
        rw [norm_smul]
        calc
          ‖projCLM I u‖ * ‖v‖ ≤ (‖projCLM I‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((projCLM I).le_opNorm u) (norm_nonneg v)
          _ = ‖projCLM I‖ * ‖v‖ * ‖u‖ := by ring
  have hdecomp :
      (fun x ↦ altHodgeStarFiberCLM n k hk (ωf x)) =
      fun x ↦ ∑ I : Fin k ↪o Fin (2 * n),
        rankOneCLM I
          (altCoordEquiv n (2 * n - k) (altHodgeStar hk (ωf x) (altBasisForm n k I))) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    rw [sum_apply]
    change altCoordEquiv n (2 * n - k) (altHodgeStar hk (ωf x) ((altCoordEquiv n k).symm u)) =
      ∑ I : Fin k ↪o Fin (2 * n),
        u.ofLp I • altCoordEquiv n (2 * n - k) (altHodgeStar hk (ωf x) (altBasisForm n k I))
    rw [altCoordEquiv_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, map_smul]
  rw [hdecomp]
  refine ContDiffOn.sum fun I _ ↦ ?_
  refine (rankOneCLM I).contDiff.comp_contDiffOn ?_
  let coordR := (altCoordEquiv n (2 * n - k)).toContinuousLinearMap.restrictScalars ℝ
  refine coordR.contDiff.comp_contDiffOn ?_
  -- Smoothness of `x ↦ altHodgeStar hk (ωf x) (altBasisForm n k I)` on `U`:
  let smulBilin : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) →L[ℝ]
      ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous₂
      { toFun := fun c ↦
          { toFun := fun η ↦ c • η
            map_add' := fun _ _ ↦ smul_add c _ _
            map_smul' := fun r η ↦ by ext v; simp [Complex.real_smul]; ring }
        map_add' := fun c₁ c₂ ↦ by ext η v; simp [add_mul]
        map_smul' := fun r c ↦ by ext η v; simp [Complex.real_smul, mul_assoc] }
      1
      fun c η ↦ by
        rw [one_mul]
        exact ContinuousAlternatingMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg c) (norm_nonneg η)) fun v ↦ by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg c)
  have heq : (fun x ↦ altHodgeStar hk (ωf x) (altBasisForm n k I)) =
      fun x ↦ (smulBilin ((k.factorial : ℂ)⁻¹))
        (∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (smulBilin
            ((((∏ r : Fin k, (gramMatrix (ωf x))⁻¹ (A r) (B r) : ℝ) : ℂ)) *
              altBasisForm n k I (stdRealBasis n ∘ A)))
            (altFixFirstCLM hk (stdRealBasis n ∘ B) (volForm (ωf x)))) := rfl
  rw [heq]
  refine (smulBilin ((k.factorial : ℂ)⁻¹)).contDiff.comp_contDiffOn ?_
  refine ContDiffOn.sum fun A _ ↦ ContDiffOn.sum fun B _ ↦ ?_
  have hsc : ContDiffOn ℝ ∞
      (fun x ↦ (((∏ r : Fin k, (gramMatrix (ωf x))⁻¹ (A r) (B r) : ℝ) : ℂ)) *
        altBasisForm n k I (stdRealBasis n ∘ A)) U := by
    refine ContDiffOn.mul ?_ contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_prod (t := Finset.univ) fun r _ ↦
        ((contDiffOn_gramMatrix_inv_entry hω_cd hdet_ne (A r) (B r)).of_le (by simp)).comp
          (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hx ↦ hx)
  have hff : ContDiffOn ℝ ∞
      (fun x ↦ altFixFirstCLM hk (stdRealBasis n ∘ B) (volForm (ωf x))) U :=
    (altFixFirstCLM hk (stdRealBasis n ∘ B)).contDiff.comp_contDiffOn hvol_cd
  exact (smulBilin.contDiff.comp_contDiffOn hsc).clm_apply hff

/-- Local coordinate expansion of `extDeriv` in Euclidean basis directions:
`extDeriv α w = ∑ a, dx_a ∧ fderiv ℝ α w (stdRealBasis n a)`. -/
private lemma extDeriv_eq_sum_wedge_realBasis {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    extDeriv α w =
      ∑ a : Fin (2 * n),
        altDomCast (by omega : 1 + k = k + 1)
          (altWedge (realCoordOneForm a) (fderiv ℝ α w (stdRealBasis n a))) := by
  ext v
  rw [extDeriv_apply hα, ContinuousAlternatingMap.sum_apply]
  simp_rw [altWedge_one_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : v i = ∑ a : Fin (2 * n), ((realCoordEquiv n).symm (v i) a) • stdRealBasis n a := by
    have hrepr := ((stdRealBasis n).sum_repr (v i)).symm
    exact hrepr
  have hdi : fderiv ℝ (fun y ↦ α y (i.removeNth v)) w (v i) =
      fderiv ℝ α w (v i) (i.removeNth v) := by
    have hcomp : (fun y ↦ α y (i.removeNth v)) =
        (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (i.removeNth v)) ∘ α := rfl
    rw [hcomp, ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
      (i.removeNth v)).hasFDerivAt.comp w hα.hasFDerivAt).fderiv]
    rfl
  rw [hdi]
  conv_lhs => rw [hvi]
  rw [map_sum, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ContinuousAlternatingMap.smul_apply, realCoordOneForm_apply]
  simp only [Matrix.cons_val_zero, Complex.real_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  ring

/-- Local Euclidean formula for `cinfExtDeriv` in chart `e`:
`(d α)_e(x) = ∑ a, E_a (∂_a α_e(x))`. -/
private lemma cinfExtDeriv_inEucChart {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (α : CInfDifferentialForm n M k) {x : EuclideanSpace ℝ (Fin (2 * n))}
    (hx : eucRealCoordEquiv n x ∈ e.target) :
    cinfFormInEucChart n (k + 1) e he (cinfExtDeriv n M k α) x =
      ∑ a : Fin (2 * n), altWedgeRealCoordCLM n k a
        (eucPartialDeriv a (cinfFormInEucChart n k e he α) x) := by
  dsimp only [cinfFormInEucChart]
  rw [cinfExtDeriv_inChart_of_mem α e he hx]
  have hα : DifferentiableAt ℝ (α.inChart e he) (eucRealCoordEquiv n x) :=
    ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [extDeriv_eq_sum_wedge_realBasis hα, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← altWedgeRealCoordCLM_apply]
  congr 1
  have hchain : eucPartialDeriv a
      (fun y ↦ altCoordEquiv n k (α.inChart e he (eucRealCoordEquiv n y))) x =
      altCoordEquiv n k (fderiv ℝ (α.inChart e he) (eucRealCoordEquiv n x) (stdRealBasis n a)) := by
    have hcomp :
        (fun y ↦ altCoordEquiv n k (α.inChart e he (eucRealCoordEquiv n y))) =
        (((altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ) ∘ α.inChart e he) ∘
          (eucRealCoordEquiv n) := rfl
    dsimp only [eucPartialDeriv]
    have h1 := (((altCoordEquiv n k).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp
      (eucRealCoordEquiv n x) hα.hasFDerivAt).comp x (eucRealCoordEquiv n).hasFDerivAt
    rw [hcomp, h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, eucRealCoordEquiv_single]
  exact hchain.symm

/-- Pointwise `d*` principal-symbol operator `D_a(ω₀) = -⋆_{ω₀}(dx_a ∧ ⋆_{ω₀} ·)` on `AltFiber`. -/
private def altDStarSymbolCLM (n k : ℕ) (a : Fin (2 * n))
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    AltFiber n (k + 1) →L[ℂ] AltFiber n k :=
  if hk : k + 1 ≤ 2 * n then
    -(((altFiberCastCLM (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).comp
      (altHodgeStarFiberCLM n (2 * n - (k + 1) + 1) (by omega) ω₀)).comp
      ((altWedgeRealCoordCLM n (2 * n - (k + 1)) a).comp
        (altHodgeStarFiberCLM n (k + 1) hk ω₀)))
  else 0

private lemma gramMatrix_inv_eq_mul_transpose {n : ℕ}
    (G M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hG : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = Mᵀ * G * M) (hdetM : M.det ≠ 0) :
    G⁻¹ = M * Mᵀ := by
  have hdetMT : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact Ne.isUnit hdetM
  have hleft : Mᵀ * (G * M) = 1 := by simpa [Matrix.mul_assoc] using hG.symm
  have hGM : G * M = Mᵀ⁻¹ := by
    calc
      G * M = (Mᵀ⁻¹ * Mᵀ) * (G * M) := by rw [Matrix.nonsing_inv_mul _ hdetMT, Matrix.one_mul]
      _ = Mᵀ⁻¹ * (Mᵀ * (G * M)) := by rw [Matrix.mul_assoc]
      _ = Mᵀ⁻¹ := by rw [hleft, Matrix.mul_one]
  have hright : G * (M * Mᵀ) = 1 := by
    rw [← Matrix.mul_assoc, hGM, Matrix.nonsing_inv_mul _ hdetMT]
  exact Matrix.inv_eq_right_inv hright

private lemma realCoordOneForm_pullback_eq_sum {n : ℕ}
    (TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (c : Fin (2 * n)) :
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) TR.toLinearMap
    (realCoordOneForm c).compContinuousLinearMap TR =
      ∑ d : Fin (2 * n), (M c d : ℂ) • realCoordOneForm d := by
  intro M
  apply alt_ext_on_stdRealBasis
  intro I
  have hI' : stdRealBasis n ∘ I = ![stdRealBasis n (I 0)] := by funext r; fin_cases r; rfl
  rw [hI', ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply]
  have hTR_b : TR (stdRealBasis n (I 0)) = ∑ r : Fin (2 * n), M r (I 0) • stdRealBasis n r := by
    rw [← (stdRealBasis n).sum_repr (TR (stdRealBasis n (I 0)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [M]; rw [LinearMap.toMatrix_apply]; rfl
  have hcomp : TR ∘ ![stdRealBasis n (I 0)] = ![TR (stdRealBasis n (I 0))] := by
    funext r; fin_cases r; rfl
  have hL : (realCoordOneForm c) ![TR (stdRealBasis n (I 0))] = (M c (I 0) : ℂ) := by
    rw [realCoordOneForm_apply, Matrix.cons_val_zero, hTR_b, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · rw [stdRealBasis_eq_realCoordEquiv_single, ContinuousLinearEquiv.symm_apply_apply,
        Pi.single_eq_same, mul_one]
    · intro r _ hrc
      rw [stdRealBasis_eq_realCoordEquiv_single, ContinuousLinearEquiv.symm_apply_apply,
        Pi.single_eq_of_ne (Ne.symm hrc), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ c)).elim
  rw [hcomp, hL, Finset.sum_eq_single (I 0)]
  · rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis]; simp
  · intro d _ hd
    rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
      ite_eq_right hd, smul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ (I 0))).elim

private lemma altHodgeStar_castDeg_eq {n a b : ℕ} (h : a = b) (ha : a ≤ 2 * n)
    (hb : b ≤ 2 * n) (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 * n - b = 2 * n - a) (altHodgeStar hb ω₀ (altDomCast h η)) =
      altHodgeStar ha ω₀ η := by
  subst h; rw [altDomCast_rfl, altDomCast_rfl]

private lemma altContractDual_eq_hodgeStar_succ {n k : ℕ} (hk : k + 1 ≤ 2 * n)
    (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContractDual θ β =
      altDomCast (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
        (altHodgeStar (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (stdKahlerAltForm n)
          (altDomCast (by omega : 1 + (2 * n - (k + 1)) = 2 * n - (k + 1) + 1)
            (altWedge θ (altHodgeStar hk (stdKahlerAltForm n) β)))) := by
  have htrans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c)
      (ζ : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
      altDomCast h2 (altDomCast h1 ζ) = altDomCast (h1.trans h2) ζ := by
    intro a b c h1 h2 ζ; subst h1; subst h2; rfl
  rw [altContractDual_eq_hodgeStar hk θ β]
  have hEq : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
  have hstar := altHodgeStar_castDeg_eq hEq (by omega) (by omega) (stdKahlerAltForm n)
    (altDomCast (by omega : 1 + (2 * n - (k + 1)) = 2 * n - (k + 1) + 1)
      (altWedge θ (altHodgeStar hk (stdKahlerAltForm n) β)))
  rw [← hstar, htrans, htrans]

/-- **Pointwise Clifford Identity (degree `0`)**:
`D_a(ω₀) (E_b u) = -((gramMatrix ω₀)⁻¹ a b) • u` for every Kähler-positive `(1, 1)`-form `ω₀`! -/
private lemma altClifford_zero {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (a b : Fin (2 * n)) (u : AltFiber n 0) :
    altDStarSymbolCLM n 0 a ω₀ (altWedgeRealCoordCLM n 0 b u) =
      -(((gramMatrix ω₀)⁻¹ a b : ℝ) : ℂ) • u := by
  have hn1 : 1 ≤ 2 * n := by have := a.isLt; omega
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) TR.toLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hdetTR : LinearMap.det TR.toLinearMap ≠ 0 := by
    change LinearMap.det (T.toLinearMap.restrictScalars ℝ) ≠ 0
    rw [det_restrictScalars_complex T.toLinearMap]
    have hdetC : LinearMap.det T.toLinearMap ≠ 0 := by
      intro h0
      have hbot := LinearMap.bot_lt_ker_of_det_eq_zero h0
      exact (LinearMap.ker_eq_bot.mpr T.injective ▸ hbot).false
    exact (Complex.normSq_pos.mpr hdetC).ne'
  have hG : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = Mᵀ * gramMatrix ω₀ * M := by
    rw [← gramMatrix_stdKahler n, ← hT]
    exact gramMatrix_compCLM ω₀ TR hI
  have hdetG : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  have hdetM : M.det ≠ 0 := by rw [LinearMap.det_toMatrix]; exact hdetTR
  have hGinv : (gramMatrix ω₀)⁻¹ = M * Mᵀ := gramMatrix_inv_eq_mul_transpose _ M hG hdetM
  have hpull_dx := realCoordOneForm_pullback_eq_sum TR
  let η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ := (altCoordEquiv n 0).symm u
  suffices hη :
      -(altDomCast (by omega : 2 * n - (2 * n - 1 + 1) = 0)
          (altHodgeStar (by omega : 2 * n - 1 + 1 ≤ 2 * n) ω₀
            (altDomCast (by omega : 1 + (2 * n - 1) = 2 * n - 1 + 1)
              (altWedge (realCoordOneForm a)
                (altHodgeStar hn1 ω₀
                  (altDomCast (by omega : 1 + 0 = 0 + 1)
                    (altWedge (realCoordOneForm b) η))))))) =
        -(((gramMatrix ω₀)⁻¹ a b : ℝ) : ℂ) • η by
    dsimp only [altDStarSymbolCLM]
    simp only [hn1, ↓reduceDIte, neg_apply, ContinuousLinearMap.comp_apply]
    have hu_eq : u = altCoordEquiv n 0 η := ((altCoordEquiv n 0).apply_symm_apply u).symm
    conv_lhs => rw [hu_eq]
    rw [altWedgeRealCoordCLM_apply, altHodgeStarFiberCLM_apply, altWedgeRealCoordCLM_apply,
      altHodgeStarFiberCLM_apply, altFiberCastCLM_apply, ← map_neg, hη, map_smul, ← hu_eq]
  apply compContinuousLinearMap_injective_of_det_ne_zero hdetTR
  have hneg_c : ∀ (ζ : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
      (-ζ).compContinuousLinearMap TR = -(ζ.compContinuousLinearMap TR) := fun _ ↦ by ext _; rfl
  have hsmul_c : ∀ (c : ℂ) (ζ : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
      (c • ζ).compContinuousLinearMap TR = c • (ζ.compContinuousLinearMap TR) :=
    fun _ _ ↦ by ext _; rfl
  rw [hneg_c, hsmul_c, altDomCast_compCLM,
    ← altHodgeStar_compCLM (by omega) ω₀ hdetG TR hI hdetTR, hT, altDomCast_compCLM,
    altWedge_compContinuousLinearMap, ← altHodgeStar_compCLM hn1 ω₀ hdetG TR hI hdetTR, hT,
    altDomCast_compCLM, altWedge_compContinuousLinearMap, hpull_dx a, hpull_dx b,
    ← altContractDual_eq_hodgeStar_succ hn1]
  have hcd_apply : ∀ (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (ζ : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
      altContractDual (∑ c : Fin (2 * n), (M a c : ℂ) • realCoordOneForm c)
        (altDomCast (by omega : 1 + 0 = 0 + 1) (altWedge θ ζ)) =
      ∑ c : Fin (2 * n), (M a c : ℂ) • (θ ![stdRealBasis n c] • ζ) := by
    intro θ ζ
    rw [altContractDual_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [altContract_altWedge_one_left_zero, ContinuousAlternatingMap.sum_apply,
      Finset.sum_eq_single c]
    · rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis]; simp
    · intro r _ hr
      rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
        ite_eq_right hr, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ c)).elim
  rw [hcd_apply]
  have hsum :
      (∑ c : Fin (2 * n), (M a c : ℂ) •
        ((∑ d : Fin (2 * n), (M b d : ℂ) • realCoordOneForm d) ![stdRealBasis n c] •
          η.compContinuousLinearMap TR)) =
      (((gramMatrix ω₀)⁻¹ a b : ℝ) : ℂ) • η.compContinuousLinearMap TR := by
    have hterm : ∀ c : Fin (2 * n),
        (M a c : ℂ) • ((∑ d : Fin (2 * n), (M b d : ℂ) • realCoordOneForm d) ![stdRealBasis n c] •
          η.compContinuousLinearMap TR) =
        ((M a c * M b c : ℝ) : ℂ) • η.compContinuousLinearMap TR := by
      intro c
      rw [ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single c]
      · rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
          ite_eq_left rfl, smul_eq_mul, mul_one, smul_smul, Complex.ofReal_mul]
      · intro d _ hd
        rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
          ite_eq_right hd, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ c)).elim
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    rw [hGinv, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hsum, neg_smul]

/-- **Pointwise Clifford Anticommutator (positive degree `m + 1`)**:
`E_b (D_a(ω₀) u) + D_a(ω₀) (E_b u) = -((gramMatrix ω₀)⁻¹ a b) • u` for EVERY Kähler-positive
`(1, 1)`-form `ω₀` and EVERY `m : ℕ`! -/
private lemma altClifford_succ {n m : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (a b : Fin (2 * n)) (u : AltFiber n (m + 1)) :
    altWedgeRealCoordCLM n m b (altDStarSymbolCLM n m a ω₀ u) +
      altDStarSymbolCLM n (m + 1) a ω₀ (altWedgeRealCoordCLM n (m + 1) b u) =
      -(((gramMatrix ω₀)⁻¹ a b : ℝ) : ℂ) • u := by
  by_cases hm : m + 1 ≤ 2 * n
  · obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
    let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) TR.toLinearMap
    have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
    have hdetTR : LinearMap.det TR.toLinearMap ≠ 0 := by
      change LinearMap.det (T.toLinearMap.restrictScalars ℝ) ≠ 0
      rw [det_restrictScalars_complex T.toLinearMap]
      have hdetC : LinearMap.det T.toLinearMap ≠ 0 := by
        intro h0
        have hbot := LinearMap.bot_lt_ker_of_det_eq_zero h0
        exact (LinearMap.ker_eq_bot.mpr T.injective ▸ hbot).false
      exact (Complex.normSq_pos.mpr hdetC).ne'
    have hG : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = Mᵀ * gramMatrix ω₀ * M := by
      rw [← gramMatrix_stdKahler n, ← hT]
      exact gramMatrix_compCLM ω₀ TR hI
    have hdetG : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
    have hdetM : M.det ≠ 0 := by rw [LinearMap.det_toMatrix]; exact hdetTR
    have hGinv : (gramMatrix ω₀)⁻¹ = M * Mᵀ := gramMatrix_inv_eq_mul_transpose _ M hG hdetM
    have hpull_dx := realCoordOneForm_pullback_eq_sum TR
    let η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ := (altCoordEquiv n (m + 1)).symm u
    let term1 : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ :=
      -(altDomCast (by omega : 1 + m = m + 1)
          (altWedge (realCoordOneForm b)
            (altDomCast (by omega : 2 * n - (2 * n - (m + 1) + 1) = m)
              (altHodgeStar (by omega : 2 * n - (m + 1) + 1 ≤ 2 * n) ω₀
                (altDomCast (by omega : 1 + (2 * n - (m + 1)) = 2 * n - (m + 1) + 1)
                  (altWedge (realCoordOneForm a) (altHodgeStar hm ω₀ η)))))))
    let term2 : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ :=
      if hm2 : m + 2 ≤ 2 * n then
        -(altDomCast (by omega : 2 * n - (2 * n - (m + 2) + 1) = m + 1)
            (altHodgeStar (by omega : 2 * n - (m + 2) + 1 ≤ 2 * n) ω₀
              (altDomCast (by omega : 1 + (2 * n - (m + 2)) = 2 * n - (m + 2) + 1)
                (altWedge (realCoordOneForm a)
                  (altHodgeStar hm2 ω₀
                    (altDomCast (by omega : 1 + (m + 1) = m + 2)
                      (altWedge (realCoordOneForm b) η)))))))
      else 0
    suffices hη : term1 + term2 = -(((gramMatrix ω₀)⁻¹ a b : ℝ) : ℂ) • η by
      have hu_eq : u = altCoordEquiv n (m + 1) η :=
        ((altCoordEquiv n (m + 1)).apply_symm_apply u).symm
      have ht1 : altWedgeRealCoordCLM n m b (altDStarSymbolCLM n m a ω₀ u) =
          altCoordEquiv n (m + 1) term1 := by
        dsimp only [altDStarSymbolCLM, term1]
        simp only [hm, ↓reduceDIte, neg_apply, ContinuousLinearMap.comp_apply, map_neg]
        conv_lhs => rw [hu_eq]
        rw [altHodgeStarFiberCLM_apply, altWedgeRealCoordCLM_apply, altHodgeStarFiberCLM_apply,
          altFiberCastCLM_apply, altWedgeRealCoordCLM_apply]
      have ht2 : altDStarSymbolCLM n (m + 1) a ω₀ (altWedgeRealCoordCLM n (m + 1) b u) =
          altCoordEquiv n (m + 1) term2 := by
        dsimp only [altDStarSymbolCLM, term2]
        by_cases hm2 : m + 2 ≤ 2 * n
        · simp only [hm2, ↓reduceDIte, neg_apply, ContinuousLinearMap.comp_apply]
          conv_lhs => rw [hu_eq]
          rw [altWedgeRealCoordCLM_apply, altHodgeStarFiberCLM_apply, altWedgeRealCoordCLM_apply,
            altHodgeStarFiberCLM_apply, altFiberCastCLM_apply, map_neg]
        · simp [hm2]
      rw [ht1, ht2, ← map_add, hη, map_smul, ← hu_eq]
    apply compContinuousLinearMap_injective_of_det_ne_zero hdetTR
    have hadd_c : ∀ (ζ₁ ζ₂ : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
        (ζ₁ + ζ₂).compContinuousLinearMap TR =
          ζ₁.compContinuousLinearMap TR + ζ₂.compContinuousLinearMap TR :=
      fun _ _ ↦ by ext _; rfl
    have hneg_c : ∀ (ζ : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
        (-ζ).compContinuousLinearMap TR = -(ζ.compContinuousLinearMap TR) :=
      fun _ ↦ by ext _; rfl
    have hsmul_c : ∀ (c : ℂ) (ζ : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
        (c • ζ).compContinuousLinearMap TR = c • (ζ.compContinuousLinearMap TR) :=
      fun _ _ ↦ by ext _; rfl
    rw [hadd_c, hsmul_c]
    let θa := ∑ c : Fin (2 * n), (M a c : ℂ) • realCoordOneForm c
    let θb := ∑ d : Fin (2 * n), (M b d : ℂ) • realCoordOneForm d
    let η' := η.compContinuousLinearMap TR
    have hT1 : term1.compContinuousLinearMap TR =
        -(altDomCast (by omega : 1 + m = m + 1) (altWedge θb (altContractDual θa η'))) := by
      dsimp only [term1]
      rw [hneg_c, altDomCast_compCLM, altWedge_compContinuousLinearMap, hpull_dx b,
        altDomCast_compCLM, ← altHodgeStar_compCLM (by omega) ω₀ hdetG TR hI hdetTR, hT,
        altDomCast_compCLM, altWedge_compContinuousLinearMap, hpull_dx a,
        ← altHodgeStar_compCLM hm ω₀ hdetG TR hI hdetTR, hT,
        ← altContractDual_eq_hodgeStar_succ hm]
    have hT2 : term2.compContinuousLinearMap TR =
        -(altContractDual θa (altDomCast (by omega : 1 + (m + 1) = (m + 1) + 1)
          (altWedge θb η'))) := by
      dsimp only [term2]
      by_cases hm2 : m + 2 ≤ 2 * n
      · simp only [hm2, ↓reduceDIte]
        rw [hneg_c, altDomCast_compCLM,
          ← altHodgeStar_compCLM (by omega) ω₀ hdetG TR hI hdetTR, hT, altDomCast_compCLM,
          altWedge_compContinuousLinearMap, hpull_dx a,
          ← altHodgeStar_compCLM hm2 ω₀ hdetG TR hI hdetTR, hT, altDomCast_compCLM,
          altWedge_compContinuousLinearMap, hpull_dx b,
          ← altContractDual_eq_hodgeStar_succ hm2]
      · simp only [hm2, ↓reduceDIte]
        have hgt : 2 * n < (m + 1) + 1 := by omega
        rw [alt_eq_zero_of_gt_two_mul hgt
          (altDomCast (by omega : 1 + (m + 1) = (m + 1) + 1) (altWedge θb η')), map_zero, neg_zero]
        ext v; rfl
    rw [hT1, hT2]
    have hcd_expand : ∀ {k : ℕ} (ζ : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
        altContractDual θa ζ =
          ∑ c : Fin (2 * n), (M a c : ℂ) • altContract (stdRealBasis n c) ζ := by
      intro k ζ
      rw [altContractDual_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      dsimp only [θa]
      rw [ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single c]
      · rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis]; simp
      · intro r _ hr
        rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
          ite_eq_right hr, smul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ c)).elim
    rw [hcd_expand, hcd_expand]
    have hwedge_sum :
        altDomCast (by omega : 1 + m = m + 1)
            (altWedge θb (∑ c : Fin (2 * n), (M a c : ℂ) • altContract (stdRealBasis n c) η')) =
          ∑ c : Fin (2 * n), (M a c : ℂ) •
            altDomCast (by omega : 1 + m = m + 1)
              (altWedge θb (altContract (stdRealBasis n c) η')) := by
      have hgen : ∀ (s : Finset (Fin (2 * n)))
          (f : Fin (2 * n) → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
          altWedge θb (∑ c ∈ s, f c) = ∑ c ∈ s, altWedge θb (f c) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, altWedge_add_right, ih]
      rw [hgen, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [altWedge_smul_right, altDomCast_smul_complex]
    rw [hwedge_sum, ← neg_add, ← Finset.sum_add_distrib]
    have hterm : ∀ c : Fin (2 * n),
        (M a c : ℂ) • altDomCast (by omega : 1 + m = m + 1)
            (altWedge θb (altContract (stdRealBasis n c) η')) +
          (M a c : ℂ) • altContract (stdRealBasis n c)
            (altDomCast (by omega : 1 + (m + 1) = (m + 1) + 1) (altWedge θb η')) =
        ((M a c * M b c : ℝ) : ℂ) • η' := by
      intro c
      rw [altContract_altWedge_one_left_succ, ← smul_add, add_sub_cancel]
      have hθb : θb ![stdRealBasis n c] = (M b c : ℂ) := by
        dsimp only [θb]
        rw [ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single c]
        · rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis]; simp
        · intro d _ hd
          rw [ContinuousAlternatingMap.smul_apply, realCoordOneForm_stdRealBasis,
            ite_eq_right hd, smul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ c)).elim
      rw [hθb, smul_smul]
      push_cast; rfl
    simp_rw [hterm, ← Finset.sum_smul, ← neg_smul]
    congr 1
    rw [hGinv, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  · -- When `2 * n < m + 1`, `Fin (m + 1) ↪o Fin (2 * n)` is empty so `AltFiber n (m + 1)` is zero!
    ext I
    exfalso
    have hle := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at hle
    omega

/-- **SCALAR-PRINCIPAL-SYMBOL WEITZENBÖCK FORMULA FOR THE `C^∞` HODGE LAPLACIAN**:
In EVERY holomorphic chart `e` of EVERY Kähler manifold `(M, g)` and EVERY degree `k : ℕ`,
the Hodge–de Rham Laplacian `Δ_d` on `U_e = (eucRealCoordEquiv n)⁻¹' e.target`
is a second-order elliptic PDE with **scalar principal symbol** `-∑_{a,b} G^{ab}(x) ∂_a ∂_b u(x)`
plus smooth `C^∞` lower-order terms `∑_a B_a(x) (∂_a u(x)) + C(x) u(x)`, where `G^{ab}(x)` is
smooth, symmetric, and strictly positive-definite on `U_e`! -/
theorem cinfLaplacianDeRham_inChart_elliptic {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) :
    let U_e : Set (EuclideanSpace ℝ (Fin (2 * n))) := (eucRealCoordEquiv n) ⁻¹' e.target
    let Ginv : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      fun x ↦ (gramMatrix (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)))⁻¹
    ∃ (B : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) → (AltFiber n k →L[ℂ] AltFiber n k))
      (C : EuclideanSpace ℝ (Fin (2 * n)) → (AltFiber n k →L[ℂ] AltFiber n k)),
      (∀ a, ContDiffOn ℝ ∞ (B a) U_e) ∧
      ContDiffOn ℝ ∞ C U_e ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun x ↦ Ginv x a b) U_e) ∧
      (∀ x ∈ U_e, (Ginv x).IsSymm ∧
        ∀ v : Fin (2 * n) → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * Ginv x a b * v b) ∧
      (∀ (α : CInfDifferentialForm n M k) (x : EuclideanSpace ℝ (Fin (2 * n))), x ∈ U_e →
        cinfFormInEucChart n k e he (cinfLaplacianDeRham g k α) x =
          - ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              ((Ginv x a b : ℝ) : ℂ) •
                eucSecondPartialDeriv a b (cinfFormInEucChart n k e he α) x +
            ∑ a : Fin (2 * n), B a x (eucPartialDeriv a (cinfFormInEucChart n k e he α) x) +
            C x (cinfFormInEucChart n k e he α x)) := by
  intro U_e Ginv
  have hU_open : IsOpen U_e := e.open_target.preimage (eucRealCoordEquiv n).continuous
  let ωf : EuclideanSpace ℝ (Fin (2 * n)) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    fun x ↦ g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  have hω_cd : ContDiffOn ℝ ω (g.kahlerForm.inChart e he) e.target := g.kahlerForm.contDiffOn e he
  have hdet_ne : ∀ w ∈ e.target, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
    fun w hw ↦ (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).ne'
  -- Part 1: Smoothness of `Ginv x a b` on `U_e`.
  have hGinv_cd : ∀ a b, ContDiffOn ℝ ∞ (fun x ↦ Ginv x a b) U_e := fun a b ↦
    ((contDiffOn_gramMatrix_inv_entry hω_cd hdet_ne a b).of_le (by simp)).comp
      (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hx ↦ hx
  -- Part 2: Symmetry and strict positive-definiteness of `Ginv x` for `x ∈ U_e`.
  have hGinv_spd : ∀ x ∈ U_e, (Ginv x).IsSymm ∧
      ∀ v : Fin (2 * n) → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * Ginv x a b * v b := by
    intro x hx
    let ω₀ := ωf x
    obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀
      (g.real e he _) (g.oneOne e he _) (g.pos e he hx)
    let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) TR.toLinearMap
    have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
    have hG : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = Mᵀ * gramMatrix ω₀ * M := by
      rw [← gramMatrix_stdKahler n, ← hT]
      exact gramMatrix_compCLM ω₀ TR hI
    have hdetM : M.det ≠ 0 := by
      rw [LinearMap.det_toMatrix]
      change LinearMap.det (T.toLinearMap.restrictScalars ℝ) ≠ 0
      rw [det_restrictScalars_complex T.toLinearMap]
      have hdetC : LinearMap.det T.toLinearMap ≠ 0 := by
        intro h0
        have hbot := LinearMap.bot_lt_ker_of_det_eq_zero h0
        exact (LinearMap.ker_eq_bot.mpr T.injective ▸ hbot).false
      exact (Complex.normSq_pos.mpr hdetC).ne'
    have hGinv_eq : Ginv x = M * Mᵀ := gramMatrix_inv_eq_mul_transpose _ M hG hdetM
    constructor
    · rw [hGinv_eq]; ext a b
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    · intro v hv
      have hquad : ∑ a, ∑ b, v a * Ginv x a b * v b =
          ∑ c : Fin (2 * n), (∑ a : Fin (2 * n), v a * M a c) ^ 2 := by
        rw [hGinv_eq]
        have hstep : ∀ a b, v a * (M * Mᵀ) a b * v b =
            ∑ c : Fin (2 * n), (v a * M a c) * (v b * M b c) := by
          intro a b
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.transpose_apply]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hquad]
      have hex : ∃ c₀ : Fin (2 * n), ∑ a : Fin (2 * n), v a * M a c₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hmv : Mᵀ.mulVec v = 0 := by
          funext c
          change ∑ a, M a c * v a = 0
          have := hall c
          simpa only [mul_comm] using this
        have hdetMT : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact Ne.isUnit hdetM
        have hv0 : v = 0 := by
          have := congrArg (Mᵀ⁻¹).mulVec hmv
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetMT, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact this
        exact hv hv0
      obtain ⟨c₀, hc₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hc₀)
        (Finset.single_le_sum (f := fun c ↦ (∑ a, v a * M a c) ^ 2)
          (fun c _ ↦ sq_nonneg _) (Finset.mem_univ c₀))
  -- Part 3: Build smooth `d*` first-order expansion `d*(v)(x) = ∑ a, D_a(x)(∂_a v x) + R(x)(v x)`
  -- for ANY degree `m : ℕ`!
  let D_op : (m : ℕ) → Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) →
      (AltFiber n (m + 1) →L[ℂ] AltFiber n m) :=
    fun m a x ↦ altDStarSymbolCLM n m a (ωf x)
  let R_op : (m : ℕ) → EuclideanSpace ℝ (Fin (2 * n)) →
      (AltFiber n (m + 1) →L[ℂ] AltFiber n m) := fun m x ↦
    if hm : m + 1 ≤ 2 * n then
      -((altFiberCastCLM (by omega : 2 * n - (2 * n - (m + 1) + 1) = m)).comp
        ((altHodgeStarFiberCLM n (2 * n - (m + 1) + 1) (by omega) (ωf x)).comp
          (∑ a : Fin (2 * n),
            (altWedgeRealCoordCLM n (2 * n - (m + 1)) a).comp
              (eucPartialDeriv a (fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)) x))))
    else 0
  have hD_cd : ∀ (m : ℕ) (a : Fin (2 * n)), ContDiffOn ℝ ∞ (D_op m a) U_e := by
    intro m a
    by_cases hm : m + 1 ≤ 2 * n
    · have heq : D_op m a = fun x ↦
          -((altFiberCastCLM (by omega : 2 * n - (2 * n - (m + 1) + 1) = m)).comp
            ((altHodgeStarFiberCLM n (2 * n - (m + 1) + 1) (by omega) (ωf x)).comp
              ((altWedgeRealCoordCLM n (2 * n - (m + 1)) a).comp
                (altHodgeStarFiberCLM n (m + 1) hm (ωf x))))) := by
        funext x; dsimp only [D_op, altDStarSymbolCLM]
        simp only [hm, ↓reduceDIte, ContinuousLinearMap.comp_assoc]
      rw [heq]
      refine ContDiffOn.neg ?_
      have hS1 := contDiffOn_altHodgeStarFiberCLM hm g e he
      have hS2 := contDiffOn_altHodgeStarFiberCLM (by omega : 2 * n - (m + 1) + 1 ≤ 2 * n) g e he
      exact contDiffOn_clm_comp contDiffOn_const
        (contDiffOn_clm_comp hS2 (contDiffOn_clm_comp contDiffOn_const hS1))
    · have heq : D_op m a = 0 := by funext x; dsimp only [D_op, altDStarSymbolCLM]; simp [hm]
      rw [heq]; exact contDiffOn_const
  have hR_cd : ∀ (m : ℕ), ContDiffOn ℝ ∞ (R_op m) U_e := by
    intro m
    by_cases hm : m + 1 ≤ 2 * n
    · have heq : R_op m = fun x ↦
          -((altFiberCastCLM (by omega : 2 * n - (2 * n - (m + 1) + 1) = m)).comp
            ((altHodgeStarFiberCLM n (2 * n - (m + 1) + 1) (by omega) (ωf x)).comp
              (∑ a : Fin (2 * n),
                (altWedgeRealCoordCLM n (2 * n - (m + 1)) a).comp
                  (eucPartialDeriv a (fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)) x)))) := by
        funext x; dsimp only [R_op]; simp [hm]
      rw [heq]
      refine ContDiffOn.neg ?_
      have hS1 := contDiffOn_altHodgeStarFiberCLM hm g e he
      have hS2 := contDiffOn_altHodgeStarFiberCLM (by omega : 2 * n - (m + 1) + 1 ≤ 2 * n) g e he
      have hsum : ContDiffOn ℝ ∞ (fun x ↦ ∑ a : Fin (2 * n),
          (altWedgeRealCoordCLM n (2 * n - (m + 1)) a).comp
            (eucPartialDeriv a (fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)) x)) U_e :=
        ContDiffOn.sum fun a _ ↦
          contDiffOn_clm_comp contDiffOn_const (eucPartialDeriv_contDiffOn hU_open hS1 a)
      exact contDiffOn_clm_comp contDiffOn_const (contDiffOn_clm_comp hS2 hsum)
    · have heq : R_op m = 0 := by funext x; dsimp only [R_op]; simp [hm]
      rw [heq]; exact contDiffOn_const
  have hdstar_euc : ∀ (m : ℕ) (β : CInfDifferentialForm n M (m + 1))
      (x : EuclideanSpace ℝ (Fin (2 * n))), x ∈ U_e →
      cinfFormInEucChart n m e he (cinfDStar g m β) x =
        ∑ a : Fin (2 * n), D_op m a x (eucPartialDeriv a (cinfFormInEucChart n (m + 1) e he β) x) +
          R_op m x (cinfFormInEucChart n (m + 1) e he β x) := by
    intro m β x hx
    by_cases hm : m + 1 ≤ 2 * n
    · have hβ_cd : ContDiffOn ℝ ∞ (cinfFormInEucChart n (m + 1) e he β) U_e := by
        let coordR := (altCoordEquiv n (m + 1)).toContinuousLinearMap.restrictScalars ℝ
        exact (coordR.contDiff.comp_contDiffOn (β.contDiffOn e he)).comp
          (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hy ↦ hy
      have hS1_cd := contDiffOn_altHodgeStarFiberCLM hm g e he
      have hS1_diff : DifferentiableAt ℝ (fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)) x :=
        (hS1_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      have hβ_diff : DifferentiableAt ℝ (cinfFormInEucChart n (m + 1) e he β) x :=
        (hβ_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      have hstar_ev :
          cinfFormInEucChart n (2 * n - (m + 1)) e he (cinfHodgeStar g (m + 1) β) =ᶠ[𝓝 x]
          fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)
            (cinfFormInEucChart n (m + 1) e he β y) := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        dsimp only [cinfFormInEucChart]
        rw [cinfHodgeStar_inChart_of_mem hm g β e he hy, altHodgeStarFiberCLM_apply]
      -- Expand `cinfDStar g m β` in chart `e` at `x`:
      have hL : cinfFormInEucChart n m e he (cinfDStar g m β) x =
          -(altFiberCastCLM (by omega : 2 * n - (2 * n - (m + 1) + 1) = m)
            (altHodgeStarFiberCLM n (2 * n - (m + 1) + 1) (by omega) (ωf x)
              (∑ a : Fin (2 * n), altWedgeRealCoordCLM n (2 * n - (m + 1)) a
                (eucPartialDeriv a
                  (cinfFormInEucChart n (2 * n - (m + 1)) e he
                    (cinfHodgeStar g (m + 1) β)) x)))) := by
        dsimp only [cinfFormInEucChart, cinfDStar]
        simp only [hm, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hin_neg : ∀ (γ : CInfDifferentialForm n M m),
            (-γ).inChart e he (eucRealCoordEquiv n x) = -(γ.inChart e he (eucRealCoordEquiv n x)) :=
          fun _ ↦ rfl
        rw [hin_neg, map_neg, CInfDifferentialForm.inChart_castDeg, ← altFiberCastCLM_apply,
          cinfHodgeStar_inChart_of_mem (by omega) g _ e he hx, ← altHodgeStarFiberCLM_apply]
        congr 3
        exact cinfExtDeriv_inEucChart e he (cinfHodgeStar g (m + 1) β) hx
      rw [hL]
      have hderiv : ∀ a : Fin (2 * n),
          eucPartialDeriv a
              (cinfFormInEucChart n (2 * n - (m + 1)) e he (cinfHodgeStar g (m + 1) β)) x =
            (eucPartialDeriv a (fun y ↦ altHodgeStarFiberCLM n (m + 1) hm (ωf y)) x)
              (cinfFormInEucChart n (m + 1) e he β x) +
            altHodgeStarFiberCLM n (m + 1) hm (ωf x)
              (eucPartialDeriv a (cinfFormInEucChart n (m + 1) e he β) x) := fun a ↦ by
        rw [eucPartialDeriv_congr_of_eventuallyEq hstar_ev a,
          eucPartialDeriv_clm_apply hS1_diff hβ_diff a]
      simp_rw [hderiv, map_add, Finset.sum_add_distrib, map_add, neg_add]
      rw [add_comm]
      congr 1
      · simp only [D_op, altDStarSymbolCLM, hm, ↓reduceDIte, map_sum, ← Finset.sum_neg_distrib,
          neg_apply, ContinuousLinearMap.comp_apply]
      · simp only [R_op, hm, ↓reduceDIte, neg_apply, ContinuousLinearMap.comp_apply, sum_apply]
    · dsimp only [cinfDStar, D_op, R_op, altDStarSymbolCLM]
      simp [hm, cinfFormInEucChart]
  -- Part 4: Dispatch `k = 0` and `k = m + 1`!
  cases k with
  | zero =>
    let B : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) → (AltFiber n 0 →L[ℂ] AltFiber n 0) :=
      fun a x ↦ (R_op 0 x).comp (altWedgeRealCoordCLM n 0 a)
    refine ⟨B, 0, ?_, contDiffOn_const, hGinv_cd, hGinv_spd, ?_⟩
    · intro a
      exact contDiffOn_clm_comp (hR_cd 0) contDiffOn_const
    · intro α x hx
      have hα_cd : ContDiffOn ℝ ∞ (cinfFormInEucChart n 0 e he α) U_e :=
        (((altCoordEquiv n 0).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
          (α.contDiffOn e he)).comp (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hy ↦ hy
      have hd_ev : cinfFormInEucChart n 1 e he (cinfExtDeriv n M 0 α) =ᶠ[𝓝 x]
          fun y ↦ ∑ b : Fin (2 * n),
            altWedgeRealCoordCLM n 0 b (eucPartialDeriv b (cinfFormInEucChart n 0 e he α) y) := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        exact cinfExtDeriv_inEucChart e he α hy
      change cinfFormInEucChart n 0 e he (cinfDStar g 0 (cinfExtDeriv n M 0 α)) x = _
      rw [hdstar_euc 0 (cinfExtDeriv n M 0 α) x hx, cinfExtDeriv_inEucChart e he α hx, map_sum]
      have h2nd : ∀ a : Fin (2 * n),
          eucPartialDeriv a (cinfFormInEucChart n 1 e he (cinfExtDeriv n M 0 α)) x =
            ∑ b : Fin (2 * n), altWedgeRealCoordCLM n 0 b
              (eucSecondPartialDeriv a b (cinfFormInEucChart n 0 e he α) x) := fun a ↦ by
        rw [eucPartialDeriv_congr_of_eventuallyEq hd_ev a, eucPartialDeriv_sum]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hb_diff : DifferentiableAt ℝ
              (eucPartialDeriv b (cinfFormInEucChart n 0 e he α)) x :=
            ((eucPartialDeriv_contDiffOn hU_open hα_cd b).contDiffAt
              (hU_open.mem_nhds hx)).differentiableAt (by simp)
          exact eucPartialDeriv_const_clm ((altWedgeRealCoordCLM n 0 b).restrictScalars ℝ) hb_diff a
        · intro b _
          have hb_diff : DifferentiableAt ℝ
              (eucPartialDeriv b (cinfFormInEucChart n 0 e he α)) x :=
            ((eucPartialDeriv_contDiffOn hU_open hα_cd b).contDiffAt
              (hU_open.mem_nhds hx)).differentiableAt (by simp)
          exact ((altWedgeRealCoordCLM n 0 b).restrictScalars ℝ).differentiableAt.comp x hb_diff
      simp_rw [h2nd, map_sum, D_op,
        altClifford_zero (ωf x) (g.real e he _) (g.oneOne e he _) (g.pos e he hx)]
      simp only [neg_smul, Finset.sum_neg_distrib, Pi.zero_apply, zero_apply,
        add_zero, B, ContinuousLinearMap.comp_apply]
      rfl
  | succ m =>
    let B : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) →
        (AltFiber n (m + 1) →L[ℂ] AltFiber n (m + 1)) := fun a x ↦
      (∑ c : Fin (2 * n),
        (altWedgeRealCoordCLM n m c).comp (eucPartialDeriv c (D_op m a) x)) +
      (altWedgeRealCoordCLM n m a).comp (R_op m x) +
      (R_op (m + 1) x).comp (altWedgeRealCoordCLM n (m + 1) a)
    let C : EuclideanSpace ℝ (Fin (2 * n)) →
        (AltFiber n (m + 1) →L[ℂ] AltFiber n (m + 1)) := fun x ↦
      ∑ a : Fin (2 * n), (altWedgeRealCoordCLM n m a).comp (eucPartialDeriv a (R_op m) x)
    refine ⟨B, C, ?_, ?_, hGinv_cd, hGinv_spd, ?_⟩
    · intro a
      refine ContDiffOn.add (ContDiffOn.add ?_ ?_) ?_
      · exact ContDiffOn.sum fun c _ ↦
          contDiffOn_clm_comp contDiffOn_const (eucPartialDeriv_contDiffOn hU_open (hD_cd m a) c)
      · exact contDiffOn_clm_comp contDiffOn_const (hR_cd m)
      · exact contDiffOn_clm_comp (hR_cd (m + 1)) contDiffOn_const
    · exact ContDiffOn.sum fun a _ ↦
        contDiffOn_clm_comp contDiffOn_const (eucPartialDeriv_contDiffOn hU_open (hR_cd m) a)
    · intro α x hx
      let u := cinfFormInEucChart n (m + 1) e he α
      have hu_cd : ContDiffOn ℝ ∞ u U_e := by
        let coordR := (altCoordEquiv n (m + 1)).toContinuousLinearMap.restrictScalars ℝ
        exact (coordR.contDiff.comp_contDiffOn (α.contDiffOn e he)).comp
          (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hy ↦ hy
      have hu_cd2 : ContDiffAt ℝ 2 u x :=
        (hu_cd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)
      have hu_diff : DifferentiableAt ℝ u x :=
        (hu_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      have hdu_diff : ∀ b : Fin (2 * n), DifferentiableAt ℝ (eucPartialDeriv b u) x := fun b ↦
        ((eucPartialDeriv_contDiffOn hU_open hu_cd b).contDiffAt
          (hU_open.mem_nhds hx)).differentiableAt (by simp)
      have hD_diff : ∀ b : Fin (2 * n), DifferentiableAt ℝ (D_op m b) x := fun b ↦
        ((hD_cd m b).contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      have hR_diff : DifferentiableAt ℝ (R_op m) x :=
        ((hR_cd m).contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      -- Split `Δ_d α = d(d* α) + d*(d α)`:
      have hsplit : cinfFormInEucChart n (m + 1) e he (cinfLaplacianDeRham g (m + 1) α) x =
          cinfFormInEucChart n (m + 1) e he (cinfExtDeriv n M m (cinfDStar g m α)) x +
          cinfFormInEucChart n (m + 1) e he
            (cinfDStar g (m + 1) (cinfExtDeriv n M (m + 1) α)) x := by
        dsimp only [cinfLaplacianDeRham, cinfFormInEucChart, LinearMap.add_apply,
          LinearMap.comp_apply]
        rw [CInfDifferentialForm.inChart_add, map_add]
      rw [hsplit]
      -- Expand `d(d* α)` at `x`:
      have hddstar :
          cinfFormInEucChart n (m + 1) e he (cinfExtDeriv n M m (cinfDStar g m α)) x =
            (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              altWedgeRealCoordCLM n m a (D_op m b x (eucSecondPartialDeriv a b u x))) +
            (∑ a : Fin (2 * n),
              ((∑ c : Fin (2 * n),
                altWedgeRealCoordCLM n m c
                  ((eucPartialDeriv c (D_op m a) x) (eucPartialDeriv a u x))) +
              altWedgeRealCoordCLM n m a (R_op m x (eucPartialDeriv a u x)))) +
            C x (u x) := by
        rw [cinfExtDeriv_inEucChart e he (cinfDStar g m α) hx]
        have hdstar_ev : cinfFormInEucChart n m e he (cinfDStar g m α) =ᶠ[𝓝 x]
            fun y ↦ (∑ b : Fin (2 * n), D_op m b y (eucPartialDeriv b u y)) + R_op m y (u y) := by
          filter_upwards [hU_open.mem_nhds hx] with y hy
          exact hdstar_euc m α y hy
        have hpart : ∀ c : Fin (2 * n),
            eucPartialDeriv c (cinfFormInEucChart n m e he (cinfDStar g m α)) x =
              (∑ b : Fin (2 * n),
                ((eucPartialDeriv c (D_op m b) x) (eucPartialDeriv b u x) +
                  D_op m b x (eucSecondPartialDeriv c b u x))) +
              ((eucPartialDeriv c (R_op m) x) (u x) + R_op m x (eucPartialDeriv c u x)) := by
          intro c
          have hsum_diff : DifferentiableAt ℝ
              (fun y ↦ ∑ b : Fin (2 * n), D_op m b y (eucPartialDeriv b u y)) x :=
            DifferentiableAt.fun_sum fun b _ ↦ differentiableAt_clm_apply (hD_diff b) (hdu_diff b)
          have hR_app_diff : DifferentiableAt ℝ (fun y ↦ R_op m y (u y)) x :=
            differentiableAt_clm_apply hR_diff hu_diff
          rw [eucPartialDeriv_congr_of_eventuallyEq hdstar_ev c,
            eucPartialDeriv_add hsum_diff hR_app_diff c,
            eucPartialDeriv_sum _ (fun b _ ↦ differentiableAt_clm_apply (hD_diff b) (hdu_diff b)) c,
            eucPartialDeriv_clm_apply hR_diff hu_diff c]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ eucPartialDeriv_clm_apply (hD_diff b) (hdu_diff b) c
        simp_rw [hpart, map_add, map_sum, map_add, Finset.sum_add_distrib]
        have hswap :
            (∑ c : Fin (2 * n), ∑ b : Fin (2 * n),
              altWedgeRealCoordCLM n m c
                ((eucPartialDeriv c (D_op m b) x) (eucPartialDeriv b u x))) =
            ∑ a : Fin (2 * n), ∑ c : Fin (2 * n),
              altWedgeRealCoordCLM n m c
                ((eucPartialDeriv c (D_op m a) x) (eucPartialDeriv a u x)) :=
          Finset.sum_comm
        rw [hswap]
        dsimp only [C]
        rw [sum_apply]
        simp only [ContinuousLinearMap.comp_apply]
        abel
      -- Expand `d*(d α)` at `x`:
      have hdstard :
          cinfFormInEucChart n (m + 1) e he (cinfDStar g (m + 1) (cinfExtDeriv n M (m + 1) α)) x =
            (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              D_op (m + 1) a x (altWedgeRealCoordCLM n (m + 1) b (eucSecondPartialDeriv a b u x))) +
            ∑ a : Fin (2 * n), R_op (m + 1) x (altWedgeRealCoordCLM n (m + 1) a
              (eucPartialDeriv a u x)) := by
        rw [hdstar_euc (m + 1) (cinfExtDeriv n M (m + 1) α) x hx,
          cinfExtDeriv_inEucChart e he α hx, map_sum]
        have hd_ev : cinfFormInEucChart n (m + 2) e he (cinfExtDeriv n M (m + 1) α) =ᶠ[𝓝 x]
            fun y ↦ ∑ b : Fin (2 * n),
              altWedgeRealCoordCLM n (m + 1) b (eucPartialDeriv b u y) := by
          filter_upwards [hU_open.mem_nhds hx] with y hy
          exact cinfExtDeriv_inEucChart e he α hy
        have h2nd : ∀ a : Fin (2 * n),
            eucPartialDeriv a (cinfFormInEucChart n (m + 2) e he (cinfExtDeriv n M (m + 1) α)) x =
              ∑ b : Fin (2 * n), altWedgeRealCoordCLM n (m + 1) b
                (eucSecondPartialDeriv a b u x) := fun a ↦ by
          rw [eucPartialDeriv_congr_of_eventuallyEq hd_ev a, eucPartialDeriv_sum]
          · refine Finset.sum_congr rfl fun b _ ↦
              eucPartialDeriv_const_clm ((altWedgeRealCoordCLM n (m + 1) b).restrictScalars ℝ)
                (hdu_diff b) a
          · intro b _
            exact ((altWedgeRealCoordCLM n (m + 1) b).restrictScalars ℝ).differentiableAt.comp x
              (hdu_diff b)
        simp_rw [h2nd, map_sum]
        rfl
      -- Combine 2nd-order terms via Schwarz symmetry + `altClifford_succ`!
      have h2nd_comb :
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            altWedgeRealCoordCLM n m a (D_op m b x (eucSecondPartialDeriv a b u x))) +
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            D_op (m + 1) a x (altWedgeRealCoordCLM n (m + 1) b (eucSecondPartialDeriv a b u x))) =
          - ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              ((Ginv x a b : ℝ) : ℂ) • eucSecondPartialDeriv a b u x := by
        have hschwarz :
            (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              altWedgeRealCoordCLM n m a (D_op m b x (eucSecondPartialDeriv a b u x))) =
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              altWedgeRealCoordCLM n m b (D_op m a x (eucSecondPartialDeriv a b u x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [eucSecondPartialDeriv_comm hu_cd2 b a]
        rw [hschwarz, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcl := altClifford_succ (ωf x) (g.real e he _) (g.oneOne e he _) (g.pos e he hx)
          a b (eucSecondPartialDeriv a b u x)
        simpa only [D_op, Ginv, neg_smul] using hcl
      rw [hddstar, hdstard]
      have hB_sum :
          (∑ a : Fin (2 * n),
            ((∑ c : Fin (2 * n),
              altWedgeRealCoordCLM n m c
                ((eucPartialDeriv c (D_op m a) x) (eucPartialDeriv a u x))) +
            altWedgeRealCoordCLM n m a (R_op m x (eucPartialDeriv a u x)))) +
          (∑ a : Fin (2 * n),
            R_op (m + 1) x (altWedgeRealCoordCLM n (m + 1) a (eucPartialDeriv a u x))) =
          ∑ a : Fin (2 * n), B a x (eucPartialDeriv a u x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [B]
        simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply]
      calc
        ((∑ a, ∑ b, altWedgeRealCoordCLM n m a (D_op m b x (eucSecondPartialDeriv a b u x))) +
          (∑ a, ((∑ c, altWedgeRealCoordCLM n m c
              ((eucPartialDeriv c (D_op m a) x) (eucPartialDeriv a u x))) +
            altWedgeRealCoordCLM n m a (R_op m x (eucPartialDeriv a u x)))) + C x (u x)) +
        ((∑ a, ∑ b, D_op (m + 1) a x
            (altWedgeRealCoordCLM n (m + 1) b (eucSecondPartialDeriv a b u x))) +
          ∑ a, R_op (m + 1) x (altWedgeRealCoordCLM n (m + 1) a (eucPartialDeriv a u x)))
          = ((∑ a, ∑ b, altWedgeRealCoordCLM n m a (D_op m b x (eucSecondPartialDeriv a b u x))) +
              ∑ a, ∑ b, D_op (m + 1) a x
                (altWedgeRealCoordCLM n (m + 1) b (eucSecondPartialDeriv a b u x))) +
            ((∑ a, ((∑ c, altWedgeRealCoordCLM n m c
                ((eucPartialDeriv c (D_op m a) x) (eucPartialDeriv a u x))) +
              altWedgeRealCoordCLM n m a (R_op m x (eucPartialDeriv a u x)))) +
              ∑ a, R_op (m + 1) x (altWedgeRealCoordCLM n (m + 1) a (eucPartialDeriv a u x))) +
            C x (u x) := by abel
        _ = (- ∑ a, ∑ b, ((Ginv x a b : ℝ) : ℂ) • eucSecondPartialDeriv a b u x) +
              (∑ a, B a x (eucPartialDeriv a u x)) + C x (u x) := by rw [h2nd_comb, hB_sum]

/-- **Chart-Local `L²` Metric Weight Operator**
`cinfChartMetricOp g e he k x : AltFiber n k →L[ℂ] AltFiber n k`
representing the pointwise Kähler metric inner product multiplied by the chart volume density
`volVal (g.kahlerForm.inChart e he (eucRealCoordEquiv n x))`. -/
def cinfChartMetricOp {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    AltFiber n k →L[ℂ] AltFiber n k :=
  let ω₀ := g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  let L : AltFiber n k →ₗ[ℂ] AltFiber n k :=
    { toFun := fun u ↦
        (WithLp.equiv 2 (Fin k ↪o Fin (2 * n) → ℂ)).symm fun J ↦
          (volVal ω₀ : ℂ) *
            ∑ I : Fin k ↪o Fin (2 * n),
              altInner ω₀ k (altBasisForm n k I) (altBasisForm n k J) * u.ofLp I
      map_add' := fun u₁ u₂ ↦ by
        ext J
        change (volVal ω₀ : ℂ) * ∑ I, _ * (u₁.ofLp I + u₂.ofLp I) =
          (volVal ω₀ : ℂ) * ∑ I, _ * u₁.ofLp I + (volVal ω₀ : ℂ) * ∑ I, _ * u₂.ofLp I
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun I _ ↦ mul_add _ _ _
      map_smul' := fun c u ↦ by
        ext J
        change (volVal ω₀ : ℂ) * ∑ I, _ * (c * u.ofLp I) =
          c * ((volVal ω₀ : ℂ) * ∑ I, _ * u.ofLp I)
        conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun I _ ↦ by ring }
  L.toContinuousLinearMap

lemma cinfChartMetricOp_inner_eq_altInner {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (u v : AltFiber n k) :
    ⟪v, cinfChartMetricOp g e he k x u⟫_ℂ =
      (volVal (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)) : ℂ) *
        altInner (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)) k
          ((altCoordEquiv n k).symm u) (conjAltForm ((altCoordEquiv n k).symm v)) := by
  let ω₀ := g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ J : Fin k ↪o Fin (2 * n),
      ((volVal ω₀ : ℂ) *
        ∑ I : Fin k ↪o Fin (2 * n),
          altInner ω₀ k (altBasisForm n k I) (altBasisForm n k J) * u.ofLp I) *
        star (v.ofLp J) =
    (volVal ω₀ : ℂ) * altInner ω₀ k ((altCoordEquiv n k).symm u)
      (conjAltForm ((altCoordEquiv n k).symm v))
  have hsum_inner : ∀ (a : Fin k ↪o Fin (2 * n) → ℂ) (b : Fin k ↪o Fin (2 * n) → ℂ),
      altInner ω₀ k (∑ I, a I • altBasisForm n k I) (∑ J, b J • altBasisForm n k J) =
        ∑ J, ∑ I, altInner ω₀ k (altBasisForm n k I) (altBasisForm n k J) * a I * b J := by
    intro a b
    dsimp only [altInner]
    simp_rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hexp :
        ((k.factorial : ℂ)⁻¹) *
          ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
            (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
              (∑ I, a I * altBasisForm n k I (stdRealBasis n ∘ A)) *
              (∑ J, b J * altBasisForm n k J (stdRealBasis n ∘ B)) =
        ∑ J : Fin k ↪o Fin (2 * n), ∑ I : Fin k ↪o Fin (2 * n),
          (((k.factorial : ℂ)⁻¹) *
            ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
              (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
                altBasisForm n k I (stdRealBasis n ∘ A) *
                altBasisForm n k J (stdRealBasis n ∘ B)) * a I * b J := by
      have hterm : ∀ A B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
            (∑ I, a I * altBasisForm n k I (stdRealBasis n ∘ A)) *
            (∑ J, b J * altBasisForm n k J (stdRealBasis n ∘ B)) =
          ∑ J, ∑ I,
            ((((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
              altBasisForm n k I (stdRealBasis n ∘ A) *
              altBasisForm n k J (stdRealBasis n ∘ B)) * a I * b J := by
        intro A B
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ by ring
      simp_rw [hterm, Finset.mul_sum]
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ ↦ by ring
    exact hexp
  have hconj_v : conjAltForm ((altCoordEquiv n k).symm v) =
      ∑ J : Fin k ↪o Fin (2 * n), star (v.ofLp J) • altBasisForm n k J := by
    rw [altCoordEquiv_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by
      rw [conjAltForm_smul_complex, altBasisForm_conj]
  rw [hconj_v, altCoordEquiv_symm_apply, hsum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ by ring

/-- Smoothness (`ContDiffOn ℝ ∞`) of `cinfChartMetricOp g e he k` on `U_e`. -/
theorem contDiffOn_cinfChartMetricOp {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) :
    ContDiffOn ℝ ∞ (cinfChartMetricOp g e he k) ((eucRealCoordEquiv n) ⁻¹' e.target) := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) := (eucRealCoordEquiv n) ⁻¹' e.target
  let ωf : EuclideanSpace ℝ (Fin (2 * n)) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    fun x ↦ g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  have hω_cd : ContDiffOn ℝ ω (g.kahlerForm.inChart e he) e.target := g.kahlerForm.contDiffOn e he
  have hdet_ne : ∀ w ∈ e.target, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
    fun w hw ↦ (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).ne'
  have hvol_cd : ContDiffOn ℝ ∞ (fun x ↦ (volVal (ωf x) : ℂ)) U := by
    have hvol_w : ContDiffOn ℝ ∞ (fun w ↦ volForm (g.kahlerForm.inChart e he w)) e.target := by
      have hfun : ∀ w ∈ e.target, volForm (g.kahlerForm.inChart e he w) =
          (((n.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm n).inChart e he w := by
        intro w hw; dsimp [volForm]; rw [globalTwoFormPower_inChart_of_mem _ n e he hw]
      exact (((((n.factorial : ℂ)⁻¹) •
          globalTwoFormPower g.kahlerForm n).contDiffOn e he).of_le (by simp)).congr hfun
    have hre := (Complex.ofRealCLM.comp (Complex.reCLM.comp
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n)))).contDiff.comp_contDiffOn
      hvol_w
    exact hre.comp (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hx ↦ hx
  let projCLM : (Fin k ↪o Fin (2 * n)) → (AltFiber n k →L[ℂ] ℂ) := fun I ↦
    (ContinuousLinearMap.proj (R := ℂ) I).comp
      (WithLp.linearEquiv 2 ℂ (Fin k ↪o Fin (2 * n) → ℂ)
        ).toContinuousLinearEquiv.toContinuousLinearMap
  let elemCLM : (Fin k ↪o Fin (2 * n)) → (Fin k ↪o Fin (2 * n)) →
      ℂ →L[ℝ] (AltFiber n k →L[ℂ] AltFiber n k) := fun I J ↦
    LinearMap.mkContinuous
      { toFun := fun c ↦ c • (projCLM I).smulRight (EuclideanSpace.single J (1 : ℂ))
        map_add' := fun _ _ ↦ by ext u; simp [add_smul]
        map_smul' := fun r c ↦ by ext u i; simp [Complex.real_smul, mul_assoc] }
      ‖(projCLM I).smulRight (EuclideanSpace.single J (1 : ℂ))‖
      fun c ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_smul, mul_comm]
  have hofLp_sum : ∀ (f : (Fin k ↪o Fin (2 * n)) → AltFiber n k),
      (∑ i : Fin k ↪o Fin (2 * n), f i).ofLp = ∑ i : Fin k ↪o Fin (2 * n), (f i).ofLp :=
    fun f ↦ map_sum (WithLp.linearEquiv 2 ℂ (Fin k ↪o Fin (2 * n) → ℂ)) f Finset.univ
  have hdecomp : cinfChartMetricOp g e he k = fun x ↦
      ∑ J : Fin k ↪o Fin (2 * n), ∑ I : Fin k ↪o Fin (2 * n),
        elemCLM I J ((volVal (ωf x) : ℂ) *
          altInner (ωf x) k (altBasisForm n k I) (altBasisForm n k J)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    ext J
    rw [sum_apply, hofLp_sum, Finset.sum_apply]
    have hJ : ∀ J' : Fin k ↪o Fin (2 * n),
        (∑ I : Fin k ↪o Fin (2 * n),
          elemCLM I J' ((volVal (ωf x) : ℂ) *
            altInner (ωf x) k (altBasisForm n k I) (altBasisForm n k J')) u).ofLp J =
        if J' = J then
          (volVal (ωf x) : ℂ) *
            ∑ I : Fin k ↪o Fin (2 * n),
              altInner (ωf x) k (altBasisForm n k I) (altBasisForm n k J) * u.ofLp I
        else 0 := by
      intro J'
      rw [hofLp_sum, Finset.sum_apply]
      by_cases hEq : J' = J
      · subst hEq
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        change (((volVal (ωf x) : ℂ) *
            altInner (ωf x) k (altBasisForm n k I) (altBasisForm n k J')) *
            (u.ofLp I * (EuclideanSpace.single J' (1 : ℂ)).ofLp J')) = _
        simp [EuclideanSpace.single]; ring
      · simp only [hEq, ↓reduceIte]
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        change (((volVal (ωf x) : ℂ) *
            altInner (ωf x) k (altBasisForm n k I) (altBasisForm n k J')) *
            (u.ofLp I * (EuclideanSpace.single J' (1 : ℂ)).ofLp J)) = 0
        simp [EuclideanSpace.single, Ne.symm hEq]
    simp only [sum_apply, hJ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hdecomp]
  refine ContDiffOn.sum fun J _ ↦ ContDiffOn.sum fun I _ ↦ ?_
  refine (elemCLM I J).contDiff.comp_contDiffOn (hvol_cd.mul ?_)
  dsimp only [altInner]
  refine contDiffOn_const.mul (ContDiffOn.sum fun A _ ↦ ContDiffOn.sum fun B _ ↦ ?_)
  refine (ContDiffOn.mul ?_ contDiffOn_const).mul contDiffOn_const
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_prod (t := Finset.univ) fun r _ ↦
      ((contDiffOn_gramMatrix_inv_entry hω_cd hdet_ne (A r) (B r)).of_le (by simp)).comp
        (eucRealCoordEquiv n).contDiff.contDiffOn fun _ hx ↦ hx)

/-- Hermitian symmetry and strict positive-definiteness of `cinfChartMetricOp g e he k` on `U_e`. -/
theorem cinfChartMetricOp_hermitian_and_pos {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : eucRealCoordEquiv n x ∈ e.target) :
    (∀ u v : AltFiber n k,
      ⟪cinfChartMetricOp g e he k x u, v⟫_ℂ = ⟪u, cinfChartMetricOp g e he k x v⟫_ℂ) ∧
    (∀ u : AltFiber n k, u ≠ 0 →
      0 < (⟪u, cinfChartMetricOp g e he k x u⟫_ℂ).re ∧
      (⟪u, cinfChartMetricOp g e he k x u⟫_ℂ).im = 0) := by
  let ω₀ := g.kahlerForm.inChart e he (eucRealCoordEquiv n x)
  have hr := g.real e he (eucRealCoordEquiv n x)
  have hJ := g.oneOne e he (eucRealCoordEquiv n x)
  have hp := g.pos e he hx
  constructor
  · intro u v
    rw [← inner_conj_symm (cinfChartMetricOp g e he k x u) v, cinfChartMetricOp_inner_eq_altInner,
      cinfChartMetricOp_inner_eq_altInner]
    have hconj_in : star (altInner ω₀ k ((altCoordEquiv n k).symm u)
          (conjAltForm ((altCoordEquiv n k).symm v))) =
        altInner ω₀ k ((altCoordEquiv n k).symm v) (conjAltForm ((altCoordEquiv n k).symm u)) := by
      rw [altInner_symm ω₀ hr hJ hp ((altCoordEquiv n k).symm v)]
      dsimp only [altInner]
      rw [star_mul', star_sum]
      have hfact : star ((k.factorial : ℂ)⁻¹) = (k.factorial : ℂ)⁻¹ := by simp
      rw [hfact]; congr 1
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp only [star_mul', conjAltForm_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
    change star ((volVal ω₀ : ℂ) * altInner ω₀ k ((altCoordEquiv n k).symm u)
        (conjAltForm ((altCoordEquiv n k).symm v))) = _
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj_in]
  · intro u hu
    rw [cinfChartMetricOp_inner_eq_altInner]
    have hu' : (altCoordEquiv n k).symm u ≠ 0 := fun h0 ↦
      hu ((altCoordEquiv n k).symm.injective (h0.trans (map_zero _).symm))
    have hin := altInner_self_nonneg_and_pos ω₀ hr hJ hp ((altCoordEquiv n k).symm u)
    have hvol := (kahlerTwoForm_volume_pos ω₀ hr hJ hp).2
    constructor
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hvol (hin.2.2 hu')
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hin.1,
        mul_zero]

/-- **Chart-Local `L²` Metric Weight Formula**:
If `α` is supported inside a compact subset `K ⊆ e.source` of a holomorphic chart `e`, then
`cinfFormL2Inner g k α β` equals the exact Euclidean Bochner integral over `ℝ^{2n}` of
`⟪β_e(x), cinfChartMetricOp g e he k x (α_e(x))⟫_ℂ`! -/
theorem cinfFormL2Inner_eq_eucIntegral_of_support_subset {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    (α β : CInfDifferentialForm n M k)
    (K : Set M) (hK_comp : IsCompact K) (hK_sub : K ⊆ e.source)
    (hsupp : ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ K → α.inChart e' he' w = 0) :
    cinfFormL2Inner g k α β =
      ∫ x : EuclideanSpace ℝ (Fin (2 * n)),
        ⟪cinfFormInEucChart n k e he β x,
          cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he α x)⟫_ℂ := by
  by_cases hk : k ≤ 2 * n
  · rw [cinfFormL2Inner_of_le hk]
    let Ω : CInfDifferentialForm n M (2 * n) :=
      CInfDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (cinfWedge n M k (2 * n - k) α (cinfHodgeStar g k (cinfConjForm n M k β)))
    have hΩ_supp : ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
        (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ K → Ω.inChart e' he' w = 0 := by
      intro e' he' w hw hnotK
      dsimp only [Ω]
      rw [CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        hsupp e' he' w hw hnotK, altWedge_zero_left_form, map_zero]
    rw [manifoldIntegral_eq_chartIntegral_of_support_subset he Ω K hK_comp hK_sub hΩ_supp]
    dsimp only [chartIntegral]
    -- Extend `∫ w in e.target` to `∫ w : Fin n → ℂ` since `Ω.inChart e he w = 0` outside:
    have hfull : (∫ w in e.target, Ω.inChart e he w (stdRealBasis n)) =
        ∫ w : Fin n → ℂ, Ω.inChart e he w (stdRealBasis n) := by
      rw [← MeasureTheory.integral_indicator e.open_target.measurableSet]
      congr 1; funext w
      by_cases hw : w ∈ e.target
      · simp [hw]
      · simp [hw, Ω.zero_outside e he w hw]
    let eM : EuclideanSpace ℝ (Fin (2 * n)) ≃ᵐ (Fin n → ℂ) :=
      (eucRealCoordEquiv n).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving eM volume volume := measurePreserving_eucRealCoordEquiv n
    have heM : ∀ y, eM y = eucRealCoordEquiv n y := fun _ ↦ rfl
    rw [hfull, ← hmp.integral_comp'
      (g := fun w : Fin n → ℂ ↦ Ω.inChart e he w (stdRealBasis n))]
    congr 1; funext x
    rw [heM]
    by_cases hx : eucRealCoordEquiv n x ∈ e.target
    · rw [cinfChartMetricOp_inner_eq_altInner]
      dsimp only [Ω, cinfFormInEucChart]
      rw [(altCoordEquiv n k).symm_apply_apply, (altCoordEquiv n k).symm_apply_apply,
        CInfDifferentialForm.inChart_castDeg, cinfWedge_inChart,
        cinfHodgeStar_inChart_of_mem hk g _ e he hx, cinfConjForm_inChart,
        altWedge_hodgeStar hk _ (g.real e he _) (g.oneOne e he _) (g.pos e he hx),
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm]
      have hvol_eq : ((volVal (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)) : ℝ) : ℂ) =
          volForm (g.kahlerForm.inChart e he (eucRealCoordEquiv n x)) (stdRealBasis n) :=
        Complex.ext rfl (by
          simp [volForm, (kahlerTwoForm_volume_pos _ (g.real e he _) (g.oneOne e he _)
            (g.pos e he hx)).1])
      rw [hvol_eq]
    · rw [Ω.zero_outside e he _ hx]
      have hα0 : cinfFormInEucChart n k e he α x = 0 := by
        dsimp only [cinfFormInEucChart]; rw [α.zero_outside e he _ hx, map_zero]
      rw [hα0, map_zero, inner_zero_right]
      rfl
  · have hα0 : α = 0 := cinfDifferentialForm_eq_zero_of_gt (by omega) α
    subst hα0
    simp only [cinfFormL2Inner_zero_left]
    have h0 : ∀ x, cinfFormInEucChart n k e he (0 : CInfDifferentialForm n M k) x = 0 := fun x ↦ by
      dsimp only [cinfFormInEucChart]; simp
    simp [h0]

/-- Self-pairing corollary of `cinfFormL2Inner_eq_eucIntegral_of_support_subset`:
`⟨α, α⟩_{L²} = ∫ x, ⟪metricOp x (u x), u x⟫_ℂ`. -/
theorem cinfFormL2Inner_self_eq_eucIntegral_of_support_subset {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    (α : CInfDifferentialForm n M k)
    (K : Set M) (hK_comp : IsCompact K) (hK_sub : K ⊆ e.source)
    (hsupp : ∀ (e' : OpenPartialHomeomorph M (Fin n → ℂ)) (he' : e' ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e'.target → e'.symm w ∉ K → α.inChart e' he' w = 0) :
    cinfFormL2Inner g k α α =
      ∫ x : EuclideanSpace ℝ (Fin (2 * n)),
        ⟪cinfChartMetricOp g e he k x (cinfFormInEucChart n k e he α x),
          cinfFormInEucChart n k e he α x⟫_ℂ := by
  rw [cinfFormL2Inner_eq_eucIntegral_of_support_subset g he α α K hK_comp hK_sub hsupp]
  congr 1; funext x
  by_cases hx : eucRealCoordEquiv n x ∈ e.target
  · exact ((cinfChartMetricOp_hermitian_and_pos g e he hx).1 _ _).symm
  · have hα0 : cinfFormInEucChart n k e he α x = 0 := by
      dsimp only [cinfFormInEucChart]; rw [α.zero_outside e he _ hx, map_zero]
    rw [hα0, map_zero, inner_zero_right]

-- === SECTION 4: C^∞ Harmonic Surjectivity → Canonical Pure ℚ-Hodge Structure Bridge ===

open scoped Simplicial in
private lemma realCInfSimplexIntegral_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] [IsManifold (𝓘(ℝ, Fin n → ℂ)) ∞ M]
    (σ : (RealSmoothSingularSet (Fin n → ℂ) M) _⦋k⦌) (α : CInfDifferentialForm n M k) :
    realCInfSimplexIntegral (Fin n → ℂ) M k σ
        (cinfFormEquivReal n M k (cinfConjForm n M k α)) =
      star (realCInfSimplexIntegral (Fin n → ℂ) M k σ (cinfFormEquivReal n M k α)) := by
  let U := Classical.choose (Subtype.property σ)
  have hU_spec := Classical.choose_spec (Subtype.property σ)
  let g := Classical.choose hU_spec
  have hg_spec := Classical.choose_spec hU_spec
  have hpull_conj : ∀ x v,
      realPullbackAlongSmoothMap (Fin n → ℂ) M k k U g
          (cinfFormEquivReal n M k (cinfConjForm n M k α)) x v =
        star (realPullbackAlongSmoothMap (Fin n → ℂ) M k k U g
          (cinfFormEquivReal n M k α) x v) := by
    intro x v
    classical
    dsimp only [realPullbackAlongSmoothMap]
    split_ifs with hx
    · rfl
    · simp
  cases k with
  | zero =>
    exact hpull_conj 0 Fin.elim0
  | succ m =>
    change euclideanSimplexIntegral (m + 1) _ = star (euclideanSimplexIntegral (m + 1) _)
    dsimp only [euclideanSimplexIntegral]
    have hfun :
        (fun x ↦ realPullbackAlongSmoothMap (Fin n → ℂ) M (m + 1) (m + 1) U g
            (cinfFormEquivReal n M (m + 1) (cinfConjForm n M (m + 1) α)) x
            (fun j ↦ Pi.single j (1 : ℝ))) =
        fun x ↦ Complex.conjCLE.toContinuousLinearMap
          (realPullbackAlongSmoothMap (Fin n → ℂ) M (m + 1) (m + 1) U g
            (cinfFormEquivReal n M (m + 1) α) x (fun j ↦ Pi.single j (1 : ℝ))) :=
      funext fun x ↦ hpull_conj x (fun j ↦ Pi.single j (1 : ℝ))
    have hint : IntegrableOn
        (fun x ↦ realPullbackAlongSmoothMap (Fin n → ℂ) M (m + 1) (m + 1) U g
          (cinfFormEquivReal n M (m + 1) α) x (fun j ↦ Pi.single j (1 : ℝ)))
        (stdEuclideanSimplex (m + 1)) volume :=
      (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
        (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
        (contDiffOn_realPullbackAlongSmoothMap hg_spec.1 hg_spec.2.2.1 hg_spec.2.2.2.2
          (cinfFormEquivReal n M (m + 1) α))).continuousOn.mono hg_spec.2.1).integrableOn_compact
        (isCompact_stdEuclideanSimplex (m + 1))
    rw [hfun, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
    rfl

/-- **Conjugation Compatibility of `cinfDeRhamToSmoothSingular`**:
`cinfDeRhamToSmoothSingular [conj α] = conj (cinfDeRhamToSmoothSingular [α])`. -/
theorem cinfDeRhamToSmoothSingular_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : CInfDifferentialForm n M k) (hα : cinfExtDeriv n M k α = 0) :
    cinfDeRhamToSmoothSingular n M k
        (cinfDeRhamClass (cinfConjForm n M k α) (by rw [cinfExtDeriv_conjForm, hα, map_zero])) =
      smoothSingularCohomologyConj n M k
        (cinfDeRhamToSmoothSingular n M k (cinfDeRhamClass α hα)) := by
  let := isManifold_real_infty n M
  change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M k) = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  funext σ
  exact realCInfSimplexIntegral_conj σ α

/-- Canonical `ℂ`-linear isomorphism `ℋ^k_{C^∞}(M, g) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` obtained
from `C^∞` harmonic surjectivity and the de Rham / singular comparison bijections! -/
def cinfHarmonicToComplexSingularEquiv {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k)) :
    CInfHarmonicForms g k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of M) k) :=
  ((LinearEquiv.ofBijective (cinfHarmonicToCInfDeRham g k)
      ⟨cinfHarmonicToCInfDeRham_injective g, hsurj⟩).trans
    (LinearEquiv.ofBijective (cinfDeRhamToSmoothSingular n M k) hDR)).trans
    (LinearEquiv.ofBijective (singularToSmoothSingular n M k) hSing).symm

/-- **Canonical `(r, k - r)` Hodge Piece from `C^∞` Harmonics**:
maps `r : ℤ` to the image of `CInfHarmonicBidegree g k r.toNat` (for `0 ≤ r`, else `⊥`) in
`Complexification (RationalSingularCohomology (TopCat.of M) k)`. -/
def canonicalHodgePieceOfCInfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    (r : ℤ) :
    Submodule ℂ (Complexification (RationalSingularCohomology (TopCat.of M) k)) :=
  if 0 ≤ r then
    (CInfHarmonicBidegree g k r.toNat).map
      (cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing).toLinearMap
  else ⊥

/-- **Canonical Internal Direct Sum Decomposition from `C^∞` Harmonics**. -/
theorem canonicalHodgePieceOfCInfHarmonics_isInternal {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k)) :
    DirectSum.IsInternal (canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing) := by
  let e := cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing
  have hint := isInternal_cinfHarmonicBidegree g k
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
  constructor
  · intro r
    by_cases hr : 0 ≤ r
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx1
      simp only [hr, ↓reduceIte, Submodule.mem_map] at hx1
      obtain ⟨α, hα, rfl⟩ := hx1
      have hsub : (⨆ (q : ℤ) (_ : q ≠ r),
            canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing q) ≤
          (⨆ (j : ℕ) (_ : j ≠ r.toNat), CInfHarmonicBidegree g k j).map e.toLinearMap := by
        refine iSup₂_le fun q hqr ↦ ?_
        by_cases hq : 0 ≤ q
        · dsimp only [canonicalHodgePieceOfCInfHarmonics]
          simp only [hq, ↓reduceIte]
          have hne : q.toNat ≠ r.toNat := by omega
          exact Submodule.map_mono (le_iSup₂_of_le q.toNat hne le_rfl)
        · dsimp only [canonicalHodgePieceOfCInfHarmonics]
          simp only [hq, ↓reduceIte]
          exact bot_le
      have hx2' := hsub hx2
      rw [Submodule.mem_map] at hx2'
      obtain ⟨β, hβ, hβe⟩ := hx2'
      have hαβ : α = β := e.injective hβe.symm
      subst hαβ
      have hdisj := hint.1 r.toNat
      rw [Submodule.disjoint_def] at hdisj
      have hα0 : α = 0 := hdisj α hα hβ
      rw [hα0, map_zero]
    · dsimp only [canonicalHodgePieceOfCInfHarmonics]
      simp only [hr, ↓reduceIte]
      exact disjoint_bot_left
  · rw [eq_top_iff]
    intro x _
    have hmem : e.symm x ∈ (⨆ j : ℕ, CInfHarmonicBidegree g k j) := by
      rw [hint.2]; trivial
    have hle : (⨆ j : ℕ, CInfHarmonicBidegree g k j).map e.toLinearMap ≤
        ⨆ r : ℤ, canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing r := by
      rw [Submodule.map_iSup]
      refine iSup_le fun j ↦ ?_
      refine le_iSup_of_le (j : ℤ) ?_
      dsimp only [canonicalHodgePieceOfCInfHarmonics]
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact le_rfl
    exact hle ⟨e.symm x, hmem, e.apply_symm_apply x⟩

/-- **Canonical Hodge Conjugation Symmetry** (`conj(H^{r,k-r}) ⊆ H^{k-r,r}`) from `C^∞` forms. -/
theorem canonicalHodgePieceOfCInfHarmonics_symmetry {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    (r : ℤ) (x : Complexification (RationalSingularCohomology (TopCat.of M) k))
    (hx : x ∈ canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing r) :
    complexificationConj _ x ∈
      canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing ((k : ℤ) - r) := by
  by_cases hr : 0 ≤ r
  · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx ⊢
    simp only [hr, ↓reduceIte, Submodule.mem_map] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    by_cases hrk : r ≤ (k : ℤ)
    · have hkr : 0 ≤ (k : ℤ) - r := by omega
      simp only [hkr, ↓reduceIte, Submodule.mem_map]
      let αbar : CInfHarmonicForms g k :=
        ⟨cinfConjForm n M k α.val, cinfConjForm_mem_cinfHarmonicForms g α.prop⟩
      have hαbar_mem : αbar ∈ CInfHarmonicBidegree g k ((k : ℤ) - r).toNat := by
        have hEq : ((k : ℤ) - r).toNat = k - r.toNat := by omega
        rw [hEq]
        exact cinfConjForm_mem_cinfHarmonicBidegree (by omega : r.toNat ≤ k) g hα
      refine ⟨αbar, hαbar_mem, ?_⟩
      apply hSing.1
      rw [singularToSmoothSingular_conj]
      have h1 : singularToSmoothSingular n M k
          ((cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing).toLinearMap αbar) =
          cinfDeRhamToSmoothSingular n M k (cinfHarmonicToCInfDeRham g k αbar) :=
        (LinearEquiv.ofBijective (singularToSmoothSingular n M k) hSing).apply_symm_apply _
      have h2 : singularToSmoothSingular n M k
          ((cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing).toLinearMap α) =
          cinfDeRhamToSmoothSingular n M k (cinfHarmonicToCInfDeRham g k α) :=
        (LinearEquiv.ofBijective (singularToSmoothSingular n M k) hSing).apply_symm_apply _
      rw [h1, h2]
      exact cinfDeRhamToSmoothSingular_conj α.val (cinfHarmonicDeRham_closed g α.prop)
    · have hbot := cinfBidegreeForms_eq_bot_of_deg_lt (n := n) (M := M) (by omega : k < r.toNat)
      have hα0 : α.val = 0 := by
        have hmem : α.val ∈ CInfBidegreeForms n M k r.toNat := hα
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      have hαeq : α = 0 := Subtype.ext hα0
      subst hαeq
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
  · dsimp only [canonicalHodgePieceOfCInfHarmonics] at hx
    simp only [hr, ↓reduceIte, Submodule.mem_bot] at hx
    subst hx
    rw [map_zero]
    exact Submodule.zero_mem _

/-- **Canonical Pure `ℚ`-Hodge Structure of Weight `k` from `C^∞` Harmonics**:
given `C^∞` harmonic surjectivity, de Rham / singular comparison bijections, and
finite-dimensionality of `H^k_{sing}(M, ℚ)`, constructs `PureHodgeStructure (k : ℤ)` directly! -/
def canonicalPureHodgeStructureOfCInfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    [Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) k)] :
    PureHodgeStructure (k : ℤ) where
  carrier := RationalSingularCohomology (TopCat.of M) k
  hodgePiece := canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing
  isInternal := canonicalHodgePieceOfCInfHarmonics_isInternal g k hsurj hDR hSing
  hodgeSymmetry := canonicalHodgePieceOfCInfHarmonics_symmetry g k hsurj hDR hSing

/-- Every `C^∞` harmonic `(p, k - p)`-form maps into the canonical Hodge piece `H^{p, k - p}`! -/
theorem cinfHarmonicBidegree_mem_canonicalHodgePiece {n k p : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (hsurj : Function.Surjective (cinfHarmonicToCInfDeRham g k))
    (hDR : Function.Bijective (cinfDeRhamToSmoothSingular n M k))
    (hSing : Function.Bijective (singularToSmoothSingular n M k))
    {α : CInfHarmonicForms g k} (hα : α ∈ CInfHarmonicBidegree g k p) :
    cinfHarmonicToComplexSingularEquiv g k hsurj hDR hSing α ∈
      canonicalHodgePieceOfCInfHarmonics g k hsurj hDR hSing (p : ℤ) := by
  dsimp only [canonicalHodgePieceOfCInfHarmonics]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Submodule.mem_map]
  exact ⟨α, hα, rfl⟩

end HodgeConjecture.Cohomology
