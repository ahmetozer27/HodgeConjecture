/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.CanonicalCycleClassMap
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase 26B (Module 26B-1): Singularity-Free Polar Cauchy–Pompeiu, Polydisc `∂∂̄`-Lemma,
# Čech–de Rham–Singular Denominator Clearing and Hermitian Holomorphic Line Bundles

This module establishes the first cornerstone of the unconditional zero-free-field Lefschetz `(1, 1)` theorem:

1. **Singularity-Free Polar Cauchy–Pompeiu Operator & Polydisc `∂̄`-Poincaré Lemma**:
   - Proves `∂_z̄ (T_R g) = g` via a `C^∞` integral over the compact rectangle `[0, R] × [0, 2π]`
     (with no `1/w` singularity).
   - Inductive `exists_dbar_sol_polydisc` for `∂̄`-closed `(0, 1)`-forms in `d` variables.
2. **Local Real `∂∂̄`-Lemma on a Polydisc (`exists_ddbar_potential_polydisc`)**:
   - For a closed real `(1, 1)`-form `η`, a smooth real potential `φ` satisfying
     `a_φ = (i/4)(∂̄ φ - ∂ φ)` and `d a_φ = η`.
3. **Polydisc-Enclosed Chart-Convex Good Cover (`exists_polydiscChartConvexGoodCover`)**:
   - Finite chart-convex good cover on any smooth projective variety such that every `U_i` stays
     within `B(a_i, R_i) ⊂ B(a_i, 2 R_i) ⊆ c_i.target`.
4. **3-Step Čech–de Rham–Singular Zig-Zag & Denominator Clearing**:
   - For every rational `(1, 1)` Hodge class `α ∈ Hdg¹(X)`, an integer `m > 0` and a Hermitian
     holomorphic line bundle `L` satisfying `[Θ(L)] = π · (1 ⊗ (m • α))`.
5. **Line Bundle Operations (`HermHolLineBundle`)**:
   - `trivial`, `tensor`, `dual`, `pow`, `pullback`, `projHyperplane` (`𝒪(1)`), `hyperplane`,
     and `anticanonical` (`K_X⁻¹`).
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial Topology

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Parametric Integral Smoothness, Polar Cauchy–Pompeiu, and ∂̄-Poincaré ===

section PolarCauchyPompeiu

/-- Parametric differentiation of a compact-interval Bochner integral of a `C^n` map:
`x ↦ ∫ t in Icc a b, G x t` is `ContDiff ℝ n` for every `n : ℕ`. -/
lemma contDiff_setIntegral_Icc {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {G : E → ℝ → F},
      ContDiff ℝ (n : WithTop ℕ∞) (fun p : E × ℝ ↦ G p.1 p.2) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x : E ↦ ∫ t in Set.Icc a b, G x t) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    simp only [Nat.cast_zero] at hG ⊢
    rw [contDiff_zero, continuous_iff_continuousAt]
    intro x₀
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc a b) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    have hcont : Continuous (fun p : E × ℝ ↦ G p.1 p.2) := hG.continuous
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine continuousAt_of_dominated
      (F := G) (μ := volume.restrict (Set.Icc a b))
      (bound := fun _ ↦ max C 0) (x₀ := x₀) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x ↦
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
      exact (hC (x, t) ⟨hx, ht⟩).trans (le_max_left C 0)
    · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · exact Eventually.of_forall fun t ↦
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt
  | succ n ih =>
    intro F _ _ _ G hG
    have hG1 : ContDiffOn ℝ 1 G.uncurry (Set.univ ×ˢ Set.Icc a b) :=
      (hG.of_le (by simp)).contDiffOn
    have hderiv : ∀ x : E,
        HasFDerivAt (fun y : E ↦ ∫ t in Set.Icc a b, G y t)
          (∫ t in Set.Icc a b, fderiv ℝ (fun y : E ↦ G y t) x) x := fun x ↦
      hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc (by simp) Subset.rfl hG1
    have hfd_eq : fderiv ℝ (fun y : E ↦ ∫ t in Set.Icc a b, G y t) =
        fun x : E ↦ ∫ t in Set.Icc a b, fderiv ℝ (fun y : E ↦ G y t) x :=
      funext fun x ↦ (hderiv x).fderiv
    have hcomp_eq : (fun p : E × ℝ ↦ fderiv ℝ (fun y : E ↦ G y p.2) p.1) =
        fun p : E × ℝ ↦ (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2) p).comp
          (ContinuousLinearMap.inl ℝ E ℝ) := by
      funext ⟨x, t⟩
      have hG_diff : HasFDerivAt (fun q : E × ℝ ↦ G q.1 q.2)
          (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2) (x, t)) (x, t) :=
        (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hinl : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
      exact (hG_diff.comp x hinl).fderiv
    have hfd_cd : ContDiff ℝ (n : WithTop ℕ∞)
        (fun p : E × ℝ ↦ fderiv ℝ (fun y : E ↦ G y p.2) p.1) := by
      rw [hcomp_eq]
      let postComp : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
        ContinuousLinearMap.compL ℝ E (E × ℝ) F |>.flip (ContinuousLinearMap.inl ℝ E ℝ)
      have hG_fd : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2)) := by
        have h' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun q : E × ℝ ↦ G q.1 q.2) := by
          simpa [Nat.cast_add, Nat.cast_one] using hG
        exact h'.fderiv_right (by simp)
      exact postComp.contDiff.comp hG_fd
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hfd_eq]
      exact ih (F := E →L[ℝ] F) hfd_cd

/-- A compact-interval Bochner integral of a `C^∞` map is `C^∞`. -/
theorem contDiff_infty_setIntegral_Icc {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : E → ℝ → F}
    (hG : ContDiff ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2)) :
    ContDiff ℝ ∞ (fun x : E ↦ ∫ t in Set.Icc a b, G x t) :=
  contDiff_infty.mpr fun n ↦ contDiff_setIntegral_Icc n (hG.of_le (by simp))

/-- Directional Fréchet derivative under a compact-interval Bochner integral. -/
lemma fderiv_setIntegral_Icc_apply {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : E → ℝ → F}
    (hG : ContDiff ℝ ∞ (fun p : E × ℝ ↦ G p.1 p.2)) (x u : E) :
    fderiv ℝ (fun y : E ↦ ∫ t in Set.Icc a b, G y t) x u =
      ∫ t in Set.Icc a b, fderiv ℝ (fun y : E ↦ G y t) x u := by
  have hG1 : ContDiffOn ℝ 1 G.uncurry (Set.univ ×ˢ Set.Icc a b) :=
    (hG.of_le (by simp)).contDiffOn
  have hderiv : HasFDerivAt (fun y : E ↦ ∫ t in Set.Icc a b, G y t)
      (∫ t in Set.Icc a b, fderiv ℝ (fun y : E ↦ G y t) x) x :=
    hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc (by simp) Subset.rfl hG1
  rw [hderiv.fderiv]
  have hint : IntegrableOn (fun t : ℝ ↦ fderiv ℝ (fun y : E ↦ G y t) x) (Set.Icc a b) volume := by
    have hcomp_eq : (fun t : ℝ ↦ fderiv ℝ (fun y : E ↦ G y t) x) =
        fun t : ℝ ↦ (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2) (x, t)).comp
          (ContinuousLinearMap.inl ℝ E ℝ) := by
      funext t
      have hG_diff : HasFDerivAt (fun q : E × ℝ ↦ G q.1 q.2)
          (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2) (x, t)) (x, t) :=
        (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hinl : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
      exact (hG_diff.comp x hinl).fderiv
    rw [hcomp_eq]
    let postComp : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ E (E × ℝ) F |>.flip (ContinuousLinearMap.inl ℝ E ℝ)
    have hG_fd : ContDiff ℝ 1 (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2)) :=
      hG.fderiv_right (m := 1) (by simp)
    have hcont : Continuous (fun t : ℝ ↦ postComp (fderiv ℝ (fun q : E × ℝ ↦ G q.1 q.2) (x, t))) :=
      postComp.continuous.comp (hG_fd.continuous.comp (continuous_const.prodMk continuous_id))
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  exact ((ContinuousLinearMap.apply ℝ F u).integral_comp_comm hint).symm

/-- 1D Wirtinger antiholomorphic derivative `∂_z̄ f z = (1/2) (f_x(z) + i f_y(z))`. -/
def dbar1D (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z (1 : ℂ) + Complex.I * fderiv ℝ f z Complex.I)

/-- 1D polar exponential `e^{i θ} = cos θ + i sin θ`. -/
def polarExp (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

lemma contDiff_polarExp : ContDiff ℝ ∞ polarExp := by
  have hlin : ContDiff ℝ ∞ (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) :=
    ((ContinuousLinearMap.mul ℝ ℂ) Complex.I).contDiff.comp Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  exact (hexp.restrict_scalars ℝ).comp hlin

lemma norm_polarExp (θ : ℝ) : ‖polarExp θ‖ = 1 := by
  dsimp [polarExp]
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

lemma polarExp_zero : polarExp 0 = 1 := by
  simp [polarExp]

lemma polarExp_two_pi : polarExp (2 * Real.pi) = 1 := by
  dsimp [polarExp]
  rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_two_pi_mul_I

lemma polarExp_neg_mul_polarExp (θ : ℝ) : polarExp (-θ) * polarExp θ = 1 := by
  dsimp [polarExp]
  rw [← Complex.exp_add]
  have h0 : Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 := by
    rw [Complex.ofReal_neg]; ring
  rw [h0, Complex.exp_zero]

lemma polarExp_eq_cos_add_sin_I (θ : ℝ) :
    polarExp θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  dsimp [polarExp]
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma hasDerivAt_polarExp (θ : ℝ) :
    HasDerivAt polarExp (Complex.I * polarExp θ) θ := by
  have hEq : polarExp = fun t : ℝ ↦
      Complex.ofRealCLM (Real.cos t) + Complex.ofRealCLM (Real.sin t) * Complex.I :=
    funext polarExp_eq_cos_add_sin_I
  rw [hEq]
  have hcos : HasDerivAt (fun t : ℝ ↦ Complex.ofRealCLM (Real.cos t))
      ((-Real.sin θ : ℝ) : ℂ) θ := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
    exact h1
  have hsin : HasDerivAt (fun t : ℝ ↦ Complex.ofRealCLM (Real.sin t) * Complex.I)
      ((Real.cos θ : ℂ) * Complex.I) θ := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
    exact h1.mul_const Complex.I
  have hsum := hcos.add hsin
  convert hsum using 1
  simp only [Complex.ofReal_neg, Complex.ofRealCLM_apply]
  linear_combination (Real.sin θ : ℂ) * Complex.I_mul_I

/-- **Singularity-Free 1D Polar Cauchy–Pompeiu Integral Operator**:
`T_R g z = -(1 / π) ∫_{r ∈ [0, R]} ∫_{θ ∈ [0, 2π]} g(z + r e^{iθ}) e^{-iθ} dθ dr`. -/
def cauchyPompeiu1D (R : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((Real.pi : ℂ)⁻¹) *
    ∫ r in Set.Icc (0 : ℝ) R,
      ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        g (z + (r : ℂ) * polarExp θ) * polarExp (-θ)

/-- Pointwise polar Cauchy–Riemann chain-rule identity:
`e^{-iθ} (∂_z̄ g)(z + r e^{iθ}) = (1/2) ∂_r [g(z + r e^{iθ})] + (i / (2r)) ∂_θ [g(z + r e^{iθ})]`.
-/
lemma polar_dbar1D_identity {g : ℂ → ℂ} {z : ℂ} {r θ : ℝ} (hr : r ≠ 0)
    (_hg : DifferentiableAt ℝ g (z + (r : ℂ) * polarExp θ)) :
    let w := z + (r : ℂ) * polarExp θ
    let L := fderiv ℝ g w
    dbar1D g w * polarExp (-θ) =
      (1 / 2 : ℂ) * L (polarExp θ) +
      (Complex.I / (2 * (r : ℂ))) * L ((r : ℂ) * (Complex.I * polarExp θ)) := by
  intro w L
  have hpe : polarExp θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
    polarExp_eq_cos_add_sin_I θ
  have hpen : polarExp (-θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [polarExp_eq_cos_add_sin_I (-θ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have h1 : L (polarExp θ) = (Real.cos θ : ℂ) * L 1 + (Real.sin θ : ℂ) * L Complex.I := by
    have hvec : polarExp θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
      rw [hpe]; simp [Complex.real_smul]
    rw [hvec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h2 : L ((r : ℂ) * (Complex.I * polarExp θ)) =
      (r : ℂ) * (-(Real.sin θ : ℂ) * L 1 + (Real.cos θ : ℂ) * L Complex.I) := by
    have hvec : (r : ℂ) * (Complex.I * polarExp θ) =
        (-(r * Real.sin θ)) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
      rw [hpe]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, mul_one]
      linear_combination (r : ℂ) * (Real.sin θ : ℂ) * Complex.I_mul_I
    rw [hvec, map_add, map_smul, map_smul]
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  dsimp only [dbar1D]
  rw [hpen, h1, h2]
  have hdiv : Complex.I / (2 * (r : ℂ)) * ((r : ℂ) *
      (-(Real.sin θ : ℂ) * L 1 + (Real.cos θ : ℂ) * L Complex.I)) =
      (Complex.I / 2) * (-(Real.sin θ : ℂ) * L 1 + (Real.cos θ : ℂ) * L Complex.I) := by
    field_simp [hrC]
  rw [hdiv]
  linear_combination -(1 / 2 : ℂ) * (Real.sin θ : ℂ) * L Complex.I * Complex.I_mul_I

/-- **1D Polar Cauchy–Pompeiu Inversion Theorem (`∂_z̄ (T_R g) z = g z`)**:
for EVERY `g : ℂ → ℂ` with `ContDiff ℝ ∞ g`, `0 < R`, and `z : ℂ` such that `g` vanishes on
the outer circle `{z + R e^{iθ} | θ ∈ [0, 2π]}`, we have `dbar1D (cauchyPompeiu1D R g) z = g z`! -/
theorem dbar1D_cauchyPompeiu1D {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    {z : ℂ} (hbdry : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g (z + (R : ℂ) * polarExp θ) = 0) :
    dbar1D (cauchyPompeiu1D R g) z = g z := by
  have hdg_cd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  let H : ℂ → ℝ → ℝ → ℂ := fun y r θ ↦ g (y + (r : ℂ) * polarExp θ) * polarExp (-θ)
  have hH_cd : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × ℝ ↦ H p.1.1 p.1.2 p.2) := by
    dsimp only [H]
    have harg : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × ℝ ↦
        p.1.1 + (p.1.2 : ℂ) * polarExp p.2) :=
      (contDiff_fst.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
          (contDiff_polarExp.comp contDiff_snd))
    have hpe : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × ℝ ↦ polarExp (-p.2)) :=
      contDiff_polarExp.comp (contDiff_snd.neg)
    exact (hg.comp harg).mul hpe
  let Inner : ℂ → ℝ → ℂ := fun y r ↦ ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), H y r θ
  have hInner_cd : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ Inner p.1 p.2) :=
    contDiff_infty_setIntegral_Icc (G := fun (p : ℂ × ℝ) (θ : ℝ) ↦ H p.1 p.2 θ) hH_cd
  have hOuter_cd : ContDiff ℝ ∞ (fun y : ℂ ↦ ∫ r in Set.Icc (0 : ℝ) R, Inner y r) :=
    contDiff_infty_setIntegral_Icc hInner_cd
  have hfd_inner : ∀ (r : ℝ) (u : ℂ),
      fderiv ℝ (fun y : ℂ ↦ Inner y r) z u =
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ g (z + (r : ℂ) * polarExp θ) u * polarExp (-θ) := by
    intro r u
    have hGr : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ H p.1 r p.2) :=
      hH_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [fderiv_setIntegral_Icc_apply hGr z u]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    have hshift : HasFDerivAt (fun y : ℂ ↦ y + (r : ℂ) * polarExp θ)
        (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).add_const _
    have hg_diff : HasFDerivAt g (fderiv ℝ g (z + (r : ℂ) * polarExp θ))
        (z + (r : ℂ) * polarExp θ) :=
      (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hmul : HasFDerivAt (fun y : ℂ ↦ g (y + (r : ℂ) * polarExp θ) * polarExp (-θ))
        (((ContinuousLinearMap.mul ℝ ℂ).flip (polarExp (-θ))).comp
          ((fderiv ℝ g (z + (r : ℂ) * polarExp θ)).comp (ContinuousLinearMap.id ℝ ℂ))) z :=
      ((ContinuousLinearMap.mul ℝ ℂ).flip (polarExp (-θ))).hasFDerivAt.comp z
        (hg_diff.comp z hshift)
    simpa [H, mul_comm] using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) hmul.fderiv
  have hfd_outer : ∀ u : ℂ,
      fderiv ℝ (fun y : ℂ ↦ ∫ r in Set.Icc (0 : ℝ) R, Inner y r) z u =
        ∫ r in Set.Icc (0 : ℝ) R,
          ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
            fderiv ℝ g (z + (r : ℂ) * polarExp θ) u * polarExp (-θ) := by
    intro u
    rw [fderiv_setIntegral_Icc_apply hInner_cd z u]
    exact setIntegral_congr_fun measurableSet_Icc fun r _ ↦ hfd_inner r u
  have hdbar_eq : dbar1D (cauchyPompeiu1D R g) z =
      -((Real.pi : ℂ)⁻¹) *
        ∫ r in Set.Icc (0 : ℝ) R,
          ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
            dbar1D g (z + (r : ℂ) * polarExp θ) * polarExp (-θ) := by
    have hsmul : ∀ u : ℂ, fderiv ℝ (cauchyPompeiu1D R g) z u =
        -((Real.pi : ℂ)⁻¹) *
          fderiv ℝ (fun y : ℂ ↦ ∫ r in Set.Icc (0 : ℝ) R, Inner y r) z u := fun u ↦ by
      have hd : HasFDerivAt (fun y : ℂ ↦ ∫ r in Set.Icc (0 : ℝ) R, Inner y r)
          (fderiv ℝ (fun y : ℂ ↦ ∫ r in Set.Icc (0 : ℝ) R, Inner y r) z) z :=
        (hOuter_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      change fderiv ℝ (fun y ↦ -((Real.pi : ℂ)⁻¹) * ∫ r in Set.Icc (0 : ℝ) R, Inner y r) z u = _
      rw [(hd.const_mul (-((Real.pi : ℂ)⁻¹))).fderiv]
      simp [_root_.smul_apply, smul_eq_mul]
    have hcont_fd : ∀ u : ℂ, Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) u * polarExp (-p.2)) := fun u ↦ by
      have harg : Continuous (fun p : ℝ × ℝ ↦ z + (p.1 : ℂ) * polarExp p.2) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (contDiff_polarExp.continuous.comp continuous_snd))
      exact (((ContinuousLinearMap.apply ℝ ℂ u).continuous.comp
        (hdg_cd.continuous.comp harg)).mul
        (contDiff_polarExp.continuous.comp continuous_snd.neg))
    have hint_in : ∀ (u : ℂ) (r : ℝ), IntegrableOn (fun θ : ℝ ↦
        fderiv ℝ g (z + (r : ℂ) * polarExp θ) u * polarExp (-θ))
        (Set.Icc (0 : ℝ) (2 * Real.pi)) volume := fun u r ↦
      ((hcont_fd u).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
    have hint_out : ∀ u : ℂ, IntegrableOn (fun r : ℝ ↦
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ g (z + (r : ℂ) * polarExp θ) u * polarExp (-θ))
        (Set.Icc (0 : ℝ) R) volume := fun u ↦ by
      have hG_u : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
          fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) u * polarExp (-p.2)) := by
        have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ z + (p.1 : ℂ) * polarExp p.2) :=
          contDiff_const.add
            ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
              (contDiff_polarExp.comp contDiff_snd))
        exact (((ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp
          (hdg_cd.comp harg)).mul (contDiff_polarExp.comp contDiff_snd.neg))
      exact (contDiff_infty_setIntegral_Icc hG_u).continuous.continuousOn.integrableOn_compact
        isCompact_Icc
    dsimp only [dbar1D]
    rw [hsmul 1, hsmul Complex.I, hfd_outer 1, hfd_outer Complex.I]
    have hpull : (1 / 2 : ℂ) * (-((Real.pi : ℂ)⁻¹) *
          (∫ r in Set.Icc (0 : ℝ) R, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
            fderiv ℝ g (z + (r : ℂ) * polarExp θ) 1 * polarExp (-θ)) +
          Complex.I * (-((Real.pi : ℂ)⁻¹) *
          (∫ r in Set.Icc (0 : ℝ) R, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
            fderiv ℝ g (z + (r : ℂ) * polarExp θ) Complex.I * polarExp (-θ)))) =
        -((Real.pi : ℂ)⁻¹) *
          ((1 / 2 : ℂ) *
            ((∫ r in Set.Icc (0 : ℝ) R, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
              fderiv ℝ g (z + (r : ℂ) * polarExp θ) 1 * polarExp (-θ)) +
            Complex.I *
              (∫ r in Set.Icc (0 : ℝ) R, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                fderiv ℝ g (z + (r : ℂ) * polarExp θ) Complex.I * polarExp (-θ)))) := by ring
    rw [hpull]
    congr 1
    rw [← integral_const_mul Complex.I,
      ← integral_add (hint_out 1) ((hint_out Complex.I).const_mul _),
      ← integral_const_mul (1 / 2 : ℂ)]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
    rw [← integral_const_mul Complex.I,
      ← integral_add (hint_in 1 r) ((hint_in Complex.I r).const_mul _),
      ← integral_const_mul (1 / 2 : ℂ)]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    ring
  rw [hdbar_eq]
  let F : ℝ → ℂ := fun r ↦
    ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      dbar1D g (z + (r : ℂ) * polarExp θ) * polarExp (-θ)
  have hF_cont : Continuous F := by
    have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        dbar1D g (z + (p.1 : ℂ) * polarExp p.2) * polarExp (-p.2)) := by
      have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ z + (p.1 : ℂ) * polarExp p.2) :=
        contDiff_const.add
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
            (contDiff_polarExp.comp contDiff_snd))
      have hfd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2)) :=
        hdg_cd.comp harg
      have hd1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
          dbar1D g (z + (p.1 : ℂ) * polarExp p.2)) :=
        contDiff_const.mul (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd).add
          (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp hfd)))
      exact hd1.mul (contDiff_polarExp.comp contDiff_snd.neg)
    exact (contDiff_infty_setIntegral_Icc hcd).continuous
  have hF_radial : ∀ {r : ℝ}, 0 < r →
      F r = (1 / 2 : ℂ) *
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ) := by
    intro r hr
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        dbar1D g (z + (r : ℂ) * polarExp θ) * polarExp (-θ) =
          (1 / 2 : ℂ) * fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ) +
          (Complex.I / (2 * (r : ℂ))) *
            fderiv ℝ g (z + (r : ℂ) * polarExp θ) ((r : ℂ) * (Complex.I * polarExp θ)) :=
      fun θ _ ↦ polar_dbar1D_identity hr.ne' (hg.differentiable (by simp)).differentiableAt
    have hcont_eval : ∀ {X : Type} [TopologicalSpace X] {L : X → (ℂ →L[ℝ] ℂ)} {v : X → ℂ},
        Continuous L → Continuous v → Continuous (fun x ↦ L x (v x)) := by
      intro X _ L v hL hv
      have hEq : (fun x ↦ L x (v x)) = fun x ↦
          (v x).re • L x 1 + (v x).im • L x Complex.I := by
        funext x
        have hvx : v x = (v x).re • (1 : ℂ) + (v x).im • Complex.I := by
          simp only [Complex.real_smul, mul_one, Complex.re_add_im]
        conv_lhs => rw [hvx]
        rw [map_add, map_smul, map_smul]
      rw [hEq]
      exact ((Complex.continuous_re.comp hv).smul
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hL)).add
        ((Complex.continuous_im.comp hv).smul
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hL))
    have hcont1 : Continuous (fun θ : ℝ ↦
        fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ)) := by
      have harg : Continuous (fun θ : ℝ ↦ z + (r : ℂ) * polarExp θ) :=
        continuous_const.add (continuous_const.mul contDiff_polarExp.continuous)
      exact hcont_eval (hdg_cd.continuous.comp harg) contDiff_polarExp.continuous
    have hcont2 : Continuous (fun θ : ℝ ↦
        fderiv ℝ g (z + (r : ℂ) * polarExp θ) ((r : ℂ) * (Complex.I * polarExp θ))) := by
      have harg : Continuous (fun θ : ℝ ↦ z + (r : ℂ) * polarExp θ) :=
        continuous_const.add (continuous_const.mul contDiff_polarExp.continuous)
      exact hcont_eval (hdg_cd.continuous.comp harg)
        (continuous_const.mul (continuous_const.mul contDiff_polarExp.continuous))
    have hθ_zero : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        fderiv ℝ g (z + (r : ℂ) * polarExp θ) ((r : ℂ) * (Complex.I * polarExp θ)) = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hderiv_θ : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ g (z + (r : ℂ) * polarExp t))
            (fderiv ℝ g (z + (r : ℂ) * polarExp θ) ((r : ℂ) * (Complex.I * polarExp θ))) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ ↦ z + (r : ℂ) * polarExp t)
            ((r : ℂ) * (Complex.I * polarExp θ)) θ :=
          ((hasDerivAt_polarExp θ).const_mul (r : ℂ)).const_add z
        have hg_d : HasFDerivAt g (fderiv ℝ g (z + (r : ℂ) * polarExp θ))
            (z + (r : ℂ) * polarExp θ) :=
          (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact hg_d.comp_hasDerivAt θ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ
        (hcont2.continuousOn.intervalIntegrable)]
      rw [polarExp_two_pi, polarExp_zero, sub_self]
    dsimp only [F]
    rw [setIntegral_congr_fun measurableSet_Icc hpt,
      integral_add ((hcont1.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
        ((hcont2.continuousOn.integrableOn_compact isCompact_Icc).const_mul _),
      integral_const_mul, integral_const_mul, hθ_zero, mul_zero, add_zero]
  have heps_eval : ∀ {ε : ℝ}, 0 < ε → ε < R →
      -((Real.pi : ℂ)⁻¹) * (∫ r in ε..R, F r) =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), g (z + (ε : ℂ) * polarExp θ) := by
    intro ε hε hεR
    rw [intervalIntegral.integral_of_le hεR.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∀ r ∈ Set.Icc ε R, F r =
        (1 / 2 : ℂ) * ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ) :=
      fun r hr ↦ hF_radial (lt_of_lt_of_le hε hr.1)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
    have hcont_rθ : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) (polarExp p.2)) := by
      have harg : Continuous (fun p : ℝ × ℝ ↦ z + (p.1 : ℂ) * polarExp p.2) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (contDiff_polarExp.continuous.comp continuous_snd))
      have hfd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2)) :=
        hdg_cd.continuous.comp harg
      have hEq : (fun p : ℝ × ℝ ↦ fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) (polarExp p.2)) =
          fun p ↦ (polarExp p.2).re • fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) 1 +
            (polarExp p.2).im • fderiv ℝ g (z + (p.1 : ℂ) * polarExp p.2) Complex.I := by
        funext p
        have hv : polarExp p.2 = (polarExp p.2).re • (1 : ℂ) + (polarExp p.2).im • Complex.I := by
          simp only [Complex.real_smul, mul_one, Complex.re_add_im]
        conv_lhs => arg 2; rw [hv]
        rw [map_add, map_smul, map_smul]
      rw [hEq]
      exact ((Complex.continuous_re.comp (contDiff_polarExp.continuous.comp continuous_snd)).smul
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hfd)).add
        ((Complex.continuous_im.comp (contDiff_polarExp.continuous.comp continuous_snd)).smul
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hfd))
    have hint_prod : Integrable (Function.uncurry fun r θ : ℝ ↦
        fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ))
        ((volume.restrict (Set.Icc ε R)).prod
          (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact hcont_rθ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hftc_r : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∫ r in Set.Icc ε R, fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ)) =
          -g (z + (ε : ℂ) * polarExp θ) := by
      intro θ hθ
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hεR.le]
      have hderiv_r : ∀ r ∈ Set.uIcc ε R,
          HasDerivAt (fun s : ℝ ↦ g (z + (s : ℂ) * polarExp θ))
            (fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ)) r := by
        intro r _
        have h1 : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * polarExp θ) (polarExp θ) r := by
          have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
          simpa [one_mul] using (hof.mul_const (polarExp θ)).const_add z
        have hg_d : HasFDerivAt g (fderiv ℝ g (z + (r : ℂ) * polarExp θ))
            (z + (r : ℂ) * polarExp θ) :=
          (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
        exact hg_d.comp_hasDerivAt r h1
      have hcont_r : Continuous (fun r : ℝ ↦
          fderiv ℝ g (z + (r : ℂ) * polarExp θ) (polarExp θ)) :=
        hcont_rθ.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r
        (hcont_r.continuousOn.intervalIntegrable), hbdry θ hθ, zero_sub]
    rw [setIntegral_congr_fun measurableSet_Icc hftc_r, integral_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  let eps : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lt : ∀ n : ℕ, eps n < R := fun n ↦ by
    dsimp [eps]
    exact div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heps_tend : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [eps] using tendsto_const_nhds.div_atTop h1
  have hLHS_tend : Tendsto (fun n : ℕ ↦ -((Real.pi : ℂ)⁻¹) * (∫ r in (eps n)..R, F r)) atTop
      (𝓝 (-((Real.pi : ℂ)⁻¹) * ∫ r in Set.Icc (0 : ℝ) R, F r)) := by
    have hI : ∫ r in Set.Icc (0 : ℝ) R, F r = ∫ r in (0 : ℝ)..R, F r := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hR.le]
    rw [hI]
    have hcont_int : Continuous (fun a : ℝ ↦ ∫ r in a..R, F r) := by
      have h1 : Continuous (fun a : ℝ ↦ ∫ r in R..a, F r) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hF_cont.continuousOn.intervalIntegrable) R
      have hEq : (fun a : ℝ ↦ ∫ r in a..R, F r) = fun a : ℝ ↦ -(∫ r in R..a, F r) :=
        funext fun a ↦ intervalIntegral.integral_symm R a
      rw [hEq]
      exact h1.neg
    exact tendsto_const_nhds.mul ((hcont_int.continuousAt.tendsto).comp heps_tend)
  have hRHS_tend : Tendsto (fun n : ℕ ↦
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), g (z + (eps n : ℂ) * polarExp θ)) atTop
      (𝓝 (g z)) := by
    have hcont_avg : Continuous (fun s : ℝ ↦
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), g (z + (s : ℂ) * polarExp θ)) := by
      have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ g (z + (p.1 : ℂ) * polarExp p.2)) :=
        hg.comp (contDiff_const.add
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
            (contDiff_polarExp.comp contDiff_snd)))
      exact continuous_const.mul (contDiff_infty_setIntegral_Icc hcd).continuous
    have hval0 : ((2 * Real.pi : ℂ)⁻¹) *
        (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), g (z + ((0 : ℝ) : ℂ) * polarExp θ)) = g z := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, setIntegral_const,
        Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Complex.real_smul]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero two_ne_zero h1
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    rw [← hval0]
    exact (hcont_avg.continuousAt.tendsto).comp heps_tend
  have hLHS_eq_RHS : (fun n : ℕ ↦ -((Real.pi : ℂ)⁻¹) * (∫ r in (eps n)..R, F r)) =
      fun n : ℕ ↦ ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), g (z + (eps n : ℂ) * polarExp θ) :=
    funext fun n ↦ heps_eval (heps_pos n) (heps_lt n)
  rw [hLHS_eq_RHS] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

/-- Coordinate Wirtinger antiholomorphic partial derivative `∂_{z̄_j} u z` of a scalar function
`u : (Fin d → ℂ) → ℂ`. -/
def dbarCoord {d : ℕ} (u : (Fin d → ℂ) → ℂ) (j : Fin d) (z : Fin d → ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (fderiv ℝ u z (Pi.single j (1 : ℂ)) + Complex.I * fderiv ℝ u z (Pi.single j Complex.I))

/-- Coordinate Wirtinger holomorphic partial derivative `∂_{z_j} u z` of a scalar function
`u : (Fin d → ℂ) → ℂ`. -/
def delCoord {d : ℕ} (u : (Fin d → ℂ) → ℂ) (j : Fin d) (z : Fin d → ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (fderiv ℝ u z (Pi.single j (1 : ℂ)) - Complex.I * fderiv ℝ u z (Pi.single j Complex.I))

lemma dbarCoord_add {d : ℕ} {u v : (Fin d → ℂ) → ℂ} {j : Fin d} {z : Fin d → ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbarCoord (fun y ↦ u y + v y) j z = dbarCoord u j z + dbarCoord v j z := by
  dsimp only [dbarCoord]
  have hfd : fderiv ℝ (fun y ↦ u y + v y) z = fderiv ℝ u z + fderiv ℝ v z :=
    (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv
  rw [hfd]
  simp only [_root_.add_apply]
  ring

lemma dbarCoord_sub {d : ℕ} {u v : (Fin d → ℂ) → ℂ} {j : Fin d} {z : Fin d → ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbarCoord (fun y ↦ u y - v y) j z = dbarCoord u j z - dbarCoord v j z := by
  dsimp only [dbarCoord]
  have hfd : fderiv ℝ (fun y ↦ u y - v y) z = fderiv ℝ u z - fderiv ℝ v z :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  rw [hfd]
  simp only [_root_.sub_apply]
  ring

lemma dbarCoord_congr_of_eventuallyEq {d : ℕ} {u v : (Fin d → ℂ) → ℂ} {j : Fin d} {z : Fin d → ℂ}
    (h : u =ᶠ[𝓝 z] v) : dbarCoord u j z = dbarCoord v j z := by
  simp only [dbarCoord, h.fderiv_eq]

lemma dbarCoord_eq_dbar1D_update {d : ℕ} (u : (Fin d → ℂ) → ℂ) (j : Fin d) (z : Fin d → ℂ)
    (hu : DifferentiableAt ℝ u z) :
    dbarCoord u j z = dbar1D (fun w : ℂ ↦ u (Function.update z j w)) (z j) := by
  let ej : Fin d → ℂ := Pi.single j (1 : ℂ)
  let upd : ℂ → (Fin d → ℂ) := fun w ↦ Function.update z j w
  have hupd_eq : upd = fun w ↦ z + (w - z j) • ej := by
    funext w; ext k
    by_cases hk : k = j
    · subst hk; simp [upd, ej]
    · simp [upd, ej, hk]
  let inc : ℂ →L[ℝ] (Fin d → ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ ej).restrictScalars ℝ
  have hupd_fderiv : HasFDerivAt upd inc (z j) := by
    have hsm : HasFDerivAt (fun w : ℂ ↦ (w - z j) • ej) inc (z j) := by
      have h1 : HasFDerivAt (fun w : ℂ ↦ w - z j) (ContinuousLinearMap.id ℝ ℂ) (z j) :=
        (hasFDerivAt_id (𝕜 := ℝ) (z j)).sub_const (z j)
      have hcomp := inc.hasFDerivAt.comp (z j) h1
      simpa [inc, Function.comp_def] using hcomp
    rw [hupd_eq]
    exact hsm.const_add z
  have hupd_z : upd (z j) = z := Function.update_eq_self j z
  have hcomp := (hupd_z ▸ hu.hasFDerivAt).comp (z j) hupd_fderiv
  have hfd : fderiv ℝ (fun w : ℂ ↦ u (Function.update z j w)) (z j) =
      (fderiv ℝ u z).comp inc := by
    change fderiv ℝ (u ∘ upd) (z j) = _
    simpa [upd, hupd_z] using hcomp.fderiv
  dsimp only [dbarCoord, dbar1D]
  rw [hfd]
  have hv1 : inc (1 : ℂ) = Pi.single j (1 : ℂ) := by
    ext k; simp [inc, ej]
  have hvI : inc Complex.I = Pi.single j Complex.I := by
    ext k
    simp only [inc, ej, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp only [ContinuousLinearMap.comp_apply, hv1, hvI]

/-- Symmetry of mixed antiholomorphic second derivatives
(`∂_{z̄_k} ∂_{z̄_j} u = ∂_{z̄_j} ∂_{z̄_k} u`) for any `C^2` scalar function near `z`. -/
lemma dbarCoord_comm {d : ℕ} {u : (Fin d → ℂ) → ℂ} {z : Fin d → ℂ}
    (hu : ContDiffAt ℝ 2 u z) (j k : Fin d) :
    dbarCoord (dbarCoord u j) k z = dbarCoord (dbarCoord u k) j z := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu.fderiv_right (m := 1) (by norm_num)
  have hsymm : ∀ v₁ v₂ : Fin d → ℂ,
      fderiv ℝ (fun y ↦ fderiv ℝ u y v₁) z v₂ =
        fderiv ℝ (fun y ↦ fderiv ℝ u y v₂) z v₁ := by
    intro v₁ v₂
    have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      (hu1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y v₁) z v₂ = fderiv ℝ (fderiv ℝ u) z v₂ v₁ := by
      have hc := (ContinuousLinearMap.apply ℝ ℂ v₁).hasFDerivAt.comp z h2
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ v₁) ∘ fderiv ℝ u) z v₂ = _
      simpa using congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L v₂) hc.fderiv
    have h1' : fderiv ℝ (fun y ↦ fderiv ℝ u y v₂) z v₁ = fderiv ℝ (fderiv ℝ u) z v₁ v₂ := by
      have hc := (ContinuousLinearMap.apply ℝ ℂ v₂).hasFDerivAt.comp z h2
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ v₂) ∘ fderiv ℝ u) z v₁ = _
      simpa using congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L v₁) hc.fderiv
    rw [h1, h1']
    exact hu.isSymmSndFDerivAt (by norm_num) v₂ v₁
  have hdiff_ev : ∀ v : Fin d → ℂ, DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) z := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z (hu1.differentiableAt (by norm_num))
  have hexp : ∀ (a b : Fin d),
      dbarCoord (dbarCoord u a) b z =
        (1 / 4 : ℂ) *
          (fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a 1)) z (Pi.single b 1) +
           Complex.I * fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a Complex.I)) z (Pi.single b 1) +
           Complex.I * fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a 1)) z (Pi.single b Complex.I) -
           fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a Complex.I)) z (Pi.single b Complex.I)) := by
    intro a b
    dsimp only [dbarCoord]
    have hd := ((hdiff_ev (Pi.single a 1)).hasFDerivAt.add
      ((hdiff_ev (Pi.single a Complex.I)).hasFDerivAt.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    have hfd_eq : fderiv ℝ (dbarCoord u a) z =
        (1 / 2 : ℂ) • (fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a 1)) z +
          Complex.I • fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a Complex.I)) z) := hd.fderiv
    rw [hfd_eq]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    linear_combination (1 / 4 : ℂ) *
      fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single a Complex.I)) z (Pi.single b Complex.I) *
      Complex.I_mul_I
  rw [hexp j k, hexp k j, hsymm (Pi.single j 1) (Pi.single k 1),
    hsymm (Pi.single j Complex.I) (Pi.single k 1),
    hsymm (Pi.single j 1) (Pi.single k Complex.I),
    hsymm (Pi.single j Complex.I) (Pi.single k Complex.I)]
  ring

/-- Smooth 1D radial cutoff `bump1D c r₁ r₂ w`: equals `1` for `‖w - c‖ ≤ r₁`, equals `0` for
`‖w - c‖ ≥ r₂`, and is globally `ContDiff ℝ ∞` on `ℂ`. -/
def bump1D (c : ℂ) (r₁ r₂ : ℝ) (w : ℂ) : ℝ :=
  1 - Real.smoothTransition ((Complex.normSq (w - c) - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma contDiff_bump1D (c : ℂ) (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (bump1D c r₁ r₂) := by
  have hns : ContDiff ℝ ∞ (fun w : ℂ ↦ Complex.normSq (w - c)) := by
    have hsub : ContDiff ℝ ∞ (fun w : ℂ ↦ w - c) := contDiff_id.sub contDiff_const
    have hre : ContDiff ℝ ∞ (fun w : ℂ ↦ (w - c).re) := Complex.reCLM.contDiff.comp hsub
    have him : ContDiff ℝ ∞ (fun w : ℂ ↦ (w - c).im) := Complex.imCLM.contDiff.comp hsub
    have hEq : (fun w : ℂ ↦ Complex.normSq (w - c)) =
        fun w : ℂ ↦ (w - c).re * (w - c).re + (w - c).im * (w - c).im :=
      funext fun w ↦ Complex.normSq_apply (w - c)
    rw [hEq]
    exact (hre.mul hre).add (him.mul him)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hns.sub contDiff_const).div_const _))

lemma bump1D_eq_one {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) {w : ℂ}
    (hw : ‖w - c‖ ≤ r₁) : bump1D c r₁ r₂ w = 1 := by
  dsimp [bump1D]
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hns : Complex.normSq (w - c) ≤ r₁ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hle : (Complex.normSq (w - c) - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hns) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma bump1D_eq_zero {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) {w : ℂ}
    (hw : r₂ ≤ ‖w - c‖) : bump1D c r₁ r₂ w = 0 := by
  dsimp [bump1D]
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hns : r₂ ^ 2 ≤ Complex.normSq (w - c) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (by linarith) hw 2
  have hge : 1 ≤ (Complex.normSq (w - c) - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) := by
    rw [le_div_iff₀ hden]; linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Slicewise 1D Cauchy–Pompeiu operator along coordinate `jm` for a globally `C^∞` function `g`. -/
private def cauchyPompeiuSlice {d : ℕ} (R_cp : ℝ) (jm : Fin d) (g : (Fin d → ℂ) → ℂ)
    (z : Fin d → ℂ) : ℂ :=
  cauchyPompeiu1D R_cp (fun w : ℂ ↦ g (Function.update z jm w)) (z jm)

private lemma cauchyPompeiuSlice_eq {d : ℕ} (R_cp : ℝ) (jm : Fin d) (g : (Fin d → ℂ) → ℂ) :
    cauchyPompeiuSlice R_cp jm g = fun z ↦ -((Real.pi : ℂ)⁻¹) *
      ∫ r' in Set.Icc (0 : ℝ) R_cp,
        ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          g (z + ((r' : ℂ) * polarExp θ) • Pi.single jm (1 : ℂ)) * polarExp (-θ) := by
  funext z
  dsimp only [cauchyPompeiuSlice, cauchyPompeiu1D]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r' _ ↦
    setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  congr 2
  ext k
  by_cases hk : k = jm
  · subst hk; simp
  · simp [hk]

private lemma contDiff_cauchyPompeiuSlice {d : ℕ} {R_cp : ℝ} {jm : Fin d}
    {g : (Fin d → ℂ) → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (cauchyPompeiuSlice R_cp jm g) := by
  let ejm : Fin d → ℂ := Pi.single jm (1 : ℂ)
  have hF : ContDiff ℝ ∞ (fun p : ((Fin d → ℂ) × ℝ) × ℝ ↦
      g (p.1.1 + ((p.1.2 : ℂ) * polarExp p.2) • ejm) * polarExp (-p.2)) := by
    have harg : ContDiff ℝ ∞ (fun p : ((Fin d → ℂ) × ℝ) × ℝ ↦
        p.1.1 + ((p.1.2 : ℂ) * polarExp p.2) • ejm) :=
      (contDiff_fst.comp contDiff_fst).add
        (((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
          (contDiff_polarExp.comp contDiff_snd)).smul contDiff_const)
    exact (hg.comp harg).mul (contDiff_polarExp.comp contDiff_snd.neg)
  have hIn : ContDiff ℝ ∞ (fun p : (Fin d → ℂ) × ℝ ↦
      ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
        g (p.1 + ((p.2 : ℂ) * polarExp θ) • ejm) * polarExp (-θ)) :=
    contDiff_infty_setIntegral_Icc
      (G := fun (p : (Fin d → ℂ) × ℝ) (θ : ℝ) ↦
        g (p.1 + ((p.2 : ℂ) * polarExp θ) • ejm) * polarExp (-θ)) hF
  rw [cauchyPompeiuSlice_eq]
  exact contDiff_const.mul (contDiff_infty_setIntegral_Icc (a := (0 : ℝ)) (b := R_cp) hIn)

private lemma fderiv_cauchyPompeiuSlice_apply {d : ℕ} {R_cp : ℝ} {jm : Fin d}
    {g : (Fin d → ℂ) → ℂ} (hg : ContDiff ℝ ∞ g) (z u : Fin d → ℂ) :
    fderiv ℝ (cauchyPompeiuSlice R_cp jm g) z u =
      -((Real.pi : ℂ)⁻¹) *
        ∫ r' in Set.Icc (0 : ℝ) R_cp,
          ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
            fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • Pi.single jm (1 : ℂ)) u * polarExp (-θ) := by
  let ejm : Fin d → ℂ := Pi.single jm (1 : ℂ)
  let InFn : (Fin d → ℂ) → ℝ → ℂ := fun y r' ↦
    ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      g (y + ((r' : ℂ) * polarExp θ) • ejm) * polarExp (-θ)
  have hF : ContDiff ℝ ∞ (fun p : ((Fin d → ℂ) × ℝ) × ℝ ↦
      g (p.1.1 + ((p.1.2 : ℂ) * polarExp p.2) • ejm) * polarExp (-p.2)) := by
    have harg : ContDiff ℝ ∞ (fun p : ((Fin d → ℂ) × ℝ) × ℝ ↦
        p.1.1 + ((p.1.2 : ℂ) * polarExp p.2) • ejm) :=
      (contDiff_fst.comp contDiff_fst).add
        (((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
          (contDiff_polarExp.comp contDiff_snd)).smul contDiff_const)
    exact (hg.comp harg).mul (contDiff_polarExp.comp contDiff_snd.neg)
  have hIn : ContDiff ℝ ∞ (fun p : (Fin d → ℂ) × ℝ ↦ InFn p.1 p.2) :=
    contDiff_infty_setIntegral_Icc
      (G := fun (p : (Fin d → ℂ) × ℝ) (θ : ℝ) ↦
        g (p.1 + ((p.2 : ℂ) * polarExp θ) • ejm) * polarExp (-θ)) hF
  have hd_out :=
    ((contDiff_infty_setIntegral_Icc (a := (0 : ℝ)) (b := R_cp) hIn).differentiable
      (by simp)).differentiableAt (x := z) |>.hasFDerivAt
  have hsm' : fderiv ℝ (cauchyPompeiuSlice R_cp jm g) z u = -((Real.pi : ℂ)⁻¹) *
      fderiv ℝ (fun y ↦ ∫ r' in Set.Icc (0 : ℝ) R_cp, InFn y r') z u := by
    rw [cauchyPompeiuSlice_eq]
    change fderiv ℝ (fun y ↦ -((Real.pi : ℂ)⁻¹) * ∫ r' in Set.Icc (0 : ℝ) R_cp, InFn y r')
      z u = _
    rw [(hd_out.const_mul (-((Real.pi : ℂ)⁻¹))).fderiv]
    simp [_root_.smul_apply, smul_eq_mul]
  rw [hsm', fderiv_setIntegral_Icc_apply hIn z u]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r' _ ↦ ?_
  dsimp only [InFn]
  have hGr' : ContDiff ℝ ∞ (fun p : (Fin d → ℂ) × ℝ ↦
      g (p.1 + ((r' : ℂ) * polarExp p.2) • ejm) * polarExp (-p.2)) := by
    have harg : ContDiff ℝ ∞ (fun p : (Fin d → ℂ) × ℝ ↦
        p.1 + ((r' : ℂ) * polarExp p.2) • ejm) :=
      contDiff_fst.add
        ((contDiff_const.mul (contDiff_polarExp.comp contDiff_snd)).smul contDiff_const)
    exact (hg.comp harg).mul (contDiff_polarExp.comp contDiff_snd.neg)
  rw [fderiv_setIntegral_Icc_apply hGr' z u]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  have hsh : HasFDerivAt
      (fun y : Fin d → ℂ ↦ y + ((r' : ℂ) * polarExp θ) • ejm)
      (ContinuousLinearMap.id ℝ (Fin d → ℂ)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const _
  have hgd := (hg.differentiable (by simp)).differentiableAt (x :=
    z + ((r' : ℂ) * polarExp θ) • ejm) |>.hasFDerivAt
  have hmul := ((ContinuousLinearMap.mul ℝ ℂ).flip (polarExp (-θ))).hasFDerivAt.comp z
    (hgd.comp z hsh)
  have hfn : (fun y : Fin d → ℂ ↦ g (y + ((r' : ℂ) * polarExp θ) • ejm) * polarExp (-θ)) =
      ((ContinuousLinearMap.mul ℝ ℂ).flip (polarExp (-θ))) ∘ g ∘
        fun y : Fin d → ℂ ↦ y + ((r' : ℂ) * polarExp θ) • ejm := rfl
  rw [hfn, hmul.fderiv]
  rfl

/-- **Inductive Polydisc `∂̄`-Poincaré Lemma (`exists_dbar_sol_polydisc_aux`)**:
if `β` is `C^∞` and `∂̄`-closed on the polydisc `B(a, R)` with `β_j = 0` for all `j.val ≥ m`,
then for every `0 < r < R` there exists a globally `C^∞` function `u : (Fin d → ℂ) → ℂ`
satisfying `∂_{z̄_j} u = β_j` for ALL `j : Fin d` on `B(a, r)`! -/
private theorem exists_dbar_sol_polydisc_aux {d : ℕ} (a : Fin d → ℂ) (m : ℕ) :
    ∀ {r R : ℝ}, 0 < r → r < R →
      ∀ (β : Fin d → (Fin d → ℂ) → ℂ),
        (∀ j, ContDiffOn ℝ ∞ (β j) (Metric.ball a R)) →
        (∀ j k, ∀ z ∈ Metric.ball a R, dbarCoord (β k) j z = dbarCoord (β j) k z) →
        (∀ j : Fin d, m ≤ j.val → ∀ z ∈ Metric.ball a R, β j z = 0) →
        ∃ u : (Fin d → ℂ) → ℂ, ContDiff ℝ ∞ u ∧
          ∀ j : Fin d, ∀ z ∈ Metric.ball a r, dbarCoord u j z = β j z := by
  classical
  induction m with
  | zero =>
    intro r R _ hrR β _ _ hvan
    refine ⟨0, contDiff_const, fun j z hz ↦ ?_⟩
    have h0 : dbarCoord (0 : (Fin d → ℂ) → ℂ) j z = 0 := by simp [dbarCoord]
    rw [h0, hvan j (Nat.zero_le _) z (Metric.ball_subset_ball hrR.le hz)]
  | succ m ih =>
    intro r R hr hrR β hβ_cd hβ_cl hvan
    by_cases hm : m < d
    · let jm : Fin d := ⟨m, hm⟩
      let ρ₂ : ℝ := (r + R) / 2
      let ρ₃ : ℝ := (ρ₂ + R) / 2
      have hr_ρ₂ : r < ρ₂ := by dsimp [ρ₂]; linarith
      have hρ₂_ρ₃ : ρ₂ < ρ₃ := by dsimp [ρ₂, ρ₃]; linarith
      have hρ₃_R : ρ₃ < R := by dsimp [ρ₂, ρ₃]; linarith
      have hρ₂_pos : 0 < ρ₂ := lt_trans hr hr_ρ₂
      let χ : (Fin d → ℂ) → ℝ := fun z ↦ ∏ i : Fin d, bump1D (a i) ρ₂ ρ₃ (z i)
      have hχ_cd : ContDiff ℝ ∞ χ :=
        contDiff_prod fun i _ ↦ (contDiff_bump1D (a i) ρ₂ ρ₃).comp (contDiff_apply ℝ _ i)
      have hχ_one : ∀ z ∈ Metric.ball a ρ₂, χ z = 1 := fun z hz ↦ by
        refine Finset.prod_eq_one fun i _ ↦ bump1D_eq_one hρ₂_pos hρ₂_ρ₃ ?_
        have hi : dist (z i) (a i) < ρ₂ := (dist_pi_lt_iff hρ₂_pos).mp (Metric.mem_ball.mp hz) i
        simpa [dist_eq_norm] using hi.le
      have hχ_zero : ∀ {z : Fin d → ℂ} {i : Fin d}, ρ₃ ≤ ‖z i - a i‖ → χ z = 0 :=
        fun {z} {i} hi ↦ Finset.prod_eq_zero (Finset.mem_univ i)
          (bump1D_eq_zero hρ₂_pos hρ₂_ρ₃ hi)
      let g : (Fin d → ℂ) → ℂ := fun z ↦ if z ∈ Metric.ball a R then (χ z : ℂ) * β jm z else 0
      have hg_cd : ContDiff ℝ ∞ g := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hz : z ∈ Metric.ball a R
        · have hev : g =ᶠ[𝓝 z] fun y ↦ (χ y : ℂ) * β jm y := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
            simp only [g, hy, ↓reduceIte]
          exact (((Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt).mul
            ((hβ_cd jm).contDiffAt (Metric.isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq hev
        · have hnot_cl : z ∉ Metric.closedBall a ρ₃ := fun hcl ↦
            hz (Metric.closedBall_subset_ball hρ₃_R hcl)
          have hopen : IsOpen (Metric.closedBall a ρ₃)ᶜ := Metric.isClosed_closedBall.isOpen_compl
          have hev : g =ᶠ[𝓝 z] 0 := by
            filter_upwards [hopen.mem_nhds hnot_cl] with y hy
            dsimp only [g, Pi.zero_apply]
            split_ifs with hyR
            · have hgt : ρ₃ < dist y a := not_le.mp (by simpa [Metric.mem_closedBall] using hy)
              have hex : ∃ i : Fin d, ρ₃ < dist (y i) (a i) := by
                by_contra hall
                push Not at hall
                linarith [(dist_pi_le_iff (by linarith)).mpr hall]
              obtain ⟨i, hi⟩ := hex
              rw [hχ_zero (by simpa [dist_eq_norm] using hi.le), Complex.ofReal_zero, zero_mul]
            · rfl
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hdg_cd : ContDiff ℝ ∞ (fderiv ℝ g) := hg_cd.fderiv_right (m := ∞) (by simp)
      let R_cp : ℝ := 2 * ρ₃
      have hRcp_pos : 0 < R_cp := by dsimp [R_cp]; linarith
      let ejm : Fin d → ℂ := Pi.single jm (1 : ℂ)
      let v : (Fin d → ℂ) → ℂ := cauchyPompeiuSlice R_cp jm g
      have hv_cd : ContDiff ℝ ∞ v := contDiff_cauchyPompeiuSlice hg_cd
      have hdv_fd_cd : ContDiff ℝ ∞ (fderiv ℝ v) := hv_cd.fderiv_right (m := ∞) (by simp)
      have hv_jm : ∀ z ∈ Metric.ball a ρ₂, dbarCoord v jm z = β jm z := by
        intro z hz
        rw [dbarCoord_eq_dbar1D_update v jm z (hv_cd.differentiable (by simp)).differentiableAt]
        have hfun : (fun w : ℂ ↦ v (Function.update z jm w)) =
            cauchyPompeiu1D R_cp (fun w : ℂ ↦ g (Function.update z jm w)) := by
          funext w
          dsimp only [v, cauchyPompeiuSlice]
          simp only [Function.update_self, Function.update_idem]
        rw [hfun]
        have hg_slice_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ g (Function.update z jm w)) := by
          have hupd : ContDiff ℝ ∞ (fun w : ℂ ↦ Function.update z jm w) := by
            have hEq : (fun w : ℂ ↦ Function.update z jm w) =
                fun w : ℂ ↦ z + (w - z jm) • ejm := by
              funext w; ext k
              by_cases hk : k = jm
              · subst hk; simp [ejm]
              · simp [ejm, hk]
            rw [hEq]
            exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
          exact hg_cd.comp hupd
        have hbdry : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            g (Function.update z jm (z jm + (R_cp : ℂ) * polarExp θ)) = 0 := by
          intro θ _
          have hzm : ‖z jm - a jm‖ < ρ₂ := by
            simpa [dist_eq_norm] using (dist_pi_lt_iff hρ₂_pos).mp (Metric.mem_ball.mp hz) jm
          have hbig : ρ₃ ≤ ‖(z jm + (R_cp : ℂ) * polarExp θ) - a jm‖ := by
            have h1 : ‖(R_cp : ℂ) * polarExp θ‖ = R_cp := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRcp_pos.le, norm_polarExp,
                mul_one]
            have htri := norm_sub_norm_le ((R_cp : ℂ) * polarExp θ) (a jm - z jm)
            have hrew : (R_cp : ℂ) * polarExp θ - (a jm - z jm) =
                (z jm + (R_cp : ℂ) * polarExp θ) - a jm := by ring
            rw [hrew, h1, norm_sub_rev] at htri
            dsimp [R_cp] at htri
            linarith
          dsimp only [g]
          split_ifs with hmem
          · have h0 := hχ_zero (z := Function.update z jm (z jm + (R_cp : ℂ) * polarExp θ))
              (i := jm) (by simpa using hbig)
            rw [h0, Complex.ofReal_zero, zero_mul]
          · rfl
        rw [dbar1D_cauchyPompeiu1D hRcp_pos hg_slice_cd hbdry, Function.update_eq_self]
        have hzR : z ∈ Metric.ball a R := Metric.ball_subset_ball (by linarith) hz
        simp only [g, hzR, ↓reduceIte, hχ_one z hz, Complex.ofReal_one, one_mul]
      have hv_gt : ∀ j : Fin d, m + 1 ≤ j.val → ∀ z ∈ Metric.ball a ρ₂, dbarCoord v j z = 0 := by
        intro j hj z hz
        have hjm_ne : j ≠ jm := fun h ↦ by
          have : j.val = m := congrArg Fin.val h; omega
        have hfd_v : ∀ u : Fin d → ℂ, fderiv ℝ v z u =
            -((Real.pi : ℂ)⁻¹) *
              ∫ r' in Set.Icc (0 : ℝ) R_cp,
                ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                  fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) u * polarExp (-θ) :=
          fun u ↦ fderiv_cauchyPompeiuSlice_apply hg_cd z u
        have hg_dbar0 : ∀ w : ℂ, dbarCoord g j (z + w • ejm) = 0 := by
          intro w
          let y := z + w • ejm
          by_cases hyR : y ∈ Metric.ball a R
          · have hzj : ‖z j - a j‖ < ρ₂ := by
              simpa [dist_eq_norm] using (dist_pi_lt_iff hρ₂_pos).mp (Metric.mem_ball.mp hz) j
            have hyj : y j = z j := by simp [y, ejm, hjm_ne]
            let Uj : Set (Fin d → ℂ) := Set.ofPred (fun q : Fin d → ℂ ↦ ‖q j - a j‖ < ρ₂)
            have hopen1 : IsOpen Uj :=
              isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const
            have hmem1 : y ∈ Uj := by
              change ‖y j - a j‖ < ρ₂; rwa [hyj]
            let χ_other : (Fin d → ℂ) → ℝ := fun q ↦
              ∏ i ∈ Finset.univ.erase j, bump1D (a i) ρ₂ ρ₃ (q i)
            have hev_g : g =ᶠ[𝓝 y] fun q ↦ (χ_other q : ℂ) * β jm q := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hyR, hopen1.mem_nhds hmem1] with q hqR hqj
              simp only [g, hqR, ↓reduceIte]
              have hχ_split : χ q = bump1D (a j) ρ₂ ρ₃ (q j) * χ_other q :=
                (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
              rw [hχ_split, bump1D_eq_one hρ₂_pos hρ₂_ρ₃ (le_of_lt hqj), one_mul]
            rw [dbarCoord_congr_of_eventuallyEq hev_g]
            have hχo_cd : ContDiff ℝ ∞ χ_other :=
              contDiff_prod fun i _ ↦ (contDiff_bump1D (a i) ρ₂ ρ₃).comp (contDiff_apply ℝ _ i)
            have hχo_dir : ∀ c : ℂ, fderiv ℝ (fun q ↦ (χ_other q : ℂ)) y (Pi.single j c) = 0 := by
              intro c
              let ejc : Fin d → ℂ := Pi.single j c
              have hconst : (fun t : ℝ ↦ (χ_other (y + t • ejc) : ℂ)) =
                  fun _ ↦ (χ_other y : ℂ) := by
                funext t; congr 1
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hij : i ≠ j := Finset.ne_of_mem_erase hi
                simp [ejc, hij]
              have hχo_cdC : ContDiff ℝ ∞ (fun q ↦ (χ_other q : ℂ)) :=
                Complex.ofRealCLM.contDiff.comp hχo_cd
              have hd : HasFDerivAt (fun q ↦ (χ_other q : ℂ))
                  (fderiv ℝ (fun q ↦ (χ_other q : ℂ)) y) (y + (0 : ℝ) • ejc) := by
                simpa using (hχo_cdC.differentiable (by simp)).differentiableAt (x := y)
                  |>.hasFDerivAt
              have hline : HasDerivAt (fun t : ℝ ↦ y + t • ejc) ejc (0 : ℝ) := by
                have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ejc).const_add y
                simpa using h1
              have hcomp := hd.comp_hasDerivAt (0 : ℝ) hline
              have h0 := hasDerivAt_const (0 : ℝ) (χ_other y : ℂ)
              have hcomp' : HasDerivAt (fun _ : ℝ ↦ (χ_other y : ℂ))
                  ((fderiv ℝ (fun q ↦ (χ_other q : ℂ)) y) ejc) (0 : ℝ) := by
                simpa [Function.comp_def, hconst] using hcomp
              exact hcomp'.unique h0
            have hβ_diff :=
              ((hβ_cd jm).contDiffAt (Metric.isOpen_ball.mem_nhds hyR)).differentiableAt (by simp)
            have hχo_diff := (Complex.ofRealCLM.contDiff.comp hχo_cd).differentiable
              (by simp) |>.differentiableAt (x := y)
            have hprod_fd := hχo_diff.hasFDerivAt.mul hβ_diff.hasFDerivAt
            have hdir : ∀ c : ℂ, fderiv ℝ (fun q ↦ (χ_other q : ℂ) * β jm q) y (Pi.single j c) =
                (χ_other y : ℂ) * fderiv ℝ (β jm) y (Pi.single j c) := fun c ↦ by
              change fderiv ℝ ((Complex.ofRealCLM ∘ χ_other) * β jm) y (Pi.single j c) = _
              rw [hprod_fd.fderiv]
              change (χ_other y : ℂ) * fderiv ℝ (β jm) y (Pi.single j c) +
                  β jm y * fderiv ℝ (fun q ↦ (χ_other q : ℂ)) y (Pi.single j c) = _
              rw [hχo_dir c, mul_zero, add_zero]
            have hdb : dbarCoord (fun q ↦ (χ_other q : ℂ) * β jm q) j y =
                (χ_other y : ℂ) * dbarCoord (β jm) j y := by
              dsimp only [dbarCoord]
              rw [hdir 1, hdir Complex.I]; ring
            rw [hdb, hβ_cl j jm y hyR]
            have hβj0 : β j =ᶠ[𝓝 y] 0 := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hyR] with q hqR
              exact hvan j hj q hqR
            rw [dbarCoord_congr_of_eventuallyEq hβj0]
            simp [dbarCoord]
          · have hnot_cl : y ∉ Metric.closedBall a ρ₃ := fun hcl ↦
              hyR (Metric.closedBall_subset_ball hρ₃_R hcl)
            have hopen : IsOpen (Metric.closedBall a ρ₃)ᶜ := Metric.isClosed_closedBall.isOpen_compl
            have hev0 : g =ᶠ[𝓝 y] 0 := by
              filter_upwards [hopen.mem_nhds hnot_cl] with q hq
              dsimp only [g, Pi.zero_apply]
              split_ifs with hqR
              · have hgt : ρ₃ < dist q a := not_le.mp (by simpa [Metric.mem_closedBall] using hq)
                have hex : ∃ i : Fin d, ρ₃ < dist (q i) (a i) := by
                  by_contra hall; push Not at hall
                  linarith [(dist_pi_le_iff (by linarith)).mpr hall]
                obtain ⟨i, hi⟩ := hex
                rw [hχ_zero (by simpa [dist_eq_norm] using hi.le), Complex.ofReal_zero, zero_mul]
              · rfl
            rw [dbarCoord_congr_of_eventuallyEq hev0]
            simp [dbarCoord]
        have hcont_g : ∀ u : Fin d → ℂ, Continuous (fun p : ℝ × ℝ ↦
            fderiv ℝ g (z + ((p.1 : ℂ) * polarExp p.2) • ejm) u * polarExp (-p.2)) := fun u ↦ by
          have harg : Continuous (fun p : ℝ × ℝ ↦ z + ((p.1 : ℂ) * polarExp p.2) • ejm) :=
            continuous_const.add
              (((Complex.continuous_ofReal.comp continuous_fst).mul
                (contDiff_polarExp.continuous.comp continuous_snd)).smul continuous_const)
          exact (((ContinuousLinearMap.apply ℝ ℂ u).continuous.comp
            (hdg_cd.continuous.comp harg)).mul
            (contDiff_polarExp.continuous.comp continuous_snd.neg))
        have hint_in : ∀ (u : Fin d → ℂ) (r' : ℝ), IntegrableOn (fun θ : ℝ ↦
            fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) u * polarExp (-θ))
            (Set.Icc (0 : ℝ) (2 * Real.pi)) volume := fun u r' ↦
          ((hcont_g u).comp
            (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
            isCompact_Icc
        have hint_out : ∀ u : Fin d → ℂ, IntegrableOn (fun r' : ℝ ↦
            ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
              fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) u * polarExp (-θ))
            (Set.Icc (0 : ℝ) R_cp) volume := fun u ↦ by
          have hcd_u : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
              fderiv ℝ g (z + ((p.1 : ℂ) * polarExp p.2) • ejm) u * polarExp (-p.2)) := by
            have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ z + ((p.1 : ℂ) * polarExp p.2) • ejm) :=
              contDiff_const.add
                (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
                  (contDiff_polarExp.comp contDiff_snd)).smul contDiff_const)
            exact (((ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp
              (hdg_cd.comp harg)).mul (contDiff_polarExp.comp contDiff_snd.neg))
          exact (contDiff_infty_setIntegral_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)
            hcd_u).continuous.continuousOn.integrableOn_compact isCompact_Icc
        dsimp only [dbarCoord]
        rw [hfd_v (Pi.single j 1), hfd_v (Pi.single j Complex.I)]
        have hpull : (1 / 2 : ℂ) * (-((Real.pi : ℂ)⁻¹) *
              (∫ r' in Set.Icc (0 : ℝ) R_cp, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j 1) * polarExp (-θ)) +
              Complex.I * (-((Real.pi : ℂ)⁻¹) *
              (∫ r' in Set.Icc (0 : ℝ) R_cp, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j Complex.I) *
                  polarExp (-θ)))) =
            -((Real.pi : ℂ)⁻¹) *
              ((1 / 2 : ℂ) *
                ((∫ r' in Set.Icc (0 : ℝ) R_cp, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                  fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j 1) *
                    polarExp (-θ)) +
                Complex.I *
                  (∫ r' in Set.Icc (0 : ℝ) R_cp, ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                    fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j Complex.I) *
                      polarExp (-θ)))) := by ring
        rw [hpull, ← integral_const_mul Complex.I,
          ← integral_add (hint_out (Pi.single j 1))
            ((hint_out (Pi.single j Complex.I)).const_mul _),
          ← integral_const_mul (1 / 2 : ℂ)]
        have hzero : ∫ r' in Set.Icc (0 : ℝ) R_cp,
            (1 / 2 : ℂ) *
              ((∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j 1) * polarExp (-θ)) +
               Complex.I *
                (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
                  fderiv ℝ g (z + ((r' : ℂ) * polarExp θ) • ejm) (Pi.single j Complex.I) *
                    polarExp (-θ))) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun r' _ ↦ ?_
          rw [← integral_const_mul Complex.I,
            ← integral_add (hint_in (Pi.single j 1) r')
              ((hint_in (Pi.single j Complex.I) r').const_mul _),
            ← integral_const_mul (1 / 2 : ℂ)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ ↦ ?_
          have h0 := hg_dbar0 ((r' : ℂ) * polarExp θ)
          dsimp only [dbarCoord] at h0
          linear_combination polarExp (-θ) * h0
        rw [hzero, mul_zero]
      let β' : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦ β j z - dbarCoord v j z
      have hdv_cd : ∀ j : Fin d, ContDiff ℝ ∞ (dbarCoord v j) := fun j ↦
        contDiff_const.mul
          (((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).contDiff.comp hdv_fd_cd).add
          (contDiff_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j Complex.I)).contDiff.comp hdv_fd_cd)))
      have hβ'_cd : ∀ j, ContDiffOn ℝ ∞ (β' j) (Metric.ball a ρ₂) := fun j ↦
        ((hβ_cd j).mono (Metric.ball_subset_ball (by linarith))).sub (hdv_cd j).contDiffOn
      have hβ'_cl : ∀ j k, ∀ z ∈ Metric.ball a ρ₂, dbarCoord (β' k) j z = dbarCoord (β' j) k z := by
        intro j k z hz
        have hzR : z ∈ Metric.ball a R := Metric.ball_subset_ball (by linarith) hz
        have hdk :=
          ((hβ_cd k).contDiffAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableAt (by simp)
        have hdj :=
          ((hβ_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableAt (by simp)
        rw [dbarCoord_sub hdk ((hdv_cd k).differentiable (by simp)).differentiableAt,
          dbarCoord_sub hdj ((hdv_cd j).differentiable (by simp)).differentiableAt,
          hβ_cl j k z hzR, dbarCoord_comm (hv_cd.of_le (by simp)).contDiffAt k j]
      have hβ'_van : ∀ j : Fin d, m ≤ j.val → ∀ z ∈ Metric.ball a ρ₂, β' j z = 0 := by
        intro j hj z hz
        rcases eq_or_lt_of_le hj with hjm_eq | hj_gt
        · have hj_eq : j = jm := Fin.ext hjm_eq.symm
          subst hj_eq
          simp [β', hv_jm z hz]
        · have hzR : z ∈ Metric.ball a R := Metric.ball_subset_ball (by linarith) hz
          simp [β', hvan j (Nat.succ_le_of_lt hj_gt) z hzR, hv_gt j (Nat.succ_le_of_lt hj_gt) z hz]
      obtain ⟨w, hw_cd, hw_eq⟩ := ih hr hr_ρ₂ β' hβ'_cd hβ'_cl hβ'_van
      refine ⟨fun z ↦ w z + v z, hw_cd.add hv_cd, fun j z hz ↦ ?_⟩
      rw [dbarCoord_add (hw_cd.differentiable (by simp)).differentiableAt
        (hv_cd.differentiable (by simp)).differentiableAt, hw_eq j z hz]
      simp [β']
    · exact ih hr hrR β hβ_cd hβ_cl (fun j hj ↦ absurd j.isLt (by omega))

/-- **Polydisc `∂̄`-Poincaré Lemma (`exists_dbar_sol_polydisc`)**:
for EVERY `0 < r < R` and EVERY smooth `∂̄`-closed `(0, 1)`-form `∑ β_j dz̄_j` on the polydisc
`Metric.ball a R`, there exists a globally `C^∞` function `u : (Fin d → ℂ) → ℂ` with
`∂_{z̄_j} u = β_j` on `Metric.ball a r` for all `j : Fin d`! -/
theorem exists_dbar_sol_polydisc {d : ℕ} {a : Fin d → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {β : Fin d → (Fin d → ℂ) → ℂ}
    (hβ_cd : ∀ j, ContDiffOn ℝ ∞ (β j) (Metric.ball a R))
    (hβ_cl : ∀ j k, ∀ z ∈ Metric.ball a R, dbarCoord (β k) j z = dbarCoord (β j) k z) :
    ∃ u : (Fin d → ℂ) → ℂ, ContDiff ℝ ∞ u ∧
      ∀ j : Fin d, ∀ z ∈ Metric.ball a r, dbarCoord u j z = β j z :=
  exists_dbar_sol_polydisc_aux a d hr hrR β hβ_cd hβ_cl (fun j hj ↦ absurd j.isLt (by omega))

end PolarCauchyPompeiu

-- === SECTION 2: Local Real ∂∂̄-Lemma on a Polydisc and the Chern Connection 1-Form ===

section LocalDdbarLemma

/-- Local Chern-connection real 1-form associated to a smooth real weight `φ : (Fin d → ℂ) → ℝ`:
`localChernConn φ z ![v] = -((1/4 : ℝ) * fderiv ℝ φ z (Complex.I • v) : ℂ)`.
Equals `(i / 4) * (∂̄ φ - ∂ φ)(z)(![v])` identically! -/
def localChernConn {d : ℕ} (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
    ((-((1 : ℝ) / 4) : ℝ) •
      (Complex.ofRealCLM.comp
        ((fderiv ℝ φ z).comp
          ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ))))

@[simp]
lemma localChernConn_apply {d : ℕ} (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ)
    (v : Fin 1 → Fin d → ℂ) :
    localChernConn φ z v =
      ((-((1 : ℝ) / 4) * fderiv ℝ φ z (Complex.I • v 0) : ℝ) : ℂ) := by
  change ((-((1 : ℝ) / 4) : ℝ) •
    ((fderiv ℝ φ z (Complex.I • v 0) : ℝ) : ℂ)) = _
  rw [Complex.real_smul, Complex.ofReal_mul]

lemma localChernConn_real {d : ℕ} (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    conjAltForm (localChernConn φ z) = localChernConn φ z := by
  ext v
  change star (localChernConn φ z v) = localChernConn φ z v
  rw [localChernConn_apply, Complex.star_def, Complex.conj_ofReal]

lemma contDiffOn_localChernConn {d : ℕ} {φ : (Fin d → ℂ) → ℝ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (localChernConn φ) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U :=
    (hφ.fderivWithin hU.uniqueDiffOn (by simp)).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  let rotI : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ
  let T : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
          ((-((1 : ℝ) / 4) : ℝ) • (Complex.ofRealCLM.comp (L.comp rotI)))
        map_add' := fun L₁ L₂ ↦ by
          ext v
          change ((-((1 : ℝ) / 4) : ℝ) • (((L₁ + L₂) (rotI (v 0)) : ℝ) : ℂ)) =
            ((-((1 : ℝ) / 4) : ℝ) • ((L₁ (rotI (v 0)) : ℝ) : ℂ)) +
            ((-((1 : ℝ) / 4) : ℝ) • ((L₂ (rotI (v 0)) : ℝ) : ℂ))
          simp [Complex.real_smul]
        map_smul' := fun r L ↦ by
          ext v
          change ((-((1 : ℝ) / 4) : ℝ) • (((r • L) (rotI (v 0)) : ℝ) : ℂ)) =
            r • ((-((1 : ℝ) / 4) : ℝ) • ((L (rotI (v 0)) : ℝ) : ℂ))
          simp [Complex.real_smul, mul_left_comm] }
  exact T.contDiff.comp_contDiffOn hfd

/-- Exact algebraic relation: `localChernConn φ z` equals `(i / 4) (∂̄ φ - ∂ φ)(z)`. -/
lemma localChernConn_eq_I_div_four_dbar_sub_del {d : ℕ} {φ : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (v : Fin d → ℂ) :
    localChernConn φ z ![v] =
      (Complex.I / 4 : ℂ) *
        (pointwiseBidegreeProj d 1 0
            (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              ((φ y : ℝ) : ℂ)) z) ![v] -
         pointwiseBidegreeProj d 1 1
            (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              ((φ y : ℝ) : ℂ)) z) ![v]) := by
  have hfdC : fderiv ℝ (fun y ↦ (φ y : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  have hd_val : ∀ u : Fin d → ℂ,
      extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
        ((φ y : ℝ) : ℂ)) z ![u] = ((fderiv ℝ φ z u : ℝ) : ℂ) := fun u ↦ by
    rw [extDeriv_constOfIsEmpty]
    change fderiv ℝ (fun y ↦ (φ y : ℂ)) z u = _
    rw [hfdC]; rfl
  have hp0 : ∀ ξ : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ,
      pointwiseBidegreeProj d 1 0 ξ ![v] =
        (1 / 2 : ℂ) * (ξ ![v] + Complex.I * ξ ![Complex.I • v]) := fun ξ ↦ by
    rw [pointwiseBidegreeProj_apply]
    have hpow : Finset.powersetCard 0 (Finset.univ : Finset (Fin 1)) = {∅} := by decide
    rw [hpow, Finset.sum_singleton]
    dsimp only [slotProjVal]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hsc1 : slotScale (∅ : Finset (Fin 1)) ∅ = 1 := by simp [slotScale]
    have hsc2 : slotScale (∅ : Finset (Fin 1)) {0} = Complex.I := by simp [slotScale]
    have hv1 : vecMulOn (∅ : Finset (Fin 1)) ![v] = ![v] := by funext i; fin_cases i; rfl
    have hv2 : vecMulOn ({0} : Finset (Fin 1)) ![v] = ![Complex.I • v] := by
      funext i; fin_cases i; simp [vecMulOn]
    rw [hsc1, hsc2, hv1, hv2]; norm_num
  have hp1 : ∀ ξ : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ,
      pointwiseBidegreeProj d 1 1 ξ ![v] =
        (1 / 2 : ℂ) * (ξ ![v] - Complex.I * ξ ![Complex.I • v]) := fun ξ ↦ by
    rw [pointwiseBidegreeProj_apply]
    have hpow : Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)) = {{0}} := by decide
    rw [hpow, Finset.sum_singleton]
    dsimp only [slotProjVal]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hsc1 : slotScale ({0} : Finset (Fin 1)) ∅ = 1 := by simp [slotScale]
    have hsc2 : slotScale ({0} : Finset (Fin 1)) {0} = -Complex.I := by simp [slotScale]
    have hv1 : vecMulOn (∅ : Finset (Fin 1)) ![v] = ![v] := by funext i; fin_cases i; rfl
    have hv2 : vecMulOn ({0} : Finset (Fin 1)) ![v] = ![Complex.I • v] := by
      funext i; fin_cases i; simp [vecMulOn]
    rw [hsc1, hsc2, hv1, hv2]; norm_num; ring
  rw [hp0, hp1, hd_val v, hd_val (Complex.I • v), localChernConn_apply]
  simp only [Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination -(1 / 4 : ℂ) * ((fderiv ℝ φ z (Complex.I • v) : ℝ) : ℂ) * Complex.I_mul_I

/-- **Exact Match with Fubini–Study**:
`localChernConn (fun z ↦ Real.log (1 + ∑ k, Complex.normSq (z k))) = fubiniStudyPotentialOneForm`!
-/
theorem localChernConn_fubiniStudyPotential {N : ℕ} (z : Fin N → ℂ) :
    localChernConn (fun y : Fin N → ℂ ↦ Real.log (1 + ∑ k : Fin N, Complex.normSq (y k))) z =
      fubiniStudyPotentialOneForm z := by
  let S : (Fin N → ℂ) → ℝ := fun y ↦ 1 + ∑ k : Fin N, Complex.normSq (y k)
  have hS_pos : 0 < S z := by
    have hnn : 0 ≤ ∑ k : Fin N, Complex.normSq (z k) :=
      Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (z k)
    dsimp [S]; linarith
  have hS_fderiv : ∀ u : Fin N → ℂ,
      fderiv ℝ S z u = 2 * ∑ k : Fin N, (star (z k) * u k).re := by
    intro u
    have hterm : ∀ k : Fin N,
        HasFDerivAt (fun y : Fin N → ℂ ↦ Complex.normSq (y k))
          ((2 : ℝ) • (Complex.reCLM.comp
            (((ContinuousLinearMap.mul ℝ ℂ) (star (z k))).comp
              ((ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ)))) z := by
      intro k
      let pk : (Fin N → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ
      have hproj : HasFDerivAt (fun y : Fin N → ℂ ↦ y k) pk z := pk.hasFDerivAt
      have hconj : HasFDerivAt (fun y : Fin N → ℂ ↦ star (y k))
          (Complex.conjCLE.toContinuousLinearMap.comp pk) z :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hproj
      have hmul := Complex.reCLM.hasFDerivAt.comp z (hconj.mul hproj)
      have hEq : (fun y : Fin N → ℂ ↦ Complex.normSq (y k)) =
          fun y : Fin N → ℂ ↦ (star (y k) * y k).re := by
        funext y; simp [Complex.normSq_apply, Complex.mul_re]
      have hL : ((2 : ℝ) • (Complex.reCLM.comp
            (((ContinuousLinearMap.mul ℝ ℂ) (star (z k))).comp
              ((ContinuousLinearMap.proj (R := ℂ) k).restrictScalars ℝ)))) =
          Complex.reCLM.comp
            (star (z k) • pk + z k • (Complex.conjCLE.toContinuousLinearMap.comp pk)) := by
        ext v
        change 2 * (star (z k) * v k).re = (star (z k) * v k + z k * star (v k)).re
        have hre_conj : (z k * star (v k)).re = (star (z k) * v k).re := by
          simp [Complex.mul_re]
        rw [Complex.add_re, hre_conj]; ring
      rw [hEq, hL]
      exact hmul
    have hsum := (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).const_add (1 : ℝ)
    have hS_eq_fun : S = fun x : Fin N → ℂ ↦ 1 + (∑ i : Fin N, fun y : Fin N → ℂ ↦
        Complex.normSq (y i)) x := by
      funext x; simp [S]
    rw [hS_eq_fun, hsum.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
  have hlog_fd : ∀ u : Fin N → ℂ, fderiv ℝ (fun y ↦ Real.log (S y)) z u =
      (2 * ∑ k : Fin N, (star (z k) * u k).re) / S z := by
    intro u
    have hS_diff : DifferentiableAt ℝ S z := by
      have hcd : ContDiff ℝ ∞ S :=
        contDiff_const.add (ContDiff.sum fun k _ ↦ by
          have h1 : ContDiff ℝ ∞ (fun y : Fin N → ℂ ↦ y k) := contDiff_apply ℝ _ k
          have hEq : (fun y : Fin N → ℂ ↦ Complex.normSq (y k)) =
              fun y ↦ (y k).re * (y k).re + (y k).im * (y k).im :=
            funext fun y ↦ Complex.normSq_apply (y k)
          rw [hEq]
          exact ((Complex.reCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h1)).add
            ((Complex.imCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h1)))
      exact (hcd.differentiable (by simp)).differentiableAt
    have hcomp := (Real.hasDerivAt_log hS_pos.ne').comp_hasFDerivAt z hS_diff.hasFDerivAt
    change fderiv ℝ (Real.log ∘ S) z u = _
    rw [hcomp.fderiv, _root_.smul_apply, hS_fderiv u, smul_eq_mul, div_eq_inv_mul, mul_comm (S z)⁻¹]
  ext v
  rw [localChernConn_apply, fubiniStudyPotentialOneForm_apply, hlog_fd (Complex.I • v 0)]
  have hS_eq : (1 + stdHermitianInner z z) = ((S z : ℝ) : ℂ) := by
    dsimp [S, stdHermitianInner]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hS_eq]
  have hnum : (((2 * ∑ k : Fin N, (star (z k) * (Complex.I * v 0 k)).re) : ℝ) : ℂ) =
      (-Complex.I) * (stdHermitianInner (v 0) z - stdHermitianInner z (v 0)) := by
    dsimp [stdHermitianInner]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre : (2 : ℂ) * (((starRingEnd ℂ (z k) * (Complex.I * v 0 k)).re : ℝ) : ℂ) =
        starRingEnd ℂ (z k) * (Complex.I * v 0 k) +
          starRingEnd ℂ (starRingEnd ℂ (z k) * (Complex.I * v 0 k)) := by
      simpa [Complex.ofReal_mul] using
        (Complex.add_conj (starRingEnd ℂ (z k) * (Complex.I * v 0 k))).symm
    rw [hre]
    simp only [map_mul, Complex.conj_conj, Complex.conj_I]
    ring
  have hrew : (∑ k : Fin N, (star (z k) * (Complex.I • v 0) k).re) =
      ∑ k : Fin N, (star (z k) * (Complex.I * v 0 k)).re := rfl
  rw [hrew]
  push_cast
  have hcast2 : (2 : ℂ) * (∑ k : Fin N, ((star (z k) * (Complex.I * v 0 k)).re : ℂ)) =
      (-Complex.I) * (stdHermitianInner (v 0) z - stdHermitianInner z (v 0)) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_sum] using hnum
  calc
    -(1 / 4 : ℂ) * ((2 * ∑ k : Fin N, ((star (z k) * (Complex.I * v 0 k)).re : ℂ)) / (S z : ℂ))
      = -(1 / 4 : ℂ) * (((-Complex.I) *
          (stdHermitianInner (v 0) z - stdHermitianInner z (v 0))) / (S z : ℂ)) := by
        rw [hcast2]
    _ = (Complex.I / 4 : ℂ) *
          (stdHermitianInner (v 0) z - stdHermitianInner z (v 0)) / (S z : ℂ) := by ring

/-- Helper: `extDeriv (localChernConn (fun z ↦ Real.log (Complex.normSq (g z)))) = 0` for any
holomorphic nonvanishing function `g` on an open neighborhood of `z`!
(Proves curvature compatibility on overlaps `U_i ∩ U_j` without any branch cuts of `log`!) -/
theorem extDeriv_localChernConn_log_normSq_holomorphic {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hg_cdC : ContDiffOn ℂ 2 g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) {z : Fin d → ℂ} (hz : z ∈ U) :
    extDeriv (localChernConn (fun y ↦ Real.log (Complex.normSq (g y)))) z = 0 := by
  have hg : DifferentiableOn ℂ g U := hg_cdC.differentiableOn (by norm_num)
  let A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ := fun y ↦ (g y)⁻¹ • fderiv ℂ g y
  have hA_cd : ContDiffOn ℂ 1 A U :=
    ((hg_cdC.of_le (by norm_num)).inv hg0).smul
      ((hg_cdC.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm)
  have hconn_eq : ∀ y ∈ U, ∀ v : Fin d → ℂ,
      localChernConn (fun q ↦ Real.log (Complex.normSq (g q))) y ![v] =
        (Complex.I / 4 : ℂ) * (star (A y v) - A y v) := by
    intro y hy v
    have hgy_ne : g y ≠ 0 := hg0 y hy
    have hns_pos : 0 < Complex.normSq (g y) := Complex.normSq_pos.mpr hgy_ne
    have hgd : HasFDerivAt g ((fderiv ℂ g y).restrictScalars ℝ) y :=
      (hg.differentiableAt (hU.mem_nhds hy)).hasFDerivAt.restrictScalars ℝ
    have hgc : HasFDerivAt (fun q ↦ star (g q))
        (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ g y).restrictScalars ℝ)) y :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hgd
    have hns_fd := (Complex.reCLM.hasFDerivAt.comp y (hgc.mul hgd)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by
        change Complex.normSq (g q) = (star (g q) * g q).re
        simp [Complex.normSq_apply, Complex.mul_re])
    have hlog_fd := (Real.hasDerivAt_log hns_pos.ne').comp_hasFDerivAt y hns_fd
    rw [localChernConn_apply]
    change ((-((1 : ℝ) / 4) * fderiv ℝ (Real.log ∘ fun q ↦ Complex.normSq (g q)) y (Complex.I • v) :
      ℝ) : ℂ) = _
    rw [hlog_fd.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
      _root_.add_apply, ContinuousLinearMap.coe_restrictScalars', map_smul, Complex.star_def]
    have hconj_val : (Complex.conjCLE.toContinuousLinearMap) (Complex.I * fderiv ℂ g y v) =
        -(Complex.I * starRingEnd ℂ (fderiv ℂ g y v)) := by
      change starRingEnd ℂ (Complex.I * fderiv ℂ g y v) = _
      simp [Complex.conj_I]
    rw [hconj_val]
    have hre_eq : (starRingEnd ℂ (g y) * (Complex.I * fderiv ℂ g y v) +
        g y * (-(Complex.I * starRingEnd ℂ (fderiv ℂ g y v)))).re =
        2 * (Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v)).re := by
      have h1 : (g y * (-(Complex.I * starRingEnd ℂ (fderiv ℂ g y v)))).re =
          (starRingEnd ℂ (Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v))).re := by
        simp [Complex.conj_I]; ring_nf
      have h2 : starRingEnd ℂ (g y) * (Complex.I * fderiv ℂ g y v) =
          Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v) := by ring
      rw [Complex.add_re, h1, h2, Complex.conj_re]
      ring
    rw [hre_eq]
    have h2re : ((2 * (Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v)).re : ℝ) : ℂ) =
        Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v) +
          starRingEnd ℂ (Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v)) :=
      (Complex.add_conj (Complex.I * (starRingEnd ℂ (g y) * fderiv ℂ g y v))).symm
    have hnsC : ((Complex.normSq (g y) : ℝ) : ℂ) = starRingEnd ℂ (g y) * g y := by
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.conj_mul']
    have hgy_star : starRingEnd ℂ (g y) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hgy_ne
    dsimp only [A]
    simp only [_root_.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, h2re, hnsC]
    simp only [map_mul, Complex.conj_conj, Complex.conj_I]
    push_cast
    field_simp [hgy_ne, hgy_star]
    ring
  let αA : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1) ((A y).restrictScalars ℝ)
  let αAbar : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
      (Complex.conjCLE.toContinuousLinearMap.comp ((A y).restrictScalars ℝ))
  have hev : localChernConn (fun q ↦ Real.log (Complex.normSq (g q))) =ᶠ[𝓝 z]
      fun y ↦ (Complex.I / 4 : ℂ) • (αAbar y - αA y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, hconn_eq y hy (v 0)]
    rfl
  rw [hev.extDeriv_eq]
  have hA_diffC : DifferentiableAt ℂ A z :=
    (hA_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hαA_diff : DifferentiableAt ℝ αA z := by
    let emb : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
            (L.restrictScalars ℝ)
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
    exact emb.differentiableAt.comp z (hA_diffC.restrictScalars ℝ)
  have hαAbar_diff : DifferentiableAt ℝ αAbar z := by
    let emb : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
            (Complex.conjCLE.toContinuousLinearMap.comp (L.restrictScalars ℝ))
          map_add' := fun _ _ ↦ by ext v; change starRingEnd ℂ _ = starRingEnd ℂ _ + _; simp
          map_smul' := fun r L ↦ by
            ext v
            change starRingEnd ℂ ((r : ℂ) * L (v 0)) = (r : ℂ) * starRingEnd ℂ (L (v 0))
            simp }
    exact emb.differentiableAt.comp z (hA_diffC.restrictScalars ℝ)
  have hsymm_A : ∀ u v : Fin d → ℂ, fderiv ℂ A z u v = fderiv ℂ A z v u := by
    intro u v
    have hg1 : DifferentiableAt ℂ g z := hg.differentiableAt (hU.mem_nhds hz)
    have hg2 : DifferentiableAt ℂ (fderiv ℂ g) z :=
      ((hg_cdC.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num) |>.congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by norm_num)
    have hinv_fd : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℂ g z) z := by
      have h1 := (hasDerivAt_inv (hg0 z hz)).hasFDerivAt.comp z hg1.hasFDerivAt
      have hL : ((-(g z ^ 2)⁻¹ : ℂ) • fderiv ℂ g z) =
          (ContinuousLinearMap.toSpanSingleton ℂ (-(g z ^ 2)⁻¹)).comp (fderiv ℂ g z) := by
        ext a
        change -(g z ^ 2)⁻¹ * fderiv ℂ g z a = fderiv ℂ g z a * -(g z ^ 2)⁻¹
        ring
      rw [hL]
      exact h1
    have hA_fd := hinv_fd.smul hg2.hasFDerivAt
    have hfd_val : ∀ a b : Fin d → ℂ, fderiv ℂ A z a b =
        (g z)⁻¹ * fderiv ℂ (fderiv ℂ g) z a b -
          (fderiv ℂ g z a / (g z) ^ 2) * fderiv ℂ g z b := fun a b ↦ by
      change (fderiv ℂ ((fun y ↦ (g y)⁻¹) • fderiv ℂ g) z a) b = _
      rw [hA_fd.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      ring
    rw [hfd_val u v, hfd_val v u,
      (hg_cdC.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) u v]
    ring
  ext v
  have hcd_all : DifferentiableAt ℝ (fun y ↦ (Complex.I / 4 : ℂ) • (αAbar y - αA y)) z := by
    let smCLM : ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun w ↦ (Complex.I / 4 : ℂ) • w
          map_add' := fun a b ↦ smul_add _ a b
          map_smul' := fun r a ↦ smul_comm (Complex.I / 4 : ℂ) r a }
        ‖(Complex.I / 4 : ℂ)‖ (fun w ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          change ‖(Complex.I / 4 : ℂ) * w v‖ ≤ _
          rw [norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (w.le_opNorm v) (norm_nonneg _))
    exact smCLM.differentiableAt.comp z (hαAbar_diff.sub hαA_diff)
  rw [extDeriv_apply hcd_all, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  have hfd_eval : ∀ w₁ w₂ : Fin d → ℂ,
      fderiv ℝ (fun y ↦ (Complex.I / 4 : ℂ) * (star (A y w₁) - A y w₁)) z w₂ =
        (Complex.I / 4 : ℂ) * (star (fderiv ℂ A z w₂ w₁) - fderiv ℂ A z w₂ w₁) := fun w₁ w₂ ↦ by
    have h1 : HasFDerivAt (fun y ↦ A y w₁)
        (((ContinuousLinearMap.apply ℂ ℂ w₁).comp (fderiv ℂ A z)).restrictScalars ℝ) z :=
      ((ContinuousLinearMap.apply ℂ ℂ w₁).hasFDerivAt.comp z
        hA_diffC.hasFDerivAt).restrictScalars ℝ
    have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z h1
    have h3 := (h2.sub h1).const_mul (Complex.I / 4 : ℂ)
    simpa using congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L w₂) h3.fderiv
  have hr0 : ((0 : Fin 2).removeNth v) = ![v 1] := by ext i; fin_cases i; rfl
  have hr1 : ((1 : Fin 2).removeNth v) = ![v 0] := by ext i; fin_cases i; rfl
  have hterm0 : (fun y ↦ (Complex.I / 4 : ℂ) *
      (αAbar y ((0 : Fin 2).removeNth v) - αA y ((0 : Fin 2).removeNth v))) =
      fun y ↦ (Complex.I / 4 : ℂ) * (star (A y (v 1)) - A y (v 1)) := by
    funext y; rw [hr0]; rfl
  have hterm1 : (fun y ↦ (Complex.I / 4 : ℂ) *
      (αAbar y ((1 : Fin 2).removeNth v) - αA y ((1 : Fin 2).removeNth v))) =
      fun y ↦ (Complex.I / 4 : ℂ) * (star (A y (v 0)) - A y (v 0)) := by
    funext y; rw [hr1]; rfl
  rw [hterm0, hterm1, hfd_eval (v 1) (v 0), hfd_eval (v 0) (v 1), hsymm_A (v 0) (v 1)]
  change _ = (0 : ℂ)
  ring

theorem exists_ddbar_potential_polydisc {d : ℕ} {a : Fin d → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {η : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hη_cd : ContDiffOn ℝ ∞ η (Metric.ball a R))
    (hη_cl : ∀ z ∈ Metric.ball a R, extDeriv η z = 0)
    (hη_real : ∀ z ∈ Metric.ball a R, conjAltForm (η z) = η z)
    (hη_11 : ∀ z ∈ Metric.ball a R, pointwiseBidegreeProj d 2 1 (η z) = η z) :
    ∃ φ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ z ∈ Metric.ball a r, extDeriv (localChernConn φ) z = η z := by
  classical
  -- Step 1: Real Poincaré primitive `β` on the star-shaped polydisc `U = Metric.ball a R`:
  let U : Opens (Fin d → ℂ) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have haU : a ∈ U := Metric.mem_ball_self (lt_trans hr hrR)
  have hstar : IsStarShaped U a := isStarShaped_of_convex (convex_ball a R) haU
  let jU : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U (Fin d → ℂ) :=
    RealSmoothMap.ofLocalChart Subtype.val continuous_subtypeVal fun x ↦ by
      let e := OpenPartialHomeomorph.refl (Fin d → ℂ)
      refine ⟨e.subtypeRestr ⟨x⟩, chart_mem_atlas (Fin d → ℂ) x, e,
        by simp [e, chartedSpaceSelf_atlas], mem_chart_source (Fin d → ℂ) x, Set.mem_univ _, ?_⟩
      have hev : (e ∘ Subtype.val ∘ (e.subtypeRestr ⟨x⟩).symm) =ᶠ[
          𝓝 ((e.subtypeRestr ⟨x⟩) x)] _root_.id := by
        filter_upwards [(e.subtypeRestr ⟨x⟩).open_target.mem_nhds
          ((e.subtypeRestr ⟨x⟩).map_source (mem_chart_source (Fin d → ℂ) x))] with w hw
        exact (e.subtypeRestr ⟨x⟩).right_inv hw
      exact contDiffAt_id.congr_of_eventuallyEq hev
  have hjU_cd : ∀ (e : OpenPartialHomeomorph U (Fin d → ℂ)), e ∈ atlas (Fin d → ℂ) U →
      ContDiffOn ℝ ∞ (Subtype.val ∘ e.symm) e.target := fun e he ↦ by
    have h := jU.contDiffOn_inCharts he
      (e₂ := OpenPartialHomeomorph.refl (Fin d → ℂ)) (by simp [chartedSpaceSelf_atlas])
    have h' : ContDiffOn ℝ ∞
        (↑(OpenPartialHomeomorph.refl (Fin d → ℂ)) ∘ jU.toFun ∘ ↑e.symm) e.target := by
      simpa only [OpenPartialHomeomorph.refl_source, Set.preimage_univ, Set.inter_univ] using h
    exact h'.congr fun w _ ↦ rfl
  let ηU : RealCInfForm (Fin d → ℂ) U 2 :=
    { inChart := fun e _ w ↦
        if w ∈ e.target then
          (η (e.symm w).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ e.symm) w)
        else 0
      zero_outside := fun e _ w hw ↦ by simp [hw]
      contDiffOn := fun e he ↦ by
        let g : (Fin d → ℂ) → (Fin d → ℂ) := Subtype.val ∘ e.symm
        have hg_cd : ContDiffOn ℝ ∞ g e.target := hjU_cd e he
        have hg_fd : ContDiffOn ℝ ∞ (fderiv ℝ g) e.target :=
          (hg_cd.fderivWithin e.open_target.uniqueDiffOn (by simp)).congr fun y hy ↦
            (fderivWithin_of_isOpen e.open_target hy).symm
        have hcomp_η : ContDiffOn ℝ ∞ (fun y ↦ η (g y)) e.target :=
          hη_cd.comp hg_cd fun y hy ↦ (e.symm y).prop
        let vecOf : (Fin 2 ↪o Fin (2 * d)) → (Fin d → ℂ) → (Fin 2 → Fin d → ℂ) :=
          fun J y k ↦ fderiv ℝ g y (stdRealBasis d (J k))
        have hvec_cd : ∀ J : Fin 2 ↪o Fin (2 * d), ContDiffOn ℝ ∞ (vecOf J) e.target := fun J ↦ by
          rw [contDiffOn_pi]
          intro k
          exact (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
            (stdRealBasis d (J k))).contDiff.comp_contDiffOn hg_fd
        have hcoord_cd : ∀ J : Fin 2 ↪o Fin (2 * d),
            ContDiffOn ℝ ∞ (fun y ↦ (η (g y)) (vecOf J y)) e.target := fun J ↦ by
          have hEq : ∀ y ∈ e.target, (η (g y)) (vecOf J y) =
              ∑ I : Fin 2 ↪o Fin (2 * d),
                η (g y) (stdRealBasis d ∘ I) * altBasisForm d 2 I (vecOf J y) := fun y _ ↦ by
            have hexp := (altCoordEquiv d 2).symm_apply_apply (η (g y))
            have hval := congrArg (fun f : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ ↦ f (vecOf J y)) hexp
            rw [altCoordEquiv_symm_apply, ContinuousAlternatingMap.sum_apply] at hval
            rw [← hval]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altCoordEquiv_apply]
            rfl
          refine (ContDiffOn.sum fun I _ ↦ ?_).congr hEq
          have hc1 : ContDiffOn ℝ ∞ (fun y ↦ η (g y) (stdRealBasis d ∘ I)) e.target :=
            (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
              (stdRealBasis d ∘ I)).contDiff.comp_contDiffOn hcomp_η
          have hc2 : ContDiffOn ℝ ∞ (fun y ↦ altBasisForm d 2 I (vecOf J y)) e.target :=
            (altBasisForm d 2 I).toContinuousMultilinearMap.contDiff.comp_contDiffOn (hvec_cd J)
          exact hc1.mul hc2
        have hrec_cd : ContDiffOn ℝ ∞ (fun y ↦
            ∑ J : Fin 2 ↪o Fin (2 * d), (η (g y) (vecOf J y)) • altBasisForm d 2 J) e.target := by
          refine ContDiffOn.sum fun J _ ↦ ?_
          let smJ : ℂ →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
            LinearMap.mkContinuous
              { toFun := fun c ↦ c • altBasisForm d 2 J
                map_add' := fun a b ↦ add_smul a b _
                map_smul' := fun r c ↦ by
                  change ((r : ℝ) • c) • altBasisForm d 2 J = r • (c • altBasisForm d 2 J)
                  rw [smul_assoc] }
              ‖altBasisForm d 2 J‖ (fun c ↦ by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
                rw [norm_smul, mul_comm])
          exact smJ.contDiff.comp_contDiffOn (hcoord_cd J)
        refine hrec_cd.congr fun y hy ↦ ?_
        simp only [hy, ↓reduceIte]
        have hexp := ((altCoordEquiv d 2).symm_apply_apply
          ((η (g y)).compContinuousLinearMap (fderiv ℝ g y))).symm
        rw [altCoordEquiv_symm_apply] at hexp
        exact hexp
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [hw1, hw2, ↓reduceIte]
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        rw [hpt]
        have hev : (Subtype.val ∘ e₁.symm) =ᶠ[𝓝 w]
            (Subtype.val ∘ e₂.symm) ∘ (e₁.symm.trans e₂) := by
          filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
          have hy2 : e₁.symm y ∈ e₂.source := hy.2
          change (e₁.symm y).val = (e₂.symm (e₂ (e₁.symm y))).val
          rw [e₂.left_inv hy2]
        have hd1 : DifferentiableAt ℝ (e₁.symm.trans e₂) w :=
          ((realChartTransition_contDiffOn he₁ he₂).contDiffAt
            ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (Subtype.val ∘ e₂.symm) ((e₁.symm.trans e₂) w) :=
          ((hjU_cd e₂ he₂).contDiffAt (e₂.open_target.mem_nhds hw2)).differentiableAt (by simp)
        have hfd : fderiv ℝ (Subtype.val ∘ e₁.symm) w =
            (fderiv ℝ (Subtype.val ∘ e₂.symm) ((e₁.symm.trans e₂) w)).comp
              (fderiv ℝ (e₁.symm.trans e₂) w) := by
          rw [hev.fderiv_eq, fderiv_comp w hd2 hd1]
        rw [hfd]; ext v; rfl }
  have hηU_cl : realCInfExtDeriv (Fin d → ℂ) U 2 ηU = 0 := by
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [realCInfExtDeriv_inChart_of_mem ηU e he hw]
      let g : (Fin d → ℂ) → (Fin d → ℂ) := Subtype.val ∘ e.symm
      have hev : ηU.inChart e he =ᶠ[𝓝 w]
          fun y ↦ (η (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
        filter_upwards [e.open_target.mem_nhds hw] with y hy
        change (if y ∈ e.target then _ else 0) = _
        simp [hy, g]
      have hη_diff : DifferentiableAt ℝ η (g w) :=
        (hη_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (e.symm w).prop)).differentiableAt (by simp)
      have hg_cd : ContDiffAt ℝ ∞ g w :=
        (hjU_cd e he).contDiffAt (e.open_target.mem_nhds hw)
      rw [hev.extDeriv_eq, extDeriv_pullback hη_diff hg_cd (by simp), hη_cl (g w) (e.symm w).prop]
      ext v; rfl
    · rw [(realCInfExtDeriv (Fin d → ℂ) U 2 ηU).zero_outside e he w hw]; rfl
  have : Subsingleton (RealCInfDeRhamCohomology (Fin d → ℂ) U 2) :=
    poincareLemma_starShaped_succ hstar 1
  have hcls0 : realCInfDeRhamClass ηU hηU_cl = 0 := Subsingleton.elim _ _
  rw [realCInfDeRhamClass, Submodule.Quotient.mk_eq_zero] at hcls0
  obtain ⟨βU, hβU_eq⟩ := hcls0
  let e_ref := chartAt (Fin d → ℂ) (⟨a, haU⟩ : U)
  have he_ref : e_ref ∈ atlas (Fin d → ℂ) U := chart_mem_atlas (Fin d → ℂ) (⟨a, haU⟩ : U)
  have href_tgt : e_ref.target = Metric.ball a R := by
    ext w
    constructor
    · intro hw
      have hval : (e_ref.symm w).val = w := e_ref.right_inv hw
      rw [← hval]
      exact (e_ref.symm w).prop
    · intro hw
      have hsrc : (⟨w, hw⟩ : U) ∈ e_ref.source := mem_chart_source (Fin d → ℂ) (⟨w, hw⟩ : U)
      have hmap := e_ref.map_source hsrc
      have heval : e_ref ⟨w, hw⟩ = w := rfl
      rwa [heval] at hmap
  have href_val : ∀ w ∈ Metric.ball a R, (e_ref.symm w).val = w := fun w hw ↦
    e_ref.right_inv (href_tgt.symm ▸ hw)
  let βraw : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) := βU.inChart e_ref he_ref
  have hβraw_cd : ContDiffOn ℝ ∞ βraw (Metric.ball a R) := href_tgt ▸ βU.contDiffOn e_ref he_ref
  have hβraw_d : ∀ z ∈ Metric.ball a R, extDeriv βraw z = η z := by
    intro z hz
    have hz' : z ∈ e_ref.target := href_tgt.symm ▸ hz
    have h1 := congrArg (fun f : RealCInfForm (Fin d → ℂ) U 2 ↦ f.inChart e_ref he_ref z) hβU_eq
    change (realCInfExtDeriv (Fin d → ℂ) U 1 βU).inChart e_ref he_ref z =
      ηU.inChart e_ref he_ref z at h1
    rw [realCInfExtDeriv_inChart_of_mem βU e_ref he_ref hz'] at h1
    have hev_id : (Subtype.val ∘ e_ref.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact href_val y hy
    have hfd_id : fderiv ℝ (Subtype.val ∘ e_ref.symm) z = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      rw [hev_id.fderiv_eq, fderiv_id]
    have hη_ref : ηU.inChart e_ref he_ref z = η z := by
      change (if z ∈ e_ref.target then _ else 0) = _
      simp only [hz', ↓reduceIte, href_val z hz, hfd_id]
      ext v; rfl
    exact h1.trans hη_ref
  -- Symmetrize `βraw` to obtain a REAL smooth 1-form `β` with `d β = η` on `B(a, R)`:
  let conjCLM : ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := conjAltForm
        map_add' := fun a b ↦ by ext v; simp [conjAltForm]
        map_smul' := fun r a ↦ by ext v; simp [conjAltForm, Complex.real_smul] }
      1 (fun a ↦ by
        rw [one_mul]
        refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg a) fun v ↦ ?_
        change ‖star (a v)‖ ≤ ‖a‖ * ∏ i : Fin 1, ‖v i‖
        rw [norm_star]
        exact a.le_opNorm v)
  let halfCLM : ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ (1 / 2 : ℂ) • a
        map_add' := fun a b ↦ smul_add _ a b
        map_smul' := fun r a ↦ smul_comm (1 / 2 : ℂ) r a }
      1 (fun a ↦ by
        rw [one_mul]
        refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg a) fun v ↦ ?_
        change ‖(1 / 2 : ℂ) * a v‖ ≤ ‖a‖ * ∏ i : Fin 1, ‖v i‖
        rw [norm_mul]
        have h12 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
        calc ‖(1 / 2 : ℂ)‖ * ‖a v‖ ≤ 1 * ‖a v‖ := mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
          _ = ‖a v‖ := one_mul _
          _ ≤ ‖a‖ * ∏ i : Fin 1, ‖v i‖ := a.le_opNorm v)
  let β : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
    fun z ↦ (1 / 2 : ℂ) • (βraw z + conjAltForm (βraw z))
  have hβ_cd : ContDiffOn ℝ ∞ β (Metric.ball a R) :=
    halfCLM.contDiff.comp_contDiffOn (hβraw_cd.add (conjCLM.contDiff.comp_contDiffOn hβraw_cd))
  have hβ_real : ∀ z, conjAltForm (β z) = β z := fun z ↦ by
    ext v
    change star ((1 / 2 : ℂ) * (βraw z v + star (βraw z v))) =
      (1 / 2 : ℂ) * (βraw z v + star (βraw z v))
    simp only [star_mul', star_add, star_star, star_div₀, star_one, star_ofNat]
    ring
  have hβ_d : ∀ z ∈ Metric.ball a R, extDeriv β z = η z := by
    intro z hz
    have hdiff : DifferentiableAt ℝ βraw z :=
      (hβraw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hcdiff : DifferentiableAt ℝ (fun y ↦ conjAltForm (βraw y)) z :=
      conjCLM.differentiableAt.comp z hdiff
    have hconj_d : extDeriv (fun y ↦ conjAltForm (βraw y)) z = conjAltForm (extDeriv βraw z) := by
      ext v
      rw [extDeriv_apply hcdiff]
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
          fderiv ℝ (fun y ↦ star (βraw y (i.removeNth v))) z (v i) =
        star (extDeriv βraw z v)
      rw [extDeriv_apply hdiff, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : DifferentiableAt ℝ (fun y ↦ βraw y (i.removeNth v)) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
          hdiff
      have hcomp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hdi.hasFDerivAt
      have hfun_st : (fun y ↦ star (βraw y (i.removeNth v))) =
          Complex.conjCLE.toContinuousLinearMap ∘ fun y ↦ βraw y (i.removeNth v) := rfl
      rw [hfun_st, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.star_def, zsmul_eq_mul, map_mul,
        map_intCast]
      rfl
    have hadd_d : extDeriv (fun y ↦ βraw y + conjAltForm (βraw y)) z =
        extDeriv βraw z + extDeriv (fun y ↦ conjAltForm (βraw y)) z := by
      ext v
      change extDeriv (βraw + fun y ↦ conjAltForm (βraw y)) z v = _
      rw [extDeriv_apply (hdiff.add hcdiff), ContinuousAlternatingMap.add_apply,
        extDeriv_apply hdiff, extDeriv_apply hcdiff, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : DifferentiableAt ℝ (fun y ↦ βraw y (i.removeNth v)) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
          hdiff
      have h2 : DifferentiableAt ℝ (fun y ↦ conjAltForm (βraw y) (i.removeNth v)) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
          hcdiff
      have hfun : (fun y ↦ (βraw + fun y ↦ conjAltForm (βraw y)) y (i.removeNth v)) =
          (fun y ↦ βraw y (i.removeNth v)) + (fun y ↦ conjAltForm (βraw y) (i.removeNth v)) := rfl
      rw [hfun, (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv, _root_.add_apply, smul_add]
    have hsm_d : extDeriv β z =
        (1 / 2 : ℂ) • extDeriv (fun y ↦ βraw y + conjAltForm (βraw y)) z := by
      ext v
      have hβ_diff' : DifferentiableAt ℝ β z :=
        (hβ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
      change extDeriv β z v = ((1 / 2 : ℂ) • extDeriv (βraw + fun y ↦ conjAltForm (βraw y)) z) v
      rw [extDeriv_apply hβ_diff', ContinuousAlternatingMap.smul_apply,
        extDeriv_apply (hdiff.add hcdiff), smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h12 :
          DifferentiableAt ℝ (fun y ↦ (βraw + fun y ↦ conjAltForm (βraw y)) y (i.removeNth v)) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
          (hdiff.add hcdiff)
      have hfun : (fun y ↦ β y (i.removeNth v)) =
          fun y ↦ (1 / 2 : ℂ) * (βraw + fun y ↦ conjAltForm (βraw y)) y (i.removeNth v) := rfl
      rw [hfun, (h12.hasFDerivAt.const_mul (1 / 2 : ℂ)).fderiv, _root_.smul_apply, smul_eq_mul,
        zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [hsm_d, hadd_d, hconj_d, hβraw_d z hz, hη_real z hz]
    ext v; simp; ring
  -- Step 2: Extract `(0, 1)`-components `β01 j z := (1/2) (β z ![e_j] + i β z ![i • e_j])`
  -- and prove `∂̄`-closedness `dbarCoord (β01 k) j z = dbarCoord (β01 j) k z` from `π_{0,2}(dβ)=0`:
  let β01 : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦
    (1 / 2 : ℂ) * (β z ![Pi.single j (1 : ℂ)] + Complex.I * β z ![Pi.single j Complex.I])
  have hβ01_cd : ∀ j : Fin d, ContDiffOn ℝ ∞ (β01 j) (Metric.ball a R) := fun j ↦
    contDiffOn_const.mul
      (((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          ![Pi.single j (1 : ℂ)]).contDiff.comp_contDiffOn hβ_cd).add
        (contDiffOn_const.mul
          ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
            ![Pi.single j Complex.I]).contDiff.comp_contDiffOn hβ_cd)))
  have hβ01_cl : ∀ j k : Fin d, ∀ z ∈ Metric.ball a R,
      dbarCoord (β01 k) j z = dbarCoord (β01 j) k z := by
    intro j k z hz
    have hπ0 : pointwiseBidegreeProj d 2 0 (extDeriv β z) = 0 := by
      rw [hβ_d z hz, ← hη_11 z hz]
      simpa using pointwiseBidegreeProj_comp (N := d) (k := 2) (p₁ := 0) (p₂ := 1) (η z)
    have hval0 : pointwiseBidegreeProj d 2 0 (extDeriv β z)
        ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] = 0 := by
      rw [hπ0]; rfl
    -- Expand `pointwiseBidegreeProj d 2 0` as the 4-term sum over `T ⊆ Fin 2`:
    have hexp0 : pointwiseBidegreeProj d 2 0 (extDeriv β z)
        ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] =
        (1 / 4 : ℂ) *
          (extDeriv β z ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] +
           Complex.I * extDeriv β z ![Pi.single j Complex.I, Pi.single k (1 : ℂ)] +
           Complex.I * extDeriv β z ![Pi.single j (1 : ℂ), Pi.single k Complex.I] -
           extDeriv β z ![Pi.single j Complex.I, Pi.single k Complex.I]) := by
      rw [pointwiseBidegreeProj_apply]
      have hpow : Finset.powersetCard 0 (Finset.univ : Finset (Fin 2)) = {∅} := by decide
      rw [hpow, Finset.sum_singleton]
      dsimp only [slotProjVal]
      have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
      rw [huniv]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hs0 : slotScale (∅ : Finset (Fin 2)) ∅ = 1 := by simp [slotScale]
      have hs1 : slotScale (∅ : Finset (Fin 2)) {0} = Complex.I := by simp [slotScale]
      have hs2 : slotScale (∅ : Finset (Fin 2)) {1} = Complex.I := by simp [slotScale]
      have hs3 : slotScale (∅ : Finset (Fin 2)) {0, 1} = -1 := by
        simp [slotScale, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      have hI_single : ∀ i : Fin d, Complex.I • Pi.single i (1 : ℂ) = Pi.single i Complex.I :=
        fun i ↦ by ext m; by_cases hm : m = i <;> simp [hm]
      have hv0 : vecMulOn (∅ : Finset (Fin 2)) ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] =
          ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] := by funext i; fin_cases i <;> rfl
      have hv1 : vecMulOn ({0} : Finset (Fin 2)) ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] =
          ![Pi.single j Complex.I, Pi.single k (1 : ℂ)] := by
        funext i; fin_cases i
        · simpa [vecMulOn] using hI_single j
        · simp [vecMulOn]
      have hv2 : vecMulOn ({1} : Finset (Fin 2)) ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] =
          ![Pi.single j (1 : ℂ), Pi.single k Complex.I] := by
        funext i; fin_cases i
        · simp [vecMulOn]
        · simpa [vecMulOn] using hI_single k
      have hv3 : vecMulOn ({0, 1} : Finset (Fin 2)) ![Pi.single j (1 : ℂ), Pi.single k (1 : ℂ)] =
          ![Pi.single j Complex.I, Pi.single k Complex.I] := by
        funext i; fin_cases i
        · simpa [vecMulOn] using hI_single j
        · simpa [vecMulOn] using hI_single k
      rw [hs0, hs1, hs2, hs3, hv0, hv1, hv2, hv3]
      norm_num; ring
    have hβ_diff : DifferentiableAt ℝ β z :=
      (hβ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hd_pair : ∀ u v : Fin d → ℂ, extDeriv β z ![u, v] =
        fderiv ℝ (fun y ↦ β y ![v]) z u - fderiv ℝ (fun y ↦ β y ![u]) z v := fun u v ↦ by
      rw [extDeriv_apply hβ_diff, Fin.sum_univ_two]
      have hr0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by ext i; fin_cases i; rfl
      have hr1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by ext i; fin_cases i; rfl
      simp [hr0, hr1, sub_eq_add_neg]
    have hd_β01 : ∀ (a' b' : Fin d), dbarCoord (β01 a') b' z =
        (1 / 4 : ℂ) *
          (fderiv ℝ (fun y ↦ β y ![Pi.single a' (1 : ℂ)]) z (Pi.single b' (1 : ℂ)) +
           Complex.I * fderiv ℝ (fun y ↦ β y ![Pi.single a' Complex.I]) z (Pi.single b' (1 : ℂ)) +
           Complex.I * fderiv ℝ (fun y ↦ β y ![Pi.single a' (1 : ℂ)]) z (Pi.single b' Complex.I) -
           fderiv ℝ (fun y ↦ β y ![Pi.single a' Complex.I]) z (Pi.single b' Complex.I)) := by
      intro a' b'
      have h1 : DifferentiableAt ℝ (fun y ↦ β y ![Pi.single a' (1 : ℂ)]) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          ![Pi.single a' (1 : ℂ)]).differentiableAt.comp z hβ_diff
      have h2 : DifferentiableAt ℝ (fun y ↦ β y ![Pi.single a' Complex.I]) z :=
        (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
          ![Pi.single a' Complex.I]).differentiableAt.comp z hβ_diff
      have hfd := (h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
      dsimp only [dbarCoord]
      have hfd_eq : fderiv ℝ (β01 a') z =
          (1 / 2 : ℂ) • (fderiv ℝ (fun y ↦ β y ![Pi.single a' (1 : ℂ)]) z +
            Complex.I • fderiv ℝ (fun y ↦ β y ![Pi.single a' Complex.I]) z) := hfd.fderiv
      rw [hfd_eq]
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
      linear_combination (1 / 4 : ℂ) *
        fderiv ℝ (fun y ↦ β y ![Pi.single a' Complex.I]) z (Pi.single b' Complex.I) *
        Complex.I_mul_I
    rw [hexp0, hd_pair, hd_pair, hd_pair, hd_pair] at hval0
    rw [hd_β01 k j, hd_β01 j k]
    linear_combination hval0
  -- Step 3: Solve `∂_{z̄_j} u = β01 j` on `B(a, r)` via `exists_dbar_sol_polydisc`,
  -- set `φ := 4 * u.im`, and prove `β = d(u.re) + localChernConn φ` on `B(a, r)`:
  obtain ⟨u, hu_cd, hu_eq⟩ := exists_dbar_sol_polydisc hr hrR hβ01_cd hβ01_cl
  let φ : (Fin d → ℂ) → ℝ := fun z ↦ 4 * (u z).im
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.mul (Complex.imCLM.contDiff.comp hu_cd)
  refine ⟨φ, hφ_cd, fun z hz ↦ ?_⟩
  let uReForm : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) := fun y ↦
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) ((u y).re : ℂ)
  have huRe_cd : ContDiff ℝ ∞ uReForm := by
    let c0 : ℂ →L[ℝ] ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
    exact c0.contDiff.comp (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hu_cd))
  have hβ_decomp : ∀ y ∈ Metric.ball a r,
      β y = extDeriv uReForm y + localChernConn φ y := by
    intro y hy
    have hu_diff : DifferentiableAt ℝ u y := (hu_cd.differentiable (by simp)).differentiableAt
    have hRe_fd : ∀ w : Fin d → ℂ, extDeriv uReForm y ![w] = ((fderiv ℝ u y w).re : ℂ) := by
      intro w
      rw [extDeriv_constOfIsEmpty]
      have hc := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp y hu_diff.hasFDerivAt
      change fderiv ℝ ((Complex.ofRealCLM.comp Complex.reCLM) ∘ u) y w = _
      simpa using congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L w) hc.fderiv
    have hφ_fd : ∀ w : Fin d → ℂ, fderiv ℝ φ y w = 4 * (fderiv ℝ u y w).im := by
      intro w
      have hc := (Complex.imCLM.hasFDerivAt.comp y hu_diff.hasFDerivAt).const_mul (4 : ℝ)
      simpa [φ] using congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℝ ↦ L w) hc.fderiv
    have hβ_real_val : ∀ w : Fin d → ℂ, (β y ![w]).im = 0 := fun w ↦ by
      have h1 := congrArg (fun f : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ f ![w]) (hβ_real y)
      change star (β y ![w]) = β y ![w] at h1
      have him := congrArg Complex.im h1
      simp at him
      linarith
    have hbasis : ∀ j : Fin d,
        β y ![Pi.single j (1 : ℂ)] =
          extDeriv uReForm y ![Pi.single j (1 : ℂ)] +
            localChernConn φ y ![Pi.single j (1 : ℂ)] ∧
        β y ![Pi.single j Complex.I] =
          extDeriv uReForm y ![Pi.single j Complex.I] +
            localChernConn φ y ![Pi.single j Complex.I] := by
      intro j
      have heq := hu_eq j y hy
      dsimp only [dbarCoord, β01] at heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      have h1 : (β y ![Pi.single j (1 : ℂ)]).im = 0 := hβ_real_val _
      have h2 : (β y ![Pi.single j Complex.I]).im = 0 := hβ_real_val _
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, h1, h2] at hre him
      have hI1 : Complex.I • Pi.single j (1 : ℂ) = Pi.single j Complex.I := by
        ext k; by_cases hk : k = j <;> simp [hk]
      have hII : Complex.I • Pi.single j Complex.I = -(Pi.single j (1 : ℂ)) := by
        ext k; by_cases hk : k = j <;> simp [hk]
      constructor
      · rw [hRe_fd, localChernConn_apply]
        simp only [Matrix.cons_val_zero, hI1, hφ_fd]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re]; linarith
        · simp only [Complex.add_im, Complex.ofReal_im, add_zero, h1]
      · rw [hRe_fd, localChernConn_apply]
        simp only [Matrix.cons_val_zero, hII, map_neg, hφ_fd, Complex.neg_im]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re]; ring_nf at him ⊢; linarith
        · simp only [Complex.add_im, Complex.ofReal_im, add_zero, h2]
    -- Both sides are `ℝ`-linear in `v 0`, so agreement on the real basis `{e_j, i • e_j}` suffices!
    ext v
    have hv_eq : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv_eq]
    have hupd_eq : ∀ w₁ w₂ : Fin d → ℂ, Function.update ![w₁] 0 w₂ = ![w₂] := fun _ _ ↦ by
      ext i; fin_cases i; rfl
    let LHS : (Fin d → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun w ↦ β y ![w]
        map_add' := fun w₁ w₂ ↦ by
          have h := (β y).map_update_add ![w₁] 0 w₁ w₂
          rwa [hupd_eq, hupd_eq, hupd_eq] at h
        map_smul' := fun c w ↦ by
          have h := (β y).map_update_smul ![w] 0 c w
          rwa [hupd_eq, hupd_eq] at h }
    let RHS : (Fin d → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun w ↦ (extDeriv uReForm y + localChernConn φ y) ![w]
        map_add' := fun w₁ w₂ ↦ by
          have h := (extDeriv uReForm y + localChernConn φ y).map_update_add ![w₁] 0 w₁ w₂
          rwa [hupd_eq, hupd_eq, hupd_eq] at h
        map_smul' := fun c w ↦ by
          have h := (extDeriv uReForm y + localChernConn φ y).map_update_smul ![w] 0 c w
          rwa [hupd_eq, hupd_eq] at h }
    have hv_sum : v 0 = ∑ j : Fin d,
        ((v 0 j).re • Pi.single (M := fun _ : Fin d ↦ ℂ) j (1 : ℂ) +
         (v 0 j).im • Pi.single (M := fun _ : Fin d ↦ ℂ) j Complex.I) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single k]
      · simp [Complex.re_add_im]
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hnot; exact (hnot (Finset.mem_univ k)).elim
    change LHS (v 0) = RHS (v 0)
    rw [hv_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    change (v 0 j).re • β y ![Pi.single j (1 : ℂ)] + (v 0 j).im • β y ![Pi.single j Complex.I] =
      (v 0 j).re • (extDeriv uReForm y ![Pi.single j (1 : ℂ)] +
        localChernConn φ y ![Pi.single j (1 : ℂ)]) +
      (v 0 j).im • (extDeriv uReForm y ![Pi.single j Complex.I] +
        localChernConn φ y ![Pi.single j Complex.I])
    rw [(hbasis j).1, (hbasis j).2]
  have hev_β : β =ᶠ[𝓝 z] fun y ↦ extDeriv uReForm y + localChernConn φ y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hβ_decomp y hy
  have hzR : z ∈ Metric.ball a R := Metric.ball_subset_ball hrR.le hz
  have h1 : η z = extDeriv (fun y ↦ extDeriv uReForm y + localChernConn φ y) z := by
    rw [← hβ_d z hzR, hev_β.extDeriv_eq]
  have hd_uRe : DifferentiableAt ℝ (extDeriv uReForm) z := by
    have hfun : extDeriv uReForm = fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ
        (0 : Fin 1) (fderiv ℝ (fun q ↦ ((u q).re : ℂ)) y) := by
      funext y
      exact extDeriv_constOfIsEmpty (fun q ↦ ((u q).re : ℂ)) y
    rw [hfun]
    let ofSub : ((Fin d → ℂ) →L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
    have hu_re_cd : ContDiff ℝ ∞ (fun q ↦ ((u q).re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hu_cd)
    have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ (fun q ↦ ((u q).re : ℂ))) :=
      hu_re_cd.fderiv_right (by simp)
    exact ofSub.differentiableAt.comp z ((hfd_cd.differentiable (by simp)).differentiableAt)
  have hd_conn : DifferentiableAt ℝ (localChernConn φ) z :=
    ((contDiffOn_localChernConn isOpen_univ hφ_cd.contDiffOn).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt (by simp)
  have hadd_ext : extDeriv (fun y ↦ extDeriv uReForm y + localChernConn φ y) z =
      extDeriv (extDeriv uReForm) z + extDeriv (localChernConn φ) z := by
    ext v
    change extDeriv (extDeriv uReForm + localChernConn φ) z v = _
    rw [extDeriv_apply (hd_uRe.add hd_conn), ContinuousAlternatingMap.add_apply,
      extDeriv_apply hd_uRe, extDeriv_apply hd_conn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : DifferentiableAt ℝ (fun y ↦ extDeriv uReForm y (i.removeNth v)) z :=
      (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
        hd_uRe
    have hb : DifferentiableAt ℝ (fun y ↦ localChernConn φ y (i.removeNth v)) z :=
      (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp z
        hd_conn
    have hfun : (fun y ↦ (extDeriv uReForm + localChernConn φ) y (i.removeNth v)) =
        (fun y ↦ extDeriv uReForm y (i.removeNth v)) +
        (fun y ↦ localChernConn φ y (i.removeNth v)) := rfl
    rw [hfun, (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv, _root_.add_apply, smul_add]
  have hdd0 : extDeriv (extDeriv uReForm) z = 0 :=
    extDeriv_extDeriv_apply (huRe_cd.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (by norm_num)
  rw [h1, hadd_ext, hdd0, zero_add]

end LocalDdbarLemma

-- === SECTION 3: Polydisc-Enclosed Chart-Convex Good Cover ===

section PolydiscGoodCover

/-- Membership in a nonempty finite infimum of `Opens`. -/
private lemma mem_finset_inf_opens_26b {M ι : Type*} [TopologicalSpace M]
    {s : Finset ι} (hs : s.Nonempty) (U : ι → Opens M) (z : M) :
    z ∈ (s.inf U : Opens M) ↔ ∀ i ∈ s, z ∈ U i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.inf_cons]
    simp only [Opens.mem_inf, Finset.mem_cons, forall_eq_or_imp, ih]

/-- A finite open cover `U : Fin r → Opens M` is a **polydisc-enclosed chart-convex good cover**
if it is a chart-convex good cover AND every open set `U i` lies inside a holomorphic atlas chart
`c i` with `U i ⊆ c i.symm '' Metric.ball (a i) (R i)` and concentric doubled polydisc
`Metric.ball (a i) (2 * R i) ⊆ (c i).target`! -/
structure PolydiscChartConvexGoodCover (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] where
  numOpens : ℕ
  cover : Fin numOpens → Opens M
  good : IsChartConvexGoodCover d numOpens cover
  chart : Fin numOpens → OpenPartialHomeomorph M (Fin d → ℂ)
  chart_mem : ∀ i, chart i ∈ atlas (Fin d → ℂ) M
  center : Fin numOpens → (Fin d → ℂ)
  radius : Fin numOpens → ℝ
  radius_pos : ∀ i, 0 < radius i
  double_ball_sub : ∀ i, Metric.ball (center i) (2 * radius i) ⊆ (chart i).target
  cover_sub_ball : ∀ i, (cover i : Set M) ⊆ (chart i).symm '' Metric.ball (center i) (radius i)

/-- **Existence of a Polydisc-Enclosed Chart-Convex Good Cover on EVERY Smooth Projective Variety**:
refines `exists_chartConvexGoodCover_smoothProjective` by shrinking each local Euclidean radius `η`
so every cover open sits inside a half-radius polydisc `B(c x, ρ x / 2) ⊂ B(c x, ρ x) ⊆ c.target`!
-/
theorem exists_polydiscChartConvexGoodCover {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Nonempty (PolydiscChartConvexGoodCover d (ComplexPoints toSpecC)) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  by_cases hne : Nonempty (ComplexPoints toSpecC)
  · let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
    let Φ := smoothProjectiveEuclideanEmbed e
    have hΦ_emb := isClosedEmbedding_smoothProjectiveEuclideanEmbed e
    have hΦ_cont : Continuous Φ := hΦ_emb.continuous
    have hloc := fun x ↦ exists_local_convex_ball_chart (d := d) e x
    let ρ : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose
    let η0 : ComplexPoints toSpecC → ℝ := fun x ↦ (hloc x).choose_spec.choose
    have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ (hloc x).choose_spec.choose_spec.1
    have hη0_pos : ∀ x, 0 < η0 x := fun x ↦ (hloc x).choose_spec.choose_spec.2.1
    have hρ_sub : ∀ x, Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) ⊆
        (chartAt (Fin d → ℂ) x).target :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.1
    have hpre0_sub : ∀ x, Φ ⁻¹' Metric.ball (Φ x) (3 * η0 x) ⊆
        (chartAt (Fin d → ℂ) x).symm '' Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.1
    have hconv_loc : ∀ x p, p ∈ Metric.ball (Φ x) (3 * η0 x) →
        ConvexOn ℝ (Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x))
          (fun u ↦ ‖Φ ((chartAt (Fin d → ℂ) x).symm u) - p‖ ^ 2) :=
      fun x ↦ (hloc x).choose_spec.choose_spec.2.2.2.2
    -- Shrink `η0 x` to `η x ≤ η0 x` so that `Φ ⁻¹' B(Φ x, 3 * η x) ⊆ c.symm '' B(c x, ρ x / 2)`:
    have hshrink : ∀ x : ComplexPoints toSpecC, ∃ η : ℝ, 0 < η ∧ η ≤ η0 x ∧
        Φ ⁻¹' Metric.ball (Φ x) (3 * η) ⊆
          (chartAt (Fin d → ℂ) x).symm '' Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x / 2) := by
      intro x
      let c := chartAt (Fin d → ℂ) x
      have hopenW : IsOpen (c.symm '' Metric.ball (c x) (ρ x / 2)) := by
        have hsub : Metric.ball (c x) (ρ x / 2) ⊆ c.target :=
          (Metric.ball_subset_ball (by linarith [hρ_pos x])).trans (hρ_sub x)
        have hEq : c.symm '' Metric.ball (c x) (ρ x / 2) =
            c.source ∩ c ⁻¹' Metric.ball (c x) (ρ x / 2) := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨c.map_target (hsub hu), by
              change c (c.symm u) ∈ Metric.ball (c x) (ρ x / 2)
              rwa [c.right_inv (hsub hu)]⟩
          · rintro ⟨hz_s, hz_b⟩
            exact ⟨c z, hz_b, c.left_inv hz_s⟩
        rw [hEq]
        exact c.isOpen_inter_preimage Metric.isOpen_ball
      have hxW : x ∈ c.symm '' Metric.ball (c x) (ρ x / 2) :=
        ⟨c x, Metric.mem_ball_self (half_pos (hρ_pos x)), c.left_inv (mem_chart_source _ x)⟩
      obtain ⟨V, hV_open, hV_pre⟩ := hΦ_emb.isInducing.isOpen_iff.mp hopenW
      have hΦx_V : Φ x ∈ V := by rw [← Set.mem_preimage, hV_pre]; exact hxW
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (Φ x) hΦx_V
      refine ⟨min (η0 x) (δ / 3), lt_min (hη0_pos x) (by linarith), min_le_left _ _, ?_⟩
      have hsub : Metric.ball (Φ x) (3 * min (η0 x) (δ / 3)) ⊆ V :=
        (Metric.ball_subset_ball (by linarith [min_le_right (η0 x) (δ / 3)])).trans hδ_sub
      exact (Set.preimage_mono hsub).trans (by rw [hV_pre])
    let η : ComplexPoints toSpecC → ℝ := fun x ↦ (hshrink x).choose
    have hη_pos : ∀ x, 0 < η x := fun x ↦ (hshrink x).choose_spec.1
    have hη_le : ∀ x, η x ≤ η0 x := fun x ↦ (hshrink x).choose_spec.2.1
    have hpre_half : ∀ x, Φ ⁻¹' Metric.ball (Φ x) (3 * η x) ⊆
        (chartAt (Fin d → ℂ) x).symm '' Metric.ball (chartAt (Fin d → ℂ) x x) (ρ x / 2) :=
      fun x ↦ (hshrink x).choose_spec.2.2
    obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : ComplexPoints toSpecC ↦ Φ ⁻¹' Metric.ball (Φ x) (η x))
      (fun x ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hη_pos x)⟩)
    have hT_ne : T.Nonempty := by
      obtain ⟨x₀⟩ := hne
      obtain ⟨x, hxT, _⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ x₀))
      exact ⟨x, hxT⟩
    let r₀ : ℝ := (T.inf' hT_ne η) / 2
    have hr₀_pos : 0 < r₀ := by
      apply half_pos; rw [Finset.lt_inf'_iff]; exact fun x _ ↦ hη_pos x
    have hr₀_le : ∀ x ∈ T, r₀ ≤ η x / 2 := fun x hx ↦
      div_le_div_of_nonneg_right (Finset.inf'_le η hx) (by norm_num)
    obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun y : ComplexPoints toSpecC ↦ Φ ⁻¹' Metric.ball (Φ y) r₀)
      (fun y ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hr₀_pos⟩)
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let U : Fin S.card → Opens (ComplexPoints toSpecC) :=
      fun i ↦ ⟨Φ ⁻¹' Metric.ball (Φ (eS i).val) r₀, Metric.isOpen_ball.preimage hΦ_cont⟩
    -- For each `i : Fin S.card`, choose `x_i ∈ T` covering `(eS i).val`:
    have hx_ex : ∀ i : Fin S.card, ∃ x ∈ T, dist (Φ (eS i).val) (Φ x) < η x := fun i ↦ by
      obtain ⟨x, hxT, hxmem⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ (eS i).val))
      exact ⟨x, hxT, Metric.mem_ball.mp hxmem⟩
    let xi : Fin S.card → ComplexPoints toSpecC := fun i ↦ (hx_ex i).choose
    have hxi_T : ∀ i, xi i ∈ T := fun i ↦ (hx_ex i).choose_spec.1
    have hxi_dist : ∀ i, dist (Φ (eS i).val) (Φ (xi i)) < η (xi i) :=
      fun i ↦ (hx_ex i).choose_spec.2
    refine ⟨{
      numOpens := S.card
      cover := U
      good := ⟨?_, ?_⟩
      chart := fun i ↦ chartAt (Fin d → ℂ) (xi i)
      chart_mem := fun i ↦ chart_mem_atlas (Fin d → ℂ) (xi i)
      center := fun i ↦ chartAt (Fin d → ℂ) (xi i) (xi i)
      radius := fun i ↦ ρ (xi i) / 2
      radius_pos := fun i ↦ half_pos (hρ_pos (xi i))
      double_ball_sub := fun i ↦ by
        have h2 : 2 * (ρ (xi i) / 2) = ρ (xi i) := by ring
        rw [h2]; exact hρ_sub (xi i)
      cover_sub_ball := fun i z hz ↦ by
        have hz_i : dist (Φ z) (Φ (eS i).val) < r₀ := Metric.mem_ball.mp hz
        have hzx : Φ z ∈ Metric.ball (Φ (xi i)) (3 * η (xi i)) := by
          rw [Metric.mem_ball]
          have htri := dist_triangle (Φ z) (Φ (eS i).val) (Φ (xi i))
          linarith [hr₀_le (xi i) (hxi_T i), hxi_dist i, hη_pos (xi i)]
        exact hpre_half (xi i) hzx }⟩
    · ext z
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨y, hyS, hyz⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ z))
      exact (Finset.le_sup (f := U) (Finset.mem_univ (eS.symm ⟨y, hyS⟩))) (by simpa [U] using hyz)
    · intro s hs ⟨z₀, hz₀⟩
      obtain ⟨x, hxT, hxz₀⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ z₀))
      have hz₀_dist : dist (Φ z₀) (Φ x) < η x := Metric.mem_ball.mp hxz₀
      have hcenter : ∀ i ∈ s, Φ (eS i).val ∈ Metric.ball (Φ x) (3 * η0 x) := fun i hi ↦ by
        have hz₀_i : dist (Φ z₀) (Φ (eS i).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens_26b hs U z₀).mp hz₀ i hi)
        rw [Metric.mem_ball]
        have htri := dist_triangle (Φ (eS i).val) (Φ z₀) (Φ x)
        rw [dist_comm (Φ (eS i).val) (Φ z₀)] at htri
        linarith [hr₀_le x hxT, hη_pos x, hη_le x]
      let c := chartAt (Fin d → ℂ) x
      let B : Set (Fin d → ℂ) := Metric.ball (c x) (ρ x)
      have hW_ball : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.symm '' B := by
        intro z hz
        obtain ⟨i₀, hi₀⟩ := id hs
        have hz_i₀ : dist (Φ z) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens_26b hs U z).mp hz i₀ hi₀)
        have hz₀_i₀ : dist (Φ z₀) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens_26b hs U z₀).mp hz₀ i₀ hi₀)
        have hzx : Φ z ∈ Metric.ball (Φ x) (3 * η0 x) := by
          rw [Metric.mem_ball]
          have h1 := dist_triangle (Φ z) (Φ (eS i₀).val) (Φ x)
          have h2 := dist_triangle (Φ (eS i₀).val) (Φ z₀) (Φ x)
          rw [dist_comm (Φ (eS i₀).val) (Φ z₀)] at h2
          linarith [hr₀_le x hxT, hη_pos x, hη_le x]
        exact hpre0_sub x hzx
      have hW_src : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.source := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := hW_ball hz
        exact c.map_target (hρ_sub x hu)
      have hΩ_eq :
          c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) =
            B ∩ ⋂ i ∈ s, { u | u ∈ B ∧ ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2 } := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu_t, hu_W⟩
          obtain ⟨u', hu'B, hu'_eq⟩ := hW_ball hu_W
          have huB : u ∈ B := by
            have heq : u' = u := by
              have := congrArg c hu'_eq
              rwa [c.right_inv (hρ_sub x hu'B), c.right_inv hu_t] at this
            rwa [← heq]
          refine ⟨huB, fun i hi ↦ ⟨huB, ?_⟩⟩
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val‖ < r₀ := by
            have hmem := (mem_finset_inf_opens_26b hs U _).mp hu_W i hi
            simpa [dist_eq_norm] using Metric.mem_ball.mp hmem
          exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
        · rintro ⟨huB, hall⟩
          refine ⟨hρ_sub x huB, (mem_finset_inf_opens_26b hs U (c.symm u)).mpr fun i hi ↦ ?_⟩
          have hsq : ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2 := (hall i hi).2
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val‖ < r₀ := by
            nlinarith [norm_nonneg (Φ (c.symm u) - Φ (eS i).val)]
          simpa [U, Metric.mem_ball, dist_eq_norm] using hlt
      have hΩ_conv :
          Convex ℝ (c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _)) := by
        rw [hΩ_eq]
        refine (convex_ball (c x) (ρ x)).inter (convex_iInter fun i ↦ convex_iInter fun hi ↦ ?_)
        exact convex_sublevel_norm_sq (hconv_loc x (Φ (eS i).val) (hcenter i hi)) r₀
      have hc_smooth : IsSmoothChart d c := by
        have := isManifold_real_infty d (ComplexPoints toSpecC)
        intro eM heM
        exact ⟨realChartTransition_contDiffOn (chart_mem_atlas _ x) heM,
          realChartTransition_contDiffOn heM (chart_mem_atlas _ x)⟩
      exact ⟨c, hc_smooth, hW_src, hΩ_conv⟩
  · refine ⟨{
      numOpens := 0
      cover := Fin.elim0
      good := ⟨by ext x; exact (hne ⟨x⟩).elim, fun _ _ ⟨x, _⟩ ↦ (hne ⟨x⟩).elim⟩
      chart := Fin.elim0
      chart_mem := fun i ↦ Fin.elim0 i
      center := Fin.elim0
      radius := Fin.elim0
      radius_pos := fun i ↦ Fin.elim0 i
      double_ball_sub := fun i ↦ Fin.elim0 i
      cover_sub_ball := fun i ↦ Fin.elim0 i }⟩

end PolydiscGoodCover

-- === SECTION 4: Hermitian Holomorphic Line Bundles, Curvature Form, and Basic Operations ===

section HermHolLineBundleSection

/-- Pullback of `localChernConn` under any holomorphic map `τ`:
`localChernConn (φ ∘ τ) w = (localChernConn φ (τ w)).compContinuousLinearMap (fderiv ℝ τ w)`. -/
lemma localChernConn_comp_holomorphic {d₁ d₂ : ℕ} {τ : (Fin d₁ → ℂ) → (Fin d₂ → ℂ)}
    {φ : (Fin d₂ → ℂ) → ℝ} {w : Fin d₁ → ℂ}
    (hτ : DifferentiableAt ℂ τ w) (hφ : DifferentiableAt ℝ φ (τ w)) :
    localChernConn (φ ∘ τ) w =
      (localChernConn φ (τ w)).compContinuousLinearMap (fderiv ℝ τ w) := by
  ext v
  rw [localChernConn_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    localChernConn_apply]
  have hτR : HasFDerivAt τ ((fderiv ℂ τ w).restrictScalars ℝ) w := hτ.hasFDerivAt.restrictScalars ℝ
  have hcomp := hφ.hasFDerivAt.comp w hτR
  have hI : fderiv ℝ τ w (Complex.I • v 0) = Complex.I • fderiv ℝ τ w (v 0) := by
    rw [hτR.fderiv]
    exact (fderiv ℂ τ w).map_smul Complex.I (v 0)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← hτR.fderiv, hI]
  rfl

/-- `localChernConn (φ₁ + φ₂) = localChernConn φ₁ + localChernConn φ₂` at differentiable points. -/
lemma localChernConn_add {d : ℕ} {φ₁ φ₂ : (Fin d → ℂ) → ℝ} {w : Fin d → ℂ}
    (h₁ : DifferentiableAt ℝ φ₁ w) (h₂ : DifferentiableAt ℝ φ₂ w) :
    localChernConn (fun y ↦ φ₁ y + φ₂ y) w = localChernConn φ₁ w + localChernConn φ₂ w := by
  ext v
  rw [localChernConn_apply, ContinuousAlternatingMap.add_apply,
    localChernConn_apply, localChernConn_apply]
  change ((-((1 : ℝ) / 4) * fderiv ℝ (φ₁ + φ₂) w (Complex.I • v 0) : ℝ) : ℂ) = _
  rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv, _root_.add_apply]
  push_cast
  ring

/-- `localChernConn (c * φ) = (c : ℂ) • localChernConn φ` for any real constant `c`. -/
lemma localChernConn_const_mul {d : ℕ} (c : ℝ) {φ : (Fin d → ℂ) → ℝ} {w : Fin d → ℂ}
    (hφ : DifferentiableAt ℝ φ w) :
    localChernConn (fun y ↦ c * φ y) w = (c : ℂ) • localChernConn φ w := by
  ext v
  rw [localChernConn_apply, ContinuousAlternatingMap.smul_apply, localChernConn_apply, smul_eq_mul]
  rw [(hφ.hasFDerivAt.const_mul c).fderiv, _root_.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma localChernConn_zero {d : ℕ} (w : Fin d → ℂ) :
    localChernConn (fun _ : Fin d → ℂ ↦ (0 : ℝ)) w = 0 := by
  ext v
  rw [localChernConn_apply]
  simp

/-- `extDeriv (localChernConn φ)` is linear in `φ` on open sets of `C^2` functions. -/
lemma extDeriv_localChernConn_add {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {φ₁ φ₂ : (Fin d → ℂ) → ℝ} (h₁ : ContDiffOn ℝ ∞ φ₁ U) (h₂ : ContDiffOn ℝ ∞ φ₂ U)
    {w : Fin d → ℂ} (hw : w ∈ U) :
    extDeriv (localChernConn (fun y ↦ φ₁ y + φ₂ y)) w =
      extDeriv (localChernConn φ₁) w + extDeriv (localChernConn φ₂) w := by
  have hev : localChernConn (fun y ↦ φ₁ y + φ₂ y) =ᶠ[𝓝 w]
      localChernConn φ₁ + localChernConn φ₂ := by
    filter_upwards [hU.mem_nhds hw] with y hy
    exact localChernConn_add
      ((h₁.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((h₂.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  rw [hev.extDeriv_eq]
  have hd₁ : DifferentiableAt ℝ (localChernConn φ₁) w :=
    ((contDiffOn_localChernConn hU h₁).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (localChernConn φ₂) w :=
    ((contDiffOn_localChernConn hU h₂).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  ext v
  rw [extDeriv_apply (hd₁.add hd₂), ContinuousAlternatingMap.add_apply,
    extDeriv_apply hd₁, extDeriv_apply hd₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : DifferentiableAt ℝ (fun y ↦ localChernConn φ₁ y (i.removeNth v)) w :=
    (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp w hd₁
  have hb : DifferentiableAt ℝ (fun y ↦ localChernConn φ₂ y (i.removeNth v)) w :=
    (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp w hd₂
  have hfun : (fun y ↦ (localChernConn φ₁ + localChernConn φ₂) y (i.removeNth v)) =
      (fun y ↦ localChernConn φ₁ y (i.removeNth v)) +
      (fun y ↦ localChernConn φ₂ y (i.removeNth v)) := rfl
  rw [hfun, (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv, _root_.add_apply, smul_add]

lemma extDeriv_localChernConn_const_mul {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (c : ℝ) {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {w : Fin d → ℂ} (hw : w ∈ U) :
    extDeriv (localChernConn (fun y ↦ c * φ y)) w = (c : ℂ) • extDeriv (localChernConn φ) w := by
  have hev : localChernConn (fun y ↦ c * φ y) =ᶠ[𝓝 w] fun y ↦ (c : ℂ) • localChernConn φ y := by
    filter_upwards [hU.mem_nhds hw] with y hy
    exact localChernConn_const_mul c ((hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  rw [hev.extDeriv_eq]
  have hd : DifferentiableAt ℝ (localChernConn φ) w :=
    ((contDiffOn_localChernConn hU hφ).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hdc : DifferentiableAt ℝ (fun y ↦ (c : ℂ) • localChernConn φ y) w := by
    let smC : ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun α ↦ (c : ℂ) • α
          map_add' := fun a b ↦ smul_add (c : ℂ) a b
          map_smul' := fun r a ↦ smul_comm (c : ℂ) r a }
        ‖(c : ℂ)‖ (fun α ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          change ‖(c : ℂ) * α v‖ ≤ _
          rw [norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (α.le_opNorm v) (norm_nonneg _))
    exact smC.differentiableAt.comp w hd
  ext v
  rw [extDeriv_apply hdc, ContinuousAlternatingMap.smul_apply, extDeriv_apply hd,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : DifferentiableAt ℝ (fun y ↦ localChernConn φ y (i.removeNth v)) w :=
    (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (i.removeNth v)).differentiableAt.comp w hd
  have hfun : (fun y ↦ ((c : ℂ) • localChernConn φ y) (i.removeNth v)) =
      fun y ↦ (c : ℂ) * localChernConn φ y (i.removeNth v) := rfl
  rw [hfun, (ha.hasFDerivAt.const_mul (c : ℂ)).fderiv, _root_.smul_apply, smul_eq_mul,
    zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Explicit second-derivative formula for `extDeriv (localChernConn φ)` on an open set `U`:
`d(localChernConn φ)_w(u, v) = -(1/4) (D²φ_w(u, i v) - D²φ_w(v, i u))`. -/
lemma extDeriv_localChernConn_apply_pair {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {w : Fin d → ℂ} (hw : w ∈ U)
    (u v : Fin d → ℂ) :
    extDeriv (localChernConn φ) w ![u, v] =
      ((-((1 : ℝ) / 4) *
        (fderiv ℝ (fderiv ℝ φ) w u (Complex.I • v) -
          fderiv ℝ (fderiv ℝ φ) w v (Complex.I • u)) : ℝ) : ℂ) := by
  have hcd_conn := contDiffOn_localChernConn hU hφ
  have hdiff_conn : DifferentiableAt ℝ (localChernConn φ) w :=
    (hcd_conn.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hfd_φ : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    ((hφ.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp) |>.congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hterm : ∀ x a : Fin d → ℂ,
      fderiv ℝ (fun y ↦ localChernConn φ y ![x]) w a =
        ((-((1 : ℝ) / 4) * fderiv ℝ (fderiv ℝ φ) w a (Complex.I • x) : ℝ) : ℂ) := fun x a ↦ by
    have hfun : (fun y ↦ localChernConn φ y ![x]) =
        Complex.ofRealCLM ∘
          (fun y ↦ -((1 : ℝ) / 4) *
            ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • x)) ∘ fderiv ℝ φ) y) := by
      funext y; exact localChernConn_apply φ y ![x]
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • x)).hasFDerivAt.comp w
      hfd_φ.hasFDerivAt).const_mul (-((1 : ℝ) / 4))
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp w h1
    rw [hfun, h2.fderiv]
    simp
  rw [extDeriv_apply hdiff_conn, Fin.sum_univ_two]
  have hr0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by ext i; fin_cases i; rfl
  have hr1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, hterm v u, hterm u v]
  push_cast
  ring

/-- `extDeriv (localChernConn φ)` is a REAL 2-form! -/
lemma extDeriv_localChernConn_real {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {w : Fin d → ℂ} (hw : w ∈ U) :
    conjAltForm (extDeriv (localChernConn φ) w) = extDeriv (localChernConn φ) w := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change star (extDeriv (localChernConn φ) w ![v 0, v 1]) = _
  rw [extDeriv_localChernConn_apply_pair hU hφ hw (v 0) (v 1)]
  simp

/-- `extDeriv (localChernConn φ)` is `J`-invariant (`(1, 1)`-type)! -/
lemma extDeriv_localChernConn_oneOne {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {w : Fin d → ℂ} (hw : w ∈ U)
    (u v : Fin d → ℂ) :
    extDeriv (localChernConn φ) w ![Complex.I • u, Complex.I • v] =
      extDeriv (localChernConn φ) w ![u, v] := by
  rw [extDeriv_localChernConn_apply_pair hU hφ hw, extDeriv_localChernConn_apply_pair hU hφ hw]
  have hII : ∀ x : Fin d → ℂ, Complex.I • (Complex.I • x) = -x := fun x ↦ by
    ext k; change Complex.I * (Complex.I * x k) = -(x k)
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hsymm : ∀ a b : Fin d → ℂ, fderiv ℝ (fderiv ℝ φ) w a b = fderiv ℝ (fderiv ℝ φ) w b a :=
    (hφ.contDiffAt (hU.mem_nhds hw)).isSymmSndFDerivAt (by simp)
  rw [hII v, hII u, map_neg, map_neg, hsymm (Complex.I • u) v, hsymm (Complex.I • v) u]
  congr 1
  ring

/-- `extDeriv (localChernConn φ)` is smooth (`ContDiffOn ℝ ∞`) on `U`. -/
lemma contDiffOn_extDeriv_localChernConn {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {φ : (Fin d → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (extDeriv (localChernConn φ)) U := by
  have hconn_cd := contDiffOn_localChernConn hU hφ
  have hfd_conn : ContDiffOn ℝ ∞ (fderiv ℝ (localChernConn φ)) U :=
    (hconn_cd.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm
  have hcoord : ∀ J : Fin 2 ↪o Fin (2 * d),
      ContDiffOn ℝ ∞ (fun y ↦ extDeriv (localChernConn φ) y (stdRealBasis d ∘ J)) U := by
    intro J
    have hEq : ∀ y ∈ U, extDeriv (localChernConn φ) y (stdRealBasis d ∘ J) =
        fderiv ℝ (localChernConn φ) y (stdRealBasis d (J 0)) ![stdRealBasis d (J 1)] -
        fderiv ℝ (localChernConn φ) y (stdRealBasis d (J 1)) ![stdRealBasis d (J 0)] := by
      intro y hy
      have hdiff : DifferentiableAt ℝ (localChernConn φ) y :=
        (hconn_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hv : stdRealBasis d ∘ J = ![stdRealBasis d (J 0), stdRealBasis d (J 1)] := by
        ext i; fin_cases i <;> rfl
      rw [hv, extDeriv_apply hdiff, Fin.sum_univ_two]
      have hr0 : (0 : Fin 2).removeNth ![stdRealBasis d (J 0), stdRealBasis d (J 1)] =
          ![stdRealBasis d (J 1)] := by ext i; fin_cases i; rfl
      have hr1 : (1 : Fin 2).removeNth ![stdRealBasis d (J 0), stdRealBasis d (J 1)] =
          ![stdRealBasis d (J 0)] := by ext i; fin_cases i; rfl
      have hev : ∀ u v : Fin d → ℂ,
          fderiv ℝ (fun q ↦ localChernConn φ q ![v]) y u =
            fderiv ℝ (localChernConn φ) y u ![v] := fun u v ↦ by
        have hcomp := (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ ![v]).hasFDerivAt.comp y
          hdiff.hasFDerivAt
        exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ ↦ L u) hcomp.fderiv
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, hev, sub_eq_add_neg]
    refine ContDiffOn.congr ?_ hEq
    refine ContDiffOn.sub ?_ ?_
    · exact ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ ![stdRealBasis d (J 1)]).contDiff.comp
        (ContinuousLinearMap.apply ℝ _ (stdRealBasis d (J 0))).contDiff).comp_contDiffOn hfd_conn
    · exact ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ ![stdRealBasis d (J 0)]).contDiff.comp
        (ContinuousLinearMap.apply ℝ _ (stdRealBasis d (J 1))).contDiff).comp_contDiffOn hfd_conn
  have hrec : ContDiffOn ℝ ∞ (fun y ↦
      ∑ J : Fin 2 ↪o Fin (2 * d),
        extDeriv (localChernConn φ) y (stdRealBasis d ∘ J) • altBasisForm d 2 J) U := by
    refine ContDiffOn.sum fun J _ ↦ ?_
    let smJ : ℂ →L[ℝ] ((Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun c ↦ c • altBasisForm d 2 J
          map_add' := fun a b ↦ add_smul a b _
          map_smul' := fun r c ↦ by
            change ((r : ℝ) • c) • altBasisForm d 2 J = r • (c • altBasisForm d 2 J)
            rw [smul_assoc] }
        ‖altBasisForm d 2 J‖ (fun c ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_smul, mul_comm])
    exact smJ.contDiff.comp_contDiffOn (hcoord J)
  refine hrec.congr fun y _ ↦ ?_
  have hexp := ((altCoordEquiv d 2).symm_apply_apply (extDeriv (localChernConn φ) y)).symm
  rw [altCoordEquiv_symm_apply] at hexp
  exact hexp

/-- **Hermitian Holomorphic Line Bundle (`HermHolLineBundle d M`)** on a complex `d`-manifold `M`:
finite open trivializing cover `{U_i}`, holomorphic nonvanishing transition cocycle
`g_{ij} : U_i ∩ U_j → ℂ×` (`s_i = g_{ij} · s_j`), and smooth real Hermitian metric weights
`φ_i : U_i → ℝ` (`h_i = e^{-φ_i}`) satisfying exact metric compatibility
`e^{-φ_i} |g_{ij}|² = e^{-φ_j}`. -/
structure HermHolLineBundle (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] where
  numOpens : ℕ
  cover : Fin numOpens → Opens M
  covers : ∀ x : M, ∃ i : Fin numOpens, x ∈ cover i
  trans : Fin numOpens → Fin numOpens → M → ℂ
  trans_hol : ∀ (i j : Fin numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)),
    e ∈ atlas (Fin d → ℂ) M →
    ContDiffOn ℂ ∞ (trans i j ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' ((cover i : Set M) ∩ (cover j : Set M)))
  trans_ne_zero : ∀ (i j : Fin numOpens) {x : M}, x ∈ cover i → x ∈ cover j → trans i j x ≠ 0
  trans_self : ∀ (i : Fin numOpens) {x : M}, x ∈ cover i → trans i i x = 1
  trans_cocycle : ∀ (i j k : Fin numOpens) {x : M},
    x ∈ cover i → x ∈ cover j → x ∈ cover k →
    trans i j x * trans j k x = trans i k x
  weight : Fin numOpens → M → ℝ
  weight_smooth : ∀ (i : Fin numOpens) (e : OpenPartialHomeomorph M (Fin d → ℂ)),
    e ∈ atlas (Fin d → ℂ) M →
    ContDiffOn ℝ ∞ (weight i ∘ e.symm) (e.target ∩ e.symm ⁻¹' (cover i : Set M))
  metric_compat : ∀ (i j : Fin numOpens) {x : M}, x ∈ cover i → x ∈ cover j →
    Real.exp (-weight i x) * Complex.normSq (trans i j x) = Real.exp (-weight j x)

namespace HermHolLineBundle

variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]

lemma trans_mul_symm (L : HermHolLineBundle d M) (i j : Fin L.numOpens) {x : M}
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    L.trans i j x * L.trans j i x = 1 :=
  (L.trans_cocycle i j i hi hj hi).trans (L.trans_self i hi)

lemma weight_sub_eq_log_normSq (L : HermHolLineBundle d M) (i j : Fin L.numOpens) {x : M}
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    L.weight i x - L.weight j x = Real.log (Complex.normSq (L.trans i j x)) := by
  have hmc := L.metric_compat i j hi hj
  have hexp : Real.exp (L.weight i x - L.weight j x) = Complex.normSq (L.trans i j x) := by
    rw [sub_eq_add_neg, Real.exp_add, ← hmc, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [← hexp, Real.log_exp]

/-- Overlap independence of the local Chern curvature 2-form
`d(localChernConn (weight i ∘ e⁻¹))`. -/
lemma extDeriv_localChernConn_weight_eq (L : HermHolLineBundle d M)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    (i j : Fin L.numOpens) {w : Fin d → ℂ} (hw : w ∈ e.target)
    (hi : e.symm w ∈ L.cover i) (hj : e.symm w ∈ L.cover j) :
    extDeriv (localChernConn (L.weight i ∘ e.symm)) w =
      extDeriv (localChernConn (L.weight j ∘ e.symm)) w := by
  let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((L.cover i : Set M) ∩ (L.cover j : Set M))
  have hV_open : IsOpen V :=
    e.isOpen_inter_preimage_symm ((L.cover i).isOpen.inter (L.cover j).isOpen)
  have hwV : w ∈ V := ⟨hw, hi, hj⟩
  have hφj : ContDiffOn ℝ ∞ (L.weight j ∘ e.symm) V :=
    (L.weight_smooth j e he).mono fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have hg_hol : ContDiffOn ℂ ∞ (L.trans i j ∘ e.symm) V := L.trans_hol i j e he
  have hg0 : ∀ y ∈ V, (L.trans i j ∘ e.symm) y ≠ 0 :=
    fun y hy ↦ L.trans_ne_zero i j hy.2.1 hy.2.2
  have hlog_cd :
      ContDiffOn ℝ ∞ (fun y ↦ Real.log (Complex.normSq ((L.trans i j ∘ e.symm) y))) V := by
    have hgR : ContDiffOn ℝ ∞ (L.trans i j ∘ e.symm) V := hg_hol.restrict_scalars ℝ
    have hns_cd : ContDiffOn ℝ ∞ (fun y ↦ Complex.normSq ((L.trans i j ∘ e.symm) y)) V := by
      have hEq : (fun y ↦ Complex.normSq ((L.trans i j ∘ e.symm) y)) =
          fun y ↦ ((L.trans i j ∘ e.symm) y).re * ((L.trans i j ∘ e.symm) y).re +
            ((L.trans i j ∘ e.symm) y).im * ((L.trans i j ∘ e.symm) y).im :=
        funext fun y ↦ Complex.normSq_apply _
      rw [hEq]
      exact ((Complex.reCLM.contDiff.comp_contDiffOn hgR).mul
          (Complex.reCLM.contDiff.comp_contDiffOn hgR)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hgR).mul
          (Complex.imCLM.contDiff.comp_contDiffOn hgR))
    exact hns_cd.log fun y hy ↦ (Complex.normSq_pos.mpr (hg0 y hy)).ne'
  have hev : (L.weight i ∘ e.symm) =ᶠ[𝓝 w]
      fun y ↦ (L.weight j ∘ e.symm) y + Real.log (Complex.normSq ((L.trans i j ∘ e.symm) y)) := by
    filter_upwards [hV_open.mem_nhds hwV] with y hy
    have hsub := L.weight_sub_eq_log_normSq i j hy.2.1 hy.2.2
    change L.weight i (e.symm y) =
      L.weight j (e.symm y) + Real.log (Complex.normSq (L.trans i j (e.symm y)))
    linarith
  have hev_conn : localChernConn (L.weight i ∘ e.symm) =ᶠ[𝓝 w]
      localChernConn (fun y ↦ (L.weight j ∘ e.symm) y +
        Real.log (Complex.normSq ((L.trans i j ∘ e.symm) y))) := by
    filter_upwards [hV_open.mem_nhds hwV] with y hy
    have hevy : (L.weight i ∘ e.symm) =ᶠ[𝓝 y]
        fun q ↦ (L.weight j ∘ e.symm) q + Real.log (Complex.normSq ((L.trans i j ∘ e.symm) q)) := by
      filter_upwards [hV_open.mem_nhds hy] with q hq
      have hsub := L.weight_sub_eq_log_normSq i j hq.2.1 hq.2.2
      change L.weight i (e.symm q) =
        L.weight j (e.symm q) + Real.log (Complex.normSq (L.trans i j (e.symm q)))
      linarith
    ext v
    rw [localChernConn_apply, localChernConn_apply, hevy.fderiv_eq]
  rw [hev_conn.extDeriv_eq, extDeriv_localChernConn_add hV_open hφj hlog_cd hwV,
    extDeriv_localChernConn_log_normSq_holomorphic hV_open (hg_hol.of_le (by simp)) hg0 hwV,
    add_zero]

/-- **Global Chern Curvature 2-Form `Θ(L) ∈ Ω^{1,1}_{C^∞}(M)`** of a Hermitian holomorphic line
bundle `L`: locally `d(localChernConn (φ_i ∘ e⁻¹)) = (i/2) ∂∂̄ φ_i` (so `Θ(𝒪(1)) = ω_FS`!). -/
def curvatureForm (L : HermHolLineBundle d M) : CInfDifferentialForm d M 2 := by
  classical
  exact
    { inChart := fun e _ w ↦
        if w ∈ e.target then
          extDeriv (localChernConn (L.weight (L.covers (e.symm w)).choose ∘ e.symm)) w
        else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he w hw ↦ by
        let i := (L.covers (e.symm w)).choose
        have hi : e.symm w ∈ L.cover i := (L.covers (e.symm w)).choose_spec
        let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover i : Set M)
        have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (L.cover i).isOpen
        have hwVi : w ∈ Vi := ⟨hw, hi⟩
        have hcd := contDiffOn_extDeriv_localChernConn hVi_open (L.weight_smooth i e he)
        have hev : (fun y ↦ if y ∈ e.target then
            extDeriv (localChernConn (L.weight (L.covers (e.symm y)).choose ∘ e.symm)) y
            else 0) =ᶠ[𝓝 w]
            extDeriv (localChernConn (L.weight i ∘ e.symm)) := by
          filter_upwards [hVi_open.mem_nhds hwVi] with y hy
          simp only [hy.1, ↓reduceIte]
          exact L.extDeriv_localChernConn_weight_eq e he _ i hy.1
            (L.covers (e.symm y)).choose_spec hy.2
        exact ((hcd.contDiffAt (hVi_open.mem_nhds hwVi)).congr_of_eventuallyEq hev).contDiffWithinAt
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [hw1, hw2, ↓reduceIte]
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        let i := (L.covers (e₁.symm w)).choose
        have hi1 : e₁.symm w ∈ L.cover i := (L.covers (e₁.symm w)).choose_spec
        have hi2 : e₂.symm ((e₁.symm.trans e₂) w) ∈ L.cover i := by rwa [hpt]
        rw [L.extDeriv_localChernConn_weight_eq e₂ he₂ _ i hw2
          (L.covers (e₂.symm ((e₁.symm.trans e₂) w))).choose_spec hi2]
        let τ := e₁.symm.trans e₂
        have htr_hol : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
          intro z hz
          have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
            ⟨by simpa using hz, ⟨z, rfl⟩⟩
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Set.preimage_id, Set.inter_univ] using hmem
        let W : Set (Fin d → ℂ) := τ.source ∩ e₁.symm ⁻¹' (L.cover i : Set M)
        have hW_open : IsOpen W := by
          have : W = τ.source ∩ (e₁.target ∩ e₁.symm ⁻¹' (L.cover i : Set M)) := by
            ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
          rw [this]
          exact τ.open_source.inter (e₁.isOpen_inter_preimage_symm (L.cover i).isOpen)
        have hwW : w ∈ W := ⟨hw, hi1⟩
        let V₂ : Set (Fin d → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (L.cover i : Set M)
        have hV₂_open : IsOpen V₂ := e₂.isOpen_inter_preimage_symm (L.cover i).isOpen
        have hφ₂_cd : ContDiffOn ℝ ∞ (L.weight i ∘ e₂.symm) V₂ := L.weight_smooth i e₂ he₂
        have hev_conn : localChernConn (L.weight i ∘ e₁.symm) =ᶠ[𝓝 w]
            fun y ↦ (localChernConn (L.weight i ∘ e₂.symm) (τ y)).compContinuousLinearMap
              (fderiv ℝ τ y) := by
          filter_upwards [hW_open.mem_nhds hwW] with y hy
          have hy2_src : e₁.symm y ∈ e₂.source := hy.1.2
          have hy2 : τ y ∈ V₂ := by
            refine ⟨e₂.map_source hy2_src, ?_⟩
            change e₂.symm (e₂ (e₁.symm y)) ∈ L.cover i
            rw [e₂.left_inv hy2_src]
            exact hy.2
          have hev_φ : (L.weight i ∘ e₁.symm) =ᶠ[𝓝 y] (L.weight i ∘ e₂.symm) ∘ τ := by
            filter_upwards [hW_open.mem_nhds hy] with q hq
            have hq2_src : e₁.symm q ∈ e₂.source := hq.1.2
            change L.weight i (e₁.symm q) = L.weight i (e₂.symm (e₂ (e₁.symm q)))
            rw [e₂.left_inv hq2_src]
          have hconn_eq : localChernConn (L.weight i ∘ e₁.symm) y =
              localChernConn ((L.weight i ∘ e₂.symm) ∘ τ) y := by
            ext v; rw [localChernConn_apply, localChernConn_apply, hev_φ.fderiv_eq]
          rw [hconn_eq]
          exact localChernConn_comp_holomorphic
            ((htr_hol.contDiffAt (τ.open_source.mem_nhds hy.1)).differentiableAt (by simp))
            ((hφ₂_cd.contDiffAt (hV₂_open.mem_nhds hy2)).differentiableAt (by simp))
        have hconn₂_diff : DifferentiableAt ℝ (localChernConn (L.weight i ∘ e₂.symm)) (τ w) :=
          ((contDiffOn_localChernConn hV₂_open hφ₂_cd).contDiffAt
            (hV₂_open.mem_nhds ⟨hw2, hi2⟩)).differentiableAt (by simp)
        have hτ_cdR : ContDiffAt ℝ ∞ τ w :=
          ((htr_hol.contDiffAt (τ.open_source.mem_nhds hw)).restrict_scalars ℝ).of_le (by simp)
        rw [hev_conn.extDeriv_eq, extDeriv_pullback hconn₂_diff hτ_cdR (by simp)] }

lemma curvatureForm_inChart_of_mem (L : HermHolLineBundle d M)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    (i : Fin L.numOpens) {w : Fin d → ℂ} (hw : w ∈ e.target) (hi : e.symm w ∈ L.cover i) :
    L.curvatureForm.inChart e he w = extDeriv (localChernConn (L.weight i ∘ e.symm)) w := by
  classical
  dsimp only [curvatureForm]
  simp only [hw, ↓reduceIte]
  exact L.extDeriv_localChernConn_weight_eq e he _ i hw (L.covers (e.symm w)).choose_spec hi

theorem curvatureForm_closed (L : HermHolLineBundle d M) :
    cinfExtDeriv d M 2 L.curvatureForm = 0 := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [cinfExtDeriv_inChart_of_mem _ e he hw]
    obtain ⟨i, hi⟩ := L.covers (e.symm w)
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover i : Set M)
    have hVi_open : IsOpen Vi := e.isOpen_inter_preimage_symm (L.cover i).isOpen
    have hwVi : w ∈ Vi := ⟨hw, hi⟩
    have hev : L.curvatureForm.inChart e he =ᶠ[𝓝 w]
        extDeriv (localChernConn (L.weight i ∘ e.symm)) := by
      filter_upwards [hVi_open.mem_nhds hwVi] with y hy
      exact L.curvatureForm_inChart_of_mem he i hy.1 hy.2
    rw [hev.extDeriv_eq]
    exact extDeriv_extDeriv_apply
      (((contDiffOn_localChernConn hVi_open (L.weight_smooth i e he)).contDiffAt
        (hVi_open.mem_nhds hwVi)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (by norm_num)
  · rw [(cinfExtDeriv d M 2 L.curvatureForm).zero_outside e he w hw]; rfl

theorem curvatureForm_real (L : HermHolLineBundle d M) :
    cinfConjForm d M 2 L.curvatureForm = L.curvatureForm := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := L.covers (e.symm w)
    rw [cinfConjForm_inChart, L.curvatureForm_inChart_of_mem he i hw hi]
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover i : Set M)
    exact extDeriv_localChernConn_real (e.isOpen_inter_preimage_symm (L.cover i).isOpen)
      (L.weight_smooth i e he) ⟨hw, hi⟩
  · rw [cinfConjForm_inChart, L.curvatureForm.zero_outside e he w hw]; ext v; simp

theorem curvatureForm_mem_bidegree_one_one (L : HermHolLineBundle d M) :
    L.curvatureForm ∈ CInfBidegreeForms d M 2 1 := by
  rw [mem_cinfBidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
  intro e he w z v
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := L.covers (e.symm w)
    rw [L.curvatureForm_inChart_of_mem he i hw hi]
    let Vi : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (L.cover i : Set M)
    have h11 := extDeriv_localChernConn_oneOne (e.isOpen_inter_preimage_symm (L.cover i).isOpen)
      (L.weight_smooth i e he) ⟨hw, hi⟩
    exact altTwoForm_oneOne_z_smul _ h11 z v
  · rw [L.curvatureForm.zero_outside e he w hw]; simp

/-- Trivial Hermitian holomorphic line bundle `𝒪_M` with flat metric (`φ = 0`). -/
def trivial (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] :
    HermHolLineBundle d M where
  numOpens := 1
  cover _ := ⊤
  covers _ := ⟨0, True.intro⟩
  trans _ _ _ := 1
  trans_hol _ _ _ _ := contDiffOn_const
  trans_ne_zero _ _ {_} _ _ := one_ne_zero
  trans_self _ {_} _ := rfl
  trans_cocycle _ _ _ {_} _ _ _ := mul_one 1
  weight _ _ := 0
  weight_smooth _ _ _ := contDiffOn_const
  metric_compat _ _ {_} _ _ := by simp

theorem curvatureForm_trivial : (trivial d M).curvatureForm = 0 := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [(trivial d M).curvatureForm_inChart_of_mem he (0 : Fin 1) hw True.intro]
    have hev : localChernConn (fun _ : Fin d → ℂ ↦ (0 : ℝ)) =ᶠ[𝓝 w] 0 :=
      Eventually.of_forall fun y ↦ localChernConn_zero y
    change extDeriv (localChernConn (fun _ : Fin d → ℂ ↦ (0 : ℝ))) w = 0
    rw [hev.extDeriv_eq]
    change extDeriv (fun _ : Fin d → ℂ ↦ (0 : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) w = 0
    ext v; rw [extDeriv_apply (differentiableAt_const (0 : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ))]; simp
  · rw [(trivial d M).curvatureForm.zero_outside e he w hw]; rfl

/-- Dual Hermitian holomorphic line bundle `L⁻¹` (`g_{ij}⁻¹`, `-φ_i`). -/
def dual (L : HermHolLineBundle d M) : HermHolLineBundle d M where
  numOpens := L.numOpens
  cover := L.cover
  covers := L.covers
  trans i j x := (L.trans i j x)⁻¹
  trans_hol i j e he := (L.trans_hol i j e he).inv fun w hw ↦ L.trans_ne_zero i j hw.2.1 hw.2.2
  trans_ne_zero i j {_} hi hj := inv_ne_zero (L.trans_ne_zero i j hi hj)
  trans_self i {_} hi := by rw [L.trans_self i hi, inv_one]
  trans_cocycle i j k {x} hi hj hk := by
    rw [← mul_inv, L.trans_cocycle i j k hi hj hk]
  weight i x := -L.weight i x
  weight_smooth i e he := (L.weight_smooth i e he).neg
  metric_compat i j {x} hi hj := by
    have hmc := L.metric_compat i j hi hj
    simp only [neg_neg, map_inv₀]
    have h1 : Real.exp (L.weight i x) * (Complex.normSq (L.trans i j x))⁻¹ =
        (Real.exp (-L.weight i x) * Complex.normSq (L.trans i j x))⁻¹ := by
      rw [mul_inv, Real.exp_neg, inv_inv]
    rw [h1, hmc, Real.exp_neg, inv_inv]

theorem curvatureForm_dual (L : HermHolLineBundle d M) :
    L.dual.curvatureForm = -L.curvatureForm := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := L.covers (e.symm w)
    rw [L.dual.curvatureForm_inChart_of_mem he i hw hi,
      show (-L.curvatureForm).inChart e he w = -(L.curvatureForm.inChart e he w) from rfl,
      L.curvatureForm_inChart_of_mem he i hw hi]
    have hfun : (L.dual.weight i ∘ e.symm) = fun y ↦ (-1 : ℝ) * (L.weight i ∘ e.symm) y := by
      funext y; change -L.weight i (e.symm y) = (-1 : ℝ) * L.weight i (e.symm y); ring
    rw [hfun, extDeriv_localChernConn_const_mul (e.isOpen_inter_preimage_symm (L.cover i).isOpen)
      (-1 : ℝ) (L.weight_smooth i e he) ⟨hw, hi⟩]
    simp
  · rw [L.dual.curvatureForm.zero_outside e he w hw,
      show (-L.curvatureForm).inChart e he w = -(L.curvatureForm.inChart e he w) from rfl,
      L.curvatureForm.zero_outside e he w hw, neg_zero]

/-- Tensor power `L^{⊗ k}` (`g_{ij}^k`, `k · φ_i`, keeping the SAME open cover!). -/
def pow (L : HermHolLineBundle d M) (k : ℕ) : HermHolLineBundle d M where
  numOpens := L.numOpens
  cover := L.cover
  covers := L.covers
  trans i j x := (L.trans i j x) ^ k
  trans_hol i j e he := (L.trans_hol i j e he).pow k
  trans_ne_zero i j {_} hi hj := pow_ne_zero k (L.trans_ne_zero i j hi hj)
  trans_self i {_} hi := by rw [L.trans_self i hi, one_pow]
  trans_cocycle i j k' {_} hi hj hk' := by rw [← mul_pow, L.trans_cocycle i j k' hi hj hk']
  weight i x := (k : ℝ) * L.weight i x
  weight_smooth i e he := contDiffOn_const.mul (L.weight_smooth i e he)
  metric_compat i j {x} hi hj := by
    have hmc := L.metric_compat i j hi hj
    rw [map_pow, show -((k : ℝ) * L.weight i x) = (k : ℝ) * (-L.weight i x) by ring,
      Real.exp_natCast_mul, ← mul_pow, hmc, ← Real.exp_natCast_mul]
    congr 1; ring

theorem curvatureForm_pow (L : HermHolLineBundle d M) (k : ℕ) :
    (L.pow k).curvatureForm = (k : ℂ) • L.curvatureForm := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := L.covers (e.symm w)
    rw [(L.pow k).curvatureForm_inChart_of_mem he i hw hi, CInfDifferentialForm.inChart_smul,
      L.curvatureForm_inChart_of_mem he i hw hi]
    have hfun : ((L.pow k).weight i ∘ e.symm) = fun y ↦ (k : ℝ) * (L.weight i ∘ e.symm) y := rfl
    rw [hfun, extDeriv_localChernConn_const_mul (e.isOpen_inter_preimage_symm (L.cover i).isOpen)
      (k : ℝ) (L.weight_smooth i e he) ⟨hw, hi⟩]
    simp
  · rw [(L.pow k).curvatureForm.zero_outside e he w hw, CInfDifferentialForm.inChart_smul,
      L.curvatureForm.zero_outside e he w hw, smul_zero]

/-- Tensor product `L₁ ⊗ L₂` on the refined product open cover `{U_i ∩ V_j}`. -/
def tensor (L₁ L₂ : HermHolLineBundle d M) : HermHolLineBundle d M where
  numOpens := L₁.numOpens * L₂.numOpens
  cover p := L₁.cover (finProdFinEquiv.symm p).1 ⊓ L₂.cover (finProdFinEquiv.symm p).2
  covers x := by
    obtain ⟨i, hi⟩ := L₁.covers x
    obtain ⟨j, hj⟩ := L₂.covers x
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩
  trans p q x :=
    L₁.trans (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 x *
      L₂.trans (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 x
  trans_hol p q e he := by
    refine ContDiffOn.mul ?_ ?_
    · exact (L₁.trans_hol _ _ e he).mono fun w hw ↦ ⟨hw.1, hw.2.1.1, hw.2.2.1⟩
    · exact (L₂.trans_hol _ _ e he).mono fun w hw ↦ ⟨hw.1, hw.2.1.2, hw.2.2.2⟩
  trans_ne_zero p q {_} hp hq :=
    mul_ne_zero (L₁.trans_ne_zero _ _ hp.1 hq.1) (L₂.trans_ne_zero _ _ hp.2 hq.2)
  trans_self p {_} hp := by rw [L₁.trans_self _ hp.1, L₂.trans_self _ hp.2, mul_one]
  trans_cocycle p q r {_} hp hq hr := by
    rw [← L₁.trans_cocycle _ _ _ hp.1 hq.1 hr.1, ← L₂.trans_cocycle _ _ _ hp.2 hq.2 hr.2]
    ring
  weight p x :=
    L₁.weight (finProdFinEquiv.symm p).1 x + L₂.weight (finProdFinEquiv.symm p).2 x
  weight_smooth p e he := by
    refine ContDiffOn.add ?_ ?_
    · exact (L₁.weight_smooth _ e he).mono fun w hw ↦ ⟨hw.1, hw.2.1⟩
    · exact (L₂.weight_smooth _ e he).mono fun w hw ↦ ⟨hw.1, hw.2.2⟩
  metric_compat p q {_} hp hq := by
    rw [neg_add, Real.exp_add, neg_add, Real.exp_add, map_mul,
      ← L₁.metric_compat _ _ hp.1 hq.1, ← L₂.metric_compat _ _ hp.2 hq.2]
    ring

theorem curvatureForm_tensor (L₁ L₂ : HermHolLineBundle d M) :
    (L₁.tensor L₂).curvatureForm = L₁.curvatureForm + L₂.curvatureForm := by
  apply CInfDifferentialForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · obtain ⟨i, hi⟩ := L₁.covers (e.symm w)
    obtain ⟨j, hj⟩ := L₂.covers (e.symm w)
    let p := finProdFinEquiv (i, j)
    have hp : e.symm w ∈ (L₁.tensor L₂).cover p := by
      dsimp [tensor, p]; simp only [Equiv.symm_apply_apply]; exact ⟨hi, hj⟩
    rw [(L₁.tensor L₂).curvatureForm_inChart_of_mem he p hw hp,
      CInfDifferentialForm.inChart_add, L₁.curvatureForm_inChart_of_mem he i hw hi,
      L₂.curvatureForm_inChart_of_mem he j hw hj]
    let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((L₁.cover i : Set M) ∩ (L₂.cover j : Set M))
    have hV_open : IsOpen V :=
      e.isOpen_inter_preimage_symm ((L₁.cover i).isOpen.inter (L₂.cover j).isOpen)
    have hfun : ((L₁.tensor L₂).weight p ∘ e.symm) =
        fun y ↦ (L₁.weight i ∘ e.symm) y + (L₂.weight j ∘ e.symm) y := by
      funext y; dsimp [tensor, p]; simp only [Equiv.symm_apply_apply]
    rw [hfun]
    exact extDeriv_localChernConn_add hV_open
      ((L₁.weight_smooth i e he).mono fun y hy ↦ ⟨hy.1, hy.2.1⟩)
      ((L₂.weight_smooth j e he).mono fun y hy ↦ ⟨hy.1, hy.2.2⟩) ⟨hw, hi, hj⟩
  · rw [(L₁.tensor L₂).curvatureForm.zero_outside e he w hw, CInfDifferentialForm.inChart_add,
      L₁.curvatureForm.zero_outside e he w hw, L₂.curvatureForm.zero_outside e he w hw, add_zero]

/-- Pullback `f^* L` of a Hermitian holomorphic line bundle along any holomorphic map `f`. -/
def pullback {d₁ d₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) (L : HermHolLineBundle d₂ M₂) :
    HermHolLineBundle d₁ M₁ where
  numOpens := L.numOpens
  cover i := ⟨f.toFun ⁻¹' (L.cover i : Set M₂), (L.cover i).isOpen.preimage f.contMDiff.continuous⟩
  covers x := L.covers (f.toFun x)
  trans i j x := L.trans i j (f.toFun x)
  trans_hol i j e₁ he₁ w hw := by
    let e₂ := chartAt (Fin d₂ → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    let W₁ : Set (Fin d₁ → ℂ) :=
      (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) ∩
        (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' ((L.cover i : Set M₂) ∩ (L.cover j : Set M₂))))
    have hW₁_open : IsOpen W₁ :=
      (e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)).inter
        (e₁.isOpen_inter_preimage_symm
          (((L.cover i).isOpen.inter (L.cover j).isOpen).preimage f.contMDiff.continuous))
    have hwW₁ : w ∈ W₁ := ⟨⟨hw.1, hf2⟩, ⟨hw.1, hw.2⟩⟩
    have hf_cd : ContDiffAt ℂ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
      ((f.contDiffOn_inCharts he₁ he₂).contDiffAt
        ((e₁.isOpen_inter_preimage_symm
          (e₂.open_source.preimage f.contMDiff.continuous)).mem_nhds ⟨hw.1, hf2⟩)).of_le (by simp)
    let V₂ : Set (Fin d₂ → ℂ) :=
      e₂.target ∩ e₂.symm ⁻¹' ((L.cover i : Set M₂) ∩ (L.cover j : Set M₂))
    have hV₂_open : IsOpen V₂ :=
      e₂.isOpen_inter_preimage_symm ((L.cover i).isOpen.inter (L.cover j).isOpen)
    have hfwV₂ : e₂ (f.toFun (e₁.symm w)) ∈ V₂ :=
      ⟨e₂.map_source hf2, by simpa [e₂.left_inv hf2] using hw.2⟩
    have hg_cd : ContDiffAt ℂ ∞ (L.trans i j ∘ e₂.symm) (e₂ (f.toFun (e₁.symm w))) :=
      (L.trans_hol i j e₂ he₂).contDiffAt (hV₂_open.mem_nhds hfwV₂)
    have hev : (fun y ↦ L.trans i j (f.toFun (e₁.symm y))) =ᶠ[𝓝 w]
        (L.trans i j ∘ e₂.symm) ∘ (e₂ ∘ f.toFun ∘ e₁.symm) := by
      filter_upwards [hW₁_open.mem_nhds hwW₁] with y hy
      change L.trans i j (f.toFun (e₁.symm y)) =
        L.trans i j (e₂.symm (e₂ (f.toFun (e₁.symm y))))
      rw [e₂.left_inv hy.1.2]
    exact ((hg_cd.comp w hf_cd).congr_of_eventuallyEq hev).contDiffWithinAt
  trans_ne_zero i j {_} hi hj := L.trans_ne_zero i j hi hj
  trans_self i {_} hi := L.trans_self i hi
  trans_cocycle i j k {_} hi hj hk := L.trans_cocycle i j k hi hj hk
  weight i x := L.weight i (f.toFun x)
  weight_smooth i e₁ he₁ w hw := by
    let e₂ := chartAt (Fin d₂ → ℂ) (f.toFun (e₁.symm w))
    have he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂ := chart_mem_atlas _ _
    have hf2 : f.toFun (e₁.symm w) ∈ e₂.source := mem_chart_source _ _
    let W₁ : Set (Fin d₁ → ℂ) :=
      (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) ∩
        (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' (L.cover i : Set M₂)))
    have hW₁_open : IsOpen W₁ :=
      (e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)).inter
        (e₁.isOpen_inter_preimage_symm ((L.cover i).isOpen.preimage f.contMDiff.continuous))
    have hwW₁ : w ∈ W₁ := ⟨⟨hw.1, hf2⟩, ⟨hw.1, hw.2⟩⟩
    have hf_cd : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) w :=
      (((f.contDiffOn_inCharts he₁ he₂).contDiffAt
        ((e₁.isOpen_inter_preimage_symm
          (e₂.open_source.preimage f.contMDiff.continuous)).mem_nhds ⟨hw.1, hf2⟩)).restrict_scalars
        ℝ).of_le (by simp)
    let V₂ : Set (Fin d₂ → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (L.cover i : Set M₂)
    have hV₂_open : IsOpen V₂ := e₂.isOpen_inter_preimage_symm (L.cover i).isOpen
    have hfwV₂ : e₂ (f.toFun (e₁.symm w)) ∈ V₂ :=
      ⟨e₂.map_source hf2, by simpa [e₂.left_inv hf2] using hw.2⟩
    have hφ_cd : ContDiffAt ℝ ∞ (L.weight i ∘ e₂.symm) (e₂ (f.toFun (e₁.symm w))) :=
      (L.weight_smooth i e₂ he₂).contDiffAt (hV₂_open.mem_nhds hfwV₂)
    have hev : (fun y ↦ L.weight i (f.toFun (e₁.symm y))) =ᶠ[𝓝 w]
        (L.weight i ∘ e₂.symm) ∘ (e₂ ∘ f.toFun ∘ e₁.symm) := by
      filter_upwards [hW₁_open.mem_nhds hwW₁] with y hy
      change L.weight i (f.toFun (e₁.symm y)) =
        L.weight i (e₂.symm (e₂ (f.toFun (e₁.symm y))))
      rw [e₂.left_inv hy.1.2]
    exact ((hφ_cd.comp w hf_cd).congr_of_eventuallyEq hev).contDiffWithinAt
  metric_compat i j {_} hi hj := L.metric_compat i j hi hj

theorem curvatureForm_pullback_inChart {d₁ d₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    (f : HolomorphicMap d₁ d₂ M₁ M₂) (L : HermHolLineBundle d₂ M₂)
    {e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ)} (he₁ : e₁ ∈ atlas (Fin d₁ → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)} (he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂)
    {w : Fin d₁ → ℂ} (hw : w ∈ e₁.target) (hf2 : f.toFun (e₁.symm w) ∈ e₂.source) :
    (L.pullback f).curvatureForm.inChart e₁ he₁ w =
      (L.curvatureForm.inChart e₂ he₂ (e₂ (f.toFun (e₁.symm w)))).compContinuousLinearMap
        (fderiv ℝ (e₂ ∘ f.toFun ∘ e₁.symm) w) := by
  obtain ⟨i, hi⟩ := L.covers (f.toFun (e₁.symm w))
  have hi2 : e₂.symm (e₂ (f.toFun (e₁.symm w))) ∈ L.cover i := by rwa [e₂.left_inv hf2]
  rw [(L.pullback f).curvatureForm_inChart_of_mem he₁ i hw hi,
    L.curvatureForm_inChart_of_mem he₂ i (e₂.map_source hf2) hi2]
  let τ := e₂ ∘ f.toFun ∘ e₁.symm
  let W₁ : Set (Fin d₁ → ℂ) :=
    (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) ∩
      (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' (L.cover i : Set M₂)))
  have hW₁_open : IsOpen W₁ :=
    (e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)).inter
      (e₁.isOpen_inter_preimage_symm ((L.cover i).isOpen.preimage f.contMDiff.continuous))
  have hwW₁ : w ∈ W₁ := ⟨⟨hw, hf2⟩, ⟨hw, hi⟩⟩
  let V₂ : Set (Fin d₂ → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (L.cover i : Set M₂)
  have hV₂_open : IsOpen V₂ := e₂.isOpen_inter_preimage_symm (L.cover i).isOpen
  have hφ₂_cd : ContDiffOn ℝ ∞ (L.weight i ∘ e₂.symm) V₂ := L.weight_smooth i e₂ he₂
  have hev_conn : localChernConn ((L.pullback f).weight i ∘ e₁.symm) =ᶠ[𝓝 w]
      fun y ↦ (localChernConn (L.weight i ∘ e₂.symm) (τ y)).compContinuousLinearMap
        (fderiv ℝ τ y) := by
    filter_upwards [hW₁_open.mem_nhds hwW₁] with y hy
    have hy2 : τ y ∈ V₂ := ⟨e₂.map_source hy.1.2, by simpa [τ, e₂.left_inv hy.1.2] using hy.2.2⟩
    have hev_φ : ((L.pullback f).weight i ∘ e₁.symm) =ᶠ[𝓝 y] (L.weight i ∘ e₂.symm) ∘ τ := by
      filter_upwards [hW₁_open.mem_nhds hy] with q hq
      change L.weight i (f.toFun (e₁.symm q)) =
        L.weight i (e₂.symm (e₂ (f.toFun (e₁.symm q))))
      rw [e₂.left_inv hq.1.2]
    have hconn_eq : localChernConn ((L.pullback f).weight i ∘ e₁.symm) y =
        localChernConn ((L.weight i ∘ e₂.symm) ∘ τ) y := by
      ext v; rw [localChernConn_apply, localChernConn_apply, hev_φ.fderiv_eq]
    rw [hconn_eq]
    exact localChernConn_comp_holomorphic
      (((f.contDiffOn_inCharts he₁ he₂).contDiffAt
        ((e₁.isOpen_inter_preimage_symm
          (e₂.open_source.preimage f.contMDiff.continuous)).mem_nhds hy.1)).differentiableAt
        (by simp))
      ((hφ₂_cd.contDiffAt (hV₂_open.mem_nhds hy2)).differentiableAt (by simp))
  have hconn₂_diff : DifferentiableAt ℝ (localChernConn (L.weight i ∘ e₂.symm)) (τ w) :=
    ((contDiffOn_localChernConn hV₂_open hφ₂_cd).contDiffAt
      (hV₂_open.mem_nhds ⟨e₂.map_source hf2, hi2⟩)).differentiableAt (by simp)
  have hτ_cdR : ContDiffAt ℝ ∞ τ w :=
    (((f.contDiffOn_inCharts he₁ he₂).contDiffAt
      ((e₁.isOpen_inter_preimage_symm
        (e₂.open_source.preimage f.contMDiff.continuous)).mem_nhds ⟨hw, hf2⟩)).restrict_scalars
      ℝ).of_le (by simp)
  rw [hev_conn.extDeriv_eq, extDeriv_pullback hconn₂_diff hτ_cdR (by simp)]
  rfl

/-- **Canonical Hyperplane Line Bundle `𝒪_{ℙ^N}(1)`** equipped with the Fubini–Study Hermitian
metric (`φ_i(w) = log(1 + ‖w‖²)`, `g_{ij}(x) = X_j / X_i`). Its Chern curvature form equals
`fubiniStudyGlobalForm N` identically! -/
def projHyperplane (N : ℕ) :
    HermHolLineBundle N (ComplexPoints (projSpaceToSpecC.{u} N)) where
  numOpens := N + 1
  cover i := ⟨(projSpaceOpenChart.{u} N i).source, (projSpaceOpenChart.{u} N i).open_source⟩
  covers x :=
    ⟨(exists_chart_projComplexPoint x).choose, (exists_chart_projComplexPoint x).choose_spec⟩
  trans i j x := (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) (projSpaceOpenChart.{u} N i x)) j
  trans_hol i j e he := by
    rcases he with ⟨k, rfl⟩
    let c_k := projSpaceOpenChart.{u} N k
    let c_i := projSpaceOpenChart.{u} N i
    have htr_cd : ContDiffOn ℂ ∞ (c_k.symm.trans c_i) (c_k.symm.trans c_i).source :=
      (projSpaceOpenChart_transition_contDiffOn k i).of_le (by simp)
    have hsub : c_k.target ∩ c_k.symm ⁻¹' (c_i.source ∩ (projSpaceOpenChart.{u} N j).source) ⊆
        (c_k.symm.trans c_i).source := fun w hw ↦ ⟨hw.1, hw.2.1⟩
    exact ((contDiff_insertNth_coord i j).contDiffOn.of_le (by simp)).comp (htr_cd.mono hsub)
      (fun _ _ ↦ Set.mem_univ _)
  trans_ne_zero i j {x} hi hj := by
    have hmem : projSpaceOpenChart.{u} N i x ∈
        ((projSpaceOpenChart.{u} N i).symm.trans (projSpaceOpenChart.{u} N j)).source :=
      ⟨(projSpaceOpenChart.{u} N i).map_source hi, by
        simpa [(projSpaceOpenChart.{u} N i).left_inv hi] using hj⟩
    exact (projSpaceOpenChart_transition_eq i j hmem).1
  trans_self i {x} _ := by simp
  trans_cocycle i j k {x} hi hj hk := by
    let ci := projSpaceOpenChart.{u} N i
    let cj := projSpaceOpenChart.{u} N j
    let wi := ci x
    let wj := cj x
    have hi' : x ∈ ci.source := hi
    have hj' : x ∈ cj.source := hj
    have hij : wi ∈ (ci.symm.trans cj).source :=
      ⟨ci.map_source hi', by change ci.symm (ci x) ∈ cj.source; rwa [ci.left_inv hi']⟩
    obtain ⟨hvj, hwj_eq⟩ := projSpaceOpenChart_transition_eq i j hij
    have hwj_val : wj = fun r ↦
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) wi) (j.succAbove r) /
          (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) wi) j := by
      have h1 : (ci.symm.trans cj) wi = wj := by
        change cj (ci.symm (ci x)) = cj x; rw [ci.left_inv hi']
      rw [← h1]; exact hwj_eq
    by_cases hkj : k = j
    · subst hkj; simp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [Fin.insertNth_apply_succAbove]
      change (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) wi) j * wj r =
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) wi) (j.succAbove r)
      rw [hwj_val]
      exact mul_div_cancel₀ _ hvj
  weight i x :=
    Real.log (1 + ∑ r : Fin N, Complex.normSq (projSpaceOpenChart.{u} N i x r))
  weight_smooth i e he := by
    rcases he with ⟨k, rfl⟩
    let c_k := projSpaceOpenChart.{u} N k
    let c_i := projSpaceOpenChart.{u} N i
    have htr_cd : ContDiffOn ℝ ∞ (c_k.symm.trans c_i) (c_k.symm.trans c_i).source :=
      ((projSpaceOpenChart_transition_contDiffOn k i).restrict_scalars ℝ).of_le (by simp)
    have hlog_cd : ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦ Real.log (1 + ∑ r, Complex.normSq (w r))) := by
      refine ContDiff.log ?_ fun w ↦ by
        have hpos : 0 < 1 + ∑ r : Fin N, Complex.normSq (w r) :=
          lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
            (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _))
        exact hpos.ne'
      refine contDiff_const.add (ContDiff.sum fun r _ ↦ ?_)
      have h1 : ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦ w r) := contDiff_apply ℝ _ r
      have hEq : (fun w : Fin N → ℂ ↦ Complex.normSq (w r)) =
          fun w ↦ (w r).re * (w r).re + (w r).im * (w r).im :=
        funext fun w ↦ Complex.normSq_apply (w r)
      rw [hEq]
      exact ((Complex.reCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h1)).add
        ((Complex.imCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h1))
    exact hlog_cd.contDiffOn.comp htr_cd (fun _ _ ↦ Set.mem_univ _)
  metric_compat i j {x} hi hj := by
    let ci := projSpaceOpenChart.{u} N i
    let cj := projSpaceOpenChart.{u} N j
    let wi := ci x
    let wj := cj x
    let vi : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) wi
    let vj : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) j (1 : ℂ) wj
    have hi' : x ∈ ci.source := hi
    have hj' : x ∈ cj.source := hj
    have hij : wi ∈ (ci.symm.trans cj).source :=
      ⟨ci.map_source hi', by change ci.symm (ci x) ∈ cj.source; rwa [ci.left_inv hi']⟩
    obtain ⟨hvj, hwj_eq⟩ := projSpaceOpenChart_transition_eq i j hij
    have hwj_val : wj = fun r ↦ vi (j.succAbove r) / vi j := by
      have h1 : (ci.symm.trans cj) wi = wj := by
        change cj (ci.symm (ci x)) = cj x; rw [ci.left_inv hi']
      rw [← h1]; exact hwj_eq
    have hSi :
        1 + ∑ r : Fin N, Complex.normSq (wi r) = ∑ m : Fin (N + 1), Complex.normSq (vi m) := by
      rw [Fin.sum_univ_succAbove _ i]; simp [vi]
    have hSj :
        1 + ∑ r : Fin N, Complex.normSq (wj r) = ∑ m : Fin (N + 1), Complex.normSq (vj m) := by
      rw [Fin.sum_univ_succAbove _ j]; simp [vj]
    have hv_rel : ∀ m : Fin (N + 1), vi m = vi j * vj m := fun m ↦ by
      by_cases hmj : m = j
      · subst hmj; simp [vj]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hmj
        simp only [vj, Fin.insertNth_apply_succAbove, hwj_val]
        exact (mul_div_cancel₀ _ hvj).symm
    have hsum_rel : ∑ m : Fin (N + 1), Complex.normSq (vi m) =
        Complex.normSq (vi j) * ∑ m : Fin (N + 1), Complex.normSq (vj m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [hv_rel m, map_mul]
    have hSi_pos : 0 < 1 + ∑ r : Fin N, Complex.normSq (wi r) :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _))
    have hSj_pos : 0 < 1 + ∑ r : Fin N, Complex.normSq (wj r) :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _))
    rw [Real.exp_neg, Real.exp_neg, Real.exp_log hSi_pos, Real.exp_log hSj_pos]
    change (1 + ∑ r : Fin N, Complex.normSq (wi r))⁻¹ * Complex.normSq (vi j) =
      (1 + ∑ r : Fin N, Complex.normSq (wj r))⁻¹
    rw [hSi, hSj, hsum_rel]
    have hns_pos : Complex.normSq (vi j) ≠ 0 := (Complex.normSq_pos.mpr hvj).ne'
    have hSj_ne : ∑ m : Fin (N + 1), Complex.normSq (vj m) ≠ 0 := by rw [← hSj]; exact hSj_pos.ne'
    field_simp [hns_pos, hSj_ne]

/-- **Exact Curvature Identity for `𝒪_{ℙ^N}(1)`**: `Θ(𝒪_{ℙ^N}(1)) = ω_FS`! -/
theorem curvatureForm_projHyperplane (N : ℕ) :
    (projHyperplane.{u} N).curvatureForm =
      SmoothDifferentialForm.toCInf 2 (fubiniStudyGlobalForm.{u} N) := by
  apply CInfDifferentialForm.ext; intro e he w
  rcases he with ⟨i, rfl⟩
  have hw : w ∈ (projSpaceOpenChart.{u} N i).target := Set.mem_univ w
  have hi : (projSpaceOpenChart.{u} N i).symm w ∈ (projHyperplane.{u} N).cover i :=
    (projSpaceOpenChart.{u} N i).map_target hw
  rw [(projHyperplane.{u} N).curvatureForm_inChart_of_mem ⟨i, rfl⟩ i hw hi]
  have hfun : (projHyperplane.{u} N).weight i ∘ (projSpaceOpenChart.{u} N i).symm =
      fun y : Fin N → ℂ ↦ Real.log (1 + ∑ r : Fin N, Complex.normSq (y r)) := by
    funext y
    change Real.log (1 + ∑ r : Fin N, Complex.normSq
      ((projSpaceOpenChart.{u} N i) ((projSpaceOpenChart.{u} N i).symm y) r)) = _
    rw [(projSpaceOpenChart.{u} N i).right_inv (Set.mem_univ y)]
  have hconn_eq : localChernConn (fun y : Fin N → ℂ ↦
      Real.log (1 + ∑ r : Fin N, Complex.normSq (y r))) = fubiniStudyPotentialOneForm :=
    funext fun z ↦ localChernConn_fubiniStudyPotential z
  rw [hfun, hconn_eq]
  rfl

/-- **Hyperplane Line Bundle `𝒪_X(1) := e^* 𝒪_{ℙ^N}(1)`** for any projective embedding `e` of a
smooth projective variety `X / Spec ℂ`. -/
def hyperplane {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    HermHolLineBundle d (ComplexPoints toSpecC) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  (projHyperplane.{u} e.ambientDim).pullback (e.holomorphicImmersion (d := d)).toHolomorphicMap

/-- **Exact Curvature Identity for `𝒪_X(1)`**: `Θ(𝒪_X(1)) = ω_e` (induced Fubini–Study Kähler)! -/
theorem curvatureForm_hyperplane {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    (hyperplane (d := d) e).curvatureForm =
      SmoothDifferentialForm.toCInf 2 (e.holomorphicImmersion (d := d)).inducedKahlerForm := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  apply CInfDifferentialForm.ext; intro c hc w
  by_cases hw : w ∈ c.target
  · let f := (e.holomorphicImmersion (d := d)).toHolomorphicMap
    let e₂ := chartAt (Fin e.ambientDim → ℂ) (f.toFun (c.symm w))
    have he₂ := chart_mem_atlas (Fin e.ambientDim → ℂ) (f.toFun (c.symm w))
    have hf2 := mem_chart_source (Fin e.ambientDim → ℂ) (f.toFun (c.symm w))
    change (pullback f (projHyperplane.{u} e.ambientDim)).curvatureForm.inChart c hc w = _
    rw [curvatureForm_pullback_inChart f (projHyperplane.{u} e.ambientDim) hc he₂ hw hf2,
      curvatureForm_projHyperplane e.ambientDim]
    change ((fubiniStudyGlobalForm.{u} e.ambientDim).inChart e₂ he₂ _).compContinuousLinearMap _ = _
    dsimp [HolomorphicImmersion.inducedKahlerForm, SmoothDifferentialForm.toCInf]
    rw [pullbackForm_inChart_of_mem f (fubiniStudyGlobalForm.{u} e.ambientDim) hc he₂ hw hf2]
  · rw [(hyperplane (d := d) e).curvatureForm.zero_outside c hc w hw,
      (SmoothDifferentialForm.toCInf 2
        (e.holomorphicImmersion (d := d)).inducedKahlerForm).zero_outside c hc w hw]

/-- Helper: for any pointwise Kähler `(1, 1)`-form `ω₀`, `volForm ω₀ (stdRealBasis d)` is a
strictly positive real number (`im = 0`, `0 < re`). -/
lemma volForm_stdRealBasis_real_pos {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    (volForm ω₀ (stdRealBasis n)).im = 0 ∧ 0 < (volForm ω₀ (stdRealBasis n)).re := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hdet_pos : 0 < LinearMap.det TR.toLinearMap := by
    have hEq : TR.toLinearMap = T.toLinearMap.restrictScalars ℝ := rfl
    rw [hEq, det_restrictScalars_complex]
    refine Complex.normSq_pos.mpr ?_
    intro h0
    have hmul : LinearMap.det (T.symm.toLinearMap.comp T.toLinearMap) = 0 := by
      rw [LinearMap.det_comp, h0, mul_zero]
    have hid : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ T.symm_apply_apply v
    rw [hid, LinearMap.det_id] at hmul
    exact one_ne_zero hmul
  have hstd1 : volForm (stdKahlerAltForm n) (stdRealBasis n) = 1 := by
    dsimp [volForm]
    have harg : stdRealBasis n =
        fun r : Fin (2 * n) ↦
          stdRealBasis n ⟨2 * ((id : Fin n → Fin n) ⟨r.val / 2, by omega⟩).val + r.val % 2,
            by omega⟩ := by
      funext r; congr 1; ext; dsimp; omega
    conv_lhs => arg 2; rw [harg]
    rw [altTwoFormPower_stdKahler_basis id Function.injective_id]
    have hne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact inv_mul_cancel₀ hne
  have hpull : volForm (stdKahlerAltForm n) (stdRealBasis n) =
      ((LinearMap.det TR.toLinearMap : ℝ) : ℂ) * volForm ω₀ (stdRealBasis n) := by
    rw [← hT, volForm_compCLM]
    exact topAlt_compCLM_stdRealBasis (volForm ω₀) TR
  rw [hstd1] at hpull
  have hval : volForm ω₀ (stdRealBasis n) = (((LinearMap.det TR.toLinearMap)⁻¹ : ℝ) : ℂ) := by
    have hne : ((LinearMap.det TR.toLinearMap : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdet_pos.ne'
    apply mul_left_cancel₀ hne
    rw [← hpull, ← Complex.ofReal_mul, mul_inv_cancel₀ hdet_pos.ne', Complex.ofReal_one]
  rw [hval]
  exact ⟨Complex.ofReal_im _, inv_pos.mpr hdet_pos⟩

/-- **Anticanonical Hermitian Holomorphic Line Bundle `K_M⁻¹ = det(T^{1,0} M)`** on any compact
Kähler manifold `(M, g)`: transition `g_{ij}(x) = det_ℂ D(c_i ∘ c_j⁻¹)(c_j x)` and metric weight
`φ_i(x) = -log(vol_g(c_i x)(stdRealBasis d))`! -/
def anticanonical [CompactSpace M] (g : KahlerManifoldMetric d M) :
    HermHolLineBundle d M := by
  classical
  -- Extract a finite chart subcover `{c_0, ..., c_{r-1}}` of compact `M`:
  have hcov_fin : ∃ (S : Finset M), Set.univ ⊆ ⋃ p ∈ S, (chartAt (Fin d → ℂ) p).source :=
    isCompact_univ.elim_finite_subcover (fun p : M ↦ (chartAt (Fin d → ℂ) p).source)
      (fun p ↦ (chartAt (Fin d → ℂ) p).open_source)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source (Fin d → ℂ) x⟩)
  let S := hcov_fin.choose
  have hS_cov : Set.univ ⊆ ⋃ p ∈ S, (chartAt (Fin d → ℂ) p).source := hcov_fin.choose_spec
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let c : Fin S.card → OpenPartialHomeomorph M (Fin d → ℂ) := fun i ↦ chartAt (Fin d → ℂ) (eS i).val
  have hc_mem : ∀ i, c i ∈ atlas (Fin d → ℂ) M := fun i ↦ chart_mem_atlas _ _
  have htr_hol : ∀ (e₁ e₂ : OpenPartialHomeomorph M (Fin d → ℂ)),
      e₁ ∈ atlas (Fin d → ℂ) M → e₂ ∈ atlas (Fin d → ℂ) M →
      ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    intro e₁ e₂ he₁ he₂ z hz
    have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
      ⟨by simpa using hz, ⟨z, rfl⟩⟩
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id, Set.inter_univ] using hmem
  have hdet_cdC : ∀ (U : Set (Fin d → ℂ)) (F : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)),
      ContDiffOn ℂ ∞ F U → ContDiffOn ℂ ∞ (fun w ↦ LinearMap.det (F w).toLinearMap) U := by
    intro U F hF
    let b := Pi.basisFun ℂ (Fin d)
    have hEq : (fun w ↦ LinearMap.det (F w).toLinearMap) = fun w ↦
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin d, F w (Pi.single a (1 : ℂ)) (σ a) := by
      funext w
      rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [hEq]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun a _ ↦ ?_)
    exact ((ContinuousLinearMap.proj (R := ℂ) (σ a)).comp
      (ContinuousLinearMap.apply ℂ (Fin d → ℂ) (Pi.single a (1 : ℂ)))).contDiff.comp_contDiffOn hF
  exact
    { numOpens := S.card
      cover := fun i ↦ ⟨(c i).source, (c i).open_source⟩
      covers := fun x ↦ by
        obtain ⟨p, hpS, hxp⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ x))
        refine ⟨eS.symm ⟨p, hpS⟩, ?_⟩
        simpa [c] using hxp
      trans := fun i j x ↦
        if x ∈ (c i).source ∩ (c j).source then
          LinearMap.det (fderiv ℂ ((c j).symm.trans (c i)) (c j x)).toLinearMap
        else 1
      trans_hol := fun i j e he ↦ by
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((c i).source ∩ (c j).source)
        have hV_open : IsOpen V :=
          e.isOpen_inter_preimage_symm ((c i).open_source.inter (c j).open_source)
        have htr_ji : ContDiffOn ℂ ∞ ((c j).symm.trans (c i)) ((c j).symm.trans (c i)).source :=
          (htr_hol (c j) (c i) (hc_mem j) (hc_mem i)).of_le (by simp)
        have hfd_ji : ContDiffOn ℂ ∞ (fderiv ℂ ((c j).symm.trans (c i)))
            ((c j).symm.trans (c i)).source :=
          (htr_ji.fderivWithin ((c j).symm.trans (c i)).open_source.uniqueDiffOn (by simp)).congr
            fun y hy ↦ (fderivWithin_of_isOpen ((c j).symm.trans (c i)).open_source hy).symm
        have htr_ej : ContDiffOn ℂ ∞ (e.symm.trans (c j)) V :=
          ((htr_hol e (c j) he (hc_mem j)).of_le (by simp)).mono fun w hw ↦ ⟨hw.1, hw.2.2⟩
        have hmaps : Set.MapsTo (e.symm.trans (c j)) V ((c j).symm.trans (c i)).source :=
          fun w hw ↦ ⟨(c j).map_source hw.2.2, by
            change (c j).symm (c j (e.symm w)) ∈ (c i).source
            rw [(c j).left_inv hw.2.2]; exact hw.2.1⟩
        have hcd := hdet_cdC V (fun w ↦ fderiv ℂ ((c j).symm.trans (c i)) ((e.symm.trans (c j)) w))
          (hfd_ji.comp htr_ej hmaps)
        exact hcd.congr fun w hw ↦ by
          have hw2 : e.symm w ∈ (c i).source ∩ (c j).source := hw.2
          exact ite_eq_left_iff.mpr fun h ↦ absurd hw2 h
      trans_ne_zero := fun i j {x} hi hj ↦ by
        have hi' : x ∈ (c i).source := hi
        have hj' : x ∈ (c j).source := hj
        simp only [Set.mem_inter_iff, hi', hj', and_self, ↓reduceIte]
        have hmem : c j x ∈ ((c j).symm.trans (c i)).source :=
          ⟨(c j).map_source hj', by simpa [(c j).left_inv hj'] using hi'⟩
        have hpos := det_chartTransition_pos (hc_mem j) (hc_mem i) hmem
        have hdiffC : DifferentiableAt ℂ ((c j).symm.trans (c i)) (c j x) :=
          ((htr_hol (c j) (c i) (hc_mem j) (hc_mem i)).contDiffAt
            (((c j).symm.trans (c i)).open_source.mem_nhds hmem)).differentiableAt (by simp)
        have hEq : (fderiv ℝ ((c j).symm.trans (c i)) (c j x)).toLinearMap =
            (fderiv ℂ ((c j).symm.trans (c i)) (c j x)).toLinearMap.restrictScalars ℝ :=
          LinearMap.ext fun v ↦ congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L v)
            (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
        rw [hEq, det_restrictScalars_complex] at hpos
        exact Complex.normSq_pos.mp hpos
      trans_self := fun i {x} hi ↦ by
        have hi' : x ∈ (c i).source := hi
        simp only [Set.mem_inter_iff, hi', and_self, ↓reduceIte]
        have hev : ((c i).symm.trans (c i)) =ᶠ[𝓝 (c i x)] id := by
          filter_upwards [(c i).open_target.mem_nhds ((c i).map_source hi')] with y hy
          exact (c i).right_inv hy
        rw [hev.fderiv_eq, fderiv_id]
        exact LinearMap.det_id
      trans_cocycle := fun i j k {x} hi hj hk ↦ by
        have hi' : x ∈ (c i).source := hi
        have hj' : x ∈ (c j).source := hj
        have hk' : x ∈ (c k).source := hk
        simp only [Set.mem_inter_iff, hi', hj', hk', and_self, ↓reduceIte]
        have hkj : c k x ∈ ((c k).symm.trans (c j)).source :=
          ⟨(c k).map_source hk', by simpa [(c k).left_inv hk'] using hj'⟩
        have hji : c j x ∈ ((c j).symm.trans (c i)).source :=
          ⟨(c j).map_source hj', by simpa [(c j).left_inv hj'] using hi'⟩
        have hpt : ((c k).symm.trans (c j)) (c k x) = c j x := by
          change c j ((c k).symm (c k x)) = c j x; rw [(c k).left_inv hk']
        have hd1 : DifferentiableAt ℂ ((c k).symm.trans (c j)) (c k x) :=
          ((htr_hol (c k) (c j) (hc_mem k) (hc_mem j)).contDiffAt
            (((c k).symm.trans (c j)).open_source.mem_nhds hkj)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℂ ((c j).symm.trans (c i))
            (((c k).symm.trans (c j)) (c k x)) := by
          rw [hpt]
          exact ((htr_hol (c j) (c i) (hc_mem j) (hc_mem i)).contDiffAt
            (((c j).symm.trans (c i)).open_source.mem_nhds hji)).differentiableAt (by simp)
        have hev : ((c k).symm.trans (c i)) =ᶠ[𝓝 (c k x)]
            ((c j).symm.trans (c i)) ∘ ((c k).symm.trans (c j)) := by
          let W := ((c k).symm.trans (c j)).source ∩ ((c k).symm.trans (c i)).source
          have hW_open : IsOpen W :=
            ((c k).symm.trans (c j)).open_source.inter ((c k).symm.trans (c i)).open_source
          have hmemW : c k x ∈ W :=
            ⟨hkj, (c k).map_source hk', by simpa [(c k).left_inv hk'] using hi'⟩
          filter_upwards [hW_open.mem_nhds hmemW] with y hy
          have hyj : (c k).symm y ∈ (c j).source := hy.1.2
          change c i ((c k).symm y) = c i ((c j).symm (c j ((c k).symm y)))
          rw [(c j).left_inv hyj]
        have hfd : fderiv ℂ ((c k).symm.trans (c i)) (c k x) =
            (fderiv ℂ ((c j).symm.trans (c i)) (c j x)).comp
              (fderiv ℂ ((c k).symm.trans (c j)) (c k x)) := by
          rw [hev.fderiv_eq, fderiv_comp (c k x) hd2 hd1, hpt]
        rw [hfd]
        exact (LinearMap.det_comp _ _).symm
      weight := fun i x ↦
        if x ∈ (c i).source then
          -Real.log ((volForm (g.kahlerForm.inChart (c i) (hc_mem i) (c i x)) (stdRealBasis d)).re)
        else 0
      weight_smooth := fun i e he ↦ by
        let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (c i).source
        have htr_ei : ContDiffOn ℝ ∞ (e.symm.trans (c i)) V :=
          ((htr_hol e (c i) he (hc_mem i)).restrict_scalars ℝ).of_le (by simp)
        have hvol_cd : ContDiffOn ℝ ∞
            (fun y ↦ (volForm (g.kahlerForm.inChart (c i) (hc_mem i) y) (stdRealBasis d)).re)
            (c i).target := by
          have hform : ContDiffOn ℝ ω
              (fun y ↦ volForm (g.kahlerForm.inChart (c i) (hc_mem i) y)) (c i).target := by
            have hEq : ∀ y ∈ (c i).target, volForm (g.kahlerForm.inChart (c i) (hc_mem i) y) =
                (((d.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm d).inChart
                  (c i) (hc_mem i) y := fun y hy ↦ by
              dsimp [volForm]
              rw [globalTwoFormPower_inChart_of_mem g.kahlerForm d (c i) (hc_mem i) hy]
            exact ((((d.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm d).contDiffOn
              (c i) (hc_mem i)).congr hEq
          have hcd_all : ContDiffOn ℝ ω
              (fun y ↦ (volForm (g.kahlerForm.inChart (c i) (hc_mem i) y) (stdRealBasis d)).re)
              (c i).target :=
            (Complex.reCLM.comp (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
              (stdRealBasis d))).contDiff.comp_contDiffOn hform
          exact hcd_all.of_le (by simp)
        have hcomp : ContDiffOn ℝ ∞
            (fun w ↦ -Real.log ((volForm
              (g.kahlerForm.inChart (c i) (hc_mem i) ((e.symm.trans (c i)) w))
              (stdRealBasis d)).re)) V :=
          ((hvol_cd.comp htr_ei fun w hw ↦ (c i).map_source hw.2).log fun w hw ↦
            (volForm_stdRealBasis_real_pos _ (g.real (c i) (hc_mem i) _)
              (g.oneOne (c i) (hc_mem i) _) (g.pos (c i) (hc_mem i)
                ((c i).map_source hw.2))).2.ne').neg
        exact hcomp.congr fun w hw ↦ by
          have hw2 : e.symm w ∈ (c i).source := hw.2
          exact ite_eq_left_iff.mpr fun h ↦ absurd hw2 h
      metric_compat := fun i j {x} hi hj ↦ by
        have hi' : x ∈ (c i).source := hi
        have hj' : x ∈ (c j).source := hj
        simp only [Set.mem_inter_iff, hi', hj', and_self, ↓reduceIte, neg_neg]
        have hpos_i := volForm_stdRealBasis_real_pos _ (g.real (c i) (hc_mem i) (c i x))
          (g.oneOne (c i) (hc_mem i) (c i x)) (g.pos (c i) (hc_mem i) ((c i).map_source hi'))
        have hpos_j := volForm_stdRealBasis_real_pos _ (g.real (c j) (hc_mem j) (c j x))
          (g.oneOne (c j) (hc_mem j) (c j x)) (g.pos (c j) (hc_mem j) ((c j).map_source hj'))
        rw [Real.exp_log hpos_i.2, Real.exp_log hpos_j.2]
        have hmem : c j x ∈ ((c j).symm.trans (c i)).source :=
          ⟨(c j).map_source hj', by simpa [(c j).left_inv hj'] using hi'⟩
        have hpt : ((c j).symm.trans (c i)) (c j x) = c i x := by
          change c i ((c j).symm (c j x)) = c i x; rw [(c j).left_inv hj']
        have hpb := g.kahlerForm.pullback_compat (c j) (hc_mem j) (c i) (hc_mem i) (c j x) hmem
        rw [hpt] at hpb
        have hvol_pb : volForm (g.kahlerForm.inChart (c j) (hc_mem j) (c j x)) (stdRealBasis d) =
            ((LinearMap.det (fderiv ℝ ((c j).symm.trans (c i)) (c j x)).toLinearMap : ℝ) : ℂ) *
              volForm (g.kahlerForm.inChart (c i) (hc_mem i) (c i x)) (stdRealBasis d) := by
          rw [← hpb, volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply]
          exact topAlt_compCLM_stdRealBasis _ _
        have hdiffC : DifferentiableAt ℂ ((c j).symm.trans (c i)) (c j x) :=
          ((htr_hol (c j) (c i) (hc_mem j) (hc_mem i)).contDiffAt
            (((c j).symm.trans (c i)).open_source.mem_nhds hmem)).differentiableAt (by simp)
        have hdet_eq : LinearMap.det (fderiv ℝ ((c j).symm.trans (c i)) (c j x)).toLinearMap =
            Complex.normSq
              (LinearMap.det (fderiv ℂ ((c j).symm.trans (c i)) (c j x)).toLinearMap) := by
          have hEq : (fderiv ℝ ((c j).symm.trans (c i)) (c j x)).toLinearMap =
              (fderiv ℂ ((c j).symm.trans (c i)) (c j x)).toLinearMap.restrictScalars ℝ :=
            LinearMap.ext fun v ↦ congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L v)
              (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
          rw [hEq, det_restrictScalars_complex]
        have hre := congrArg Complex.re hvol_pb
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hdet_eq] at hre
        linarith }

end HermHolLineBundle

end HermHolLineBundleSection

-- === SECTION 5: 3-Step Čech–de Rham–Singular Zig-Zag, Denominator Clearing, and Line Bundle Construction ===

section CechDeRhamSingularZigZag

/-- Continuous `ℝ`-linear projection `A ↦ (1/2)(A - i A(i ·))` from `ℝ`-linear maps to `ℂ`-linear
maps on `ℂ^d → E`. -/
private def toComplexCLM {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ((Fin d → ℂ) →L[ℝ] E) →L[ℝ] ((Fin d → ℂ) →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦
        LinearMap.mkContinuous
          { toFun := fun ξ ↦ (1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ))
            map_add' := fun ξ η ↦ by
              rw [map_add, smul_add, map_add, smul_add]
              rw [show A ξ + A η - (Complex.I • A (Complex.I • ξ) +
                    Complex.I • A (Complex.I • η)) =
                  (A ξ - Complex.I • A (Complex.I • ξ)) +
                    (A η - Complex.I • A (Complex.I • η)) by abel,
                smul_add]
            map_smul' := fun c ξ ↦ by
              have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
              have hsplit : ∀ w : Fin d → ℂ, c • w = c.re • w + c.im • (Complex.I • w) := fun w ↦ by
                ext j; change c * w j = (c.re : ℂ) * w j + (c.im : ℂ) * (Complex.I * w j)
                conv_lhs => rw [hc]
                ring
              have hII : Complex.I • (Complex.I • ξ) = -ξ := by
                ext j; change Complex.I * (Complex.I * ξ j) = -(ξ j)
                rw [← mul_assoc, Complex.I_mul_I]; ring
              have hsplitE : ∀ y : E, c • y = c.re • y + c.im • (Complex.I • y) := fun y ↦ by
                conv_lhs => rw [hc]
                rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
              have hIIE : ∀ y : E, Complex.I • (Complex.I • y) = -y := fun y ↦ by
                rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
              have hI_act : (1 / 2 : ℂ) •
                    (A (Complex.I • ξ) - Complex.I • A (Complex.I • (Complex.I • ξ))) =
                  Complex.I • ((1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ))) := by
                rw [hII, map_neg, smul_neg, sub_neg_eq_add, smul_comm Complex.I,
                  smul_sub, hIIE, sub_neg_eq_add, add_comm]
              change (1 / 2 : ℂ) • (A (c • ξ) - Complex.I • A (Complex.I • (c • ξ))) =
                c • ((1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ)))
              rw [smul_comm Complex.I c, hsplit ξ, hsplit (Complex.I • ξ), map_add, map_add,
                A.map_smul, A.map_smul, A.map_smul, A.map_smul, smul_add,
                smul_comm Complex.I c.re, smul_comm Complex.I c.im]
              have hrearr :
                  c.re • A ξ + c.im • A (Complex.I • ξ) -
                    (c.re • (Complex.I • A (Complex.I • ξ)) +
                      c.im • (Complex.I • A (Complex.I • (Complex.I • ξ)))) =
                  c.re • (A ξ - Complex.I • A (Complex.I • ξ)) +
                    c.im • (A (Complex.I • ξ) - Complex.I • A (Complex.I • (Complex.I • ξ))) := by
                simp only [smul_sub]; abel
              rw [hrearr, smul_add, smul_comm (1 / 2 : ℂ) c.re, smul_comm (1 / 2 : ℂ) c.im,
                hI_act, ← hsplitE] }
          ‖A‖ fun ξ ↦ by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hI1 : ‖Complex.I • ξ‖ = ‖ξ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
            calc
              ‖(1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ))‖
                = (1 / 2 : ℝ) * ‖A ξ - Complex.I • A (Complex.I • ξ)‖ := by
                    rw [norm_smul]; norm_num
              _ ≤ (1 / 2 : ℝ) * (‖A ξ‖ + ‖Complex.I • A (Complex.I • ξ)‖) := by
                    gcongr; exact norm_sub_le _ _
              _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖ξ‖ + ‖A‖ * ‖ξ‖) := by
                    gcongr
                    · exact A.le_opNorm ξ
                    · rw [norm_smul, Complex.norm_I, one_mul, ← hI1]; exact A.le_opNorm _
              _ = ‖A‖ * ‖ξ‖ := by ring
      map_add' := fun A B ↦ by
        ext ξ
        change (1 / 2 : ℂ) • ((A ξ + B ξ) - Complex.I • (A (Complex.I • ξ) + B (Complex.I • ξ))) =
          (1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ)) +
          (1 / 2 : ℂ) • (B ξ - Complex.I • B (Complex.I • ξ))
        rw [← smul_add]; congr 1; rw [smul_add]; abel
      map_smul' := fun r A ↦ by
        ext ξ
        change (1 / 2 : ℂ) • (r • A ξ - Complex.I • (r • A (Complex.I • ξ))) =
          r • ((1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ)))
        rw [smul_comm Complex.I r, ← smul_sub, smul_comm (1 / 2 : ℂ) r] }
    1 fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ξ ↦ ?_
      change ‖(1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ))‖ ≤ ‖A‖ * ‖ξ‖
      have hI1 : ‖Complex.I • ξ‖ = ‖ξ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      calc
        ‖(1 / 2 : ℂ) • (A ξ - Complex.I • A (Complex.I • ξ))‖
          = (1 / 2 : ℝ) * ‖A ξ - Complex.I • A (Complex.I • ξ)‖ := by rw [norm_smul]; norm_num
        _ ≤ (1 / 2 : ℝ) * (‖A ξ‖ + ‖Complex.I • A (Complex.I • ξ)‖) := by
              gcongr; exact norm_sub_le _ _
        _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖ξ‖ + ‖A‖ * ‖ξ‖) := by
              gcongr
              · exact A.le_opNorm ξ
              · rw [norm_smul, Complex.norm_I, one_mul, ← hI1]; exact A.le_opNorm _
        _ = ‖A‖ * ‖ξ‖ := by ring

/-- Inductive Cauchy–Riemann smoothness bridge: on an open set `V ⊆ ℂ^d`, any `C^n_ℝ` map `F`
whose real Fréchet derivative commutes with `i` everywhere on `V` is `C^n_ℂ` on `V`! -/
private theorem contDiffOn_complex_of_real_I_linear {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {F : (Fin d → ℂ) → E},
      ContDiffOn ℝ (n : WithTop ℕ∞) F V →
      (∀ w ∈ V, ∀ ξ : Fin d → ℂ, fderiv ℝ F w (Complex.I • ξ) = Complex.I • fderiv ℝ F w ξ) →
      ContDiffOn ℂ (n : WithTop ℕ∞) F V := by
  induction n with
  | zero =>
    intro E _ _ _ F hF _
    simp only [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact hF
  | succ k ih =>
    intro E _ _ _ F hF hI
    have hfd_has : ∀ w ∈ V, HasFDerivAt F (toComplexCLM (fderiv ℝ F w)) w := by
      intro w hw
      have hdiffR : HasFDerivAt F (fderiv ℝ F w) w :=
        ((hF.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have heq_L : ∀ ξ : Fin d → ℂ, toComplexCLM (fderiv ℝ F w) ξ = fderiv ℝ F w ξ := fun ξ ↦ by
        change (1 / 2 : ℂ) • (fderiv ℝ F w ξ - Complex.I • fderiv ℝ F w (Complex.I • ξ)) = _
        rw [hI w hw ξ, ← mul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
          ← two_smul ℂ, smul_smul]
        norm_num
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hdiffR ⊢
      simpa only [heq_L] using hdiffR
    have hdiffC : DifferentiableOn ℂ F V :=
      fun w hw ↦ (hfd_has w hw).differentiableAt.differentiableWithinAt
    have hfd_eq : ∀ w ∈ V, fderivWithin ℂ F V w = toComplexCLM (fderiv ℝ F w) := fun w hw ↦ by
      rw [fderivWithin_of_isOpen hV hw, (hfd_has w hw).fderiv]
    have hfdR_cd : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ F) V := by
      have hF' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F V := by
        simpa [Nat.cast_add, Nat.cast_one] using hF
      exact (hF'.fderivWithin hV.uniqueDiffOn (m := (k : WithTop ℕ∞)) (by simp)).congr fun w hw ↦
        (fderivWithin_of_isOpen hV hw).symm
    have hfdC_cdR : ContDiffOn ℝ (k : WithTop ℕ∞) (fderivWithin ℂ F V) V :=
      ((toComplexCLM (d := d) (E := E)).contDiff.comp_contDiffOn hfdR_cd).congr hfd_eq
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hV.uniqueDiffOn]
    refine ⟨hdiffC, ?_, ?_⟩
    · simp
    · cases k with
      | zero =>
        simp only [Nat.cast_zero, contDiffOn_zero] at hfdC_cdR ⊢
        exact hfdC_cdR
      | succ k' =>
        have hfdC_I : ∀ w ∈ V, ∀ ξ : Fin d → ℂ,
            fderiv ℝ (fderivWithin ℂ F V) w (Complex.I • ξ) =
              Complex.I • fderiv ℝ (fderivWithin ℂ F V) w ξ := by
          intro w hw ξ
          have hF2 : ContDiffAt ℝ 2 F w :=
            (hF.contDiffAt (hV.mem_nhds hw)).of_le (by
              norm_cast
              omega)
          have hsymm : ∀ a b : Fin d → ℂ,
              fderiv ℝ (fderiv ℝ F) w a b = fderiv ℝ (fderiv ℝ F) w b a :=
            hF2.isSymmSndFDerivAt (by norm_num)
          have hfdR_diff : DifferentiableAt ℝ (fderiv ℝ F) w :=
            (hfdR_cd.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)
          have hev_fd : fderivWithin ℂ F V =ᶠ[𝓝 w] toComplexCLM ∘ fderiv ℝ F := by
            filter_upwards [hV.mem_nhds hw] with y hy
            exact hfd_eq y hy
          have hcomp_fd : fderiv ℝ (fderivWithin ℂ F V) w =
              toComplexCLM.comp (fderiv ℝ (fderiv ℝ F) w) := by
            rw [hev_fd.fderiv_eq, (toComplexCLM.hasFDerivAt.comp w hfdR_diff.hasFDerivAt).fderiv]
          have hH_I_right : ∀ a b : Fin d → ℂ,
              fderiv ℝ (fderiv ℝ F) w a (Complex.I • b) =
                Complex.I • fderiv ℝ (fderiv ℝ F) w a b := fun a b ↦ by
            have hev_b : (fun y ↦ fderiv ℝ F y (Complex.I • b)) =ᶠ[𝓝 w]
                fun y ↦ Complex.I • fderiv ℝ F y b := by
              filter_upwards [hV.mem_nhds hw] with y hy
              exact hI y hy b
            have h1 := (ContinuousLinearMap.apply ℝ E (Complex.I • b)).hasFDerivAt.comp w
              hfdR_diff.hasFDerivAt
            have h2 := (ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp w hfdR_diff.hasFDerivAt
            let smI : E →L[ℝ] E := (ContinuousLinearMap.id ℂ E).restrictScalars ℝ |>.comp
              ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)
            have h3 := smI.hasFDerivAt.comp w h2
            have heq := congrArg (fun L : (Fin d → ℂ) →L[ℝ] E ↦ L a)
              (h1.fderiv.symm.trans (hev_b.fderiv_eq.trans h3.fderiv))
            simpa [smI] using heq
          rw [hcomp_fd]
          ext η
          change toComplexCLM (fderiv ℝ (fderiv ℝ F) w (Complex.I • ξ)) η =
            Complex.I • toComplexCLM (fderiv ℝ (fderiv ℝ F) w ξ) η
          have hleft_I : ∀ b : Fin d → ℂ,
              fderiv ℝ (fderiv ℝ F) w (Complex.I • ξ) b =
                Complex.I • fderiv ℝ (fderiv ℝ F) w ξ b := fun b ↦ by
            rw [hsymm (Complex.I • ξ) b, hH_I_right b ξ, hsymm b ξ]
          change (1 / 2 : ℂ) • (fderiv ℝ (fderiv ℝ F) w (Complex.I • ξ) η -
              Complex.I • fderiv ℝ (fderiv ℝ F) w (Complex.I • ξ) (Complex.I • η)) =
            Complex.I • ((1 / 2 : ℂ) • (fderiv ℝ (fderiv ℝ F) w ξ η -
              Complex.I • fderiv ℝ (fderiv ℝ F) w ξ (Complex.I • η)))
          rw [hleft_I η, hleft_I (Complex.I • η), ← smul_sub Complex.I,
            smul_comm (1 / 2 : ℂ) Complex.I]
        exact ih (E := (Fin d → ℂ) →L[ℂ] E) hfdC_cdR hfdC_I

/-- `C^∞_ℝ` + `I`-linearity of `fderiv ℝ` on an open set `V ⊆ ℂ^d` implies `ContDiffOn ℂ ∞`! -/
theorem contDiffOn_complex_infty_of_real_I_linear {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    {F : (Fin d → ℂ) → ℂ} (hF : ContDiffOn ℝ ∞ F V)
    (hI : ∀ w ∈ V, ∀ ξ : Fin d → ℂ, fderiv ℝ F w (Complex.I • ξ) = Complex.I • fderiv ℝ F w ξ) :
    ContDiffOn ℂ ∞ F V := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_complex_of_real_I_linear hV n (hF.of_le (by simp)) hI

/-- Smooth contractibility of any nonempty `IsChartConvexOpen d M W` to `PUnit.{u + 1}`! -/
private def contractibleOfIsChartConvexOpen {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {W : Opens M} (hW : IsChartConvexOpen d M W) {z₀ : M} (hz₀ : z₀ ∈ W) :
    letI := isManifold_real_infty d M
    RealSmoothHomotopyEquiv (Fin d → ℂ) (Fin 0 → ℝ) W PUnit.{u + 1} := by
  letI := isManifold_real_infty d M
  let c := hW.choose
  have hc : IsSmoothChart d c := hW.choose_spec.1
  have hW_sub : (W : Set M) ⊆ c.source := hW.choose_spec.2.1
  have hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)) := hW.choose_spec.2.2
  let Ω_E : Opens (Fin d → ℂ) :=
    ⟨c.target ∩ c.symm ⁻¹' (W : Set M), c.isOpen_inter_preimage_symm W.isOpen⟩
  let Ω : Opens (ULift.{u} (Fin d → ℂ)) :=
    ⟨ULift.down ⁻¹' (Ω_E : Set (Fin d → ℂ)), Ω_E.isOpen.preimage continuous_uliftDown⟩
  have hmaps_fwd : ∀ x : W, ULift.up (c x.val) ∈ Ω := fun x ↦
    ⟨c.map_source (hW_sub x.prop), by
      change c.symm (c x.val) ∈ W
      rw [c.left_inv (hW_sub x.prop)]
      exact x.prop⟩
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
        refine ⟨e₁, chart_mem_atlas (Fin d → ℂ) x, e₂, chart_mem_atlas (Fin d → ℂ) y,
          mem_chart_source (Fin d → ℂ) x, mem_chart_source (Fin d → ℂ) y, ?_⟩
        have hmem : e₁ x ∈ (eM.symm.trans c).source :=
          ⟨eM.map_source (mem_chart_source (Fin d → ℂ) x.val), by
            change eM.symm (eM x.val) ∈ c.source
            rw [eM.left_inv (mem_chart_source (Fin d → ℂ) x.val)]
            exact hW_sub x.prop⟩
        have hev : (e₂ ∘ (fun z : W ↦ (⟨ULift.up (c z.val), hmaps_fwd z⟩ : Ω)) ∘ e₁.symm) =ᶠ[
            𝓝 (e₁ x)] (eM.symm.trans c) := by
          filter_upwards [e₁.open_target.mem_nhds
            (e₁.map_source (mem_chart_source (Fin d → ℂ) x))] with u hu
          have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu
          change c (e₁.symm u).val = c (eM.symm u)
          rw [hval]
        exact (((hc eM (chart_mem_atlas (Fin d → ℂ) x.val)).2).contDiffAt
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
        refine ⟨e₁, chart_mem_atlas (Fin d → ℂ) y, e₂, chart_mem_atlas (Fin d → ℂ) x,
          mem_chart_source (Fin d → ℂ) y, mem_chart_source (Fin d → ℂ) x, ?_⟩
        have hmem : y.val.down ∈ (c.symm.trans eM).source :=
          ⟨y.prop.1, by
            change c.symm y.val.down ∈ eM.source
            exact mem_chart_source (Fin d → ℂ) x.val⟩
        have hev : (e₂ ∘ (fun z : Ω ↦ (⟨c.symm z.val.down, z.prop.2⟩ : W)) ∘ e₁.symm) =ᶠ[
            𝓝 (e₁ y)] (c.symm.trans eM) := by
          filter_upwards [e₁.open_target.mem_nhds
            (e₁.map_source (mem_chart_source (Fin d → ℂ) y))] with u hu
          have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
          change eM (c.symm (e₁.symm u).val.down) = eM (c.symm u)
          rw [hsym]
        exact (((hc eM (chart_mem_atlas (Fin d → ℂ) x.val)).1).contDiffAt
          ((c.symm.trans eM).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
  have hstar : IsStarShaped ⟨ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))),
      Ω.isOpen.preimage continuous_uliftUp⟩ (c z₀) :=
    isStarShaped_of_convex (U := Ω_E) hconv ⟨c.map_source (hW_sub hz₀), by
      change c.symm (c z₀) ∈ W
      rw [c.left_inv (hW_sub hz₀)]
      exact hz₀⟩
  let eStar := uliftStarShapedHomotopyEquiv.{u} Ω (c z₀) hstar
  let dEq : RealSmoothHomotopyEquiv (Fin d → ℂ) (Fin d → ℂ) W Ω :=
    RealSmoothHomotopyEquiv.ofDiffeo fwd bwd
      (fun x ↦ Subtype.ext (c.left_inv (hW_sub x.prop)))
      (fun y ↦ Subtype.ext (ULift.ext (c.right_inv y.prop.1)))
  exact
    { toFun := eStar.toFun.comp dEq.toFun
      invFun := dEq.invFun.comp eStar.invFun
      left_inv := by
        letI := realProdChartedSpace ℝ (Fin d → ℂ) ℝ W
        letI := isManifold_real_prod ℝ (Fin d → ℂ) ℝ W
        letI := realProdChartedSpace ℝ (Fin d → ℂ) ℝ Ω
        letI := isManifold_real_prod ℝ (Fin d → ℂ) ℝ Ω
        let idProdFwd : RealSmoothMap (ℝ × (Fin d → ℂ)) (ℝ × (Fin d → ℂ)) (ℝ × W) (ℝ × Ω) :=
          RealSmoothMap.ofLocalChart (fun p ↦ (p.1, fwd.toFun p.2))
            (continuous_fst.prodMk (fwd.continuous.comp continuous_snd))
            fun p ↦ by
              let e₁ := chartAt (Fin d → ℂ) p.2
              let e₂ := chartAt (Fin d → ℂ) (fwd.toFun p.2)
              let eP₁ := (OpenPartialHomeomorph.refl ℝ).prod e₁
              let eP₂ := (OpenPartialHomeomorph.refl ℝ).prod e₂
              refine ⟨eP₁, prodChart_refl_mem_atlas (chart_mem_atlas (Fin d → ℂ) p.2),
                eP₂, prodChart_refl_mem_atlas (chart_mem_atlas (Fin d → ℂ) (fwd.toFun p.2)),
                ⟨Set.mem_univ p.1, mem_chart_source (Fin d → ℂ) p.2⟩,
                ⟨Set.mem_univ p.1, mem_chart_source (Fin d → ℂ) (fwd.toFun p.2)⟩, ?_⟩
              have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (fwd.toFun ⁻¹' e₂.source)) :=
                e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage fwd.continuous)
              have hmem : e₁ p.2 ∈ e₁.target ∩ e₁.symm ⁻¹' (fwd.toFun ⁻¹' e₂.source) :=
                ⟨e₁.map_source (mem_chart_source (Fin d → ℂ) p.2), by
                  change fwd.toFun (e₁.symm (e₁ p.2)) ∈ e₂.source
                  rw [e₁.left_inv (mem_chart_source (Fin d → ℂ) p.2)]
                  exact mem_chart_source (Fin d → ℂ) (fwd.toFun p.2)⟩
              let φ : (Fin d → ℂ) → (Fin d → ℂ) := e₂ ∘ fwd.toFun ∘ e₁.symm
              have hfwd_cd : ContDiffAt ℝ ∞ φ (e₁ p.2) :=
                (fwd.contDiffOn_inCharts (chart_mem_atlas (Fin d → ℂ) p.2)
                  (chart_mem_atlas (Fin d → ℂ) (fwd.toFun p.2))).contDiffAt (hopen.mem_nhds hmem)
              have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin d → ℂ) ↦ φ q.2) (p.1, e₁ p.2) :=
                ContDiffAt.comp (f := Prod.snd) (g := φ) (p.1, e₁ p.2) hfwd_cd contDiffAt_snd
              exact contDiffAt_fst.prodMk h2
        exact
          { homotopy := bwd.comp (eStar.left_inv.homotopy.comp idProdFwd)
            map_zero := fun x ↦ by
              change bwd.toFun (eStar.left_inv.homotopy.toFun (0, fwd.toFun x)) =
                bwd.toFun (eStar.invFun.toFun PUnit.unit)
              rw [eStar.left_inv.map_zero (fwd.toFun x)]
              rfl
            map_one := fun x ↦ by
              change bwd.toFun (eStar.left_inv.homotopy.toFun (1, fwd.toFun x)) = x
              rw [eStar.left_inv.map_one (fwd.toFun x)]
              exact Subtype.ext (c.left_inv (hW_sub x.prop)) }
      right_inv :=
        { homotopy :=
            letI := realProdChartedSpace ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
            letI := isManifold_real_prod ℝ (Fin 0 → ℝ) ℝ PUnit.{u + 1}
            RealSmoothMap.const PUnit.unit
          map_zero := fun _ ↦ rfl
          map_one := fun _ ↦ rfl } }

/-- Vanishing of positive-degree `C^∞` de Rham, smooth singular, and rational singular cohomology
on EVERY nonempty chart-convex open set `W : Opens M`! -/
private theorem chartConvex_cohomology_vanishing {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {W : Opens M} (hW : IsChartConvexOpen d M W) {z₀ : M} (hz₀ : z₀ ∈ W) (k : ℕ) :
    letI := isManifold_real_infty d M
    Subsingleton (RealCInfDeRhamCohomology (Fin d → ℂ) W (k + 1)) ∧
    Subsingleton (RealSmoothSingularCohomology (Fin d → ℂ) W (k + 1)) ∧
    Subsingleton (SingularCohomologyGroup (TopCat.of W) (k + 1)) := by
  let _ := isManifold_real_infty d M
  let e := contractibleOfIsChartConvexOpen hW hz₀
  have h1 := realCInfDeRhamCohomology_punit_succ.{u} k
  have h2 := realSmoothSingularCohomology_punit_succ.{u} k
  have h3 := rationalSingularCohomology_punit_succ.{u} k
  refine ⟨(e.deRhamEquiv (k + 1)).symm.injective.subsingleton,
    (e.smoothSingularEquiv (k + 1)).symm.injective.subsingleton, ?_⟩
  have h4 : Subsingleton (RationalSingularCohomology (TopCat.of W) (k + 1)) :=
    (e.rationalSingularEquiv (k + 1)).symm.injective.subsingleton
  exact (singularCohomologyEquivRational (TopCat.of W) (k + 1)).injective.subsingleton

/-- Constant continuous `0`-simplex at a point `x : T`. -/
private def ptContSimplex0 (T : Type u) [TopologicalSpace T] (x : T) :
    (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋0⦌)).symm (ContinuousMap.const _ x)

/-- Point evaluated by a continuous `0`-simplex. -/
private def ptOfSimplex0 {T : Type u} [TopologicalSpace T]
    (σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌) : T :=
  (TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋0⦌) σ)
    (simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩)

private lemma ptOfSimplex0_ptContSimplex0 {T : Type u} [TopologicalSpace T] (x : T) :
    ptOfSimplex0 (ptContSimplex0 T x) = x := by
  simp [ptOfSimplex0, ptContSimplex0]

private lemma simplex0_eq_ptContSimplex0 {T : Type u} [TopologicalSpace T]
    (σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌) :
    σ = ptContSimplex0 T (ptOfSimplex0 σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋0⦌)).injective
  ext t
  simp only [ptContSimplex0, Equiv.apply_symm_apply, ContinuousMap.const_apply, ptOfSimplex0]
  congr 1
  ext i
  fin_cases i
  have ht : t.weights 0 = 1 := by simp
  have h1 : (simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩).weights 0 = 1 := by
    simp [simplexEmbedToStd]
  exact ht.trans h1.symm

/-- Constant smooth `0`-simplex at a point `x : M`. -/
private def ptSmoothSimplex0 (d : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M] (x : M) :
    letI := isManifold_real_infty d M
    (RealSmoothSingularSet (Fin d → ℂ) M) _⦋0⦌ :=
  letI := isManifold_real_infty d M
  ⟨ptContSimplex0 M x, Set.univ, fun _ ↦ x, isOpen_univ, Set.subset_univ _, continuousOn_const,
    fun _ _ ↦ by simp [ptContSimplex0], fun _ _ ↦ contDiffOn_const⟩

private lemma smoothSimplex0_eq_ptSmoothSimplex0 {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (σ : letI := isManifold_real_infty d M; (RealSmoothSingularSet (Fin d → ℂ) M) _⦋0⦌) :
    σ = ptSmoothSimplex0 d M (ptOfSimplex0 σ.val) :=
  Subtype.ext (simplex0_eq_ptContSimplex0 σ.val)

/-- Smooth straight-line `1`-simplex connecting any two points `x, y ∈ W` in a chart-convex open
set `W`, with `δ 0 σ = pt y` and `δ 1 σ = pt x`! -/
private lemma exists_smoothSegment1_chartConvex {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {W : Opens M} (hW : IsChartConvexOpen d M W) (x y : W) :
    letI := isManifold_real_infty d M
    ∃ σ : (RealSmoothSingularSet (Fin d → ℂ) W) _⦋1⦌,
      (RealSmoothSingularSet (Fin d → ℂ) W).δ 0 σ = ptSmoothSimplex0 d W y ∧
      (RealSmoothSingularSet (Fin d → ℂ) W).δ 1 σ = ptSmoothSimplex0 d W x := by
  classical
  let _ := isManifold_real_infty d M
  let c := hW.choose
  have hc : IsSmoothChart d c := hW.choose_spec.1
  have hW_sub : (W : Set M) ⊆ c.source := hW.choose_spec.2.1
  have hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)) := hW.choose_spec.2.2
  let Ω : Set (Fin d → ℂ) := c.target ∩ c.symm ⁻¹' (W : Set M)
  have hΩ_open : IsOpen Ω := c.isOpen_inter_preimage_symm W.isOpen
  have hux : c x.val ∈ Ω := ⟨c.map_source (hW_sub x.prop), by
    change c.symm (c x.val) ∈ W; rw [c.left_inv (hW_sub x.prop)]; exact x.prop⟩
  have huy : c y.val ∈ Ω := ⟨c.map_source (hW_sub y.prop), by
    change c.symm (c y.val) ∈ W; rw [c.left_inv (hW_sub y.prop)]; exact y.prop⟩
  let γ : (Fin 1 → ℝ) → (Fin d → ℂ) := fun v ↦ (1 - v 0) • c x.val + (v 0) • c y.val
  have hγ_cd : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)).smul contDiff_const).add
      ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).smul contDiff_const)
  let U : Set (Fin 1 → ℝ) := γ ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage hγ_cd.continuous
  have hU_sub : stdEuclideanSimplex 1 ⊆ U := fun v hv ↦ by
    have h0 : 0 ≤ v 0 := hv.1 0
    have h1 : v 0 ≤ 1 := by simpa [Fin.sum_univ_one] using hv.2
    exact hconv hux huy (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 (v 0))
  let g : (Fin 1 → ℝ) → W := fun v ↦ if hv : v ∈ U then ⟨c.symm (γ v), hv.2⟩ else x
  have hg_cont : ContinuousOn g U := by
    have hraw : ContinuousOn (fun v ↦ c.symm (γ v)) U :=
      c.continuousOn_invFun.comp hγ_cd.continuous.continuousOn fun v hv ↦ hv.1
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun v : U ↦ (⟨c.symm (γ v.val), v.prop.2⟩ : W)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hraw) _
    exact hsub.congr fun v ↦ by simp [g, v.prop]
  let fCont : C(Convexity.StdSimplex ℝ (Fin (1 + 1)), W) :=
    ⟨fun t ↦ g (stdToEuclideanSimplex 1 t),
      hg_cont.comp_continuous (continuous_stdToEuclideanSimplex 1)
        fun t ↦ hU_sub (stdToEuclideanSimplex_mem 1 t)⟩
  let σ0 : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋1⦌)).symm fCont
  have hσ_sm : IsRealSmoothSimplex (Fin d → ℂ) W 1 σ0 := by
    refine ⟨U, g, hU_open, hU_sub, hg_cont, fun v hv ↦ ?_, fun e he v hv ↦ ?_⟩
    · simp [σ0, fCont, stdToEuclideanSimplex_simplexEmbedToStd]
    · let eM := chartAt (Fin d → ℂ) (g v).val
      have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
      have hgve : g v ∈ e.source := hv.2
      have hopen1 : IsOpen (U ∩ g ⁻¹' e.source) :=
        hg_cont.isOpen_inter_preimage hU_open e.open_source
      have hopen2 : IsOpen (U ∩ g ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
        hg_cont.isOpen_inter_preimage hU_open (eM.open_source.preimage continuous_subtypeVal)
      let eW := chartAt (Fin d → ℂ) (g v)
      have hev1 : (e ∘ g) =ᶠ[𝓝 v] (eW.symm.trans e) ∘ (eW ∘ g) := by
        filter_upwards [hopen1.mem_nhds hv,
          (hg_cont.isOpen_inter_preimage hU_open eW.open_source).mem_nhds
            ⟨hv.1, mem_chart_source (Fin d → ℂ) (g v)⟩] with q hq1 hqW
        change e (g q) = e (eW.symm (eW (g q)))
        rw [eW.left_inv hqW.2]
      have hev2 : (eW ∘ g) =ᶠ[𝓝 v] (c.symm.trans eM) ∘ γ := by
        filter_upwards [hopen2.mem_nhds ⟨hv.1, mem_chart_source (Fin d → ℂ) (g v).val⟩] with q hq
        change eM (g q).val = eM (c.symm (γ q))
        simp [g, hq.1]
      have hcd_tr1 : ContDiffAt ℝ ∞ (c.symm.trans eM) (γ v) := by
        have hmem_tr : γ v ∈ (c.symm.trans eM).source := by
          refine ⟨hv.1.1, ?_⟩
          have hgvv : (g v).val = c.symm (γ v) := by simp [g, hv.1]
          change c.symm (γ v) ∈ eM.source
          rw [← hgvv]; exact mem_chart_source (Fin d → ℂ) (g v).val
        exact (hc eM heM).1.contDiffAt ((c.symm.trans eM).open_source.mem_nhds hmem_tr)
      have hcd_eW : ContDiffAt ℝ ∞ (eW ∘ g) v :=
        (hcd_tr1.comp v hγ_cd.contDiffAt).congr_of_eventuallyEq hev2
      have hcd_tr2 : ContDiffAt ℝ ∞ (eW.symm.trans e) (eW (g v)) := by
        have hmem_tr : eW (g v) ∈ (eW.symm.trans e).source :=
          ⟨eW.map_source (mem_chart_source _ _), by
            simpa [eW.left_inv (mem_chart_source _ _)] using hgve⟩
        exact (realChartTransition_contDiffOn (chart_mem_atlas _ _) he).contDiffAt
          ((eW.symm.trans e).open_source.mem_nhds hmem_tr)
      exact ((hcd_tr2.comp v hcd_eW).congr_of_eventuallyEq hev1).contDiffWithinAt
  refine ⟨⟨σ0, hσ_sm⟩, ?_, ?_⟩
  · refine (smoothSimplex0_eq_ptSmoothSimplex0 _).trans ?_
    congr 1
    have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
    have hface : faceEmbed 0 (0 : Fin 2) (0 : Fin 0 → ℝ) = ![1] := by
      ext i; fin_cases i
      dsimp [faceEmbed, simplexAffineMap]
      rw [Finset.sum_filter, Fin.sum_univ_one]
      simp [SimplexCategory.δ, Fin.succAbove, simplexEmbed_zero]
    have hpt : ptOfSimplex0 ((RealSmoothSingularSet (Fin d → ℂ) W).δ 0 ⟨σ0, hσ_sm⟩).val =
        g ![1] := by
      change (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋1⦌) σ0)
          (Convexity.StdSimplex.map (SimplexCategory.δ 0).toOrderHom
            (simplexEmbedToStd 0 ⟨0, h0⟩)) = _
      rw [← simplexEmbed_simplexAffineMap (SimplexCategory.δ 0) 0 h0]
      change g (stdToEuclideanSimplex 1 (simplexEmbedToStd 1 ⟨simplexAffineMap _ 0, _⟩)) = _
      rw [stdToEuclideanSimplex_simplexEmbedToStd]
      exact congrArg g hface
    rw [hpt]
    have h1U : (![1] : Fin 1 → ℝ) ∈ U := hU_sub ⟨fun j ↦ by fin_cases j; norm_num, by simp⟩
    apply Subtype.ext
    simp only [g, h1U, ↓reduceDIte, γ, Matrix.cons_val_zero, sub_self, zero_smul,
      one_smul, zero_add]
    exact c.left_inv (hW_sub y.prop)
  · refine (smoothSimplex0_eq_ptSmoothSimplex0 _).trans ?_
    congr 1
    have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
    have hface : faceEmbed 0 (1 : Fin 2) (0 : Fin 0 → ℝ) = ![0] := by
      ext i; fin_cases i
      dsimp [faceEmbed, simplexAffineMap]
      rw [Finset.sum_filter, Fin.sum_univ_one]
      simp [SimplexCategory.δ, Fin.succAbove]
    have hpt : ptOfSimplex0 ((RealSmoothSingularSet (Fin d → ℂ) W).δ 1 ⟨σ0, hσ_sm⟩).val =
        g ![0] := by
      change (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋1⦌) σ0)
          (Convexity.StdSimplex.map (SimplexCategory.δ 1).toOrderHom
            (simplexEmbedToStd 0 ⟨0, h0⟩)) = _
      rw [← simplexEmbed_simplexAffineMap (SimplexCategory.δ 1) 0 h0]
      change g (stdToEuclideanSimplex 1 (simplexEmbedToStd 1 ⟨simplexAffineMap _ 0, _⟩)) = _
      rw [stdToEuclideanSimplex_simplexEmbedToStd]
      exact congrArg g hface
    rw [hpt]
    have h0U : (![0] : Fin 1 → ℝ) ∈ U := hU_sub ⟨fun j ↦ by fin_cases j; norm_num, by simp⟩
    apply Subtype.ext
    simp only [g, h0U, ↓reduceDIte, γ, Matrix.cons_val_zero, sub_zero, one_smul,
      zero_smul, add_zero]
    exact c.left_inv (hW_sub x.prop)

/-- Any smooth singular `0`-cocycle on a chart-convex open set `W` is constant! -/
private lemma realSmoothCochain0_const_of_coboundary_zero {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {W : Opens M} (hW : IsChartConvexOpen d M W)
    {φ : letI := isManifold_real_infty d M; RealSmoothSingularCochain (Fin d → ℂ) W 0}
    (hφ : letI := isManifold_real_infty d M; realSmoothSingularCoboundary (Fin d → ℂ) W 0 φ = 0)
    (x y : W) :
    letI := isManifold_real_infty d M
    φ (ptSmoothSimplex0 d W y) = φ (ptSmoothSimplex0 d W x) := by
  let _ := isManifold_real_infty d M
  obtain ⟨σ, h0, h1⟩ := exists_smoothSegment1_chartConvex hW x y
  have hval := congrFun hφ σ
  change ∑ i : Fin 2, ((-1 : ℂ) ^ i.val) * φ ((RealSmoothSingularSet (Fin d → ℂ) W).δ i σ) = 0
    at hval
  rw [Fin.sum_univ_two, h0, h1] at hval
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul] at hval
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hval)

/-- Any rational singular `0`-cocycle on a chart-convex open set `W` is constant! -/
private lemma singularCochain0_const_of_coboundary_zero {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {W : Opens M} (hW : IsChartConvexOpen d M W)
    {φ : SingularCochain (TopCat.of W) 0}
    (hφ : singularCoboundary (TopCat.of W) 0 φ = 0) (x y : W) :
    φ (ptContSimplex0 W y) = φ (ptContSimplex0 W x) := by
  let _ := isManifold_real_infty d M
  obtain ⟨σ, h0, h1⟩ := exists_smoothSegment1_chartConvex hW x y
  have hval := congrFun hφ σ.val
  change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * φ ((TopCat.toSSet.obj (TopCat.of W)).δ i σ.val) = 0
    at hval
  have hd0 : (TopCat.toSSet.obj (TopCat.of W)).δ 0 σ.val = ptContSimplex0 W y :=
    congrArg Subtype.val h0
  have hd1 : (TopCat.toSSet.obj (TopCat.of W)).δ 1 σ.val = ptContSimplex0 W x :=
    congrArg Subtype.val h1
  rw [Fin.sum_univ_two, hd0, hd1] at hval
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul] at hval
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hval)

/-- Evaluation of `realCInfSimplexIntegral` of a smooth `0`-form at a constant `0`-simplex. -/
private lemma realCInfSimplexIntegral_zero_pt {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (f : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M 0) (x : M) :
    letI := isManifold_real_infty d M
    realCInfSimplexIntegral (Fin d → ℂ) M 0 (ptSmoothSimplex0 d M x) f =
      f.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x) (chartAt (Fin d → ℂ) x x) ![] := by
  let _ := isManifold_real_infty d M
  rw [realCInfSimplexIntegral_eq_of_ext (g := fun _ : Fin 0 → ℝ ↦ x) (ptSmoothSimplex0 d M x)
    isOpen_univ (Set.subset_univ _) continuousOn_const
    (fun _ _ ↦ by simp [ptSmoothSimplex0, ptContSimplex0]) (fun _ _ ↦ contDiffOn_const)]
  dsimp only [euclideanSimplexIntegral]
  rw [realPullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
    (fun _ _ ↦ contDiffOn_const) f (chart_mem_atlas (Fin d → ℂ) x) (Set.mem_univ _)
    (mem_chart_source (Fin d → ℂ) x)]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; exact Subsingleton.elim _ _

/-- Any smooth form whose chart representations are pointwise real (`conjAltForm = id`) integrates
to a real number on every smooth simplex! -/
private lemma realCInfSimplexIntegral_im_eq_zero_of_real {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (σ : letI := isManifold_real_infty d M; (RealSmoothSingularSet (Fin d → ℂ) M) _⦋k⦌)
    (η : letI := isManifold_real_infty d M; RealCInfForm (Fin d → ℂ) M k)
    (hreal : letI := isManifold_real_infty d M
      ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
        (w : Fin d → ℂ), conjAltForm (η.inChart e he w) = η.inChart e he w) :
    letI := isManifold_real_infty d M
    (realCInfSimplexIntegral (Fin d → ℂ) M k σ η).im = 0 := by
  let _ := isManifold_real_infty d M
  let U := Classical.choose (Subtype.property σ)
  have hU_spec := Classical.choose_spec (Subtype.property σ)
  let g := Classical.choose hU_spec
  have hg_spec := Classical.choose_spec hU_spec
  have hpull_real : ∀ x v,
      realPullbackAlongSmoothMap (Fin d → ℂ) M k k U g η x v =
        star (realPullbackAlongSmoothMap (Fin d → ℂ) M k k U g η x v) := by
    intro x v
    classical
    dsimp only [realPullbackAlongSmoothMap]
    split_ifs with hx
    · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have h := DFunLike.congr_fun (hreal (chartAt (Fin d → ℂ) (g x))
        (chart_mem_atlas (Fin d → ℂ) (g x)) (chartAt (Fin d → ℂ) (g x) (g x)))
        (⇑(fderiv ℝ (↑(chartAt (Fin d → ℂ) (g x)) ∘ g) x) ∘ v)
      rw [conjAltForm_apply] at h
      exact h.symm
    · simp
  have hstar : realCInfSimplexIntegral (Fin d → ℂ) M k σ η =
      star (realCInfSimplexIntegral (Fin d → ℂ) M k σ η) := by
    cases k with
    | zero => exact hpull_real 0 Fin.elim0
    | succ m =>
      change euclideanSimplexIntegral (m + 1) _ = star (euclideanSimplexIntegral (m + 1) _)
      dsimp only [euclideanSimplexIntegral]
      have hfun :
          (fun x ↦ realPullbackAlongSmoothMap (Fin d → ℂ) M (m + 1) (m + 1) U g η x
              (fun j ↦ Pi.single j (1 : ℝ))) =
          fun x ↦ Complex.conjCLE.toContinuousLinearMap
            (realPullbackAlongSmoothMap (Fin d → ℂ) M (m + 1) (m + 1) U g η x
              (fun j ↦ Pi.single j (1 : ℝ))) :=
        funext fun x ↦ hpull_real x (fun j ↦ Pi.single j (1 : ℝ))
      have hint : IntegrableOn
          (fun x ↦ realPullbackAlongSmoothMap (Fin d → ℂ) M (m + 1) (m + 1) U g η x
            (fun j ↦ Pi.single j (1 : ℝ)))
          (stdEuclideanSimplex (m + 1)) volume :=
        (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
          (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (contDiffOn_realPullbackAlongSmoothMap hg_spec.1 hg_spec.2.2.1 hg_spec.2.2.2.2
            η)).continuousOn.mono hg_spec.2.1).integrableOn_compact
          (isCompact_stdEuclideanSimplex (m + 1))
      conv_lhs => rw [hfun]
      rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
      rfl
  have him := congrArg Complex.im hstar
  simp at him
  linarith

/-- Helper: membership in a finite supremum of `Opens`. -/
private lemma mem_finset_sup_opens_26b {M ι : Type*} [TopologicalSpace M]
    (s : Finset ι) (U : ι → Opens M) (z : M) :
    z ∈ (s.sup U : Opens M) ↔ ∃ i ∈ s, z ∈ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    simp only [Opens.mem_sup, Finset.mem_insert, ih, exists_eq_or_imp]

/-- Helper: target characterization of the restricted open-submanifold chart `chartAt _ x`. -/
private lemma opensChart_target_iff {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {U : Opens M} (x : U) (y : Fin d → ℂ) :
    y ∈ (chartAt (Fin d → ℂ) x).target ↔
      y ∈ (chartAt (Fin d → ℂ) x.val).target ∧ (chartAt (Fin d → ℂ) x.val).symm y ∈ U := by
  change y ∈ ((chartAt (Fin d → ℂ) x.val).subtypeRestr ⟨x⟩).target ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

/-- Helper: `.symm` of the restricted open-submanifold chart `chartAt _ x` agrees with the ambient
chart's `.symm`. -/
private lemma opensChart_symm_val {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {U : Opens M} (x : U) {y : Fin d → ℂ}
    (hy : y ∈ (chartAt (Fin d → ℂ) x).target) :
    ((chartAt (Fin d → ℂ) x).symm y).val = (chartAt (Fin d → ℂ) x.val).symm y :=
  (chartAt (Fin d → ℂ) x.val).subtypeRestr_symm_apply ⟨x⟩ hy

/-- Helper: every point of `C.cover i` lies in `(C.chart i).source` and maps into
`Metric.ball (C.center i) (C.radius i)`. -/
private lemma polydiscCover_mem_source_and_ball {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    (C : PolydiscChartConvexGoodCover d M) (i : Fin C.numOpens) {x : M} (hx : x ∈ C.cover i) :
    x ∈ (C.chart i).source ∧ C.chart i x ∈ Metric.ball (C.center i) (C.radius i) := by
  obtain ⟨u, hu, rfl⟩ := C.cover_sub_ball i hx
  have hu_t : u ∈ (C.chart i).target :=
    C.double_ball_sub i (Metric.ball_subset_ball (by linarith [C.radius_pos i]) hu)
  exact ⟨(C.chart i).map_target hu_t, by rwa [(C.chart i).right_inv hu_t]⟩

set_option maxHeartbeats 1200000 in
-- Multi-step Čech–de Rham–Singular cochain zig-zag across good cover overlaps and chart maps.
/-- **UNCONDITIONAL RATIONAL HODGE `(1, 1)` LINE-BUNDLE REALIZATION THEOREM**
(`exists_hermHolLineBundle_of_hodgeClass_one`):
For **EVERY** smooth complex projective variety `X / Spec ℂ` of dimension `d` and **EVERY**
canonical rational `(1, 1)` Hodge class `α ∈ Hdg¹(X)`, there exist a strictly positive integer
`m : ℕ` (`0 < m`) and a Hermitian holomorphic line bundle `L : HermHolLineBundle d X(ℂ)` whose
Chern curvature 2-form represents `π · (1 ⊗ (m • α))` in `H²_{sm}(X(ℂ), ℂ)`!

Proof: 3-step cochain-level Čech–de Rham–Singular zig-zag on a polydisc-enclosed chart-convex good
cover (`exists_polydiscChartConvexGoodCover`), using `exists_ddbar_potential_polydisc` and
finite denominator clearing `m = ∏_{i,j,k} (q_{ijk}).den` — ZERO Čech spectral sequence! -/
theorem exists_hermHolLineBundle_of_hodgeClass_one
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC]
    {α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) 2}
    (hα : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := d)
      (toSpecC := toSpecC) 1).hodgeClasses) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∃ (m : ℕ) (_ : 0 < m) (L : HermHolLineBundle d (ComplexPoints toSpecC)),
      cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) 2
          (cinfDeRhamClass L.curvatureForm L.curvatureForm_closed) =
        (Real.pi : ℂ) • singularToSmoothSingular d (ComplexPoints toSpecC) 2
          (complexificationMap _ ((m : ℚ) • α)) := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let M := ComplexPoints toSpecC
  by_cases hne : Nonempty M
  · -- Step 0: Extract a real, closed, `(1, 1)` form `η₀` representing `1 ⊗ α`, set `Θ₀ = π · η₀`,
    -- and get a rational 2-cocycle `φ` and real 1-cochain `τ₁` with `∫ Θ₀ = π φ + δ τ₁`:
    let g := smoothProjective_kahlerMetric (d := d) (toSpecC := toSpecC)
    have hDR2 :=
      smoothProjective_cinfDeRhamToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2
    have hSing2 :=
      smoothProjective_singularToSmoothSingular_bijective (d := d) (toSpecC := toSpecC) 2
    have hsurj2 := cinfHarmonicToCInfDeRham_surjective g 2
    have hα_mem : complexificationMap _ α ∈
        canonicalHodgePieceOfCInfHarmonics g 2 hsurj2 hDR2 hSing2 (1 : ℤ) := hα
    dsimp only [canonicalHodgePieceOfCInfHarmonics] at hα_mem
    simp only [zero_le_one, ↓reduceIte, Int.toNat_one, Submodule.mem_map] at hα_mem
    obtain ⟨h, hh_bi, hh_eq⟩ := hα_mem
    have hh_cl : cinfExtDeriv d M 2 h.val = 0 := cinfHarmonicDeRham_closed g h.prop
    have hh_sm : cinfDeRhamToSmoothSingular d M 2 (cinfDeRhamClass h.val hh_cl) =
        singularToSmoothSingular d M 2 (complexificationMap _ α) := by
      have h1 := congrArg (singularToSmoothSingular d M 2) hh_eq
      have h2 : singularToSmoothSingular d M 2
          ((cinfHarmonicToComplexSingularEquiv g 2 hsurj2 hDR2 hSing2).toLinearMap h) =
          cinfDeRhamToSmoothSingular d M 2 (cinfDeRhamClass h.val hh_cl) :=
        (LinearEquiv.ofBijective (singularToSmoothSingular d M 2) hSing2).apply_symm_apply _
      exact h2.symm.trans h1
    let η₀ : CInfDifferentialForm d M 2 := (1 / 2 : ℂ) • (h.val + cinfConjForm d M 2 h.val)
    have hη₀_cl : cinfExtDeriv d M 2 η₀ = 0 := by
      dsimp only [η₀]
      rw [map_smul, map_add, hh_cl, cinfExtDeriv_conjForm, hh_cl, map_zero, add_zero, smul_zero]
    have hη₀_real : cinfConjForm d M 2 η₀ = η₀ := by
      dsimp only [η₀]
      rw [cinfConjForm_smul_complex, map_add, cinfConjForm_involutive, add_comm]
      have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [h12]
    have hη₀_11 : η₀ ∈ CInfBidegreeForms d M 2 1 := by
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ hh_bi ?_)
      have hbar := cinfConjForm_mem_cinfHarmonicBidegree (by omega : 1 ≤ 2) g hh_bi
      exact hbar
    have hη₀_sm : cinfDeRhamToSmoothSingular d M 2 (cinfDeRhamClass η₀ hη₀_cl) =
        singularToSmoothSingular d M 2 (complexificationMap _ α) := by
      have hconj_cl : cinfExtDeriv d M 2 (cinfConjForm d M 2 h.val) = 0 := by
        rw [cinfExtDeriv_conjForm, hh_cl, map_zero]
      have hconj_sm : cinfDeRhamToSmoothSingular d M 2
          (cinfDeRhamClass (cinfConjForm d M 2 h.val) hconj_cl) =
          singularToSmoothSingular d M 2 (complexificationMap _ α) := by
        rw [cinfDeRhamToSmoothSingular_conj h.val hh_cl, hh_sm, ← singularToSmoothSingular_conj]
        have hfix : complexificationConj _ (complexificationMap _ α) = complexificationMap _ α := by
          simp [complexificationConj, complexificationMap]
        rw [hfix]
      have hmk_eq : cinfDeRhamClass η₀ hη₀_cl =
          (1 / 2 : ℂ) • (cinfDeRhamClass h.val hh_cl +
            cinfDeRhamClass (cinfConjForm d M 2 h.val) hconj_cl) := by
        change (Submodule.Quotient.mk _ : CInfDeRhamCohomology d M 2) =
          (1 / 2 : ℂ) • (Submodule.Quotient.mk _ + Submodule.Quotient.mk _)
        rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
        rfl
      rw [hmk_eq, map_smul, map_add, hh_sm, hconj_sm, ← two_smul ℂ, smul_smul]
      norm_num
    let Θ₀ : CInfDifferentialForm d M 2 := (Real.pi : ℂ) • η₀
    have hΘ₀_cl : cinfExtDeriv d M 2 Θ₀ = 0 := by
      dsimp only [Θ₀]; rw [map_smul, hη₀_cl, smul_zero]
    have hΘ₀_real : cinfConjForm d M 2 Θ₀ = Θ₀ := by
      dsimp only [Θ₀]; rw [cinfConjForm_smul_complex, hη₀_real]; simp
    have hΘ₀_11 : Θ₀ ∈ CInfBidegreeForms d M 2 1 := Submodule.smul_mem _ _ hη₀_11
    -- Pick a rational singular 2-cocycle `φ` representing `α`:
    obtain ⟨φ, hφ_eq⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) 2)
      ((singularCohomologyEquivRational (TopCat.of M) 2).symm α)
    have hα_mk : α = singularCohomologyEquivRational (TopCat.of M) 2 (Submodule.Quotient.mk φ) := by
      rw [hφ_eq, (singularCohomologyEquivRational (TopCat.of M) 2).apply_symm_apply]
    have hΘ₀_sm : cinfDeRhamToSmoothSingular d M 2 (cinfDeRhamClass Θ₀ hΘ₀_cl) =
        (Real.pi : ℂ) • singularToSmoothSingular d M 2 (complexificationMap _ α) := by
      have hmk : cinfDeRhamClass Θ₀ hΘ₀_cl = (Real.pi : ℂ) • cinfDeRhamClass η₀ hη₀_cl := by
        change (Submodule.Quotient.mk _ : CInfDeRhamCohomology d M 2) =
          (Real.pi : ℂ) • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; rfl
      rw [hmk, map_smul, hη₀_sm]
    have hcoch_diff :
        ∃ τ₁ : RealSmoothSingularCochain (Fin d → ℂ) M 1,
          (∀ σ, (τ₁ σ).im = 0) ∧
          realCInfDeRhamCochainMap (Fin d → ℂ) M 2 (cinfFormEquivReal d M 2 Θ₀) -
            (Real.pi : ℂ) • realRestrictCochainToSmooth (Fin d → ℂ) M 2 φ.val =
          realSmoothSingularCoboundary (Fin d → ℂ) M 1 τ₁ := by
      have hq_eq :
          (Submodule.Quotient.mk
            ⟨realCInfDeRhamCochainMap (Fin d → ℂ) M 2 (cinfFormEquivReal d M 2 Θ₀), by
              rw [RealSmoothSingularCocycles, LinearMap.mem_ker,
                realSmoothSingularCoboundary_deRhamCochainMap,
                ← cinfFormEquivReal_extDeriv, hΘ₀_cl, map_zero, map_zero]⟩ :
            RealSmoothSingularCohomology (Fin d → ℂ) M 2) =
          (Real.pi : ℂ) • Submodule.Quotient.mk
            ⟨realRestrictCochainToSmooth (Fin d → ℂ) M 2 φ.val, by
              rw [RealSmoothSingularCocycles, LinearMap.mem_ker,
                realSmoothSingularCoboundary_restrict,
                show singularCoboundary (TopCat.of M) 2 φ.val = 0 from φ.prop]
              funext σ; simp [realRestrictCochainToSmooth]⟩ := by
        have h1 := hΘ₀_sm
        rw [← realSingularToSmoothSingular_eq_complex, hα_mk] at h1
        have h2 := realSingularToSmoothSingular_mk (E := Fin d → ℂ) (M := M) (1 : ℂ) φ
        rw [one_smul] at h2
        change (Submodule.Quotient.mk _ : RealSmoothSingularCohomology (Fin d → ℂ) M 2) =
          (Real.pi : ℂ) • realSingularToSmoothSingular (Fin d → ℂ) M 2
            (1 ⊗ₜ[ℚ] singularCohomologyEquivRational (TopCat.of M) 2 (Submodule.Quotient.mk φ))
          at h1
        rw [h1, h2]
      rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero] at hq_eq
      rcases hq_eq with ⟨τ_raw, hτ_raw⟩
      let τ₁ : RealSmoothSingularCochain (Fin d → ℂ) M 1 := fun σ ↦ ((τ_raw σ).re : ℂ)
      refine ⟨τ₁, fun σ ↦ Complex.ofReal_im _, ?_⟩
      funext σ
      have hraw : realSmoothSingularCoboundary (Fin d → ℂ) M 1 τ_raw σ =
          realCInfSimplexIntegral (Fin d → ℂ) M 2 σ (cinfFormEquivReal d M 2 Θ₀) -
            (Real.pi : ℂ) * ((φ.val σ.val : ℚ) : ℂ) := congrFun hτ_raw σ
      have hre := congrArg Complex.re hraw
      have hΘ_re : (realCInfSimplexIntegral (Fin d → ℂ) M 2 σ (cinfFormEquivReal d M 2 Θ₀)).im =
          0 :=
        realCInfSimplexIntegral_im_eq_zero_of_real σ (cinfFormEquivReal d M 2 Θ₀) fun e he w ↦
          congrArg (fun f : CInfDifferentialForm d M 2 ↦ f.inChart e he w) hΘ₀_real
      apply Complex.ext
      · change ((realCInfSimplexIntegral (Fin d → ℂ) M 2 σ (cinfFormEquivReal d M 2 Θ₀)) -
            (Real.pi : ℂ) * ((φ.val σ.val : ℚ) : ℂ)).re =
          (∑ i : Fin 3, ((-1 : ℂ) ^ i.val) *
            (((τ_raw ((RealSmoothSingularSet (Fin d → ℂ) M).δ i σ)).re : ℝ) : ℂ)).re
        rw [← hre]
        dsimp [realSmoothSingularCoboundary]
        rw [Complex.re_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpow : ((-1 : ℂ) ^ i.val) = (((-1 : ℝ) ^ i.val : ℝ) : ℂ) := by push_cast; rfl
        rw [hpow, Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      · change ((realCInfSimplexIntegral (Fin d → ℂ) M 2 σ (cinfFormEquivReal d M 2 Θ₀)) -
            (Real.pi : ℂ) * ((φ.val σ.val : ℚ) : ℂ)).im =
          (∑ i : Fin 3, ((-1 : ℂ) ^ i.val) *
            (((τ_raw ((RealSmoothSingularSet (Fin d → ℂ) M).δ i σ)).re : ℝ) : ℂ)).im
        have hqR : ((φ.val σ.val : ℚ) : ℂ) = (((φ.val σ.val : ℚ) : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_im, hΘ_re, hqR, ← Complex.ofReal_mul, Complex.ofReal_im, sub_self,
          Complex.im_sum]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hpow : ((-1 : ℂ) ^ i.val) = (((-1 : ℝ) ^ i.val : ℝ) : ℂ) := by push_cast; rfl
        rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_im]
    obtain ⟨τ₁, hτ₁_real, hτ₁_eq⟩ := hcoch_diff
    -- Step 1: Take a polydisc-enclosed chart-convex good cover `C` of `M`:
    obtain ⟨C⟩ := exists_polydiscChartConvexGoodCover (d := d) (toSpecC := toSpecC)
    let r := C.numOpens
    -- Helper: local `∂∂̄`-potential `Φ_i : (Fin d → ℂ) → ℝ` on each `B(C.center i, C.radius i)`:
    have hpot_ex : ∀ i : Fin r, ∃ Φ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ Φ ∧
        ∀ z ∈ Metric.ball (C.center i) (C.radius i),
          extDeriv (localChernConn Φ) z = Θ₀.inChart (C.chart i) (C.chart_mem i) z := fun i ↦ by
      have hsub := C.double_ball_sub i
      have hcd := (Θ₀.contDiffOn (C.chart i) (C.chart_mem i)).mono hsub
      have hcl : ∀ z ∈ Metric.ball (C.center i) (2 * C.radius i),
          extDeriv (Θ₀.inChart (C.chart i) (C.chart_mem i)) z = 0 := fun z hz ↦ by
        rw [← cinfExtDeriv_inChart_of_mem Θ₀ (C.chart i) (C.chart_mem i) (hsub hz), hΘ₀_cl]; rfl
      have hre : ∀ z ∈ Metric.ball (C.center i) (2 * C.radius i),
          conjAltForm (Θ₀.inChart (C.chart i) (C.chart_mem i) z) =
            Θ₀.inChart (C.chart i) (C.chart_mem i) z := fun z _ ↦
        congrArg (fun f : CInfDifferentialForm d M 2 ↦ f.inChart (C.chart i) (C.chart_mem i) z)
          hΘ₀_real
      have h11 : ∀ z ∈ Metric.ball (C.center i) (2 * C.radius i),
          pointwiseBidegreeProj d 2 1 (Θ₀.inChart (C.chart i) (C.chart_mem i) z) =
            Θ₀.inChart (C.chart i) (C.chart_mem i) z := fun z _ ↦
        congrArg (fun f : CInfDifferentialForm d M 2 ↦ f.inChart (C.chart i) (C.chart_mem i) z)
          (mem_cinfBidegreeForms_iff_proj_eq.mp hΘ₀_11)
      exact exists_ddbar_potential_polydisc (C.radius_pos i) (by linarith [C.radius_pos i])
        hcd hcl hre h11
    let Φ_loc : Fin r → (Fin d → ℂ) → ℝ := fun i ↦ (hpot_ex i).choose
    have hΦ_cd : ∀ i, ContDiff ℝ ∞ (Φ_loc i) := fun i ↦ (hpot_ex i).choose_spec.1
    have hΦ_eq : ∀ i, ∀ z ∈ Metric.ball (C.center i) (C.radius i),
        extDeriv (localChernConn (Φ_loc i)) z = Θ₀.inChart (C.chart i) (C.chart_mem i) z :=
      fun i ↦ (hpot_ex i).choose_spec.2
    let φ_wt : Fin r → M → ℝ := fun i x ↦ if x ∈ C.cover i then Φ_loc i (C.chart i x) else 0
    have hφ_wt_smooth : ∀ (i : Fin r) (e : OpenPartialHomeomorph M (Fin d → ℂ)),
        e ∈ atlas (Fin d → ℂ) M →
        ContDiffOn ℝ ∞ (φ_wt i ∘ e.symm) (e.target ∩ e.symm ⁻¹' (C.cover i : Set M)) := by
      intro i e he
      have hsub : e.target ∩ e.symm ⁻¹' (C.cover i : Set M) ⊆
          (e.symm.trans (C.chart i)).source := fun w hw ↦
        ⟨hw.1, (polydiscCover_mem_source_and_ball C i hw.2).1⟩
      have htr := (realChartTransition_contDiffOn he (C.chart_mem i)).mono hsub
      exact ((hΦ_cd i).contDiffOn.comp htr fun _ _ ↦ Set.mem_univ _).congr fun w hw ↦ by
        have hw2 : e.symm w ∈ C.cover i := hw.2
        exact ite_eq_left_iff.mpr fun h ↦ absurd hw2 h
    -- Construct the global real 1-form `a_i` on `C.cover i` with `d a_i = Θ₀|_{C.cover i}`:
    let aForm : ∀ i : Fin r, RealCInfForm (Fin d → ℂ) (C.cover i) 1 := fun i ↦
      { inChart := fun e _ w ↦
          if w ∈ e.target then localChernConn (fun y ↦ φ_wt i (e.symm y).val) w else 0
        zero_outside := fun _ _ _ hw ↦ by simp [hw]
        contDiffOn := fun e he w hw ↦ by
          have hcd_wt : ContDiffOn ℝ ∞ (fun y ↦ φ_wt i (e.symm y).val) e.target := by
            intro q hq
            let eMq := chartAt (Fin d → ℂ) (e.symm q).val
            let eWq := chartAt (Fin d → ℂ) (e.symm q)
            have hopen := (e.symm.trans eWq).open_source
            have hmem : q ∈ (e.symm.trans eWq).source :=
              ⟨hq, mem_chart_source (Fin d → ℂ) (e.symm q)⟩
            have htr := (realChartTransition_contDiffOn he (chart_mem_atlas _ _)).contDiffAt
              (hopen.mem_nhds hmem)
            have hVopen : IsOpen (eMq.target ∩ eMq.symm ⁻¹' (C.cover i : Set M)) :=
              eMq.isOpen_inter_preimage_symm (C.cover i).isOpen
            have hqV : eWq (e.symm q) ∈ eMq.target ∩ eMq.symm ⁻¹' (C.cover i : Set M) := by
              refine ⟨eMq.map_source (mem_chart_source _ _), ?_⟩
              change eMq.symm (eMq (e.symm q).val) ∈ C.cover i
              rw [eMq.left_inv (mem_chart_source _ _)]; exact (e.symm q).prop
            have hφq := (hφ_wt_smooth i eMq (chart_mem_atlas _ _)).contDiffAt (hVopen.mem_nhds hqV)
            have hev_q : (fun y ↦ φ_wt i (e.symm y).val) =ᶠ[𝓝 q]
                (φ_wt i ∘ eMq.symm) ∘ (e.symm.trans eWq) := by
              filter_upwards [hopen.mem_nhds hmem] with y hy
              have hy2 : e.symm y ∈ eWq.source := hy.2
              have hleft : eWq.symm (eWq (e.symm y)) = e.symm y := eWq.left_inv hy2
              have hsub_val : (eWq.symm (eWq (e.symm y))).val = eMq.symm (eWq (e.symm y)) :=
                eMq.subtypeRestr_symm_apply ⟨e.symm q⟩ (eWq.map_source hy2)
              change φ_wt i (e.symm y).val = φ_wt i (eMq.symm (eWq (e.symm y)))
              rw [← hsub_val, hleft]
            exact ((hφq.comp q htr).congr_of_eventuallyEq hev_q).contDiffWithinAt
          have hconn := contDiffOn_localChernConn e.open_target hcd_wt
          have hev : (fun y ↦ if y ∈ e.target then
              localChernConn (fun q ↦ φ_wt i (e.symm q).val) y else 0) =ᶠ[𝓝 w]
              localChernConn (fun q ↦ φ_wt i (e.symm q).val) := by
            filter_upwards [e.open_target.mem_nhds hw] with y hy
            simp [hy]
          exact ((hconn.contDiffAt (e.open_target.mem_nhds hw)).congr_of_eventuallyEq
            hev).contDiffWithinAt
        pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
          have hw1 : w ∈ e₁.target := hw.1
          have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
          simp only [hw1, hw2, ↓reduceIte]
          have htr_hol : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
            intro z hz
            have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he₁ he₂).1 z
              ⟨by simpa using hz, ⟨z, rfl⟩⟩
            simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
              Set.preimage_id, Set.inter_univ] using hmem
          have hτ_diff : DifferentiableAt ℂ (e₁.symm.trans e₂) w :=
            (htr_hol.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt
              (by simp)
          have hφ₂_diff : DifferentiableAt ℝ (fun y ↦ φ_wt i (e₂.symm y).val)
              ((e₁.symm.trans e₂) w) := by
            let x := e₂.symm ((e₁.symm.trans e₂) w)
            let eM := chartAt (Fin d → ℂ) x.val
            let eW := chartAt (Fin d → ℂ) x
            have hopen := (e₂.symm.trans eW).open_source
            have hmem : (e₁.symm.trans e₂) w ∈ (e₂.symm.trans eW).source :=
              ⟨hw2, mem_chart_source (Fin d → ℂ) x⟩
            have htr := (realChartTransition_contDiffOn he₂ (chart_mem_atlas _ _)).contDiffAt
              (hopen.mem_nhds hmem)
            have hVopen : IsOpen (eM.target ∩ eM.symm ⁻¹' (C.cover i : Set M)) :=
              eM.isOpen_inter_preimage_symm (C.cover i).isOpen
            have hqV : eW x ∈ eM.target ∩ eM.symm ⁻¹' (C.cover i : Set M) := by
              refine ⟨eM.map_source (mem_chart_source _ _), ?_⟩
              change eM.symm (eM x.val) ∈ C.cover i
              rw [eM.left_inv (mem_chart_source _ _)]; exact x.prop
            have hφx := (hφ_wt_smooth i eM (chart_mem_atlas _ _)).contDiffAt (hVopen.mem_nhds hqV)
            have hev_x : (fun y ↦ φ_wt i (e₂.symm y).val) =ᶠ[𝓝 ((e₁.symm.trans e₂) w)]
                (φ_wt i ∘ eM.symm) ∘ (e₂.symm.trans eW) := by
              filter_upwards [hopen.mem_nhds hmem] with y hy
              have hy2 : e₂.symm y ∈ eW.source := hy.2
              have hleft : eW.symm (eW (e₂.symm y)) = e₂.symm y := eW.left_inv hy2
              have hsub_val : (eW.symm (eW (e₂.symm y))).val = eM.symm (eW (e₂.symm y)) :=
                eM.subtypeRestr_symm_apply ⟨x⟩ (eW.map_source hy2)
              change φ_wt i (e₂.symm y).val = φ_wt i (eM.symm (eW (e₂.symm y)))
              rw [← hsub_val, hleft]
            exact ((hφx.comp ((e₁.symm.trans e₂) w) htr).congr_of_eventuallyEq
              hev_x).differentiableAt (by simp)
          have hev_φ : (fun y ↦ φ_wt i (e₁.symm y).val) =ᶠ[𝓝 w]
              (fun y ↦ φ_wt i (e₂.symm y).val) ∘ (e₁.symm.trans e₂) := by
            filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with y hy
            have hy2 : e₁.symm y ∈ e₂.source := hy.2
            change φ_wt i (e₁.symm y).val = φ_wt i (e₂.symm (e₂ (e₁.symm y))).val
            rw [e₂.left_inv hy2]
          have hconn_eq : localChernConn (fun y ↦ φ_wt i (e₁.symm y).val) w =
              localChernConn ((fun y ↦ φ_wt i (e₂.symm y).val) ∘ (e₁.symm.trans e₂)) w := by
            ext v; rw [localChernConn_apply, localChernConn_apply, hev_φ.fderiv_eq]
          rw [hconn_eq]
          exact (localChernConn_comp_holomorphic hτ_diff hφ₂_diff).symm }
    -- Prove `d (aForm i) = (opensSubtypeVal (C.cover i))^* Θ₀` on every `C.cover i`:
    have haForm_d : ∀ i : Fin r, realCInfExtDeriv (Fin d → ℂ) (C.cover i) 1 (aForm i) =
        realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (C.cover i)) 2
          (cinfFormEquivReal d M 2 Θ₀) := by
      intro i
      apply RealCInfForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · rw [realCInfExtDeriv_inChart_of_mem (aForm i) e he hw]
        have hxi_src : (e.symm w).val ∈ (C.chart i).source :=
          (polydiscCover_mem_source_and_ball C i (e.symm w).prop).1
        rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal (C.cover i)) _ he
          (C.chart_mem i) hw hxi_src]
        let τ : (Fin d → ℂ) → (Fin d → ℂ) := C.chart i ∘ Subtype.val ∘ e.symm
        have hτ_hol : ContDiffAt ℂ ω τ w := by
          let eW := chartAt (Fin d → ℂ) (e.symm w)
          let eM := chartAt (Fin d → ℂ) (e.symm w).val
          have hopen1 := (e.symm.trans eW).open_source
          have hmem1 : w ∈ (e.symm.trans eW).source :=
            ⟨hw, mem_chart_source (Fin d → ℂ) (e.symm w)⟩
          have htr1 : ContDiffOn ℂ ω (e.symm.trans eW) (e.symm.trans eW).source := by
            intro z hz
            have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he
              (chart_mem_atlas _ _)).1 z ⟨by simpa using hz, ⟨z, rfl⟩⟩
            simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
              Set.preimage_id, Set.inter_univ] using hmem
          have htr2 : ContDiffOn ℂ ω (eM.symm.trans (C.chart i))
              (eM.symm.trans (C.chart i)).source := by
            intro z hz
            have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible
              (chart_mem_atlas _ _) (C.chart_mem i)).1 z ⟨by simpa using hz, ⟨z, rfl⟩⟩
            simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
              Set.preimage_id, Set.inter_univ] using hmem
          have hmem2 : eW (e.symm w) ∈ (eM.symm.trans (C.chart i)).source := by
            refine ⟨eM.map_source (mem_chart_source _ _), ?_⟩
            change eM.symm (eM (e.symm w).val) ∈ (C.chart i).source
            rw [eM.left_inv (mem_chart_source _ _)]; exact hxi_src
          have hev : τ =ᶠ[𝓝 w] (eM.symm.trans (C.chart i)) ∘ (e.symm.trans eW) := by
            filter_upwards [hopen1.mem_nhds hmem1] with y hy
            have hy2 : e.symm y ∈ eW.source := hy.2
            have hleft : eW.symm (eW (e.symm y)) = e.symm y := eW.left_inv hy2
            have hsub_val : (eW.symm (eW (e.symm y))).val = eM.symm (eW (e.symm y)) :=
              eM.subtypeRestr_symm_apply ⟨e.symm w⟩ (eW.map_source hy2)
            change C.chart i (e.symm y).val = C.chart i (eM.symm (eW (e.symm y)))
            rw [← hsub_val, hleft]
          exact ((htr2.contDiffAt ((eM.symm.trans (C.chart i)).open_source.mem_nhds hmem2)).comp w
            (htr1.contDiffAt (hopen1.mem_nhds hmem1))).congr_of_eventuallyEq hev
        have hτ_ev : ∀ᶠ y in 𝓝 w, ContDiffAt ℂ (1 : ℕ) τ y :=
          (hτ_hol.of_le (by simp)).eventually (by simp)
        have hev_a : (aForm i).inChart e he =ᶠ[𝓝 w]
            fun y ↦ (localChernConn (Φ_loc i) (τ y)).compContinuousLinearMap (fderiv ℝ τ y) := by
          filter_upwards [e.open_target.mem_nhds hw, hτ_ev] with y hy hτy
          have hconn_eq : (aForm i).inChart e he y = localChernConn (Φ_loc i ∘ τ) y := by
            change (if y ∈ e.target then
              localChernConn (fun q ↦ φ_wt i (e.symm q).val) y else 0) = _
            simp only [hy, ↓reduceIte]
            have hev_φ : (fun q ↦ φ_wt i (e.symm q).val) =ᶠ[𝓝 y] Φ_loc i ∘ τ := by
              filter_upwards [e.open_target.mem_nhds hy] with q hq
              have hqi : (e.symm q).val ∈ C.cover i := (e.symm q).prop
              exact ite_eq_left_iff.mpr fun h ↦ absurd hqi h
            ext v; rw [localChernConn_apply, localChernConn_apply, hev_φ.fderiv_eq]
          rw [hconn_eq]
          exact localChernConn_comp_holomorphic
            (hτy.differentiableAt (by simp))
            (((hΦ_cd i).differentiable (by simp)).differentiableAt)
        have hconn_diff : DifferentiableAt ℝ (localChernConn (Φ_loc i)) (τ w) :=
          ((contDiffOn_localChernConn isOpen_univ (hΦ_cd i).contDiffOn).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
        have hτ_cdR : ContDiffAt ℝ ∞ τ w := (hτ_hol.restrict_scalars ℝ).of_le (by simp)
        rw [hev_a.extDeriv_eq, extDeriv_pullback hconn_diff hτ_cdR (by simp),
          hΦ_eq i (τ w) (polydiscCover_mem_source_and_ball C i (e.symm w).prop).2]
        rfl
      · rw [(realCInfExtDeriv (Fin d → ℂ) (C.cover i) 1 (aForm i)).zero_outside e he w hw,
          (realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (C.cover i)) 2
            (cinfFormEquivReal d M 2 Θ₀)).zero_outside e he w hw]
    -- Helper: `aForm i` integrates to REAL numbers on every smooth 1-simplex:
    have haForm_real : ∀ (i : Fin r) (σ : (RealSmoothSingularSet (Fin d → ℂ) (C.cover i)) _⦋1⦌),
        (realCInfSimplexIntegral (Fin d → ℂ) (C.cover i) 1 σ (aForm i)).im = 0 := by
      intro i σ
      refine realCInfSimplexIntegral_im_eq_zero_of_real σ (aForm i) fun e he w ↦ ?_
      change conjAltForm (if w ∈ e.target then _ else 0) = if w ∈ e.target then _ else 0
      by_cases hw : w ∈ e.target
      · simp only [hw, ↓reduceIte]; exact localChernConn_real _ w
      · simp [hw]
    -- Step 2: On each `U_i = C.cover i`, choose rational 1-cochain `γ_i` with `δ γ_i = φ|_{U_i}`
    -- and real smooth 0-cochain `λ_i` with `δ λ_i = ∫ a_i - τ₁|_{U_i} - π γ_i`:
    let incU : ∀ i : Fin r, RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (C.cover i) M :=
      fun i ↦ RealSmoothMap.opensSubtypeVal (C.cover i)
    let incUTop : ∀ i : Fin r, TopCat.of (C.cover i) ⟶ TopCat.of M :=
      fun i ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    have hγ_ex : ∀ i : Fin r, ∃ γ : SingularCochain (TopCat.of (C.cover i)) 1,
        singularCoboundary (TopCat.of (C.cover i)) 1 γ =
          singularCochainPullback (incUTop i) 2 φ.val := fun i ↦ by
      by_cases hne_i : ((C.cover i : Opens M) : Set M).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne_i
        have hW : IsChartConvexOpen d M (C.cover i) := by
          have := C.good.2 {i} (Finset.singleton_nonempty i) (by simpa using ⟨z₀, hz₀⟩)
          simpa using this
        have hsub := (chartConvex_cohomology_vanishing hW hz₀ 1).2.2
        have hcl : singularCoboundary (TopCat.of (C.cover i)) 2
            (singularCochainPullback (incUTop i) 2 φ.val) = 0 := by
          rw [singularCoboundary_pullback, show singularCoboundary (TopCat.of M) 2 φ.val = 0
            from φ.prop, map_zero]
        have h0 : (Submodule.Quotient.mk ⟨singularCochainPullback (incUTop i) 2 φ.val, hcl⟩ :
            SingularCohomologyGroup (TopCat.of (C.cover i)) 2) = 0 :=
          @Subsingleton.elim _ hsub _ _
        rw [Submodule.Quotient.mk_eq_zero] at h0
        rcases h0 with ⟨γ, hγ⟩
        exact ⟨γ, hγ⟩
      · refine ⟨0, funext fun σ ↦ ?_⟩
        let x0 : C.cover i := ptOfSimplex0 ((TopCat.toSSet.obj (TopCat.of (C.cover i))).δ 0
          ((TopCat.toSSet.obj (TopCat.of (C.cover i))).δ 0 σ))
        exact (hne_i ⟨x0.val, x0.prop⟩).elim
    let γ : ∀ i : Fin r, SingularCochain (TopCat.of (C.cover i)) 1 := fun i ↦ (hγ_ex i).choose
    have hγ_d : ∀ i : Fin r, singularCoboundary (TopCat.of (C.cover i)) 1 (γ i) =
        singularCochainPullback (incUTop i) 2 φ.val := fun i ↦ (hγ_ex i).choose_spec
    have hlam_ex : ∀ i : Fin r, ∃ lam : (C.cover i) → ℝ,
        realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0
            (fun s ↦ (lam (ptOfSimplex0 s.val) : ℂ)) =
          realCInfDeRhamCochainMap (Fin d → ℂ) (C.cover i) 1 (aForm i) -
            realSmoothSingularCochainPullback (incU i) 1 τ₁ -
            (Real.pi : ℂ) • realRestrictCochainToSmooth (Fin d → ℂ) (C.cover i) 1 (γ i) := by
      intro i
      by_cases hne_i : ((C.cover i : Opens M) : Set M).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne_i
        have hW : IsChartConvexOpen d M (C.cover i) := by
          have := C.good.2 {i} (Finset.singleton_nonempty i) (by simpa using ⟨z₀, hz₀⟩)
          simpa using this
        have hsub := (chartConvex_cohomology_vanishing hW hz₀ 0).2.1
        let coc : RealSmoothSingularCochain (Fin d → ℂ) (C.cover i) 1 :=
          realCInfDeRhamCochainMap (Fin d → ℂ) (C.cover i) 1 (aForm i) -
            realSmoothSingularCochainPullback (incU i) 1 τ₁ -
            (Real.pi : ℂ) • realRestrictCochainToSmooth (Fin d → ℂ) (C.cover i) 1 (γ i)
        have hcoc_cl : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 1 coc = 0 := by
          dsimp only [coc]
          rw [map_sub, map_sub, map_smul, realSmoothSingularCoboundary_deRhamCochainMap, haForm_d i,
            realSmoothSingularCoboundary_pullback, realSmoothSingularCoboundary_restrict, hγ_d i]
          funext σ
          have h1 := realCInfSimplexIntegral_pullbackForm (incU i) σ (cinfFormEquivReal d M 2 Θ₀)
          have h2 : realCInfSimplexIntegral (Fin d → ℂ) M 2
                ((realSmoothSingularSetMap (incU i)).app (op ⦋2⦌) σ)
                (cinfFormEquivReal d M 2 Θ₀) -
              (Real.pi : ℂ) *
                ((φ.val ((TopCat.toSSet.map (incUTop i)).app (op ⦋2⦌) σ.val) : ℚ) : ℂ) =
            realSmoothSingularCoboundary (Fin d → ℂ) M 1 τ₁
              ((realSmoothSingularSetMap (incU i)).app (op ⦋2⦌) σ) :=
            congrFun hτ₁_eq ((realSmoothSingularSetMap (incU i)).app (op ⦋2⦌) σ)
          change realCInfSimplexIntegral (Fin d → ℂ) (C.cover i) 2 σ
              (realCInfPullbackForm (incU i) 2 (cinfFormEquivReal d M 2 Θ₀)) -
            realSmoothSingularCoboundary (Fin d → ℂ) M 1 τ₁
              ((realSmoothSingularSetMap (incU i)).app (op ⦋2⦌) σ) -
            (Real.pi : ℂ) *
              ((φ.val ((TopCat.toSSet.map (incUTop i)).app (op ⦋2⦌) σ.val) : ℚ) : ℂ) = 0
          rw [h1, ← h2]
          ring
        have h0 : (Submodule.Quotient.mk ⟨coc, hcoc_cl⟩ :
            RealSmoothSingularCohomology (Fin d → ℂ) (C.cover i) 1) = 0 :=
          @Subsingleton.elim _ hsub _ _
        rw [Submodule.Quotient.mk_eq_zero] at h0
        rcases h0 with ⟨lam_raw, hlam_raw⟩
        let lam : C.cover i → ℝ := fun x ↦ (lam_raw (ptSmoothSimplex0 d (C.cover i) x)).re
        refine ⟨lam, ?_⟩
        funext σ
        have hraw : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0 lam_raw σ = coc σ :=
          congrFun hlam_raw σ
        have hre := congrArg Complex.re hraw
        have hcoc_im : (coc σ).im = 0 := by
          change (realCInfSimplexIntegral (Fin d → ℂ) (C.cover i) 1 σ (aForm i) -
            τ₁ ((realSmoothSingularSetMap (incU i)).app (op ⦋1⦌) σ) -
            (Real.pi : ℂ) * ((γ i σ.val : ℚ) : ℂ)).im = 0
          have hqR : ((γ i σ.val : ℚ) : ℂ) = (((γ i σ.val : ℚ) : ℝ) : ℂ) := by push_cast; rfl
          rw [Complex.sub_im, Complex.sub_im, haForm_real i σ, hτ₁_real _,
            hqR, ← Complex.ofReal_mul, Complex.ofReal_im]
          ring
        apply Complex.ext
        · rw [← hre]
          dsimp [realSmoothSingularCoboundary, lam]
          rw [Complex.re_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow : ((-1 : ℂ) ^ k.val) = (((-1 : ℝ) ^ k.val : ℝ) : ℂ) := by push_cast; rfl
          have hpt_eq := smoothSimplex0_eq_ptSmoothSimplex0
            ((RealSmoothSingularSet (Fin d → ℂ) (C.cover i)).δ k σ)
          conv_rhs => rw [hpt_eq]
          rw [hpow, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
        · rw [hcoc_im]
          dsimp [realSmoothSingularCoboundary]
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hpow : ((-1 : ℂ) ^ k.val) = (((-1 : ℝ) ^ k.val : ℝ) : ℂ) := by push_cast; rfl
          rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_im]
      · refine ⟨fun x ↦ (hne_i ⟨x.val, x.prop⟩).elim, funext fun σ ↦ ?_⟩
        let x0 : C.cover i :=
          ptOfSimplex0 ((RealSmoothSingularSet (Fin d → ℂ) (C.cover i)).δ 0 σ).val
        exact (hne_i ⟨x0.val, x0.prop⟩).elim
    let lam : ∀ i : Fin r, C.cover i → ℝ := fun i ↦ (hlam_ex i).choose
    have hlam_d : ∀ i : Fin r,
        realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0
            (fun s ↦ (lam i (ptOfSimplex0 s.val) : ℂ)) =
          realCInfDeRhamCochainMap (Fin d → ℂ) (C.cover i) 1 (aForm i) -
            realSmoothSingularCochainPullback (incU i) 1 τ₁ -
            (Real.pi : ℂ) • realRestrictCochainToSmooth (Fin d → ℂ) (C.cover i) 1 (γ i) :=
      fun i ↦ (hlam_ex i).choose_spec
    -- Step 3: On each pairwise overlap `W_{ij} = C.cover i ⊓ C.cover j`, construct `r_{ij} : C^0`
    -- and smooth real `ψ_{ij} : W_{ij} → ℝ` with `d ψ_{ij} = a_i - a_j` and
    -- `ψ_{ij}(x) = lam_i(x) - lam_j(x) + π · r_{ij}(pt x)` (and `ψ_{ii} = 0, r_{ii} = 0`)!
    let Wij : Fin r → Fin r → Opens M := fun i j ↦ C.cover i ⊓ C.cover j
    let incL : ∀ i j : Fin r, RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (Wij i j) (C.cover i) :=
      fun i j ↦ RealSmoothMap.opensInclusion inf_le_left
    let incR : ∀ i j : Fin r, RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (Wij i j) (C.cover j) :=
      fun i j ↦ RealSmoothMap.opensInclusion inf_le_right
    let incLTop : ∀ i j : Fin r, TopCat.of (Wij i j) ⟶ TopCat.of (C.cover i) :=
      fun i j ↦ TopCat.ofHom ⟨Set.inclusion inf_le_left, continuous_inclusion inf_le_left⟩
    let incRTop : ∀ i j : Fin r, TopCat.of (Wij i j) ⟶ TopCat.of (C.cover j) :=
      fun i j ↦ TopCat.ofHom ⟨Set.inclusion inf_le_right, continuous_inclusion inf_le_right⟩
    have hpair_ex : ∀ i j : Fin r,
        ∃ (rij : SingularCochain (TopCat.of (Wij i j)) 0)
          (ψij : Wij i j → ℝ),
          (i = j → rij = 0 ∧ ψij = 0) ∧
          singularCoboundary (TopCat.of (Wij i j)) 0 rij =
            singularCochainPullback (incLTop i j) 1 (γ i) -
              singularCochainPullback (incRTop i j) 1 (γ j) ∧
          (∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
            ContDiffOn ℝ ∞ (fun w ↦ if hw : e.symm w ∈ Wij i j then ψij ⟨e.symm w, hw⟩ else 0)
              (e.target ∩ e.symm ⁻¹' (Wij i j : Set M))) ∧
          (∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
            (w : Fin d → ℂ) (hw : w ∈ e.target) (hwij : e.symm w ∈ Wij i j) (ξ : Fin d → ℂ),
            fderiv ℝ (fun y ↦ if hy : e.symm y ∈ Wij i j then ψij ⟨e.symm y, hy⟩ else 0) w ξ =
              -((1 : ℝ) / 4) * fderiv ℝ (fun y ↦ φ_wt i (e.symm y) - φ_wt j (e.symm y)) w
                (Complex.I • ξ)) ∧
          (∀ x : Wij i j, ψij x =
            lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
              Real.pi * (rij (ptContSimplex0 (Wij i j) x) : ℝ)) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        refine ⟨0, 0, fun _ ↦ ⟨rfl, rfl⟩, ?_, fun e _ ↦ ?_, fun e _ w hw hwij ξ ↦ ?_,
          fun x ↦ by simp⟩
        · have hA : singularCochainPullback (incLTop i i) 1 (γ i) =
              singularCochainPullback (incRTop i i) 1 (γ i) := rfl
          rw [hA, sub_self, map_zero]
        · exact contDiffOn_const.congr fun w _ ↦ by split_ifs <;> rfl
        · have h0 : (fun y ↦ if hy : e.symm y ∈ Wij i i then (0 : Wij i i → ℝ) ⟨e.symm y, hy⟩
              else 0) = fun _ ↦ (0 : ℝ) := by funext y; split_ifs <;> rfl
          have hsub0 : (fun y ↦ φ_wt i (e.symm y) - φ_wt i (e.symm y)) = fun _ ↦ (0 : ℝ) := by
            funext y; exact sub_self _
          rw [h0, hsub0]; simp
      · by_cases hne_ij : ((Wij i j : Opens M) : Set M).Nonempty
        · obtain ⟨z₀, hz₀⟩ := hne_ij
          have hW : IsChartConvexOpen d M (Wij i j) := by
            have hinf : ({i, j} : Finset (Fin r)).inf C.cover = Wij i j := by
              rw [Finset.inf_insert, Finset.inf_singleton]
            rw [← hinf]
            exact C.good.2 {i, j} (Finset.insert_nonempty i {j}) (by rw [hinf]; exact ⟨z₀, hz₀⟩)
          have hsub_dR := (chartConvex_cohomology_vanishing hW hz₀ 0).1
          have hsub_sg := (chartConvex_cohomology_vanishing hW hz₀ 0).2.2
          -- Rational 0-cochain `rij` with `δ rij = γ_i - γ_j`:
          have hγ_diff_cl : singularCoboundary (TopCat.of (Wij i j)) 1
              (singularCochainPullback (incLTop i j) 1 (γ i) -
                singularCochainPullback (incRTop i j) 1 (γ j)) = 0 := by
            rw [map_sub, singularCoboundary_pullback, singularCoboundary_pullback, hγ_d i, hγ_d j]
            funext σ
            change φ.val _ - φ.val _ = 0
            exact sub_self _
          have hr0 : (Submodule.Quotient.mk ⟨singularCochainPullback (incLTop i j) 1 (γ i) -
                singularCochainPullback (incRTop i j) 1 (γ j), hγ_diff_cl⟩ :
              SingularCohomologyGroup (TopCat.of (Wij i j)) 1) = 0 :=
            @Subsingleton.elim _ hsub_sg _ _
          rw [Submodule.Quotient.mk_eq_zero] at hr0
          rcases hr0 with ⟨rij, hrij⟩
          -- Smooth 0-form `f₀` on `Wij i j` with `d f₀ = a_i - a_j`:
          let adiff : RealCInfForm (Fin d → ℂ) (Wij i j) 1 :=
            realCInfPullbackForm (incL i j) 1 (aForm i) -
              realCInfPullbackForm (incR i j) 1 (aForm j)
          have hadiff_cl : realCInfExtDeriv (Fin d → ℂ) (Wij i j) 1 adiff = 0 := by
            dsimp only [adiff]
            rw [map_sub, realCInfExtDeriv_pullbackForm, realCInfExtDeriv_pullbackForm,
              haForm_d i, haForm_d j, ← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
            have hcomp_eq : (RealSmoothMap.opensSubtypeVal (C.cover i)).comp (incL i j) =
                (RealSmoothMap.opensSubtypeVal (C.cover j)).comp (incR i j) := rfl
            rw [hcomp_eq, sub_self]
          have hf0 : realCInfDeRhamClass adiff hadiff_cl = 0 :=
            @Subsingleton.elim _ hsub_dR _ _
          rw [realCInfDeRhamClass, Submodule.Quotient.mk_eq_zero] at hf0
          rcases hf0 with ⟨f₀, hf₀⟩
          let ψraw : Wij i j → ℝ := fun x ↦
            (f₀.inChart (chartAt (Fin d → ℂ) x) (chart_mem_atlas _ x)
              (chartAt (Fin d → ℂ) x x) ![]).re
          have hψraw_chart : ∀ (e : OpenPartialHomeomorph (Wij i j) (Fin d → ℂ))
              (he : e ∈ atlas (Fin d → ℂ) (Wij i j)) (w : Fin d → ℂ) (hw : w ∈ e.target),
              ψraw (e.symm w) = (f₀.inChart e he w ![]).re := fun e he w hw ↦ by
            let x := e.symm w
            let ex := chartAt (Fin d → ℂ) x
            have hmem : ex x ∈ (ex.symm.trans e).source :=
              ⟨ex.map_source (mem_chart_source _ _), by
                change ex.symm (ex x) ∈ e.source; rw [ex.left_inv (mem_chart_source _ _)]
                exact e.map_target hw⟩
            have hpb := f₀.pullback_compat ex (chart_mem_atlas _ x) e he (ex x) hmem
            have hpt : (ex.symm.trans e) (ex x) = w := by
              change e (ex.symm (ex x)) = w; rw [ex.left_inv (mem_chart_source _ _), e.right_inv hw]
            rw [hpt] at hpb
            have hval := congrArg (fun η : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ ↦ (η ![]).re) hpb
            have h0 : (⇑(fderiv ℝ (ex.symm.trans e) (ex x)) ∘ (![] : Fin 0 → Fin d → ℂ)) = ![] :=
              Subsingleton.elim _ _
            rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h0] at hval
            exact hval.symm
          -- Show `ψraw - (lam_i - lam_j + π r_{ij})` has zero smooth coboundary, hence is constant!
          let err0 : RealSmoothSingularCochain (Fin d → ℂ) (Wij i j) 0 := fun s ↦
            let x := ptOfSimplex0 s.val
            ((ψraw x - (lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
              Real.pi * (rij (ptContSimplex0 (Wij i j) x) : ℝ)) : ℝ) : ℂ)
          have herr0_d : realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0 err0 = 0 := by
            funext σ
            -- Evaluate `δ(f₀)(σ) = ∫_σ d f₀ = ∫_σ adiff`:
            have hf₀_stokes := congrFun (realSmoothSingularCoboundary_deRhamCochainMap f₀) σ
            rw [hf₀] at hf₀_stokes
            have hf₀_re :
                (realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                  (realCInfDeRhamCochainMap (Fin d → ℂ) (Wij i j) 0 f₀) σ).re =
                (realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff).re :=
              congrArg Complex.re hf₀_stokes
            have hadiff_int : realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff =
                realCInfSimplexIntegral (Fin d → ℂ) (C.cover i) 1
                  ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) (aForm i) -
                realCInfSimplexIntegral (Fin d → ℂ) (C.cover j) 1
                  ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) (aForm j) := by
              dsimp only [adiff]
              rw [map_sub, realCInfSimplexIntegral_pullbackForm,
                realCInfSimplexIntegral_pullbackForm]
            have hadiff_im : (realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff).im = 0 := by
              rw [hadiff_int, Complex.sub_im, haForm_real i _, haForm_real j _, sub_self]
            -- Express `∫_σ adiff` via `hlam_d i`, `hlam_d j`, and `hrij`:
            have hlam_i :=
              congrFun (hlam_d i) ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ)
            have hlam_j :=
              congrFun (hlam_d j) ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ)
            have hrij_σ := congrFun hrij σ.val
            have hdiff_eq : realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff =
                realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                  (fun s ↦
                    let x := ptOfSimplex0 s.val
                    ((lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
                      Real.pi * (rij (ptContSimplex0 (Wij i j) x) : ℝ) : ℝ) : ℂ)) σ := by
              have htau_cancel :
                  realSmoothSingularCochainPullback (incU i) 1 τ₁
                    ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) =
                  realSmoothSingularCochainPullback (incU j) 1 τ₁
                    ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) := rfl
              have hδL : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0
                    (fun s ↦ (lam i (ptOfSimplex0 s.val) : ℂ))
                    ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) =
                  realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                    (fun s ↦ (lam i ⟨(ptOfSimplex0 s.val).val, (ptOfSimplex0 s.val).prop.1⟩ : ℂ))
                    σ := by
                have h := congrFun (realSmoothSingularCoboundary_pullback (incL i j) 0
                  (fun s ↦ (lam i (ptOfSimplex0 s.val) : ℂ))) σ
                exact h.symm
              have hδR : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover j) 0
                    (fun s ↦ (lam j (ptOfSimplex0 s.val) : ℂ))
                    ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) =
                  realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                    (fun s ↦ (lam j ⟨(ptOfSimplex0 s.val).val, (ptOfSimplex0 s.val).prop.2⟩ : ℂ))
                    σ := by
                have h := congrFun (realSmoothSingularCoboundary_pullback (incR i j) 0
                  (fun s ↦ (lam j (ptOfSimplex0 s.val) : ℂ))) σ
                exact h.symm
              have hδr : (Real.pi : ℂ) * ((singularCoboundary (TopCat.of (Wij i j)) 0 rij σ.val :
                    ℚ) : ℂ) =
                  realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                    (fun s ↦ ((Real.pi * (rij (ptContSimplex0 (Wij i j) (ptOfSimplex0 s.val)) :
                      ℝ) : ℝ) : ℂ)) σ := by
                dsimp [singularCoboundary, realSmoothSingularCoboundary]
                push_cast
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hpt := simplex0_eq_ptContSimplex0
                  ((TopCat.toSSet.obj (TopCat.of (Wij i j))).δ k σ.val)
                change (Real.pi : ℂ) * ((-1 : ℂ) ^ k.val * ((rij _ : ℚ) : ℂ)) = _
                conv_lhs => rw [hpt]
                push_cast
                ring_nf; rfl
              have hsub_a : realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff =
                  realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0
                      (fun s ↦ (lam i (ptOfSimplex0 s.val) : ℂ))
                      ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) -
                    realSmoothSingularCoboundary (Fin d → ℂ) (C.cover j) 0
                      (fun s ↦ (lam j (ptOfSimplex0 s.val) : ℂ))
                      ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) +
                    (Real.pi : ℂ) * ((singularCoboundary (TopCat.of (Wij i j)) 0 rij σ.val :
                      ℚ) : ℂ) := by
                have hlam_i' : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover i) 0
                      (fun s ↦ (lam i (ptOfSimplex0 s.val) : ℂ))
                      ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) =
                    realCInfSimplexIntegral (Fin d → ℂ) (C.cover i) 1
                      ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) (aForm i) -
                    realSmoothSingularCochainPullback (incU i) 1 τ₁
                      ((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ) -
                    (Real.pi : ℂ) * ((γ i (((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌)
                      σ).val) : ℚ) : ℂ) := hlam_i
                have hlam_j' : realSmoothSingularCoboundary (Fin d → ℂ) (C.cover j) 0
                      (fun s ↦ (lam j (ptOfSimplex0 s.val) : ℂ))
                      ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) =
                    realCInfSimplexIntegral (Fin d → ℂ) (C.cover j) 1
                      ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) (aForm j) -
                    realSmoothSingularCochainPullback (incU j) 1 τ₁
                      ((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ) -
                    (Real.pi : ℂ) * ((γ j (((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌)
                      σ).val) : ℚ) : ℂ) := hlam_j
                have hrij' : ((singularCoboundary (TopCat.of (Wij i j)) 0 rij σ.val : ℚ) : ℂ) =
                    ((γ i (((realSmoothSingularSetMap (incL i j)).app (op ⦋1⦌) σ).val) : ℚ) : ℂ) -
                    ((γ j (((realSmoothSingularSetMap (incR i j)).app (op ⦋1⦌) σ).val) : ℚ) :
                      ℂ) := by
                  rw [hrij_σ]
                  change (((γ i _ - γ j _ : ℚ)) : ℂ) = _
                  push_cast
                  rfl
                rw [hadiff_int, hlam_i', hlam_j', hrij', htau_cancel]
                ring
              rw [hsub_a, hδL, hδR, hδr]
              dsimp [realSmoothSingularCoboundary]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast; ring
            have hδψ : realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                (fun s ↦ (ψraw (ptOfSimplex0 s.val) : ℂ)) σ =
                realCInfSimplexIntegral (Fin d → ℂ) (Wij i j) 1 σ adiff := by
              apply Complex.ext
              · rw [← hf₀_re]
                dsimp [realSmoothSingularCoboundary, realCInfDeRhamCochainMap]
                rw [Complex.re_sum, Complex.re_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hpow : ((-1 : ℂ) ^ k.val) = (((-1 : ℝ) ^ k.val : ℝ) : ℂ) := by push_cast; rfl
                have hpt := smoothSimplex0_eq_ptSmoothSimplex0
                  ((RealSmoothSingularSet (Fin d → ℂ) (Wij i j)).δ k σ)
                conv_rhs => rw [hpt, realCInfSimplexIntegral_zero_pt]
                rw [hpow, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
              · rw [hadiff_im]
                dsimp [realSmoothSingularCoboundary]
                rw [Complex.im_sum]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                have hpow : ((-1 : ℂ) ^ k.val) = (((-1 : ℝ) ^ k.val : ℝ) : ℂ) := by push_cast; rfl
                rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_im]
            have hsub_eq : realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0 err0 σ =
                realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                  (fun s ↦ (ψraw (ptOfSimplex0 s.val) : ℂ)) σ -
                realSmoothSingularCoboundary (Fin d → ℂ) (Wij i j) 0
                  (fun s ↦
                    let x := ptOfSimplex0 s.val
                    ((lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
                      Real.pi * (rij (ptContSimplex0 (Wij i j) x) : ℝ) : ℝ) : ℂ)) σ := by
              dsimp [realSmoothSingularCoboundary, err0]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast; ring
            rw [hsub_eq, hδψ, hdiff_eq, sub_self]; rfl
          let c_const : ℝ :=
            ψraw ⟨z₀, hz₀⟩ - (lam i ⟨z₀, hz₀.1⟩ - lam j ⟨z₀, hz₀.2⟩ +
              Real.pi * (rij (ptContSimplex0 (Wij i j) ⟨z₀, hz₀⟩) : ℝ))
          let ψij : Wij i j → ℝ := fun x ↦ ψraw x - c_const
          have hψij_eq : ∀ x : Wij i j, ψij x =
              lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
                Real.pi * (rij (ptContSimplex0 (Wij i j) x) : ℝ) := fun x ↦ by
            have hconst := realSmoothCochain0_const_of_coboundary_zero hW herr0_d ⟨z₀, hz₀⟩ x
            have hre := congrArg Complex.re hconst
            simp only [err0, ptSmoothSimplex0, ptOfSimplex0_ptContSimplex0,
              Complex.ofReal_re] at hre
            dsimp only [ψij, c_const]
            linarith
          have hψij_cd : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
              (_he : e ∈ atlas (Fin d → ℂ) M),
              ContDiffOn ℝ ∞
                (fun w ↦ if hw : e.symm w ∈ Wij i j then ψij ⟨e.symm w, hw⟩ else 0)
                (e.target ∩ e.symm ⁻¹' (Wij i j : Set M)) := by
            intro e he w hw
            let x : Wij i j := ⟨e.symm w, hw.2⟩
            let eM := chartAt (Fin d → ℂ) x.val
            have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
            let eW := chartAt (Fin d → ℂ) x
            have heW : eW ∈ atlas (Fin d → ℂ) (Wij i j) := chart_mem_atlas _ _
            have hwM : eM x.val ∈ eW.target := by
              change eW x ∈ eW.target; exact eW.map_source (mem_chart_source _ _)
            have hmem_tr : w ∈ (e.symm.trans eM).source :=
              ⟨hw.1, mem_chart_source (Fin d → ℂ) x.val⟩
            have htr : ContDiffAt ℝ ∞ (e.symm.trans eM) w :=
              (realChartTransition_contDiffOn he heM).contDiffAt
                ((e.symm.trans eM).open_source.mem_nhds hmem_tr)
            have hcd_f0 : ContDiffAt ℝ ∞
                (fun y ↦ (f₀.inChart eW heW y ![]).re - c_const) (eM x.val) :=
              ((Complex.reCLM.comp (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ
                ![])).contDiff.comp_contDiffOn (f₀.contDiffOn eW heW) |>.contDiffAt
                (eW.open_target.mem_nhds hwM)).sub contDiffAt_const
            have hopen_nb : IsOpen ((e.target ∩ e.symm ⁻¹' (Wij i j : Set M)) ∩
                (e.symm.trans eM).source) :=
              (e.isOpen_inter_preimage_symm (Wij i j).isOpen).inter (e.symm.trans eM).open_source
            have hev : (fun y ↦ if hy : e.symm y ∈ Wij i j then ψij ⟨e.symm y, hy⟩ else 0) =ᶠ[𝓝 w]
                (fun z ↦ (f₀.inChart eW heW z ![]).re - c_const) ∘ (e.symm.trans eM) := by
              filter_upwards [hopen_nb.mem_nhds ⟨hw, hmem_tr⟩] with y hy
              have hy2 : e.symm y ∈ Wij i j := hy.1.2
              have hsrc : e.symm y ∈ eM.source := hy.2.2
              have hyM : (e.symm.trans eM) y ∈ eW.target := by
                rw [opensChart_target_iff]
                refine ⟨eM.map_source hsrc, ?_⟩
                change eM.symm (eM (e.symm y)) ∈ Wij i j
                rw [eM.left_inv hsrc]; exact hy2
              have hsym_eq : eW.symm ((e.symm.trans eM) y) = ⟨e.symm y, hy2⟩ := by
                apply Subtype.ext
                rw [opensChart_symm_val x hyM]
                exact eM.left_inv hsrc
              simp only [hy2, ↓reduceDIte, ψij, Function.comp_apply]
              rw [← hsym_eq, hψraw_chart eW heW _ hyM]
            exact ((hcd_f0.comp w htr).congr_of_eventuallyEq hev).contDiffWithinAt
          have hψij_fd : ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
              (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ) (hw : w ∈ e.target)
              (hwij : e.symm w ∈ Wij i j) (ξ : Fin d → ℂ),
              fderiv ℝ (fun y ↦ if hy : e.symm y ∈ Wij i j then ψij ⟨e.symm y, hy⟩ else 0) w ξ =
                -((1 : ℝ) / 4) * fderiv ℝ (fun y ↦ φ_wt i (e.symm y) - φ_wt j (e.symm y)) w
                  (Complex.I • ξ) := by
            intro e he w hw hwij ξ
            let x : Wij i j := ⟨e.symm w, hwij⟩
            let eM := chartAt (Fin d → ℂ) x.val
            have heM : eM ∈ atlas (Fin d → ℂ) M := chart_mem_atlas _ _
            let eW := chartAt (Fin d → ℂ) x
            have heW : eW ∈ atlas (Fin d → ℂ) (Wij i j) := chart_mem_atlas _ _
            let wM : Fin d → ℂ := eM x.val
            have hwM_t : wM ∈ eM.target := eM.map_source (mem_chart_source _ _)
            have hwM_W : wM ∈ eW.target := by
              change eW x ∈ eW.target; exact eW.map_source (mem_chart_source _ _)
            have hmem_tr : w ∈ (e.symm.trans eM).source :=
              ⟨hw, mem_chart_source (Fin d → ℂ) x.val⟩
            have htr_hol : ContDiffOn ℂ ω (e.symm.trans eM) (e.symm.trans eM).source := by
              intro z hz
              have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he heM).1 z
                ⟨by simpa using hz, ⟨z, rfl⟩⟩
              simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
                Set.preimage_id, Set.inter_univ] using hmem
            have hτ_diffC : DifferentiableAt ℂ (e.symm.trans eM) w :=
              (htr_hol.contDiffAt ((e.symm.trans eM).open_source.mem_nhds hmem_tr)).differentiableAt
                (by simp)
            have hτ_diffR : DifferentiableAt ℝ (e.symm.trans eM) w :=
              hτ_diffC.restrictScalars ℝ
            let ξM : Fin d → ℂ := fderiv ℝ (e.symm.trans eM) w ξ
            have hτ_I : fderiv ℝ (e.symm.trans eM) w (Complex.I • ξ) = Complex.I • ξM := by
              have hfdR : fderiv ℝ (e.symm.trans eM) w =
                  (fderiv ℂ (e.symm.trans eM) w).restrictScalars ℝ :=
                (hτ_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
              dsimp only [ξM]
              rw [hfdR]
              exact (fderiv ℂ (e.symm.trans eM) w).map_smul Complex.I ξ
            -- Prove the identity in the base chart `eM` at `wM` for `ξM`:
            have h1 := congrArg (fun η : RealCInfForm (Fin d → ℂ) (Wij i j) 1 ↦
              (η.inChart eW heW wM ![ξM]).re) hf₀
            rw [realCInfExtDeriv_inChart_of_mem f₀ eW heW hwM_W] at h1
            have hf0_diff : DifferentiableAt ℝ (f₀.inChart eW heW) wM :=
              ((f₀.contDiffOn eW heW).contDiffAt (eW.open_target.mem_nhds hwM_W)).differentiableAt
                (by simp)
            have hf0_ev : DifferentiableAt ℝ (fun y ↦ f₀.inChart eW heW y ![]) wM :=
              (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ ![]).differentiableAt.comp wM
                hf0_diff
            have hLHS_M : (extDeriv (f₀.inChart eW heW) wM ![ξM]).re =
                fderiv ℝ (fun y ↦ if hy : eM.symm y ∈ Wij i j then ψij ⟨eM.symm y, hy⟩ else 0)
                  wM ξM := by
              rw [extDeriv_apply hf0_diff, Fin.sum_univ_one]
              simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
              have hrem : (0 : Fin 1).removeNth ![ξM] = ![] := Subsingleton.elim _ _
              rw [hrem]
              have hcomp := Complex.reCLM.hasFDerivAt.comp wM hf0_ev.hasFDerivAt
              have hre_fd : (fderiv ℝ (fun y ↦ f₀.inChart eW heW y ![]) wM ξM).re =
                  fderiv ℝ (fun y ↦ (f₀.inChart eW heW y ![]).re - c_const) wM ξM := by
                have hsub := hcomp.sub_const c_const
                exact (congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℝ ↦ L ξM) hsub.fderiv).symm
              rw [hre_fd]
              have hev : (fun y ↦ (f₀.inChart eW heW y ![]).re - c_const) =ᶠ[𝓝 wM]
                  fun y ↦ if hy : eM.symm y ∈ Wij i j then ψij ⟨eM.symm y, hy⟩ else 0 := by
                filter_upwards [eW.open_target.mem_nhds hwM_W] with y hy
                have hy2 : eM.symm y ∈ Wij i j := ((opensChart_target_iff x y).mp hy).2
                have hsym_eq : eW.symm y = ⟨eM.symm y, hy2⟩ :=
                  Subtype.ext (opensChart_symm_val x hy)
                simp only [hy2, ↓reduceDIte, ψij]
                rw [← hsym_eq, hψraw_chart eW heW y hy]
              rw [hev.fderiv_eq]
            have hRHS_M : (adiff.inChart eW heW wM ![ξM]).re =
                -((1 : ℝ) / 4) * fderiv ℝ (fun y ↦ φ_wt i (eM.symm y) - φ_wt j (eM.symm y)) wM
                  (Complex.I • ξM) := by
              let xi : C.cover i := ⟨x.val, x.prop.1⟩
              let xj : C.cover j := ⟨x.val, x.prop.2⟩
              let eUi := chartAt (Fin d → ℂ) xi
              let eUj := chartAt (Fin d → ℂ) xj
              have heUi : eUi ∈ atlas (Fin d → ℂ) (C.cover i) := chart_mem_atlas _ _
              have heUj : eUj ∈ atlas (Fin d → ℂ) (C.cover j) := chart_mem_atlas _ _
              have heW_wM : (eW.symm wM).val = x.val := by
                rw [opensChart_symm_val x hwM_W, eM.left_inv (mem_chart_source _ _)]
              have hsrc_i : (incL i j).toFun (eW.symm wM) ∈ eUi.source := by
                have heq : (incL i j).toFun (eW.symm wM) = xi := Subtype.ext heW_wM
                rw [heq]; exact mem_chart_source (Fin d → ℂ) xi
              have hsrc_j : (incR i j).toFun (eW.symm wM) ∈ eUj.source := by
                have heq : (incR i j).toFun (eW.symm wM) = xj := Subtype.ext heW_wM
                rw [heq]; exact mem_chart_source (Fin d → ℂ) xj
              dsimp only [adiff]
              change ((realCInfPullbackForm (incL i j) 1 (aForm i)).inChart eW heW wM ![ξM] -
                (realCInfPullbackForm (incR i j) 1 (aForm j)).inChart eW heW wM ![ξM]).re = _
              rw [realCInfPullbackForm_inChart_of_mem (incL i j) (aForm i) heW heUi hwM_W hsrc_i,
                realCInfPullbackForm_inChart_of_mem (incR i j) (aForm j) heW heUj hwM_W hsrc_j]
              have hev_id_i : (eUi ∘ (incL i j).toFun ∘ eW.symm) =ᶠ[𝓝 wM] id := by
                filter_upwards [eW.open_target.mem_nhds hwM_W] with y hy
                change eM (eW.symm y).val = y
                rw [opensChart_symm_val x hy, eM.right_inv ((opensChart_target_iff x y).mp hy).1]
              have hev_id_j : (eUj ∘ (incR i j).toFun ∘ eW.symm) =ᶠ[𝓝 wM] id := by
                filter_upwards [eW.open_target.mem_nhds hwM_W] with y hy
                change eM (eW.symm y).val = y
                rw [opensChart_symm_val x hy, eM.right_inv ((opensChart_target_iff x y).mp hy).1]
              have hpt_i : eUi ((incL i j).toFun (eW.symm wM)) = wM := by
                change eM (eW.symm wM).val = wM
                rw [heW_wM]
              have hpt_j : eUj ((incR i j).toFun (eW.symm wM)) = wM := by
                change eM (eW.symm wM).val = wM
                rw [heW_wM]
              rw [hev_id_i.fderiv_eq, hev_id_j.fderiv_eq, fderiv_id, hpt_i, hpt_j]
              have hwUi_amb : wM ∈ eM.target ∩ eM.symm ⁻¹' (C.cover i : Set M) :=
                ⟨hwM_t, by
                  change eM.symm (eM x.val) ∈ C.cover i
                  rw [eM.left_inv (mem_chart_source _ _)]; exact x.prop.1⟩
              have hwUj_amb : wM ∈ eM.target ∩ eM.symm ⁻¹' (C.cover j : Set M) :=
                ⟨hwM_t, by
                  change eM.symm (eM x.val) ∈ C.cover j
                  rw [eM.left_inv (mem_chart_source _ _)]; exact x.prop.2⟩
              have hwUi : wM ∈ eUi.target := (opensChart_target_iff xi wM).mpr hwUi_amb
              have hwUj : wM ∈ eUj.target := (opensChart_target_iff xj wM).mpr hwUj_amb
              have hai_val : (aForm i).inChart eUi heUi wM ![ξM] =
                  ((-((1 : ℝ) / 4) * fderiv ℝ (φ_wt i ∘ eM.symm) wM (Complex.I • ξM) : ℝ) : ℂ) := by
                have hite : (aForm i).inChart eUi heUi wM =
                    localChernConn (fun y ↦ φ_wt i (eUi.symm y).val) wM := by
                  change (if wM ∈ eUi.target then _ else 0) = _; simp [hwUi]
                rw [hite, localChernConn_apply, Matrix.cons_val_zero]
                have hev_φi : (fun y ↦ φ_wt i (eUi.symm y).val) =ᶠ[𝓝 wM] φ_wt i ∘ eM.symm := by
                  filter_upwards [eUi.open_target.mem_nhds hwUi] with y hy
                  change φ_wt i (eUi.symm y).val = φ_wt i (eM.symm y)
                  rw [opensChart_symm_val xi hy]
                rw [hev_φi.fderiv_eq]
              have haj_val : (aForm j).inChart eUj heUj wM ![ξM] =
                  ((-((1 : ℝ) / 4) * fderiv ℝ (φ_wt j ∘ eM.symm) wM (Complex.I • ξM) : ℝ) : ℂ) := by
                have hite : (aForm j).inChart eUj heUj wM =
                    localChernConn (fun y ↦ φ_wt j (eUj.symm y).val) wM := by
                  change (if wM ∈ eUj.target then _ else 0) = _; simp [hwUj]
                rw [hite, localChernConn_apply, Matrix.cons_val_zero]
                have hev_φj : (fun y ↦ φ_wt j (eUj.symm y).val) =ᶠ[𝓝 wM] φ_wt j ∘ eM.symm := by
                  filter_upwards [eUj.open_target.mem_nhds hwUj] with y hy
                  change φ_wt j (eUj.symm y).val = φ_wt j (eM.symm y)
                  rw [opensChart_symm_val xj hy]
                rw [hev_φj.fderiv_eq]
              have hcomp_id : (ContinuousLinearMap.id ℝ (Fin d → ℂ)) ∘ ![ξM] = ![ξM] := rfl
              simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_id,
                hai_val, haj_val, Complex.sub_re, Complex.ofReal_re]
              have hdi : DifferentiableAt ℝ (φ_wt i ∘ eM.symm) wM :=
                ((hφ_wt_smooth i eM heM).contDiffAt
                  ((eM.isOpen_inter_preimage_symm (C.cover i).isOpen).mem_nhds
                    hwUi_amb)).differentiableAt (by simp)
              have hdj : DifferentiableAt ℝ (φ_wt j ∘ eM.symm) wM :=
                ((hφ_wt_smooth j eM heM).contDiffAt
                  ((eM.isOpen_inter_preimage_symm (C.cover j).isOpen).mem_nhds
                    hwUj_amb)).differentiableAt (by simp)
              have hsub_fd : fderiv ℝ (fun y ↦ φ_wt i (eM.symm y) - φ_wt j (eM.symm y)) wM
                  (Complex.I • ξM) =
                  fderiv ℝ (φ_wt i ∘ eM.symm) wM (Complex.I • ξM) -
                    fderiv ℝ (φ_wt j ∘ eM.symm) wM (Complex.I • ξM) := by
                change fderiv ℝ ((φ_wt i ∘ eM.symm) - (φ_wt j ∘ eM.symm)) wM (Complex.I • ξM) = _
                rw [(hdi.hasFDerivAt.sub hdj.hasFDerivAt).fderiv, _root_.sub_apply]
              rw [hsub_fd]; ring
            have hM_eq : fderiv ℝ (fun y ↦ if hy : eM.symm y ∈ Wij i j then
                  ψij ⟨eM.symm y, hy⟩ else 0) wM ξM =
                -((1 : ℝ) / 4) * fderiv ℝ (fun y ↦ φ_wt i (eM.symm y) - φ_wt j (eM.symm y)) wM
                  (Complex.I • ξM) := hLHS_M.symm.trans (h1.trans hRHS_M)
            -- Pull back from `eM` to `e` via chain rule along `e.symm.trans eM`!
            have hopen_tr := (e.symm.trans eM).open_source
            let VM : Set (Fin d → ℂ) := eM.target ∩ eM.symm ⁻¹' (Wij i j : Set M)
            have hwM_VM : wM ∈ VM := ⟨hwM_t, by
              change eM.symm (eM x.val) ∈ Wij i j
              rw [eM.left_inv (mem_chart_source _ _)]; exact x.prop⟩
            have hVM_open : IsOpen VM := eM.isOpen_inter_preimage_symm (Wij i j).isOpen
            have hψM_diff : DifferentiableAt ℝ
                (fun y ↦ if hy : eM.symm y ∈ Wij i j then ψij ⟨eM.symm y, hy⟩ else 0) wM :=
              ((hψij_cd eM heM).contDiffAt (hVM_open.mem_nhds hwM_VM)).differentiableAt (by simp)
            have hVM_i : VM ⊆ eM.target ∩ eM.symm ⁻¹' (C.cover i : Set M) :=
              fun y hy ↦ ⟨hy.1, hy.2.1⟩
            have hVM_j : VM ⊆ eM.target ∩ eM.symm ⁻¹' (C.cover j : Set M) :=
              fun y hy ↦ ⟨hy.1, hy.2.2⟩
            have hφM_diff : DifferentiableAt ℝ
                (fun y ↦ φ_wt i (eM.symm y) - φ_wt j (eM.symm y)) wM :=
              ((((hφ_wt_smooth i eM heM).mono hVM_i).sub
                ((hφ_wt_smooth j eM heM).mono hVM_j)).contDiffAt
                (hVM_open.mem_nhds hwM_VM)).differentiableAt (by simp)
            have hev_ψ_pb :
                (fun y ↦ if hy : e.symm y ∈ Wij i j then ψij ⟨e.symm y, hy⟩ else 0) =ᶠ[𝓝 w]
                (fun z ↦ if hz : eM.symm z ∈ Wij i j then ψij ⟨eM.symm z, hz⟩ else 0) ∘
                  (e.symm.trans eM) := by
              filter_upwards [hopen_tr.mem_nhds hmem_tr] with y hy
              have hinv : eM.symm ((e.symm.trans eM) y) = e.symm y := eM.left_inv hy.2
              change (if _ : e.symm y ∈ Wij i j then _ else 0) =
                if _ : eM.symm ((e.symm.trans eM) y) ∈ Wij i j then _ else 0
              simp only [hinv]
            have hev_φ_pb :
                (fun y ↦ φ_wt i (e.symm y) - φ_wt j (e.symm y)) =ᶠ[𝓝 w]
                (fun z ↦ φ_wt i (eM.symm z) - φ_wt j (eM.symm z)) ∘ (e.symm.trans eM) := by
              filter_upwards [hopen_tr.mem_nhds hmem_tr] with y hy
              have hinv : eM.symm ((e.symm.trans eM) y) = e.symm y := eM.left_inv hy.2
              change φ_wt i (e.symm y) - φ_wt j (e.symm y) =
                φ_wt i (eM.symm ((e.symm.trans eM) y)) - φ_wt j (eM.symm ((e.symm.trans eM) y))
              rw [hinv]
            rw [hev_ψ_pb.fderiv_eq, hev_φ_pb.fderiv_eq, fderiv_comp w hψM_diff hτ_diffR,
              fderiv_comp w hφM_diff hτ_diffR, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, hτ_I]
            exact hM_eq
          exact ⟨rij, ψij, fun h ↦ absurd h hij, hrij, hψij_cd, hψij_fd, hψij_eq⟩
        · refine ⟨0, fun x ↦ (hne_ij ⟨x.val, x.prop⟩).elim, fun h ↦ absurd h hij,
            funext fun σ ↦ by
              let x0 : Wij i j := ptOfSimplex0 ((TopCat.toSSet.obj (TopCat.of (Wij i j))).δ 0 σ)
              exact (hne_ij ⟨x0.val, x0.prop⟩).elim,
            fun e _ w hw ↦ (hne_ij ⟨e.symm w, hw.2⟩).elim,
            fun e _ w _ hwij _ ↦ (hne_ij ⟨e.symm w, hwij⟩).elim,
            fun x ↦ (hne_ij ⟨x.val, x.prop⟩).elim⟩
    let r_coch : ∀ i j : Fin r, SingularCochain (TopCat.of (Wij i j)) 0 :=
      fun i j ↦ (hpair_ex i j).choose
    let ψ_fn : ∀ i j : Fin r, Wij i j → ℝ := fun i j ↦ (hpair_ex i j).choose_spec.choose
    have hpair_diag : ∀ i : Fin r, r_coch i i = 0 ∧ ψ_fn i i = 0 :=
      fun i ↦ (hpair_ex i i).choose_spec.choose_spec.1 rfl
    have hr_d : ∀ i j : Fin r, singularCoboundary (TopCat.of (Wij i j)) 0 (r_coch i j) =
        singularCochainPullback (incLTop i j) 1 (γ i) -
          singularCochainPullback (incRTop i j) 1 (γ j) :=
      fun i j ↦ (hpair_ex i j).choose_spec.choose_spec.2.1
    have hψ_cd : ∀ (i j : Fin r) (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (_he : e ∈ atlas (Fin d → ℂ) M),
        ContDiffOn ℝ ∞ (fun w ↦ if hw : e.symm w ∈ Wij i j then ψ_fn i j ⟨e.symm w, hw⟩ else 0)
          (e.target ∩ e.symm ⁻¹' (Wij i j : Set M)) :=
      fun i j ↦ (hpair_ex i j).choose_spec.choose_spec.2.2.1
    have hψ_fd : ∀ (i j : Fin r) (e : OpenPartialHomeomorph M (Fin d → ℂ))
        (_he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ) (_hw : w ∈ e.target)
        (_hwij : e.symm w ∈ Wij i j) (ξ : Fin d → ℂ),
        fderiv ℝ (fun y ↦ if hy : e.symm y ∈ Wij i j then ψ_fn i j ⟨e.symm y, hy⟩ else 0) w ξ =
          -((1 : ℝ) / 4) * fderiv ℝ (fun y ↦ φ_wt i (e.symm y) - φ_wt j (e.symm y)) w
            (Complex.I • ξ) :=
      fun i j ↦ (hpair_ex i j).choose_spec.choose_spec.2.2.2.1
    have hψ_rel : ∀ (i j : Fin r) (x : Wij i j),
        ψ_fn i j x = lam i ⟨x.val, x.prop.1⟩ - lam j ⟨x.val, x.prop.2⟩ +
          Real.pi * (r_coch i j (ptContSimplex0 (Wij i j) x) : ℝ) :=
      fun i j ↦ (hpair_ex i j).choose_spec.choose_spec.2.2.2.2
    -- Step 4: On each triple overlap `W_{ijk} = U_i ∩ U_j ∩ U_k`, `r_{ij} + r_{jk} - r_{ik}` is
    -- a constant rational number `q i j k : ℚ`! Clear all denominators with `m := ∏ (q i j k).den`!
    have hq_ex : ∀ i j k : Fin r, ∃ q : ℚ,
        ∀ (x : M) (hi : x ∈ C.cover i) (hj : x ∈ C.cover j) (hk : x ∈ C.cover k),
          ψ_fn i j ⟨x, hi, hj⟩ + ψ_fn j k ⟨x, hj, hk⟩ - ψ_fn i k ⟨x, hi, hk⟩ =
            Real.pi * (q : ℝ) := by
      intro i j k
      let Wijk : Opens M := C.cover i ⊓ (C.cover j ⊓ C.cover k)
      by_cases hne_ijk : ((Wijk : Opens M) : Set M).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne_ijk
        have hW : IsChartConvexOpen d M Wijk := by
          have hinf : ({i, j, k} : Finset (Fin r)).inf C.cover = Wijk := by
            rw [Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
          rw [← hinf]
          exact C.good.2 {i, j, k} (Finset.insert_nonempty i {j, k})
            (by rw [hinf]; exact ⟨z₀, hz₀⟩)
        let incIJ : TopCat.of Wijk ⟶ TopCat.of (Wij i j) :=
          TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.prop.1, x.prop.2.1⟩,
            Continuous.subtype_mk continuous_subtypeVal _⟩
        let incJK : TopCat.of Wijk ⟶ TopCat.of (Wij j k) :=
          TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.prop.2.1, x.prop.2.2⟩,
            Continuous.subtype_mk continuous_subtypeVal _⟩
        let incIK : TopCat.of Wijk ⟶ TopCat.of (Wij i k) :=
          TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.prop.1, x.prop.2.2⟩,
            Continuous.subtype_mk continuous_subtypeVal _⟩
        let r3 : SingularCochain (TopCat.of Wijk) 0 :=
          singularCochainPullback incIJ 0 (r_coch i j) +
            singularCochainPullback incJK 0 (r_coch j k) -
            singularCochainPullback incIK 0 (r_coch i k)
        have hr3_cl : singularCoboundary (TopCat.of Wijk) 0 r3 = 0 := by
          dsimp only [r3]
          rw [map_sub, map_add, singularCoboundary_pullback, singularCoboundary_pullback,
            singularCoboundary_pullback, hr_d i j, hr_d j k, hr_d i k]
          funext σ
          have hEq_i : (TopCat.toSSet.map (incLTop i j)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incIJ).app (op ⦋1⦌) σ) =
              (TopCat.toSSet.map (incLTop i k)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incIK).app (op ⦋1⦌) σ) :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          have hEq_j : (TopCat.toSSet.map (incRTop i j)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incIJ).app (op ⦋1⦌) σ) =
              (TopCat.toSSet.map (incLTop j k)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incJK).app (op ⦋1⦌) σ) :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          have hEq_k : (TopCat.toSSet.map (incRTop j k)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incJK).app (op ⦋1⦌) σ) =
              (TopCat.toSSet.map (incRTop i k)).app (op ⦋1⦌)
                ((TopCat.toSSet.map incIK).app (op ⦋1⦌) σ) :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          change (γ i _ - γ j _) + (γ j _ - γ k _) - (γ i _ - γ k _) = 0
          rw [hEq_i, hEq_j, hEq_k]; ring
        refine ⟨r3 (ptContSimplex0 Wijk ⟨z₀, hz₀⟩), fun x hi hj hk ↦ ?_⟩
        have hconst := singularCochain0_const_of_coboundary_zero hW hr3_cl ⟨z₀, hz₀⟩
          ⟨x, hi, hj, hk⟩
        rw [hψ_rel i j ⟨x, hi, hj⟩, hψ_rel j k ⟨x, hj, hk⟩, hψ_rel i k ⟨x, hi, hk⟩]
        have hr3_val : (r3 (ptContSimplex0 Wijk ⟨x, hi, hj, hk⟩) : ℝ) =
            (r_coch i j (ptContSimplex0 (Wij i j) ⟨x, hi, hj⟩) : ℝ) +
              (r_coch j k (ptContSimplex0 (Wij j k) ⟨x, hj, hk⟩) : ℝ) -
              (r_coch i k (ptContSimplex0 (Wij i k) ⟨x, hi, hk⟩) : ℝ) := by
          have h1 : (TopCat.toSSet.map incIJ).app (op ⦋0⦌)
              (ptContSimplex0 Wijk ⟨x, hi, hj, hk⟩) = ptContSimplex0 (Wij i j) ⟨x, hi, hj⟩ :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          have h2 : (TopCat.toSSet.map incJK).app (op ⦋0⦌)
              (ptContSimplex0 Wijk ⟨x, hi, hj, hk⟩) = ptContSimplex0 (Wij j k) ⟨x, hj, hk⟩ :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          have h3 : (TopCat.toSSet.map incIK).app (op ⦋0⦌)
              (ptContSimplex0 Wijk ⟨x, hi, hj, hk⟩) = ptContSimplex0 (Wij i k) ⟨x, hi, hk⟩ :=
            (TopCat.toSSetObjEquiv _ _).injective (by ext t; rfl)
          change ((r_coch i j _ + r_coch j k _ - r_coch i k _ : ℚ) : ℝ) = _
          rw [h1, h2, h3]; push_cast; rfl
        rw [← hconst, hr3_val]
        ring
      · exact ⟨0, fun x hi hj hk ↦ (hne_ijk ⟨x, hi, hj, hk⟩).elim⟩
    let q_ijk : Fin r → Fin r → Fin r → ℚ := fun i j k ↦ (hq_ex i j k).choose
    have hq_eq : ∀ i j k x (hi : x ∈ C.cover i) (hj : x ∈ C.cover j) (hk : x ∈ C.cover k),
        ψ_fn i j ⟨x, hi, hj⟩ + ψ_fn j k ⟨x, hj, hk⟩ - ψ_fn i k ⟨x, hi, hk⟩ =
          Real.pi * (q_ijk i j k : ℝ) := fun i j k ↦ (hq_ex i j k).choose_spec
    let m : ℕ := ∏ i : Fin r, ∏ j : Fin r, ∏ k : Fin r, (q_ijk i j k).den
    have hm_pos : 0 < m :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦
        (q_ijk i j k).den_pos
    have hm_int : ∀ i j k : Fin r,
        ∃ n : ℤ, ((m : ℝ) * (q_ijk i j k : ℝ)) = (n : ℝ) := fun i j k ↦ by
      have hdvd : (q_ijk i j k).den ∣ m := by
        have h1 : (q_ijk i j k).den ∣ ∏ k' : Fin r, (q_ijk i j k').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
        have h2 : (∏ k' : Fin r, (q_ijk i j k').den) ∣
            ∏ j' : Fin r, ∏ k' : Fin r, (q_ijk i j' k').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have h3 : (∏ j' : Fin r, ∏ k' : Fin r, (q_ijk i j' k').den) ∣ m :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        exact h1.trans (h2.trans h3)
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(c : ℤ) * (q_ijk i j k).num, ?_⟩
      have hq_def : (q_ijk i j k : ℝ) = ((q_ijk i j k).num : ℝ) / ((q_ijk i j k).den : ℝ) :=
        Rat.cast_def (q_ijk i j k)
      have hden_ne : ((q_ijk i j k).den : ℝ) ≠ 0 := by exact_mod_cast (q_ijk i j k).den_pos.ne'
      rw [hc, hq_def]
      push_cast
      field_simp [hden_ne]
    -- Step 5: Construct the Hermitian holomorphic line bundle `L` with
    -- `g_{ij}(x) = exp((m/2)(φ_i - φ_j) + 2 i m ψ_{ij})` and `weight i = m · φ_i`!
    let h_exp : Fin r → Fin r → M → ℂ := fun i j x ↦
      if hx : x ∈ Wij i j then
        ((((m : ℝ) / 2) * (φ_wt i x - φ_wt j x) : ℝ) : ℂ) +
          Complex.I * (((2 * (m : ℝ) * ψ_fn i j ⟨x, hx⟩ : ℝ) : ℂ))
      else 0
    let L : HermHolLineBundle d M :=
      { numOpens := r
        cover := C.cover
        covers := fun x ↦ by
          have hx : x ∈ (Finset.univ.sup C.cover : Opens M) := by rw [C.good.1]; trivial
          obtain ⟨i, _, hi⟩ := (mem_finset_sup_opens_26b Finset.univ C.cover x).mp hx
          exact ⟨i, hi⟩
        trans := fun i j x ↦ Complex.exp (h_exp i j x)
        trans_hol := fun i j e he ↦ by
          let V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (Wij i j : Set M)
          have hV_open : IsOpen V := e.isOpen_inter_preimage_symm (Wij i j).isOpen
          have hV_i : V ⊆ e.target ∩ e.symm ⁻¹' (C.cover i : Set M) := fun w hw ↦ ⟨hw.1, hw.2.1⟩
          have hV_j : V ⊆ e.target ∩ e.symm ⁻¹' (C.cover j : Set M) := fun w hw ↦ ⟨hw.1, hw.2.2⟩
          have hu_cd : ContDiffOn ℝ ∞
              (fun w ↦ ((m : ℝ) / 2) * (φ_wt i (e.symm w) - φ_wt j (e.symm w))) V :=
            contDiffOn_const.mul
              (((hφ_wt_smooth i e he).mono hV_i).sub ((hφ_wt_smooth j e he).mono hV_j))
          have hv_cd : ContDiffOn ℝ ∞
              (fun w ↦ 2 * (m : ℝ) *
                (if hw : e.symm w ∈ Wij i j then ψ_fn i j ⟨e.symm w, hw⟩ else 0)) V :=
            contDiffOn_const.mul (hψ_cd i j e he)
          have hh_cdR : ContDiffOn ℝ ∞ (h_exp i j ∘ e.symm) V := by
            have hcd := (Complex.ofRealCLM.contDiff.comp_contDiffOn hu_cd).add
              ((contDiffOn_const (c := Complex.I)).mul
                (Complex.ofRealCLM.contDiff.comp_contDiffOn hv_cd))
            exact hcd.congr fun w hw ↦ by
              have hw2 : e.symm w ∈ Wij i j := hw.2
              change h_exp i j (e.symm w) = Complex.ofRealCLM _ + Complex.I * Complex.ofRealCLM _
              simp only [h_exp, hw2, ↓reduceDIte, Complex.ofRealCLM_apply]
          have hh_I : ∀ w ∈ V, ∀ ξ : Fin d → ℂ,
              fderiv ℝ (h_exp i j ∘ e.symm) w (Complex.I • ξ) =
                Complex.I • fderiv ℝ (h_exp i j ∘ e.symm) w ξ := by
            intro w hw ξ
            let ufn : (Fin d → ℂ) → ℝ :=
              fun y ↦ ((m : ℝ) / 2) * (φ_wt i (e.symm y) - φ_wt j (e.symm y))
            let vfn : (Fin d → ℂ) → ℝ :=
              fun y ↦ 2 * (m : ℝ) *
                (if hy : e.symm y ∈ Wij i j then ψ_fn i j ⟨e.symm y, hy⟩ else 0)
            have hu_diff : DifferentiableAt ℝ ufn w :=
              (hu_cd.contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
            have hv_diff : DifferentiableAt ℝ vfn w :=
              (hv_cd.contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
            have hφ_diff : DifferentiableAt ℝ (fun y ↦ φ_wt i (e.symm y) - φ_wt j (e.symm y)) w :=
              ((((hφ_wt_smooth i e he).mono hV_i).sub
                ((hφ_wt_smooth j e he).mono hV_j)).contDiffAt
                (hV_open.mem_nhds hw)).differentiableAt (by simp)
            have hψ_diff : DifferentiableAt ℝ
                (fun y ↦ if hy : e.symm y ∈ Wij i j then ψ_fn i j ⟨e.symm y, hy⟩ else 0) w :=
              ((hψ_cd i j e he).contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
            have hCR : ∀ η : Fin d → ℂ, fderiv ℝ vfn w η = -fderiv ℝ ufn w (Complex.I • η) := by
              intro η
              have hv1 := (hψ_diff.hasFDerivAt.const_mul (2 * (m : ℝ))).fderiv
              have hu1 := (hφ_diff.hasFDerivAt.const_mul ((m : ℝ) / 2)).fderiv
              change fderiv ℝ (fun y ↦ (2 * (m : ℝ)) * _) w η =
                -fderiv ℝ (fun y ↦ ((m : ℝ) / 2) * _) w (Complex.I • η)
              rw [hv1, hu1, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
                hψ_fd i j e he w hw.1 hw.2 η]
              ring
            have hev_h : (h_exp i j ∘ e.symm) =ᶠ[𝓝 w]
                fun y ↦ (ufn y : ℂ) + Complex.I * (vfn y : ℂ) := by
              filter_upwards [hV_open.mem_nhds hw] with y hy
              have hy2 : e.symm y ∈ Wij i j := hy.2
              simp only [Function.comp_apply, h_exp, hy2, ↓reduceDIte, ufn, vfn]
            have hfd_h : ∀ η : Fin d → ℂ, fderiv ℝ (h_exp i j ∘ e.symm) w η =
                (fderiv ℝ ufn w η : ℂ) + Complex.I * (fderiv ℝ vfn w η : ℂ) := fun η ↦ by
              have h1 := Complex.ofRealCLM.hasFDerivAt.comp w hu_diff.hasFDerivAt
              have h2 := (Complex.ofRealCLM.hasFDerivAt.comp w hv_diff.hasFDerivAt).const_mul
                Complex.I
              rw [hev_h.fderiv_eq]
              change fderiv ℝ ((Complex.ofRealCLM ∘ ufn) +
                fun y ↦ Complex.I * (Complex.ofRealCLM ∘ vfn) y) w η = _
              rw [(h1.add h2).fderiv]
              simp [smul_eq_mul]
            have hII : Complex.I • (Complex.I • ξ) = -ξ := by
              ext k; change Complex.I * (Complex.I * ξ k) = -(ξ k)
              rw [← mul_assoc, Complex.I_mul_I]; ring
            rw [hfd_h (Complex.I • ξ), hfd_h ξ, hCR (Complex.I • ξ), hCR ξ, hII, map_neg,
              neg_neg]
            change _ = Complex.I * _
            push_cast
            linear_combination ((fderiv ℝ ufn w (Complex.I • ξ) : ℂ)) * Complex.I_mul_I
          have hh_cdC : ContDiffOn ℂ ∞ (h_exp i j ∘ e.symm) V :=
            contDiffOn_complex_infty_of_real_I_linear hV_open hh_cdR hh_I
          have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
          exact hexp.contDiffOn.comp hh_cdC (fun _ _ ↦ Set.mem_univ _)
        trans_ne_zero := fun _ _ {_} _ _ ↦ Complex.exp_ne_zero _
        trans_self := fun i {x} hi ↦ by
          have hmem : x ∈ Wij i i := ⟨hi, hi⟩
          simp only [h_exp, hmem, ↓reduceDIte, sub_self, mul_zero, Complex.ofReal_zero,
            (hpair_diag i).2, Pi.zero_apply, zero_add, Complex.exp_zero]
        trans_cocycle := fun i j k {x} hi hj hk ↦ by
          rw [← Complex.exp_add]
          have hij : x ∈ Wij i j := ⟨hi, hj⟩
          have hjk : x ∈ Wij j k := ⟨hj, hk⟩
          have hik : x ∈ Wij i k := ⟨hi, hk⟩
          obtain ⟨n, hn⟩ := hm_int i j k
          have hsum : h_exp i j x + h_exp j k x =
              h_exp i k x + (n : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [h_exp, hij, hjk, hik, ↓reduceDIte]
            have hψ3 := hq_eq i j k x hi hj hk
            have h2m : 2 * (m : ℝ) * (ψ_fn i j ⟨x, hi, hj⟩ + ψ_fn j k ⟨x, hj, hk⟩ -
                ψ_fn i k ⟨x, hi, hk⟩) = 2 * Real.pi * (n : ℝ) := by
              rw [hψ3, show 2 * (m : ℝ) * (Real.pi * (q_ijk i j k : ℝ)) =
                2 * Real.pi * ((m : ℝ) * (q_ijk i j k : ℝ)) by ring, hn]
            have h2mC : (((2 * (m : ℝ) * ψ_fn i j ⟨x, hi, hj⟩ +
                2 * (m : ℝ) * ψ_fn j k ⟨x, hj, hk⟩ -
                2 * (m : ℝ) * ψ_fn i k ⟨x, hi, hk⟩ : ℝ) : ℂ)) =
                2 * (Real.pi : ℂ) * (n : ℂ) := by
              have hEq : 2 * (m : ℝ) * ψ_fn i j ⟨x, hi, hj⟩ +
                  2 * (m : ℝ) * ψ_fn j k ⟨x, hj, hk⟩ -
                  2 * (m : ℝ) * ψ_fn i k ⟨x, hi, hk⟩ = 2 * Real.pi * (n : ℝ) := by
                linarith
              rw [hEq]; push_cast; rfl
            push_cast at h2mC ⊢
            linear_combination Complex.I * h2mC
          rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        weight := fun i x ↦ (m : ℝ) * φ_wt i x
        weight_smooth := fun i e he ↦ contDiffOn_const.mul (hφ_wt_smooth i e he)
        metric_compat := fun i j {x} hi hj ↦ by
          have hij : x ∈ Wij i j := ⟨hi, hj⟩
          have hns : Complex.normSq (Complex.exp (h_exp i j x)) =
              Real.exp ((m : ℝ) * φ_wt i x - (m : ℝ) * φ_wt j x) := by
            rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_natCast_mul]
            congr 1
            simp only [h_exp, hij, ↓reduceDIte, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
            ring
          rw [hns, ← Real.exp_add]
          congr 1; ring }
    -- Verify `L.curvatureForm = (m : ℂ) • Θ₀` identically!
    have hcurv_eq : L.curvatureForm = (m : ℂ) • Θ₀ := by
      apply CInfDifferentialForm.ext; intro e he w
      by_cases hw : w ∈ e.target
      · obtain ⟨i, hi⟩ := L.covers (e.symm w)
        rw [L.curvatureForm_inChart_of_mem he i hw hi, CInfDifferentialForm.inChart_smul]
        have hwt_eq : (L.weight i ∘ e.symm) = fun y ↦ (m : ℝ) * (φ_wt i ∘ e.symm) y := rfl
        rw [hwt_eq, extDeriv_localChernConn_const_mul
          (e.isOpen_inter_preimage_symm (C.cover i).isOpen) (m : ℝ) (hφ_wt_smooth i e he) ⟨hw, hi⟩]
        congr 1
        -- Show `extDeriv (localChernConn (φ_wt i ∘ e.symm)) w = Θ₀.inChart e he w`:
        have hmem_tr : w ∈ (e.symm.trans (C.chart i)).source :=
          ⟨hw, (polydiscCover_mem_source_and_ball C i hi).1⟩
        have htr_hol : ContDiffOn ℂ ω (e.symm.trans (C.chart i))
            (e.symm.trans (C.chart i)).source := by
          intro z hz
          have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))).compatible he
            (C.chart_mem i)).1 z ⟨by simpa using hz, ⟨z, rfl⟩⟩
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Set.preimage_id, Set.inter_univ] using hmem
        have hW_open : IsOpen (e.target ∩ e.symm ⁻¹' (C.cover i : Set M)) :=
          e.isOpen_inter_preimage_symm (C.cover i).isOpen
        have hev_conn : localChernConn (φ_wt i ∘ e.symm) =ᶠ[𝓝 w]
            fun y ↦
              (localChernConn (Φ_loc i) ((e.symm.trans (C.chart i)) y)).compContinuousLinearMap
                (fderiv ℝ (e.symm.trans (C.chart i)) y) := by
          filter_upwards [hW_open.mem_nhds ⟨hw, hi⟩] with y hy
          have hev_φ : (φ_wt i ∘ e.symm) =ᶠ[𝓝 y] (Φ_loc i) ∘ (e.symm.trans (C.chart i)) := by
            filter_upwards [hW_open.mem_nhds hy] with q hq
            have hqi : e.symm q ∈ C.cover i := hq.2
            exact ite_eq_left_iff.mpr fun h ↦ absurd hqi h
          have hconn_eq : localChernConn (φ_wt i ∘ e.symm) y =
              localChernConn ((Φ_loc i) ∘ (e.symm.trans (C.chart i))) y := by
            ext v; rw [localChernConn_apply, localChernConn_apply, hev_φ.fderiv_eq]
          rw [hconn_eq]
          exact localChernConn_comp_holomorphic
            ((htr_hol.contDiffAt ((e.symm.trans (C.chart i)).open_source.mem_nhds
              ⟨hy.1, (polydiscCover_mem_source_and_ball C i hy.2).1⟩)).differentiableAt (by simp))
            (((hΦ_cd i).differentiable (by simp)).differentiableAt)
        have hconn_diff : DifferentiableAt ℝ (localChernConn (Φ_loc i))
            ((e.symm.trans (C.chart i)) w) :=
          ((contDiffOn_localChernConn isOpen_univ (hΦ_cd i).contDiffOn).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
        have hτ_cdR : ContDiffAt ℝ ∞ (e.symm.trans (C.chart i)) w :=
          ((htr_hol.contDiffAt ((e.symm.trans (C.chart i)).open_source.mem_nhds
            hmem_tr)).restrict_scalars ℝ).of_le (by simp)
        rw [hev_conn.extDeriv_eq, extDeriv_pullback hconn_diff hτ_cdR (by simp),
          hΦ_eq i ((e.symm.trans (C.chart i)) w) (polydiscCover_mem_source_and_ball C i hi).2,
          Θ₀.pullback_compat e he (C.chart i) (C.chart_mem i) w hmem_tr]
      · rw [L.curvatureForm.zero_outside e he w hw, CInfDifferentialForm.inChart_smul,
          Θ₀.zero_outside e he w hw, smul_zero]
    refine ⟨m, hm_pos, L, ?_⟩
    have hcls_eq : cinfDeRhamClass L.curvatureForm L.curvatureForm_closed =
        (m : ℂ) • cinfDeRhamClass Θ₀ hΘ₀_cl := by
      change (Submodule.Quotient.mk _ : CInfDeRhamCohomology d M 2) =
        (m : ℂ) • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      congr 1; exact Subtype.ext hcurv_eq
    have hcmplx : complexificationMap _ ((m : ℚ) • α) = (m : ℂ) • complexificationMap _ α := by
      change (1 : ℂ) ⊗ₜ[ℚ] ((m : ℚ) • α) = (m : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] α)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        Rat.smul_def, smul_eq_mul]; simp
    rw [hcls_eq, map_smul, hΘ₀_sm, hcmplx, map_smul, smul_comm]
  · -- Empty variety case (`IsEmpty M`): `SmoothSingularCohomology d M 2` is a `Subsingleton`!
    refine ⟨1, Nat.zero_lt_one, HermHolLineBundle.trivial d M, ?_⟩
    have : Subsingleton (SmoothSingularCohomology d M 2) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨⟨fx, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨fy, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      congr 1; apply Subtype.ext; funext σ
      exact (hne ⟨ptOfSimplex0 ((TopCat.toSSet.obj (TopCat.of M)).δ 0
        ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ.val))⟩).elim
    exact Subsingleton.elim _ _

end CechDeRhamSingularZigZag

end HodgeConjecture.Cohomology
