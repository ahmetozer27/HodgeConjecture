/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Phase 22B: Euclidean `λ`-Weighted Fourier–Sobolev Spaces, Rellich–Kondrachov Compactness,
# and All-Order Variable-Coefficient Interior Elliptic Regularity

This self-contained module (depending solely on Mathlib4) builds the analytical PDE engine
on `ℝ^m` (`EucSpace m := EuclideanSpace ℝ (Fin m)`) with finite-dimensional complex Hilbert
fibers `V`:

1. **`λ`-Weighted Fourier–Sobolev Hilbert Spaces (`SobolevH m V s lam`)**:
   - Defined as `Lp V 2 (sobolevMeasure m s lam)` on frequency space with weight
     `(max lam 1 + (2 * π)^2 * ‖ξ‖^2)^s`, giving instant `CompleteSpace` and
     `InnerProductSpace ℂ` structure.
   - Embeddings (`sobolevEmbed`), parameter equivalence (`sobolevChangeLam`), Bessel isometries
     (`sobolevBesselIso`), partial derivatives (`sobolevDeriv`), exact norm recursion
     (`sobolevH_norm_sq_succ`), constant-coefficient elliptic inversion (`constEllipticEquiv`)
     with `lam`- and `s`-independent inverse norm bound, and dense `C_c^∞` embedding
     (`ccInfToSobolevH`).
2. **Smooth Compactly Supported Multipliers (`sobolevMul`)**:
   - Defined for all `s : ℤ` with exact leading-order bound
     `‖sobolevMul A s lam u‖ ≤ (supNorm A + C * (Real.sqrt (max lam 1))⁻¹) * ‖u‖`
     and Leibniz/commutator identities.
3. **Sobolev Embedding Theorem (`sobolev_embedding_contDiff`,
   `contDiff_infty_of_forall_sobolevH`)**.
4. **Rellich–Kondrachov Compactness (`rellich_kondrachov_compact`)** via Arzelà–Ascoli.
5. **Variable-Coefficient Scalar-Principal-Symbol Elliptic Operators (`ScalarEllipticData`)**:
   - Local Gårding inequality (`local_garding_inequality`),
   - `λ`-Neumann interior elliptic regularity bootstrap (`interior_elliptic_regularity_step`),
   - All-order smooth interior elliptic regularity (`interior_elliptic_regularity_infty`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff BigOperators Topology Matrix InnerProductSpace NNReal
open scoped FourierTransform SchwartzMap BoundedContinuousFunction
open MeasureTheory Set Filter

namespace HodgeConjecture.Cohomology

-- === SECTION 0: Base Euclidean Space and Partial Derivative Convention ===

/-- Standard `m`-dimensional Euclidean space `ℝ^m`. -/
abbrev EucSpace (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- First coordinate partial derivative `∂_a u(x) = Du(x)(e_a)` on `EucSpace m`. -/
def eucPartial {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Fin m) (u : EucSpace m → V) (x : EucSpace m) : V :=
  fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))

/-- Second coordinate partial derivative `∂_a ∂_b u(x)` on `EucSpace m`. -/
def eucSecondPartial {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : Fin m) (u : EucSpace m → V) (x : EucSpace m) : V :=
  eucPartial a (eucPartial b u) x

/-- Finite-sum Bochner integrability helper. -/
private lemma integrable_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (t : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-sum Bochner integral linearity helper. -/
private lemma integral_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ t, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

-- === SECTION 1: λ-Weighted Fourier–Sobolev Hilbert Spaces ===

/-- Base frequency polynomial `max lam 1 + (2π)^2 ‖ξ‖^2 ≥ 1`. -/
def sobolevBase (m : ℕ) (lam : ℝ) (ξ : EucSpace m) : ℝ :=
  max lam 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

/-- Integer-exponent frequency weight `(max lam 1 + (2π)^2 ‖ξ‖^2)^s`. -/
def sobolevWeight (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) : ℝ :=
  (max lam 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ s

/-- Weighted Lebesgue measure on frequency space `ℝ^m` for `H^s_λ`. -/
def sobolevMeasure (m : ℕ) (s : ℤ) (lam : ℝ) : Measure (EucSpace m) :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (sobolevWeight m s lam ξ))

/-- `λ`-weighted Fourier–Sobolev Hilbert space `H^s_λ(ℝ^m, V)` (in frequency representation). -/
abbrev SobolevH (m : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (s : ℤ) (lam : ℝ) :=
  Lp V 2 (sobolevMeasure m s lam)

lemma sobolevBase_ge_max (m : ℕ) (lam : ℝ) (ξ : EucSpace m) :
    max lam 1 ≤ sobolevBase m lam ξ := by
  unfold sobolevBase
  linarith [mul_nonneg (sq_nonneg (2 * Real.pi)) (sq_nonneg ‖ξ‖)]

lemma sobolevBase_ge_one (m : ℕ) (lam : ℝ) (ξ : EucSpace m) :
    1 ≤ sobolevBase m lam ξ :=
  (le_max_right lam 1).trans (sobolevBase_ge_max m lam ξ)

lemma sobolevBase_pos (m : ℕ) (lam : ℝ) (ξ : EucSpace m) :
    0 < sobolevBase m lam ξ :=
  lt_of_lt_of_le zero_lt_one (sobolevBase_ge_one m lam ξ)

lemma one_add_norm_sq_le_sobolevBase (m : ℕ) (lam : ℝ) (ξ : EucSpace m) :
    1 + ‖ξ‖ ^ 2 ≤ sobolevBase m lam ξ := by
  unfold sobolevBase
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  nlinarith [le_max_right lam 1, sq_nonneg ‖ξ‖]

lemma sobolevWeight_eq_base (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m s lam ξ = (sobolevBase m lam ξ) ^ s := rfl

lemma sobolevWeight_pos (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    0 < sobolevWeight m s lam ξ :=
  zpow_pos (sobolevBase_pos m lam ξ) s

lemma sobolevWeight_nonneg (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    0 ≤ sobolevWeight m s lam ξ :=
  (sobolevWeight_pos m s lam ξ).le

@[simp]
lemma sobolevWeight_zero (m : ℕ) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m 0 lam ξ = 1 :=
  zpow_zero _

lemma sobolevWeight_add (m : ℕ) (s t : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m (s + t) lam ξ =
      sobolevWeight m s lam ξ * sobolevWeight m t lam ξ :=
  zpow_add₀ (sobolevBase_pos m lam ξ).ne' s t

lemma sobolevWeight_sub (m : ℕ) (s t : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m (s - t) lam ξ =
      sobolevWeight m s lam ξ / sobolevWeight m t lam ξ :=
  zpow_sub₀ (sobolevBase_pos m lam ξ).ne' s t

lemma sobolevWeight_mono_le (m : ℕ) {s t : ℤ} (hst : t ≤ s) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m t lam ξ ≤ (max lam 1) ^ (t - s) * sobolevWeight m s lam ξ := by
  have hb_pos : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
  have hl_pos : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
  have h1 : (sobolevBase m lam ξ) ^ (t - s) ≤ (max lam 1) ^ (t - s) := by
    have hnn : (0 : ℤ) ≤ s - t := sub_nonneg.mpr hst
    have hinv : (max lam 1) ^ (s - t) ≤ (sobolevBase m lam ξ) ^ (s - t) :=
      zpow_le_zpow_left₀ hnn hl_pos.le (sobolevBase_ge_max m lam ξ)
    have hts_eq : t - s = -(s - t) := by ring
    rw [hts_eq, zpow_neg, zpow_neg]
    exact inv_anti₀ (zpow_pos hl_pos _) hinv
  have hdecomp : sobolevWeight m t lam ξ =
      (sobolevBase m lam ξ) ^ (t - s) * sobolevWeight m s lam ξ := by
    rw [sobolevWeight_eq_base, sobolevWeight_eq_base, ← zpow_add₀ hb_pos.ne']
    congr 1; ring
  rw [hdecomp]
  exact mul_le_mul_of_nonneg_right h1 (sobolevWeight_nonneg m s lam ξ)

lemma continuous_sobolevBase (m : ℕ) (lam : ℝ) : Continuous (sobolevBase m lam) := by
  unfold sobolevBase
  fun_prop

lemma continuous_sobolevWeight (m : ℕ) (s : ℤ) (lam : ℝ) :
    Continuous (sobolevWeight m s lam) :=
  (continuous_sobolevBase m lam).zpow₀ s (fun ξ ↦ Or.inl (sobolevBase_pos m lam ξ).ne')

lemma measurable_sobolevWeight (m : ℕ) (s : ℤ) (lam : ℝ) :
    Measurable (sobolevWeight m s lam) :=
  (continuous_sobolevWeight m s lam).measurable

lemma sobolevMeasure_zero (m : ℕ) (lam : ℝ) :
    sobolevMeasure m 0 lam = (volume : Measure (EucSpace m)) := by
  simp [sobolevMeasure, sobolevWeight_zero]

lemma sobolevMeasure_ac_volume (m : ℕ) (s : ℤ) (lam : ℝ) :
    sobolevMeasure m s lam ≪ (volume : Measure (EucSpace m)) :=
  withDensity_absolutelyContinuous _ _

lemma volume_ac_sobolevMeasure (m : ℕ) (s : ℤ) (lam : ℝ) :
    (volume : Measure (EucSpace m)) ≪ sobolevMeasure m s lam := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_
  rw [sobolevMeasure, withDensity_apply _ hA] at hzero
  have hmeas : Measurable (fun ξ ↦ ENNReal.ofReal (sobolevWeight m s lam ξ)) :=
    (measurable_sobolevWeight m s lam).ennreal_ofReal
  have hae : ∀ᵐ ξ ∂volume.restrict A, ENNReal.ofReal (sobolevWeight m s lam ξ) = 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have hpos : ∀ ξ, ENNReal.ofReal (sobolevWeight m s lam ξ) ≠ 0 := fun ξ ↦
    (ENNReal.ofReal_pos.mpr (sobolevWeight_pos m s lam ξ)).ne'
  have hempty : volume.restrict A = 0 := by
    rw [ae_iff] at hae
    have huniv : {ξ | ¬ENNReal.ofReal (sobolevWeight m s lam ξ) = 0} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hpos
    rw [huniv] at hae
    exact Measure.measure_univ_eq_zero.mp hae
  simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) hempty

lemma ae_sobolevMeasure_iff (m : ℕ) (s : ℤ) (lam : ℝ) {p : EucSpace m → Prop} :
    (∀ᵐ ξ ∂sobolevMeasure m s lam, p ξ) ↔ ∀ᵐ ξ ∂(volume : Measure (EucSpace m)), p ξ :=
  ⟨fun h ↦ (volume_ac_sobolevMeasure m s lam).ae_le h,
   fun h ↦ (sobolevMeasure_ac_volume m s lam).ae_le h⟩

lemma aestronglyMeasurable_sobolevMeasure_iff {m : ℕ} {W : Type*} [TopologicalSpace W]
    (s : ℤ) (lam : ℝ) {f : EucSpace m → W} :
    AEStronglyMeasurable f (sobolevMeasure m s lam) ↔
      AEStronglyMeasurable f (volume : Measure (EucSpace m)) :=
  ⟨fun h ↦ h.mono_ac (volume_ac_sobolevMeasure m s lam),
   fun h ↦ h.mono_ac (sobolevMeasure_ac_volume m s lam)⟩

/-- `NNReal`-valued frequency weight, matching `sobolevWeight` pointwise. -/
def sobolevWeightNN (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) : NNReal :=
  ⟨sobolevWeight m s lam ξ, sobolevWeight_nonneg m s lam ξ⟩

lemma sobolevMeasure_eq_withDensity_coeNN (m : ℕ) (s : ℤ) (lam : ℝ) :
    sobolevMeasure m s lam =
      volume.withDensity (fun ξ ↦ (sobolevWeightNN m s lam ξ : ENNReal)) := by
  unfold sobolevMeasure sobolevWeightNN
  congr 1
  ext ξ
  exact ENNReal.ofReal_eq_coe_nnreal (sobolevWeight_nonneg m s lam ξ)

lemma measurable_sobolevWeightNN (m : ℕ) (s : ℤ) (lam : ℝ) :
    Measurable (sobolevWeightNN m s lam) :=
  (measurable_sobolevWeight m s lam).subtype_mk

section InnerAndNorm

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

lemma inner_sobolevH_eq {s : ℤ} {lam : ℝ} (u v : SobolevH m V s lam) :
    ⟪u, v⟫_ℂ = ∫ ξ, (sobolevWeight m s lam ξ : ℝ) • ⟪u ξ, v ξ⟫_ℂ := by
  rw [L2.inner_def]
  have h := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure (EucSpace m)))
    ((measurable_sobolevWeight m s lam).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    (g := fun ξ ↦ ⟪u ξ, v ξ⟫_ℂ)
  change ∫ ξ, ⟪u ξ, v ξ⟫_ℂ ∂(volume.withDensity
    (fun ξ ↦ ENNReal.ofReal (sobolevWeight m s lam ξ))) = _
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sobolevWeight_nonneg m s lam ξ)]

lemma norm_sq_sobolevH_eq {s : ℤ} {lam : ℝ} (u : SobolevH m V s lam) :
    ‖u‖ ^ 2 = ∫ ξ, sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2 := by
  have h1 : (‖u‖ ^ 2 : ℝ) = (⟪u, u⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖u‖ ^ 2 = ((‖u‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, inner_sobolevH_eq]
  have hint : Integrable (fun ξ ↦ (sobolevWeight m s lam ξ : ℝ) • ⟪u ξ, u ξ⟫_ℂ) volume := by
    have hL2 : Integrable (fun ξ ↦ ⟪u ξ, u ξ⟫_ℂ) (sobolevMeasure m s lam) :=
      L2.integrable_inner u u
    have hL2' : Integrable (fun ξ ↦ ⟪u ξ, u ξ⟫_ℂ)
        (volume.withDensity (fun ξ ↦ (sobolevWeightNN m s lam ξ : ENNReal))) := by
      rwa [← sobolevMeasure_eq_withDensity_coeNN]
    exact (integrable_withDensity_iff_integrable_smul₀
      (measurable_sobolevWeightNN m s lam).aemeasurable).mp hL2'
  rw [show (∫ ξ, (sobolevWeight m s lam ξ : ℝ) • ⟪u ξ, u ξ⟫_ℂ).re =
      Complex.reCLM (∫ ξ, (sobolevWeight m s lam ξ : ℝ) • ⟪u ξ, u ξ⟫_ℂ) from rfl,
    ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  change ((sobolevWeight m s lam ξ : ℝ) • ⟪u ξ, u ξ⟫_ℂ).re = sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2
  rw [Complex.real_smul, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  change sobolevWeight m s lam ξ * ((‖u ξ‖ : ℂ) ^ 2).re = sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma integrable_sobolevWeight_mul_norm_sq {s : ℤ} {lam : ℝ} (u : SobolevH m V s lam) :
    Integrable (fun ξ ↦ sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2) volume := by
  have hL2 : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) (sobolevMeasure m s lam) :=
    (Lp.memLp u).integrable_norm_pow two_ne_zero
  have hL2' : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2)
      (volume.withDensity (fun ξ ↦ (sobolevWeightNN m s lam ξ : ENNReal))) := by
    rwa [← sobolevMeasure_eq_withDensity_coeNN]
  exact (integrable_withDensity_iff_integrable_smul₀
    (measurable_sobolevWeightNN m s lam).aemeasurable).mp hL2'

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma memLp_sobolevMeasure_iff {s : ℤ} {lam : ℝ} {f : EucSpace m → V} :
    MemLp f 2 (sobolevMeasure m s lam) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ξ ↦ sobolevWeight m s lam ξ * ‖f ξ‖ ^ 2) volume := by
  constructor
  · intro h
    have hm : AEStronglyMeasurable f volume :=
      (aestronglyMeasurable_sobolevMeasure_iff s lam).mp h.aestronglyMeasurable
    have hi : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) (sobolevMeasure m s lam) :=
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    rw [sobolevMeasure_eq_withDensity_coeNN,
      integrable_withDensity_iff_integrable_smul₀ (measurable_sobolevWeightNN m s lam).aemeasurable]
      at hi
    exact ⟨hm, hi⟩
  · rintro ⟨hm, hi⟩
    have hm' : AEStronglyMeasurable f (sobolevMeasure m s lam) :=
      (aestronglyMeasurable_sobolevMeasure_iff s lam).mpr hm
    refine (memLp_two_iff_integrable_sq_norm hm').mpr ?_
    rw [sobolevMeasure_eq_withDensity_coeNN,
      integrable_withDensity_iff_integrable_smul₀ (measurable_sobolevWeightNN m s lam).aemeasurable]
    exact hi

lemma sobolevH_ext_ae {s : ℤ} {lam : ℝ} {u v : SobolevH m V s lam}
    (h : (u : EucSpace m → V) =ᵐ[volume] (v : EucSpace m → V)) : u = v :=
  Lp.ext ((ae_sobolevMeasure_iff m s lam).mpr h)

lemma sobolevFreqMul_memLp {s t : ℤ} {lam₁ lam₂ : ℝ} (φ : EucSpace m → ℂ) (hφ : Measurable φ)
    (C : ℝ)
    (hbound : ∀ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ‖ ^ 2 ≤ C ^ 2 * sobolevWeight m s lam₁ ξ)
    (u : SobolevH m V s lam₁) :
    MemLp (fun ξ ↦ φ ξ • u ξ) 2 (sobolevMeasure m t lam₂) := by
  rw [memLp_sobolevMeasure_iff]
  refine ⟨hφ.aestronglyMeasurable.smul
    ((Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam₁)), ?_⟩
  have hdom : Integrable (fun ξ ↦ C ^ 2 * (sobolevWeight m s lam₁ ξ * ‖u ξ‖ ^ 2)) volume :=
    (integrable_sobolevWeight_mul_norm_sq u).const_mul (C ^ 2)
  refine hdom.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact ((continuous_sobolevWeight m t lam₂).aestronglyMeasurable.mul
      ((hφ.aestronglyMeasurable.smul
        ((Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam₁))).norm.pow 2))
  · rw [Real.norm_of_nonneg (mul_nonneg (sobolevWeight_nonneg _ _ _ _) (sq_nonneg _)),
      norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (sq_nonneg _)

/-- General bounded frequency-space multiplication operator between `SobolevH` spaces. -/
def sobolevFreqMul {s t : ℤ} {lam₁ lam₂ : ℝ} (φ : EucSpace m → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ‖ ^ 2 ≤ C ^ 2 * sobolevWeight m s lam₁ ξ) :
    SobolevH m V s lam₁ →L[ℂ] SobolevH m V t lam₂ := by
  let fLin : SobolevH m V s lam₁ →ₗ[ℂ] SobolevH m V t lam₂ :=
    { toFun := fun u ↦ (sobolevFreqMul_memLp φ hφ C hbound u).toLp (fun ξ ↦ φ ξ • u ξ)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound (u + v)),
          MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound u),
          MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound v),
          Lp.coeFn_add ((sobolevFreqMul_memLp φ hφ C hbound u).toLp _)
            ((sobolevFreqMul_memLp φ hφ C hbound v).toLp _),
          (ae_sobolevMeasure_iff m t lam₂).mpr
            ((ae_sobolevMeasure_iff m s lam₁).mp (Lp.coeFn_add u v))]
          with ξ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound (c • u)),
          MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound u),
          Lp.coeFn_smul c ((sobolevFreqMul_memLp φ hφ C hbound u).toLp _),
          (ae_sobolevMeasure_iff m t lam₂).mpr
            ((ae_sobolevMeasure_iff m s lam₁).mp (Lp.coeFn_smul c u))]
          with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm] }
  refine fLin.mkContinuous C fun u ↦ ?_
  have hsq : ‖fLin u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [norm_sq_sobolevH_eq, mul_pow, norm_sq_sobolevH_eq, ← integral_const_mul]
    have hcoe : (fLin u : EucSpace m → V) =ᵐ[volume] fun ξ ↦ φ ξ • u ξ :=
      (ae_sobolevMeasure_iff m t lam₂).mp
        (MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound u))
    have heq : ∫ ξ, sobolevWeight m t lam₂ ξ * ‖fLin u ξ‖ ^ 2 =
        ∫ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ • u ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      rw [hξ]
    rw [heq]
    refine integral_mono_ae ?_ ((integrable_sobolevWeight_mul_norm_sq u).const_mul (C ^ 2))
      (ae_of_all _ fun ξ ↦ ?_)
    · exact (integrable_sobolevWeight_mul_norm_sq (fLin u)).congr (by
        filter_upwards [hcoe] with ξ hξ; rw [hξ])
    · dsimp only
      rw [norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound ξ) (sq_nonneg _)
  nlinarith [norm_nonneg (fLin u), mul_nonneg hC (norm_nonneg u)]

lemma sobolevFreqMul_coeFn {s t : ℤ} {lam₁ lam₂ : ℝ} (φ : EucSpace m → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ‖ ^ 2 ≤ C ^ 2 * sobolevWeight m s lam₁ ξ)
    (u : SobolevH m V s lam₁) :
    (sobolevFreqMul (V := V) φ hφ C hC hbound u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ φ ξ • u ξ :=
  (ae_sobolevMeasure_iff m t lam₂).mp
    (MemLp.coeFn_toLp (sobolevFreqMul_memLp φ hφ C hbound u))

lemma norm_sobolevFreqMul_le {s t : ℤ} {lam₁ lam₂ : ℝ} (φ : EucSpace m → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ‖ ^ 2 ≤ C ^ 2 * sobolevWeight m s lam₁ ξ)
    (u : SobolevH m V s lam₁) :
    ‖sobolevFreqMul (V := V) φ hφ C hC hbound u‖ ≤ C * ‖u‖ := by
  have hsq : ‖sobolevFreqMul (V := V) φ hφ C hC hbound u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [norm_sq_sobolevH_eq, mul_pow, norm_sq_sobolevH_eq, ← integral_const_mul]
    have hcoe := sobolevFreqMul_coeFn (V := V) φ hφ C hC hbound u
    have heq : ∫ ξ, sobolevWeight m t lam₂ ξ * ‖sobolevFreqMul (V := V) φ hφ C hC hbound u ξ‖ ^ 2 =
        ∫ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ • u ξ‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hcoe] with ξ hξ; rw [hξ])
    rw [heq]
    refine integral_mono_ae
      ((integrable_sobolevWeight_mul_norm_sq (sobolevFreqMul (V := V) φ hφ C hC hbound u)).congr
        (by filter_upwards [hcoe] with ξ hξ; rw [hξ]))
      ((integrable_sobolevWeight_mul_norm_sq u).const_mul (C ^ 2))
      (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (sq_nonneg _)
  nlinarith [norm_nonneg (sobolevFreqMul (V := V) φ hφ C hC hbound u),
    mul_nonneg hC (norm_nonneg u)]

lemma opNorm_sobolevFreqMul_le {s t : ℤ} {lam₁ lam₂ : ℝ} (φ : EucSpace m → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ξ, sobolevWeight m t lam₂ ξ * ‖φ ξ‖ ^ 2 ≤ C ^ 2 * sobolevWeight m s lam₁ ξ) :
    ‖sobolevFreqMul (V := V) φ hφ C hC hbound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_sobolevFreqMul_le φ hφ C hC hbound)

/-- Canonical isometric equivalence `SobolevH m V 0 lam ≃ₗᵢ[ℂ] Lp V 2 volume` (frequency space). -/
def sobolevZeroEquiv (m : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (lam : ℝ) :
    SobolevH m V 0 lam ≃ₗᵢ[ℂ] Lp V 2 (volume : Measure (EucSpace m)) := by
  have hmem_fwd : ∀ u : SobolevH m V 0 lam, MemLp (u : EucSpace m → V) 2 volume := fun u ↦ by
    simpa only [sobolevMeasure_zero] using Lp.memLp u
  have hmem_bwd : ∀ v : Lp V 2 (volume : Measure (EucSpace m)),
      MemLp (v : EucSpace m → V) 2 (sobolevMeasure m 0 lam) := fun v ↦ by
    simpa only [sobolevMeasure_zero] using Lp.memLp v
  let fwd : SobolevH m V 0 lam →ₗ[ℂ] Lp V 2 (volume : Measure (EucSpace m)) :=
    { toFun := fun u ↦ (hmem_fwd u).toLp (u : EucSpace m → V)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem_fwd (u₁ + u₂)),
          Lp.coeFn_add ((hmem_fwd u₁).toLp _) ((hmem_fwd u₂).toLp _),
          MemLp.coeFn_toLp (hmem_fwd u₁), MemLp.coeFn_toLp (hmem_fwd u₂),
          (ae_sobolevMeasure_iff m 0 lam).mp (Lp.coeFn_add u₁ u₂)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem_fwd (c • u)),
          Lp.coeFn_smul c ((hmem_fwd u).toLp _), MemLp.coeFn_toLp (hmem_fwd u),
          (ae_sobolevMeasure_iff m 0 lam).mp (Lp.coeFn_smul c u)] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
  let bwd : Lp V 2 (volume : Measure (EucSpace m)) →ₗ[ℂ] SobolevH m V 0 lam :=
    { toFun := fun v ↦ (hmem_bwd v).toLp (v : EucSpace m → V)
      map_add' := fun v₁ v₂ ↦ by
        apply sobolevH_ext_ae
        filter_upwards [(ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd (v₁ + v₂))),
          (ae_sobolevMeasure_iff m 0 lam).mp
            (Lp.coeFn_add ((hmem_bwd v₁).toLp _) ((hmem_bwd v₂).toLp _)),
          (ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd v₁)),
          (ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd v₂)),
          Lp.coeFn_add v₁ v₂] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c v ↦ by
        apply sobolevH_ext_ae
        filter_upwards [(ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd (c • v))),
          (ae_sobolevMeasure_iff m 0 lam).mp (Lp.coeFn_smul c ((hmem_bwd v).toLp _)),
          (ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd v)),
          Lp.coeFn_smul c v] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd
        (LinearMap.ext fun v ↦ Lp.ext (by
          filter_upwards [MemLp.coeFn_toLp (hmem_fwd (bwd v)),
            (ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd v))] with ξ h1 h2
          exact h1.trans h2))
        (LinearMap.ext fun u ↦ sobolevH_ext_ae (by
          filter_upwards [(ae_sobolevMeasure_iff m 0 lam).mp (MemLp.coeFn_toLp (hmem_bwd (fwd u))),
            MemLp.coeFn_toLp (hmem_fwd u)] with ξ h1 h2
          exact h1.trans h2))
      norm_map' := fun u ↦ ?_ }
  have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
    have hL2 : ‖fwd u‖ ^ 2 = ∫ ξ, ‖fwd u ξ‖ ^ 2 := by
      have h1 : (‖fwd u‖ ^ 2 : ℝ) = (⟪fwd u, fwd u⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖fwd u‖ ^ 2 = ((‖fwd u‖ : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, L2.inner_def, show (∫ a, ⟪fwd u a, fwd u a⟫_ℂ).re =
        Complex.reCLM (∫ a, ⟪fwd u a, fwd u a⟫_ℂ) from rfl,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (fwd u) (fwd u))]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      change (⟪fwd u ξ, fwd u ξ⟫_ℂ).re = ‖fwd u ξ‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖fwd u ξ‖ : ℂ) ^ 2).re = ‖fwd u ξ‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hL2, norm_sq_sobolevH_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hmem_fwd u)] with ξ hξ
    change ‖((hmem_fwd u).toLp (u : EucSpace m → V) : EucSpace m → V) ξ‖ ^ 2 =
      sobolevWeight m 0 lam ξ * ‖u ξ‖ ^ 2
    rw [hξ, sobolevWeight_zero, one_mul]
  change ‖fwd u‖ = ‖u‖
  nlinarith [norm_nonneg (fwd u), norm_nonneg u]

lemma sobolevZeroEquiv_coeFn {lam : ℝ} (u : SobolevH m V 0 lam) :
    (sobolevZeroEquiv m V lam u : EucSpace m → V) =ᵐ[volume] (u : EucSpace m → V) := by
  have hmem : MemLp (u : EucSpace m → V) 2 volume := by
    simpa only [sobolevMeasure_zero] using Lp.memLp u
  exact MemLp.coeFn_toLp hmem

/-- Isometric equivalence `H^0_λ(ℝ^m, V) ≃ₗᵢ[ℂ] L²(ℝ^m, V)` via inverse Fourier transform `𝓕⁻`. -/
def sobolevToL2 (m : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (lam : ℝ) :
    SobolevH m V 0 lam ≃ₗᵢ[ℂ] Lp V 2 (volume : Measure (EucSpace m)) :=
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  (sobolevZeroEquiv m V lam).trans (Lp.fourierTransformₗᵢ (EucSpace m) V).symm

/-- Continuous inclusion `H^s_λ ↪ H^t_λ` for `t ≤ s`. -/
def sobolevEmbed (s t : ℤ) (hst : t ≤ s) {lam : ℝ} :
    SobolevH m V s lam →L[ℂ] SobolevH m V t lam :=
  sobolevFreqMul (fun _ ↦ 1) measurable_const
    ((max lam 1) ^ (((t - s : ℤ) : ℝ) / 2))
    (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right lam 1)).le _)
    fun ξ ↦ by
      simp only [norm_one, one_pow, mul_one]
      have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
      have hpow : ((max lam 1) ^ (((t - s : ℤ) : ℝ) / 2)) ^ 2 = (max lam 1) ^ (t - s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      rw [hpow]
      exact sobolevWeight_mono_le m hst lam ξ

lemma sobolevEmbed_coeFn (s t : ℤ) (hst : t ≤ s) {lam : ℝ} (u : SobolevH m V s lam) :
    (sobolevEmbed (V := V) s t hst (lam := lam) u : EucSpace m → V) =ᵐ[volume]
      (u : EucSpace m → V) := by
  have h := sobolevFreqMul_coeFn (m := m) (V := V) (s := s) (t := t) (lam₁ := lam) (lam₂ := lam)
    (fun _ ↦ 1) measurable_const
    ((max lam 1) ^ (((t - s : ℤ) : ℝ) / 2))
    (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right lam 1)).le _)
    (fun ξ ↦ by
      simp only [norm_one, one_pow, mul_one]
      have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
      have hpow : ((max lam 1) ^ (((t - s : ℤ) : ℝ) / 2)) ^ 2 = (max lam 1) ^ (t - s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_intCast]
        congr 1; push_cast; ring
      rw [hpow]
      exact sobolevWeight_mono_le m hst lam ξ) u
  filter_upwards [h] with ξ hξ
  simpa [sobolevEmbed] using hξ

lemma norm_sobolevEmbed_le (s t : ℤ) (hst : t ≤ s) {lam : ℝ} (u : SobolevH m V s lam) :
    ‖sobolevEmbed (V := V) s t hst (lam := lam) u‖ ≤
      (max lam 1) ^ (((t - s : ℤ) : ℝ) / 2) * ‖u‖ := by
  unfold sobolevEmbed
  exact norm_sobolevFreqMul_le _ _ _ _ _ u

/-- One-step Sobolev embedding gains a factor `(√(max lam 1))⁻¹`. -/
lemma sobolevEmbed_step_norm_le (s : ℤ) {lam : ℝ} (u : SobolevH m V s lam) :
    ‖sobolevEmbed (V := V) s (s - 1) (by omega) (lam := lam) u‖ ≤
      (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
  have h := norm_sobolevEmbed_le (V := V) s (s - 1) (by omega) (lam := lam) u
  have hl : 0 ≤ max lam 1 := le_trans zero_le_one (le_max_right lam 1)
  have hexp : (max lam 1) ^ (((s - 1 - s : ℤ) : ℝ) / 2) = (Real.sqrt (max lam 1))⁻¹ := by
    have hsub : (s - 1 - s : ℤ) = -1 := by ring
    rw [hsub, Int.cast_neg, Int.cast_one, neg_div, Real.rpow_neg hl, Real.sqrt_eq_rpow]
  rwa [hexp] at h

lemma sobolevEmbed_two_step_norm_le (s : ℤ) {lam : ℝ} (u : SobolevH m V (s + 2) lam) :
    ‖sobolevEmbed (V := V) (s + 2) s (by omega) (lam := lam) u‖ ≤
      (max lam 1)⁻¹ * ‖u‖ := by
  have h := norm_sobolevEmbed_le (V := V) (s + 2) s (by omega) (lam := lam) u
  have hexp : (max lam 1) ^ (((s - (s + 2) : ℤ) : ℝ) / 2) = (max lam 1)⁻¹ := by
    have hsub : (s - (s + 2) : ℤ) = -2 := by ring
    rw [hsub, Int.cast_neg, Int.cast_ofNat, show (-(2 : ℝ)) / 2 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one]
  rwa [hexp] at h

lemma sobolevEmbed_refl (s : ℤ) {lam : ℝ} :
    sobolevEmbed (m := m) (V := V) s s le_rfl (lam := lam) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  exact sobolevH_ext_ae (sobolevEmbed_coeFn s s le_rfl u)

lemma sobolevEmbed_comp {s t r : ℤ} (hrt : r ≤ t) (hts : t ≤ s) {lam : ℝ} :
    (sobolevEmbed (m := m) (V := V) t r hrt (lam := lam)).comp
      (sobolevEmbed s t hts (lam := lam)) = sobolevEmbed s r (hrt.trans hts) (lam := lam) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  dsimp only [ContinuousLinearMap.comp_apply]
  exact sobolevH_ext_ae ((sobolevEmbed_coeFn t r hrt _).trans
    ((sobolevEmbed_coeFn s t hts u).trans (sobolevEmbed_coeFn s r (hrt.trans hts) u).symm))

lemma sobolevEmbed_injective (s t : ℤ) (hst : t ≤ s) {lam : ℝ} :
    Function.Injective (sobolevEmbed (m := m) (V := V) s t hst (lam := lam)) := by
  intro u v huv
  apply sobolevH_ext_ae
  have h1 := sobolevEmbed_coeFn s t hst u
  have h2 := sobolevEmbed_coeFn s t hst v
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  rw [← hξ1, ← hξ2, huv]

/-- Auxiliary bound comparing `sobolevWeight` across two parameters `lam₁, lam₂`. -/
private lemma sobolevWeight_changeLam_le (m : ℕ) (s : ℤ) (lam₁ lam₂ : ℝ) (ξ : EucSpace m) :
    sobolevWeight m s lam₂ ξ ≤
      (max (max lam₁ 1) (max lam₂ 1)) ^ s.natAbs * sobolevWeight m s lam₁ ξ := by
  set M := max (max lam₁ 1) (max lam₂ 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right lam₁ 1) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hbase_le : sobolevBase m lam₂ ξ ≤ M * sobolevBase m lam₁ ξ := by
    unfold sobolevBase
    have h1 : max lam₂ 1 ≤ M * max lam₁ 1 := by
      calc max lam₂ 1 ≤ M := le_max_right _ _
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * max lam₁ 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hMpos.le
    have h2 : (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 ≤ M * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by
      have hnn : 0 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by positivity
      calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = 1 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := (one_mul _).symm
        _ ≤ M * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hM1 hnn
    linarith
  have hbase_ge : sobolevBase m lam₁ ξ ≤ M * sobolevBase m lam₂ ξ := by
    unfold sobolevBase
    have h1 : max lam₁ 1 ≤ M * max lam₂ 1 := by
      calc max lam₁ 1 ≤ M := le_max_left _ _
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * max lam₂ 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hMpos.le
    have h2 : (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 ≤ M * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by
      have hnn : 0 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by positivity
      calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 = 1 * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := (one_mul _).symm
        _ ≤ M * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hM1 hnn
    linarith
  rcases le_or_gt (0 : ℤ) s with hs | hs
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simp only [sobolevWeight_eq_base, zpow_natCast, Int.natAbs_natCast]
    calc (sobolevBase m lam₂ ξ) ^ k
        ≤ (M * sobolevBase m lam₁ ξ) ^ k :=
          pow_le_pow_left₀ (sobolevBase_pos _ _ _).le hbase_le k
      _ = M ^ k * (sobolevBase m lam₁ ξ) ^ k := mul_pow _ _ _
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (le_of_lt hs)
    subst hk
    simp only [sobolevWeight_eq_base, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have h1 : (sobolevBase m lam₁ ξ) ^ k ≤ M ^ k * (sobolevBase m lam₂ ξ) ^ k := by
      calc (sobolevBase m lam₁ ξ) ^ k
          ≤ (M * sobolevBase m lam₂ ξ) ^ k :=
            pow_le_pow_left₀ (sobolevBase_pos _ _ _).le hbase_ge k
        _ = M ^ k * (sobolevBase m lam₂ ξ) ^ k := mul_pow _ _ _
    have hpos1 : 0 < (sobolevBase m lam₁ ξ) ^ k := pow_pos (sobolevBase_pos _ _ _) k
    have hpos2 : 0 < (sobolevBase m lam₂ ξ) ^ k := pow_pos (sobolevBase_pos _ _ _) k
    rw [inv_le_iff_one_le_mul₀ hpos2, mul_comm (M ^ k), mul_assoc, ← div_eq_inv_mul,
      le_div_iff₀ hpos1, one_mul, mul_comm]
    simpa [mul_comm] using h1

/-- Forward map changing `lam₁` to `lam₂` on `SobolevH`. -/
def sobolevChangeLamFwd (s : ℤ) (lam₁ lam₂ : ℝ) :
    SobolevH m V s lam₁ →L[ℂ] SobolevH m V s lam₂ :=
  sobolevFreqMul (fun _ ↦ 1) measurable_const
    (Real.sqrt ((max (max lam₁ 1) (max lam₂ 1)) ^ s.natAbs)) (Real.sqrt_nonneg _)
    fun ξ ↦ by
      simp only [norm_one, one_pow, mul_one]
      rw [Real.sq_sqrt (by positivity)]
      exact sobolevWeight_changeLam_le m s lam₁ lam₂ ξ

lemma sobolevChangeLamFwd_coeFn (s : ℤ) (lam₁ lam₂ : ℝ) (u : SobolevH m V s lam₁) :
    (sobolevChangeLamFwd (V := V) s lam₁ lam₂ u : EucSpace m → V) =ᵐ[volume]
      (u : EucSpace m → V) := by
  have h := sobolevFreqMul_coeFn (m := m) (V := V) (s := s) (t := s) (lam₁ := lam₁) (lam₂ := lam₂)
    (fun _ ↦ 1) measurable_const
    (Real.sqrt ((max (max lam₁ 1) (max lam₂ 1)) ^ s.natAbs)) (Real.sqrt_nonneg _)
    (fun ξ ↦ by
      simp only [norm_one, one_pow, mul_one]
      rw [Real.sq_sqrt (by positivity)]
      exact sobolevWeight_changeLam_le m s lam₁ lam₂ ξ) u
  filter_upwards [h] with ξ hξ
  simpa [sobolevChangeLamFwd] using hξ

/-- Equivalence of `H^s_{lam₁}` and `H^s_{lam₂}` for any two parameters `lam₁, lam₂ : ℝ`. -/
def sobolevChangeLam (s : ℤ) (lam₁ lam₂ : ℝ) :
    SobolevH m V s lam₁ ≃L[ℂ] SobolevH m V s lam₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (sobolevChangeLamFwd s lam₁ lam₂)
    (sobolevChangeLamFwd s lam₂ lam₁)
    (ContinuousLinearMap.ext fun u ↦ sobolevH_ext_ae (by
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact (sobolevChangeLamFwd_coeFn s lam₁ lam₂ _).trans
        (sobolevChangeLamFwd_coeFn s lam₂ lam₁ u)))
    (ContinuousLinearMap.ext fun u ↦ sobolevH_ext_ae (by
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact (sobolevChangeLamFwd_coeFn s lam₂ lam₁ _).trans
        (sobolevChangeLamFwd_coeFn s lam₁ lam₂ u)))

lemma sobolevChangeLam_coeFn (s : ℤ) (lam₁ lam₂ : ℝ) (u : SobolevH m V s lam₁) :
    (sobolevChangeLam (V := V) s lam₁ lam₂ u : EucSpace m → V) =ᵐ[volume]
      (u : EucSpace m → V) :=
  sobolevChangeLamFwd_coeFn s lam₁ lam₂ u

/-- Forward Bessel multiplication `H^{s+r}_λ →L H^s_λ`. -/
def sobolevBesselFwd (s r : ℤ) (lam : ℝ) :
    SobolevH m V (s + r) lam →L[ℂ] SobolevH m V s lam :=
  sobolevFreqMul (fun ξ ↦ ((sobolevBase m lam ξ) ^ ((r : ℝ) / 2) : ℝ))
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_sobolevBase m lam).measurable.pow_const _))
    1 zero_le_one fun ξ ↦ by
      have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
      have hsq : ‖(((sobolevBase m lam ξ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
          sobolevWeight m r lam ξ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        have hmul : (r : ℝ) / 2 * (2 : ℕ) = (r : ℝ) := by push_cast; ring
        rw [hmul, Real.rpow_intCast]; rfl
      rw [hsq, one_pow, one_mul, ← sobolevWeight_add]

/-- Backward Bessel multiplication `H^s_λ →L H^{s+r}_λ`. -/
def sobolevBesselBwd (s r : ℤ) (lam : ℝ) :
    SobolevH m V s lam →L[ℂ] SobolevH m V (s + r) lam :=
  sobolevFreqMul (fun ξ ↦ ((sobolevBase m lam ξ) ^ (-(r : ℝ) / 2) : ℝ))
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_sobolevBase m lam).measurable.pow_const _))
    1 zero_le_one fun ξ ↦ by
      have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
      have hsq : ‖(((sobolevBase m lam ξ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
          sobolevWeight m (-r) lam ξ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        have hmul : -(r : ℝ) / 2 * (2 : ℕ) = (-r : ℤ) := by push_cast; ring
        rw [hmul, Real.rpow_intCast]; rfl
      rw [hsq, one_pow, one_mul, ← sobolevWeight_add, add_neg_cancel_right]

lemma sobolevBesselFwd_coeFn (s r : ℤ) (lam : ℝ) (u : SobolevH m V (s + r) lam) :
    (sobolevBesselFwd (V := V) s r lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) • u ξ := by
  unfold sobolevBesselFwd
  exact sobolevFreqMul_coeFn _ _ _ _ _ u

lemma sobolevBesselBwd_coeFn (s r : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    (sobolevBesselBwd (V := V) s r lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) • u ξ := by
  unfold sobolevBesselBwd
  exact sobolevFreqMul_coeFn _ _ _ _ _ u

/-- Bessel potential isometry `H^{s+r}_λ ≃ₗᵢ[ℂ] H^s_λ` multiplying by `(lam' + 4π² ‖ξ‖²)^{r/2}`. -/
def sobolevBesselIso (s r : ℤ) (lam : ℝ) :
    SobolevH m V (s + r) lam ≃ₗᵢ[ℂ] SobolevH m V s lam := by
  have hlinv : ∀ u : SobolevH m V (s + r) lam,
      sobolevBesselBwd s r lam (sobolevBesselFwd s r lam u) = u := fun u ↦ sobolevH_ext_ae (by
    filter_upwards [sobolevBesselBwd_coeFn (V := V) s r lam (sobolevBesselFwd s r lam u),
      sobolevBesselFwd_coeFn (V := V) s r lam u] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (sobolevBase_pos m lam ξ),
      show -(r : ℝ) / 2 + (r : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])
  have hrinv : ∀ u : SobolevH m V s lam,
      sobolevBesselFwd s r lam (sobolevBesselBwd s r lam u) = u := fun u ↦ sobolevH_ext_ae (by
    filter_upwards [sobolevBesselFwd_coeFn (V := V) s r lam (sobolevBesselBwd s r lam u),
      sobolevBesselBwd_coeFn (V := V) s r lam u] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (sobolevBase_pos m lam ξ),
      show (r : ℝ) / 2 + -(r : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (sobolevBesselFwd s r lam).toLinearMap
        (sobolevBesselBwd s r lam).toLinearMap
        (LinearMap.ext hrinv) (LinearMap.ext hlinv)
      norm_map' := fun u ↦ ?_ }
  have h1 : ‖sobolevBesselFwd s r lam u‖ ≤ ‖u‖ := by
    unfold sobolevBesselFwd
    simpa using norm_sobolevFreqMul_le _ _ 1 zero_le_one _ u
  have h2 : ‖u‖ ≤ ‖sobolevBesselFwd s r lam u‖ := by
    calc ‖u‖ = ‖sobolevBesselBwd s r lam (sobolevBesselFwd s r lam u)‖ := by rw [hlinv]
      _ ≤ 1 * ‖sobolevBesselFwd s r lam u‖ := by
          unfold sobolevBesselBwd
          exact norm_sobolevFreqMul_le _ _ 1 zero_le_one _ (sobolevBesselFwd s r lam u)
      _ = ‖sobolevBesselFwd s r lam u‖ := one_mul _
  exact le_antisymm h1 h2

lemma sobolevBesselIso_coeFn (s r : ℤ) (lam : ℝ) (u : SobolevH m V (s + r) lam) :
    (sobolevBesselIso (V := V) s r lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) • u ξ :=
  sobolevBesselFwd_coeFn s r lam u

lemma sobolevBesselIso_symm_coeFn (s r : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    ((sobolevBesselIso (V := V) s r lam).symm u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) • u ξ :=
  sobolevBesselBwd_coeFn s r lam u

/-- Partial derivative `∂_a : H^s_λ →L H^{s-1}_λ`, acting as multiplication by `2πi ξ_a`. -/
def sobolevDeriv (a : Fin m) (s : ℤ) (lam : ℝ) :
    SobolevH m V s lam →L[ℂ] SobolevH m V (s - 1) lam :=
  sobolevFreqMul (fun ξ ↦ 2 * Real.pi * Complex.I * (ξ a : ℂ))
    (by fun_prop) 1 zero_le_one fun ξ ↦ by
      rw [one_pow, one_mul]
      have hnorm : ‖(2 * Real.pi * Complex.I * (ξ a : ℂ))‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ a) ^ 2 := by
        simp [Complex.norm_I, mul_pow]
      rw [hnorm]
      have hcoord : (ξ a) ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hmem : a ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ a
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun i : Fin m ↦ ‖ξ i‖ ^ 2) (fun i _ ↦ sq_nonneg _) hmem
      have hbase : (2 * Real.pi) ^ 2 * (ξ a) ^ 2 ≤ sobolevBase m lam ξ := by
        unfold sobolevBase
        have hl : 0 ≤ max lam 1 := le_trans zero_le_one (le_max_right lam 1)
        nlinarith [sq_nonneg (2 * Real.pi)]
      have hdecomp : sobolevWeight m s lam ξ =
          sobolevWeight m (s - 1) lam ξ * sobolevBase m lam ξ := by
        rw [← zpow_one (sobolevBase m lam ξ), ← sobolevWeight_eq_base, ← sobolevWeight_add]
        congr 1; ring
      rw [hdecomp]
      exact mul_le_mul_of_nonneg_left hbase (sobolevWeight_nonneg m (s - 1) lam ξ)

lemma sobolevDeriv_coeFn (a : Fin m) (s : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    (sobolevDeriv (V := V) a s lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * (ξ a : ℂ)) • u ξ := by
  unfold sobolevDeriv
  exact sobolevFreqMul_coeFn _ _ _ _ _ u

lemma norm_sobolevDeriv_le (a : Fin m) (s : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    ‖sobolevDeriv (V := V) a s lam u‖ ≤ ‖u‖ := by
  unfold sobolevDeriv
  simpa using norm_sobolevFreqMul_le _ _ 1 zero_le_one _ u

lemma opNorm_sobolevDeriv_le (a : Fin m) (s : ℤ) (lam : ℝ) :
    ‖sobolevDeriv (m := m) (V := V) a s lam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_sobolevDeriv_le a s lam u

lemma sobolevDeriv_comm (a b : Fin m) (s : ℤ) (lam : ℝ) :
    (sobolevDeriv (m := m) (V := V) a (s - 1) lam).comp (sobolevDeriv b s lam) =
      (sobolevDeriv b (s - 1) lam).comp (sobolevDeriv a s lam) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  apply sobolevH_ext_ae
  filter_upwards [sobolevDeriv_coeFn a (s - 1) lam (sobolevDeriv b s lam u),
    sobolevDeriv_coeFn b s lam u,
    sobolevDeriv_coeFn b (s - 1) lam (sobolevDeriv a s lam u),
    sobolevDeriv_coeFn a s lam u] with ξ h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply] at *
  rw [h1, h2, h3, h4, smul_smul, smul_smul, mul_comm]

lemma sobolevDeriv_comp_embed (a : Fin m) {s t : ℤ} (hst : t ≤ s) (lam : ℝ) :
    (sobolevDeriv (m := m) (V := V) a t lam).comp (sobolevEmbed s t hst (lam := lam)) =
      (sobolevEmbed (s - 1) (t - 1) (by omega) (lam := lam)).comp (sobolevDeriv a s lam) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  apply sobolevH_ext_ae
  filter_upwards [sobolevDeriv_coeFn a t lam (sobolevEmbed s t hst u),
    sobolevEmbed_coeFn s t hst u,
    sobolevEmbed_coeFn (s - 1) (t - 1) (by omega) (sobolevDeriv a s lam u),
    sobolevDeriv_coeFn a s lam u] with ξ h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply] at *
  rw [h1, h2, h3, h4]

/-- Exact norm-squared recursion for `SobolevH`:
`‖u‖²_{H^{s+1}_λ} = max lam 1 * ‖u‖²_{H^s_λ} + ∑ a, ‖∂_a u‖²_{H^s_λ}`. -/
theorem sobolevH_norm_sq_succ (s : ℤ) (lam : ℝ) (u : SobolevH m V (s + 1) lam) :
    ‖u‖ ^ 2 = max lam 1 * ‖sobolevEmbed (s + 1) s (by omega) u‖ ^ 2 +
      ∑ a : Fin m, ‖sobolevDeriv a (s + 1) lam u‖ ^ 2 := by
  rw [norm_sq_sobolevH_eq, norm_sq_sobolevH_eq, ← integral_const_mul]
  have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ξ ↦ sobolevWeight m s lam ξ * ‖sobolevDeriv a (s + 1) lam u ξ‖ ^ 2) volume :=
    fun a _ ↦ by
      have h1 : s + 1 - 1 = s := by ring
      simpa [h1] using integrable_sobolevWeight_mul_norm_sq (sobolevDeriv a (s + 1) lam u)
  have hsum_int :
      ∑ a : Fin m, ‖sobolevDeriv a (s + 1) lam u‖ ^ 2 =
        ∫ ξ, ∑ a : Fin m, sobolevWeight m s lam ξ * ‖sobolevDeriv a (s + 1) lam u ξ‖ ^ 2 := by
    rw [integral_finset_sum_aux Finset.univ hint_a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : s + 1 - 1 = s := by ring
    simpa [h1] using norm_sq_sobolevH_eq (sobolevDeriv a (s + 1) lam u)
  rw [hsum_int, ← integral_add
    ((integrable_sobolevWeight_mul_norm_sq (sobolevEmbed (s + 1) s (by omega) u)).const_mul _)
    (integrable_finset_sum_aux Finset.univ hint_a)]
  have hae_deriv : ∀ᵐ ξ ∂volume, ∀ a : Fin m,
      sobolevDeriv a (s + 1) lam u ξ = (2 * Real.pi * Complex.I * (ξ a : ℂ)) • u ξ :=
    ae_all_iff.mpr fun a ↦ sobolevDeriv_coeFn a (s + 1) lam u
  refine integral_congr_ae ?_
  filter_upwards [sobolevEmbed_coeFn (s + 1) s (by omega) u, hae_deriv] with ξ hemb hd
  rw [hemb]
  have hsum_d : ∑ a : Fin m, sobolevWeight m s lam ξ * ‖sobolevDeriv a (s + 1) lam u ξ‖ ^ 2 =
      sobolevWeight m s lam ξ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖u ξ‖ ^ 2 := by
    have h1 : ∀ a : Fin m,
        sobolevWeight m s lam ξ * ‖sobolevDeriv a (s + 1) lam u ξ‖ ^ 2 =
          sobolevWeight m s lam ξ * (2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖u ξ‖ ^ 2 := fun a ↦ by
      rw [hd a, norm_smul, mul_pow]
      have hn : ‖(2 * Real.pi * Complex.I * (ξ a : ℂ))‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ a) ^ 2 := by
        simp [Complex.norm_I, mul_pow]
      rw [hn]; ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum_d]
  have hwt : sobolevWeight m (s + 1) lam ξ =
      sobolevWeight m s lam ξ * (max lam 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := by
    rw [sobolevWeight_add, sobolevWeight_eq_base, sobolevWeight_eq_base, zpow_one]; rfl
  rw [hwt]; ring

-- === SECTION 1.5: Constant-Coefficient Elliptic Operator and λ-Independent Invertibility ===

/-- Helper: finite sums in `SobolevH` evaluate pointwise a.e. -/
private lemma sobolevH_coeFn_sum {ι : Type} (t : Finset ι) {s : ℤ} {lam : ℝ}
    (F : ι → SobolevH m V s lam) :
    ((∑ i ∈ t, F i : SobolevH m V s lam) : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ ∑ i ∈ t, F i ξ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (ae_sobolevMeasure_iff m s lam).mp (Lp.coeFn_zero V 2 (sobolevMeasure m s lam))
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [(ae_sobolevMeasure_iff m s lam).mp (Lp.coeFn_add (F i) (∑ j ∈ t, F j)),
      ih] with ξ hadd hih
    rw [hadd, Pi.add_apply, hih]

/-- Constant-coefficient strongly elliptic operator `max lam 1 - ∑_{a,b} G₀_{ab} ∂_a ∂_b`
from `H^{s+2}_λ` to `H^s_λ`. -/
def constEllipticOp (G₀ : Matrix (Fin m) (Fin m) ℝ) (s : ℤ) (lam : ℝ) :
    SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam :=
  ((max lam 1 : ℝ) : ℂ) • sobolevEmbed (s + 2) s (by omega) (lam := lam) -
    ∑ a : Fin m, ∑ b : Fin m,
      ((G₀ a b : ℝ) : ℂ) •
        ((sobolevEmbed (s + 1 - 1) s (by omega) (lam := lam)).comp
          ((sobolevDeriv a (s + 1) lam).comp
            ((sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)).comp
              (sobolevDeriv b (s + 2) lam))))

lemma constEllipticOp_coeFn (G₀ : Matrix (Fin m) (Fin m) ℝ) (s : ℤ) (lam : ℝ)
    (u : SobolevH m V (s + 2) lam) :
    (constEllipticOp (V := V) G₀ s lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ ((max lam 1 + (2 * Real.pi) ^ 2 *
        ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b : ℝ) : ℂ) • u ξ := by
  let D : Fin m → Fin m → SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam := fun a b ↦
    (sobolevEmbed (s + 1 - 1) s (by omega) (lam := lam)).comp
      ((sobolevDeriv a (s + 1) lam).comp
        ((sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)).comp
          (sobolevDeriv b (s + 2) lam)))
  have hae_d : ∀ᵐ ξ ∂volume, ∀ a b : Fin m,
      D a b u ξ = (-((2 * Real.pi) ^ 2 * (ξ a * ξ b) : ℝ) : ℂ) • u ξ := by
    refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
    filter_upwards [sobolevEmbed_coeFn (V := V) (s + 1 - 1) s (by omega) _,
      sobolevDeriv_coeFn (V := V) a (s + 1) lam _,
      sobolevEmbed_coeFn (V := V) (s + 2 - 1) (s + 1) (by omega) _,
      sobolevDeriv_coeFn (V := V) b (s + 2) lam u] with ξ h1 h2 h3 h4
    dsimp only [D, ContinuousLinearMap.comp_apply] at *
    rw [h1, h2, h3, h4, smul_smul]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdef : constEllipticOp (V := V) G₀ s lam u =
      ((max lam 1 : ℝ) : ℂ) • sobolevEmbed (s + 2) s (by omega) (lam := lam) u -
        ∑ a : Fin m, ∑ b : Fin m, ((G₀ a b : ℝ) : ℂ) • D a b u := by
    simp only [constEllipticOp, D, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  have hsub := (ae_sobolevMeasure_iff m s lam).mp
    (Lp.coeFn_sub (((max lam 1 : ℝ) : ℂ) • sobolevEmbed (s + 2) s (by omega) u)
      (∑ a : Fin m, ∑ b : Fin m, ((G₀ a b : ℝ) : ℂ) • D a b u))
  have hsmul0 := (ae_sobolevMeasure_iff m s lam).mp
    (Lp.coeFn_smul ((max lam 1 : ℝ) : ℂ) (sobolevEmbed (s + 2) s (by omega) u))
  have hsumA := sobolevH_coeFn_sum Finset.univ
    (fun a : Fin m ↦ ∑ b : Fin m, ((G₀ a b : ℝ) : ℂ) • D a b u)
  have hsumB : ∀ᵐ ξ ∂volume, ∀ a : Fin m,
      ((∑ b : Fin m, ((G₀ a b : ℝ) : ℂ) • D a b u : SobolevH m V s lam) : EucSpace m → V) ξ =
        ∑ b : Fin m, ((G₀ a b : ℝ) : ℂ) • D a b u ξ := by
    refine ae_all_iff.mpr fun a ↦ ?_
    have hsm : ∀ᵐ ξ ∂volume, ∀ b : Fin m,
        ((((G₀ a b : ℝ) : ℂ) • D a b u : SobolevH m V s lam) : EucSpace m → V) ξ =
          ((G₀ a b : ℝ) : ℂ) • D a b u ξ :=
      ae_all_iff.mpr fun b ↦ (ae_sobolevMeasure_iff m s lam).mp (Lp.coeFn_smul _ _)
    filter_upwards [sobolevH_coeFn_sum Finset.univ (fun b : Fin m ↦ ((G₀ a b : ℝ) : ℂ) • D a b u),
      hsm] with ξ hs1 hs2
    rw [hs1]
    exact Finset.sum_congr rfl fun b _ ↦ hs2 b
  filter_upwards [hsub, hsmul0, sobolevEmbed_coeFn (V := V) (s + 2) s (by omega) u,
    hsumA, hsumB, hae_d] with ξ h1 h2 h3 h4 h5 h6
  rw [hdef, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4]
  simp_rw [h5, h6, smul_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  push_cast
  simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Inverse of `constEllipticOp G₀ s lam` as a frequency multiplier with norm `≤ max 1 c₀⁻¹`. -/
def constEllipticInv (G₀ : Matrix (Fin m) (Fin m) ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G₀ a b * v b)
    (s : ℤ) (lam : ℝ) :
    SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam := by
  let P : EucSpace m → ℝ := fun ξ ↦
    max lam 1 + (2 * Real.pi) ^ 2 * ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b
  have hP_ge : ∀ ξ, (max 1 c₀⁻¹)⁻¹ * sobolevBase m lam ξ ≤ P ξ := fun ξ ↦ by
    have hq : c₀ * ‖ξ‖ ^ 2 ≤ ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b := by
      have h1 := hG₀ (fun i ↦ ξ i)
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      refine h1.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hmin_le1 : (max 1 c₀⁻¹)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_max_left 1 c₀⁻¹)
    have hmin_lec : (max 1 c₀⁻¹)⁻¹ ≤ c₀ := by
      have hpos : 0 < max 1 c₀⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₀⁻¹)
      rw [inv_le_iff_one_le_mul₀ hpos]
      calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm
        _ ≤ max 1 c₀⁻¹ * c₀ := mul_le_mul_of_nonneg_right (le_max_right 1 c₀⁻¹) hc₀.le
        _ = c₀ * max 1 c₀⁻¹ := mul_comm _ _
    have hlm : 0 ≤ max lam 1 := le_trans zero_le_one (le_max_right lam 1)
    have h1 : (max 1 c₀⁻¹)⁻¹ * max lam 1 ≤ max lam 1 := by nlinarith
    have h2 : (max 1 c₀⁻¹)⁻¹ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ≤
        (2 * Real.pi) ^ 2 * (c₀ * ‖ξ‖ ^ 2) := by
      have hnn : 0 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by positivity
      calc (max 1 c₀⁻¹)⁻¹ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
          ≤ c₀ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hmin_lec hnn
        _ = (2 * Real.pi) ^ 2 * (c₀ * ‖ξ‖ ^ 2) := by ring
    have h3 : (2 * Real.pi) ^ 2 * (c₀ * ‖ξ‖ ^ 2) ≤
        (2 * Real.pi) ^ 2 * ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    unfold sobolevBase P
    linarith
  have hP_pos : ∀ ξ, 0 < P ξ := fun ξ ↦ by
    have h1 : 0 < (max 1 c₀⁻¹)⁻¹ * sobolevBase m lam ξ :=
      mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 c₀⁻¹)))
        (sobolevBase_pos m lam ξ)
    exact lt_of_lt_of_le h1 (hP_ge ξ)
  have hP_meas : Measurable P := by
    unfold P
    have hcoord : ∀ a : Fin m, Measurable (fun ξ : EucSpace m ↦ ξ a) := fun a ↦
      (EuclideanSpace.proj a).continuous.measurable
    refine measurable_const.add (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
    exact (measurable_const.mul (hcoord a)).mul (hcoord b)
  exact sobolevFreqMul (fun ξ ↦ ((P ξ : ℂ))⁻¹)
    ((Complex.continuous_ofReal.measurable.comp hP_meas).inv)
    (max 1 c₀⁻¹) (le_trans zero_le_one (le_max_left 1 c₀⁻¹)) fun ξ ↦ by
      have hMpos : 0 < max 1 c₀⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₀⁻¹)
      have hinv : (P ξ)⁻¹ ≤ max 1 c₀⁻¹ * (sobolevBase m lam ξ)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (hP_pos ξ)]
        have h := mul_le_mul_of_nonneg_left (hP_ge ξ) hMpos.le
        have hcancel : max 1 c₀⁻¹ * ((max 1 c₀⁻¹)⁻¹ * sobolevBase m lam ξ) =
            sobolevBase m lam ξ := by
          rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
        rw [hcancel] at h
        have h2 := mul_le_mul_of_nonneg_right h (inv_pos.mpr (sobolevBase_pos m lam ξ)).le
        rw [mul_inv_cancel₀ (sobolevBase_pos m lam ξ).ne'] at h2
        simpa [mul_assoc, mul_comm, mul_left_comm] using h2
      have hnorm : ‖((P ξ : ℂ))⁻¹‖ ^ 2 = ((P ξ)⁻¹) ^ 2 := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      have hsq : ((P ξ)⁻¹) ^ 2 ≤ (max 1 c₀⁻¹) ^ 2 * ((sobolevBase m lam ξ)⁻¹) ^ 2 := by
        calc ((P ξ)⁻¹) ^ 2 ≤ (max 1 c₀⁻¹ * (sobolevBase m lam ξ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (inv_pos.mpr (hP_pos ξ)).le hinv 2
          _ = (max 1 c₀⁻¹) ^ 2 * ((sobolevBase m lam ξ)⁻¹) ^ 2 := mul_pow _ _ _
      have hwt : sobolevWeight m (s + 2) lam ξ * ((sobolevBase m lam ξ)⁻¹) ^ 2 =
          sobolevWeight m s lam ξ := by
        rw [sobolevWeight_add, sobolevWeight_eq_base, sobolevWeight_eq_base,
          show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_pow, mul_assoc,
          mul_inv_cancel₀ (pow_pos (sobolevBase_pos m lam ξ) 2).ne', mul_one]
      calc sobolevWeight m (s + 2) lam ξ * ((P ξ)⁻¹) ^ 2
          ≤ sobolevWeight m (s + 2) lam ξ *
              ((max 1 c₀⁻¹) ^ 2 * ((sobolevBase m lam ξ)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sobolevWeight_nonneg _ _ _ _)
        _ = (max 1 c₀⁻¹) ^ 2 *
              (sobolevWeight m (s + 2) lam ξ * ((sobolevBase m lam ξ)⁻¹) ^ 2) := by ring
        _ = (max 1 c₀⁻¹) ^ 2 * sobolevWeight m s lam ξ := by rw [hwt]

/-- Invertibility of constant-coefficient strongly elliptic operators `constEllipticOp G₀ s lam`,
with inverse norm bounded by `max 1 c₀⁻¹`, completely independent of `s` and `lam`. -/
def constEllipticEquiv (G₀ : Matrix (Fin m) (Fin m) ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G₀ a b * v b)
    (s : ℤ) (lam : ℝ) :
    SobolevH m V (s + 2) lam ≃L[ℂ] SobolevH m V s lam := by
  let P : EucSpace m → ℝ := fun ξ ↦
    max lam 1 + (2 * Real.pi) ^ 2 * ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b
  have hP_pos : ∀ ξ, 0 < P ξ := fun ξ ↦ by
    have hq : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, G₀ a b * ξ a * ξ b := by
      have h1 := hG₀ (fun i ↦ ξ i)
      have hnn : 0 ≤ c₀ * ∑ i, (ξ i) ^ 2 :=
        mul_nonneg hc₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact hnn.trans (h1.trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by ring)))
    have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
    unfold P; nlinarith [sq_nonneg (2 * Real.pi)]
  refine ContinuousLinearEquiv.ofContinuousLinearMap
    (constEllipticOp G₀ s lam) (constEllipticInv G₀ hc₀ hG₀ s lam)
    (ContinuousLinearMap.ext fun f ↦ sobolevH_ext_ae (by
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have hinv : (constEllipticInv (V := V) G₀ hc₀ hG₀ s lam f : EucSpace m → V) =ᵐ[volume]
          fun ξ ↦ ((P ξ : ℂ))⁻¹ • f ξ := by
        unfold constEllipticInv
        exact sobolevFreqMul_coeFn _ _ _ _ _ f
      filter_upwards [constEllipticOp_coeFn G₀ s lam (constEllipticInv G₀ hc₀ hG₀ s lam f),
        hinv] with ξ h1 h2
      rw [h1, h2, smul_smul]
      have hmul : ((P ξ : ℝ) : ℂ) * ((P ξ : ℂ))⁻¹ = 1 := by
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hP_pos ξ).ne')
      rw [hmul, one_smul]))
    (ContinuousLinearMap.ext fun u ↦ sobolevH_ext_ae (by
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have hinv : (constEllipticInv (V := V) G₀ hc₀ hG₀ s lam
          (constEllipticOp G₀ s lam u) : EucSpace m → V) =ᵐ[volume]
          fun ξ ↦ ((P ξ : ℂ))⁻¹ • (constEllipticOp G₀ s lam u) ξ := by
        unfold constEllipticInv
        exact sobolevFreqMul_coeFn _ _ _ _ _ _
      filter_upwards [hinv, constEllipticOp_coeFn G₀ s lam u] with ξ h1 h2
      rw [h1, h2, smul_smul]
      have hmul : ((P ξ : ℂ))⁻¹ * ((P ξ : ℝ) : ℂ) = 1 :=
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hP_pos ξ).ne')
      rw [hmul, one_smul]))

@[simp]
lemma constEllipticEquiv_toCLM (G₀ : Matrix (Fin m) (Fin m) ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G₀ a b * v b)
    (s : ℤ) (lam : ℝ) :
    (constEllipticEquiv (V := V) G₀ hc₀ hG₀ s lam :
        SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam) =
      constEllipticOp G₀ s lam := rfl

/-- `s`- and `lam`-independent norm bound for `(constEllipticEquiv G₀ hc₀ hG₀ s lam).symm`. -/
theorem norm_constEllipticEquiv_symm_le (G₀ : Matrix (Fin m) (Fin m) ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G₀ a b * v b)
    (s : ℤ) (lam : ℝ) (f : SobolevH m V s lam) :
    ‖(constEllipticEquiv (V := V) G₀ hc₀ hG₀ s lam).symm f‖ ≤ max 1 c₀⁻¹ * ‖f‖ := by
  change ‖constEllipticInv (V := V) G₀ hc₀ hG₀ s lam f‖ ≤ _
  unfold constEllipticInv
  exact norm_sobolevFreqMul_le _ _ _ _ _ f

theorem opNorm_constEllipticEquiv_symm_le (G₀ : Matrix (Fin m) (Fin m) ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G₀ a b * v b)
    (s : ℤ) (lam : ℝ) :
    ‖((constEllipticEquiv (V := V) G₀ hc₀ hG₀ s lam).symm :
        SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam)‖ ≤ max 1 c₀⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left 1 c₀⁻¹))
    (norm_constEllipticEquiv_symm_le G₀ hc₀ hG₀ s lam)

-- === SECTION 1.6: Dense Embedding of Schwartz and C_c^∞ Functions into SobolevH ===

lemma integrable_one_add_norm_sq_neg_m_succ (m : ℕ) :
    Integrable (fun ξ : EucSpace m ↦ (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ))) volume := by
  have hm : (Module.finrank ℝ (EucSpace m) : ℝ) < 2 * (m + 1 : ℝ) := by
    simp; linarith
  have h := integrable_rpow_neg_one_add_norm_sq (E := EucSpace m)
    (μ := (volume : Measure (EucSpace m))) (r := 2 * (m + 1 : ℝ)) hm
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  congr 1
  ring

lemma sobolevWeight_le_poly (m : ℕ) (s : ℤ) (lam : ℝ) (ξ : EucSpace m) :
    sobolevWeight m s lam ξ ≤
      (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * (1 + ‖ξ‖ ^ 2) ^ s.natAbs := by
  rcases le_or_gt (0 : ℤ) s with hs | hs
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simp only [sobolevWeight_eq_base, zpow_natCast, Int.natAbs_natCast, ← mul_pow]
    refine pow_le_pow_left₀ (sobolevBase_pos _ _ _).le ?_ k
    unfold sobolevBase
    nlinarith [le_max_right lam 1, sq_nonneg (2 * Real.pi), sq_nonneg ‖ξ‖]
  · have h1 : sobolevWeight m s lam ξ ≤ 1 :=
      zpow_le_one_of_nonpos₀ (sobolevBase_ge_one m lam ξ) hs.le
    have h2 : (1 : ℝ) ≤ (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs :=
      one_le_pow₀ (by linarith [le_max_right lam 1, sq_nonneg (2 * Real.pi)])
    have h3 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s.natAbs :=
      one_le_pow₀ (by linarith [sq_nonneg ‖ξ‖])
    nlinarith

omit [FiniteDimensional ℂ V] in
lemma schwartz_weighted_norm_sq_le (s : ℤ) (lam : ℝ) (g : 𝓢(EucSpace m, V))
    (ξ : EucSpace m) :
    sobolevWeight m s lam ξ * ‖g ξ‖ ^ 2 ≤
      ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs *
        (2 ^ (s.natAbs + m + 1) *
          (SchwartzMap.seminorm ℝ 0 0 g +
            SchwartzMap.seminorm ℝ (2 * (s.natAbs + m + 1)) 0 g)) ^ 2) *
        (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ)) := by
  set N : ℕ := s.natAbs + m + 1
  set M0 := SchwartzMap.seminorm ℝ 0 0 g
  set MN := SchwartzMap.seminorm ℝ (2 * N) 0 g
  have hM0 : 0 ≤ M0 := apply_nonneg _ _
  have hMN : 0 ≤ MN := apply_nonneg _ _
  have hbound_g : (1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖ ≤ 2 ^ N * (M0 + MN) := by
    rcases le_total 1 ‖ξ‖ with hle | hle
    · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
      have h2 : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N * ‖ξ‖ ^ (2 * N) := by
        calc (1 + ‖ξ‖ ^ 2) ^ N ≤ (2 * ‖ξ‖ ^ 2) ^ N := pow_le_pow_left₀ (by positivity) h1 N
          _ = 2 ^ N * (‖ξ‖ ^ 2) ^ N := mul_pow _ _ _
          _ = 2 ^ N * ‖ξ‖ ^ (2 * N) := by rw [← pow_mul]
      have h3 : ‖ξ‖ ^ (2 * N) * ‖g ξ‖ ≤ MN := SchwartzMap.norm_pow_mul_le_seminorm ℝ g (2 * N) ξ
      calc (1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖
          ≤ (2 ^ N * ‖ξ‖ ^ (2 * N)) * ‖g ξ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = 2 ^ N * (‖ξ‖ ^ (2 * N) * ‖g ξ‖) := by ring
        _ ≤ 2 ^ N * (M0 + MN) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
      have h2 : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) h1 N
      have h3 : ‖g ξ‖ ≤ M0 := SchwartzMap.norm_le_seminorm ℝ g ξ
      calc (1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖
          ≤ 2 ^ N * M0 := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ ≤ 2 ^ N * (M0 + MN) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1 : (1 + ‖ξ‖ ^ 2) ^ s.natAbs * ‖g ξ‖ ^ 2 ≤
      (2 ^ N * (M0 + MN)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ)) := by
    have hsq : ((1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖) ^ 2 ≤ (2 ^ N * (M0 + MN)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound_g 2
    have hge1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ N := one_le_pow₀ (by linarith [sq_nonneg ‖ξ‖])
    have hsplit : (1 + ‖ξ‖ ^ 2) ^ s.natAbs * (1 + ‖ξ‖ ^ 2) ^ (m + 1) =
        (1 + ‖ξ‖ ^ 2) ^ N := by rw [← pow_add]; rfl
    have hpos_m : 0 < (1 + ‖ξ‖ ^ 2) ^ (m + 1) := pow_pos hb1 (m + 1)
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ)) = ((1 + ‖ξ‖ ^ 2) ^ (m + 1))⁻¹ := by
      rw [Real.rpow_neg hb1.le, ← Real.rpow_natCast]; norm_cast
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ hpos_m]
    calc (1 + ‖ξ‖ ^ 2) ^ s.natAbs * ‖g ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (m + 1)
        = (1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖ ^ 2 := by rw [← hsplit]; ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ N * ((1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖ ^ 2) :=
          le_mul_of_one_le_left (by positivity) hge1
      _ = ((1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖) ^ 2 := by ring
      _ ≤ (2 ^ N * (M0 + MN)) ^ 2 := hsq
  calc sobolevWeight m s lam ξ * ‖g ξ‖ ^ 2
      ≤ ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * (1 + ‖ξ‖ ^ 2) ^ s.natAbs) * ‖g ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (sobolevWeight_le_poly m s lam ξ) (sq_nonneg _)
    _ = (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * ((1 + ‖ξ‖ ^ 2) ^ s.natAbs * ‖g ξ‖ ^ 2) := by
        ring
    _ ≤ (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs *
          ((2 ^ N * (M0 + MN)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * (2 ^ N * (M0 + MN)) ^ 2) *
          (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ)) := by ring

omit [FiniteDimensional ℂ V] in
lemma schwartz_memLp_sobolevMeasure (s : ℤ) (lam : ℝ) (g : 𝓢(EucSpace m, V)) :
    MemLp (g : EucSpace m → V) 2 (sobolevMeasure m s lam) := by
  rw [memLp_sobolevMeasure_iff]
  refine ⟨g.continuous.aestronglyMeasurable, ?_⟩
  set K : ℝ := (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs *
    (2 ^ (s.natAbs + m + 1) *
      (SchwartzMap.seminorm ℝ 0 0 g +
        SchwartzMap.seminorm ℝ (2 * (s.natAbs + m + 1)) 0 g)) ^ 2
  refine ((integrable_one_add_norm_sq_neg_m_succ m).const_mul K).mono'
    ((continuous_sobolevWeight m s lam).aestronglyMeasurable.mul
      (g.continuous.aestronglyMeasurable.norm.pow 2))
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sobolevWeight_nonneg _ _ _ _) (sq_nonneg _))]
  exact schwartz_weighted_norm_sq_le s lam g ξ

/-- Underlying linear map embedding Schwartz functions directly into frequency space `SobolevH`. -/
def schwartzToSobolevHLM (s : ℤ) (lam : ℝ) :
    𝓢(EucSpace m, V) →ₗ[ℂ] SobolevH m V s lam where
  toFun g := (schwartz_memLp_sobolevMeasure s lam g).toLp (g : EucSpace m → V)
  map_add' f g := sobolevH_ext_ae (by
    filter_upwards [(ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam (f + g))),
      (ae_sobolevMeasure_iff m s lam).mp
        (Lp.coeFn_add ((schwartz_memLp_sobolevMeasure s lam f).toLp _)
          ((schwartz_memLp_sobolevMeasure s lam g).toLp _)),
      (ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam f)),
      (ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam g))] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl)
  map_smul' c f := sobolevH_ext_ae (by
    filter_upwards [(ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam (c • f))),
      (ae_sobolevMeasure_iff m s lam).mp
        (Lp.coeFn_smul c ((schwartz_memLp_sobolevMeasure s lam f).toLp _)),
      (ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam f))] with ξ h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl)

/-- Continuous linear map embedding Schwartz functions directly into frequency space `SobolevH`. -/
def schwartzToSobolevH (s : ℤ) (lam : ℝ) :
    𝓢(EucSpace m, V) →L[ℂ] SobolevH m V s lam := by
  refine ⟨schwartzToSobolevHLM s lam, ?_⟩
  refine WithSeminorms.continuous_normedSpace_rng (SobolevH m V s lam)
    (schwartz_withSeminorms ℝ (EucSpace m) V) ((schwartzToSobolevHLM s lam).restrictScalars ℝ) ?_
  set N : ℕ := s.natAbs + m + 1
  set I0 : ℝ := ∫ ξ : EucSpace m, (1 + ‖ξ‖ ^ 2) ^ (-(m + 1 : ℝ))
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  set C : ℝ := Real.sqrt ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0) * 2 ^ (N + 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨{(0, 0), (2 * N, 0)}, ⟨C, hC⟩, fun g ↦ ?_⟩
  set M0 := SchwartzMap.seminorm ℝ 0 0 g
  set MN := SchwartzMap.seminorm ℝ (2 * N) 0 g
  have hM0 : 0 ≤ M0 := apply_nonneg _ _
  have hMN : 0 ≤ MN := apply_nonneg _ _
  have hmax : M0 + MN ≤ 2 * max M0 MN := by
    linarith [le_max_left M0 MN, le_max_right M0 MN]
  simp only [Seminorm.comp_apply, coe_normSeminorm, LinearMap.coe_restrictScalars,
    Finset.sup_insert, Finset.sup_singleton]
  change ‖schwartzToSobolevHLM s lam g‖ ≤ C * max M0 MN
  have hsq : ‖schwartzToSobolevHLM s lam g‖ ^ 2 ≤ (C * max M0 MN) ^ 2 := by
    rw [norm_sq_sobolevH_eq]
    have hcoe : (schwartzToSobolevHLM s lam g : EucSpace m → V) =ᵐ[volume] (g : EucSpace m → V) :=
      (ae_sobolevMeasure_iff m s lam).mp
        (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam g))
    have heq : ∫ ξ, sobolevWeight m s lam ξ * ‖schwartzToSobolevHLM s lam g ξ‖ ^ 2 =
        ∫ ξ, sobolevWeight m s lam ξ * ‖g ξ‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hcoe] with ξ hξ; rw [hξ])
    rw [heq]
    set K : ℝ := (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * (2 ^ N * (M0 + MN)) ^ 2
    have hle_int : ∫ ξ, sobolevWeight m s lam ξ * ‖g ξ‖ ^ 2 ≤ K * I0 := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((integrable_sobolevWeight_mul_norm_sq (schwartzToSobolevHLM s lam g)).congr (by
          filter_upwards [hcoe] with ξ hξ; rw [hξ]))
        ((integrable_one_add_norm_sq_neg_m_succ m).const_mul K)
        (ae_of_all _ fun ξ ↦ schwartz_weighted_norm_sq_le s lam g ξ)
    refine hle_int.trans ?_
    have hCsq : C ^ 2 = (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0 * (2 ^ (N + 1)) ^ 2 := by
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [mul_pow, hCsq]
    have hpow2 : (2 ^ N * (M0 + MN)) ^ 2 ≤ (2 ^ (N + 1)) ^ 2 * (max M0 MN) ^ 2 := by
      calc (2 ^ N * (M0 + MN)) ^ 2
          ≤ (2 ^ N * (2 * max M0 MN)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) 2
        _ = (2 ^ (N + 1)) ^ 2 * (max M0 MN) ^ 2 := by rw [pow_succ]; ring
    dsimp only [K]
    have hnn : 0 ≤ (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0 := by positivity
    calc (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * (2 ^ N * (M0 + MN)) ^ 2 * I0
        = ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0) * (2 ^ N * (M0 + MN)) ^ 2 := by ring
      _ ≤ ((max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0) *
            ((2 ^ (N + 1)) ^ 2 * (max M0 MN) ^ 2) := mul_le_mul_of_nonneg_left hpow2 hnn
      _ = (max lam 1 + (2 * Real.pi) ^ 2) ^ s.natAbs * I0 * (2 ^ (N + 1)) ^ 2 *
            (max M0 MN) ^ 2 := by ring
  nlinarith [norm_nonneg (schwartzToSobolevHLM s lam g),
    mul_nonneg hC (le_trans hM0 (le_max_left M0 MN))]

lemma schwartzToSobolevH_coeFn (s : ℤ) (lam : ℝ) (g : 𝓢(EucSpace m, V)) :
    (schwartzToSobolevH (V := V) s lam g : EucSpace m → V) =ᵐ[volume] (g : EucSpace m → V) :=
  (ae_sobolevMeasure_iff m s lam).mp (MemLp.coeFn_toLp (schwartz_memLp_sobolevMeasure s lam g))

/-- Continuous linear map sending a spatial Schwartz function `f` to `𝓕 f ∈ SobolevH m V s lam`. -/
def schwartzFourierToSobolevH (s : ℤ) (lam : ℝ) :
    𝓢(EucSpace m, V) →L[ℂ] SobolevH m V s lam :=
  (schwartzToSobolevH s lam).comp (SchwartzMap.fourierTransformCLM ℂ)

lemma schwartzFourierToSobolevH_coeFn (s : ℤ) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    (schwartzFourierToSobolevH (V := V) s lam f : EucSpace m → V) =ᵐ[volume]
      ((𝓕 f : 𝓢(EucSpace m, V)) : EucSpace m → V) :=
  schwartzToSobolevH_coeFn s lam (𝓕 f)

lemma sobolevZeroEquiv_schwartzToSobolevH (lam : ℝ) (g : 𝓢(EucSpace m, V)) :
    sobolevZeroEquiv m V lam (schwartzToSobolevH 0 lam g) = g.toLp 2 := by
  apply Lp.ext
  filter_upwards [sobolevZeroEquiv_coeFn (schwartzToSobolevH 0 lam g),
    schwartzToSobolevH_coeFn 0 lam g, g.coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3]

lemma sobolevToL2_schwartzFourierToSobolevH (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    sobolevToL2 m V lam (schwartzFourierToSobolevH 0 lam f) = f.toLp 2 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  unfold sobolevToL2 schwartzFourierToSobolevH
  simp only [LinearIsometryEquiv.trans_apply, ContinuousLinearMap.comp_apply]
  change (Lp.fourierTransformₗᵢ (EucSpace m) V).symm
    (sobolevZeroEquiv m V lam (schwartzToSobolevH 0 lam (𝓕 f))) = f.toLp 2
  rw [sobolevZeroEquiv_schwartzToSobolevH, ← SchwartzMap.toLp_fourier_eq]
  exact (Lp.fourierTransformₗᵢ (EucSpace m) V).symm_apply_apply (f.toLp 2)

lemma sobolevEmbed_schwartzFourierToSobolevH {s t : ℤ} (hst : t ≤ s) (lam : ℝ)
    (f : 𝓢(EucSpace m, V)) :
    sobolevEmbed s t hst (lam := lam) (schwartzFourierToSobolevH s lam f) =
      schwartzFourierToSobolevH t lam f := by
  apply sobolevH_ext_ae
  filter_upwards [sobolevEmbed_coeFn (V := V) s t hst _,
    schwartzFourierToSobolevH_coeFn s lam f,
    schwartzFourierToSobolevH_coeFn t lam f] with ξ h1 h2 h3
  rw [h1, h2, h3]

lemma sobolevChangeLam_schwartzFourierToSobolevH (s : ℤ) (lam₁ lam₂ : ℝ)
    (f : 𝓢(EucSpace m, V)) :
    sobolevChangeLam s lam₁ lam₂ (schwartzFourierToSobolevH s lam₁ f) =
      schwartzFourierToSobolevH s lam₂ f := by
  apply sobolevH_ext_ae
  filter_upwards [sobolevChangeLam_coeFn (V := V) s lam₁ lam₂ _,
    schwartzFourierToSobolevH_coeFn s lam₁ f,
    schwartzFourierToSobolevH_coeFn s lam₂ f] with ξ h1 h2 h3
  rw [h1, h2, h3]

/-- Direct Bessel isometry `H^s_λ ≃ₗᵢ[ℂ] H^0_λ` (avoiding `0 + s` casts). -/
def sobolevBesselToZero (s : ℤ) (lam : ℝ) :
    SobolevH m V s lam ≃ₗᵢ[ℂ] SobolevH m V 0 lam := by
  let fwd : SobolevH m V s lam →L[ℂ] SobolevH m V 0 lam :=
    sobolevFreqMul (fun ξ ↦ ((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ))
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_sobolevBase m lam).measurable.pow_const _))
      1 zero_le_one fun ξ ↦ by
        have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
        have hsq : ‖(((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
            sobolevWeight m s lam ξ := by
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
          have hmul : (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) := by push_cast; ring
          rw [hmul, Real.rpow_intCast]; rfl
        rw [sobolevWeight_zero, one_mul, one_pow, one_mul, hsq]
  let bwd : SobolevH m V 0 lam →L[ℂ] SobolevH m V s lam :=
    sobolevFreqMul (fun ξ ↦ ((sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) : ℝ))
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_sobolevBase m lam).measurable.pow_const _))
      1 zero_le_one fun ξ ↦ by
        have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
        have hsq : ‖(((sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
            sobolevWeight m (-s) lam ξ := by
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
          have hmul : -(s : ℝ) / 2 * (2 : ℕ) = (-s : ℤ) := by push_cast; ring
          rw [hmul, Real.rpow_intCast]; rfl
        rw [hsq, ← sobolevWeight_add, add_neg_cancel, sobolevWeight_zero, one_pow, one_mul]
  have hlinv : ∀ u, bwd (fwd u) = u := fun u ↦ sobolevH_ext_ae (by
    filter_upwards [sobolevFreqMul_coeFn (V := V) _ _ _ _ _ (fwd u),
      sobolevFreqMul_coeFn (V := V) _ _ _ _ _ u] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (sobolevBase_pos m lam ξ),
      show -(s : ℝ) / 2 + (s : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])
  have hrinv : ∀ u, fwd (bwd u) = u := fun u ↦ sobolevH_ext_ae (by
    filter_upwards [sobolevFreqMul_coeFn (V := V) _ _ _ _ _ (bwd u),
      sobolevFreqMul_coeFn (V := V) _ _ _ _ _ u] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (sobolevBase_pos m lam ξ),
      show (s : ℝ) / 2 + -(s : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul])
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
        (LinearMap.ext hrinv) (LinearMap.ext hlinv)
      norm_map' := fun u ↦ ?_ }
  have h1 : ‖fwd u‖ ≤ ‖u‖ := by
    simpa using norm_sobolevFreqMul_le _ _ 1 zero_le_one _ u
  have h2 : ‖u‖ ≤ ‖fwd u‖ := by
    calc ‖u‖ = ‖bwd (fwd u)‖ := by rw [hlinv]
      _ ≤ 1 * ‖fwd u‖ := norm_sobolevFreqMul_le _ _ 1 zero_le_one _ (fwd u)
      _ = ‖fwd u‖ := one_mul _
  exact le_antisymm h1 h2

lemma sobolevBesselToZero_coeFn (s : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    (sobolevBesselToZero (V := V) s lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ) : ℂ) • u ξ := by
  have h := sobolevFreqMul_coeFn (m := m) (V := V) (s := s) (t := 0) (lam₁ := lam) (lam₂ := lam)
    (fun ξ ↦ ((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ))
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_sobolevBase m lam).measurable.pow_const _))
    1 zero_le_one (fun ξ ↦ by
      have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
      have hsq : ‖(((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
          sobolevWeight m s lam ξ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        have hmul : (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) := by push_cast; ring
        rw [hmul, Real.rpow_intCast]; rfl
      rw [sobolevWeight_zero, one_mul, one_pow, one_mul, hsq]) u
  exact h

lemma sobolevBesselToZero_symm_coeFn (s : ℤ) (lam : ℝ) (u : SobolevH m V 0 lam) :
    ((sobolevBesselToZero (V := V) s lam).symm u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ (((sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) : ℝ) : ℂ) • u ξ := by
  have h := sobolevFreqMul_coeFn (m := m) (V := V) (s := 0) (t := s) (lam₁ := lam) (lam₂ := lam)
    (fun ξ ↦ ((sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) : ℝ))
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_sobolevBase m lam).measurable.pow_const _))
    1 zero_le_one (fun ξ ↦ by
      have hb : 0 < sobolevBase m lam ξ := sobolevBase_pos m lam ξ
      have hsq : ‖(((sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
          sobolevWeight m (-s) lam ξ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.le _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        have hmul : -(s : ℝ) / 2 * (2 : ℕ) = (-s : ℤ) := by push_cast; ring
        rw [hmul, Real.rpow_intCast]; rfl
      rw [hsq, ← sobolevWeight_add, add_neg_cancel, sobolevWeight_zero, one_pow, one_mul]) u
  exact h

lemma schwartzToSobolevH_denseRange (s : ℤ) (lam : ℝ) :
    DenseRange (schwartzToSobolevH (m := m) (V := V) s lam) := by
  have h0 : DenseRange (schwartzToSobolevH (m := m) (V := V) 0 lam) := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := EucSpace m) (F := V)
      (μ := volume) (p := 2) ENNReal.ofNat_ne_top
    have heq : (schwartzToSobolevH (m := m) (V := V) 0 lam : 𝓢(EucSpace m, V) → _) =
        (sobolevZeroEquiv m V lam).symm ∘ (SchwartzMap.toLpCLM ℂ V 2 volume) := by
      ext1 g
      apply (sobolevZeroEquiv m V lam).injective
      simp [sobolevZeroEquiv_schwartzToSobolevH]
    rw [heq]
    exact (sobolevZeroEquiv m V lam).symm.surjective.denseRange.comp hdense
      (sobolevZeroEquiv m V lam).symm.continuous
  have htemp : Function.HasTemperateGrowth
      (fun ξ : EucSpace m ↦ (sobolevBase m lam ξ) ^ (-(s : ℝ) / 2)) := by
    have hpow : ∀ ξ : EucSpace m,
        (sobolevBase m lam ξ) ^ (-(s : ℝ) / 2) =
          (max lam 1) ^ (-(s : ℝ) / 2) *
            (1 + ‖((2 * Real.pi / Real.sqrt (max lam 1)) • ξ)‖ ^ 2) ^ (-(s : ℝ) / 2) := fun ξ ↦ by
      have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
      rw [← Real.mul_rpow hl.le (by positivity)]
      congr 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
        Real.sq_sqrt hl.le]
      unfold sobolevBase
      field_simp [hl.ne']
    simp_rw [hpow]
    have h1 : Function.HasTemperateGrowth
        (fun ξ : EucSpace m ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ) / 2)) := by fun_prop
    have hlin : Function.HasTemperateGrowth
        (fun ξ : EucSpace m ↦ (2 * Real.pi / Real.sqrt (max lam 1)) • ξ) :=
      ((2 * Real.pi / Real.sqrt (max lam 1)) •
        ContinuousLinearMap.id ℝ (EucSpace m)).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const _).mul (h1.comp hlin)
  have hiso : ∀ g : 𝓢(EucSpace m, V),
      (sobolevBesselToZero (V := V) s lam).symm (schwartzToSobolevH 0 lam g) =
        schwartzToSobolevH s lam
          (SchwartzMap.smulLeftCLM V (fun ξ ↦ (sobolevBase m lam ξ) ^ (-(s : ℝ) / 2)) g) := by
    intro g
    apply sobolevH_ext_ae
    filter_upwards [sobolevBesselToZero_symm_coeFn (V := V) s lam (schwartzToSobolevH 0 lam g),
      schwartzToSobolevH_coeFn (V := V) 0 lam g,
      schwartzToSobolevH_coeFn (V := V) s lam _] with ξ h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply htemp]
    simp
  have hrange : Set.range ((sobolevBesselToZero (m := m) (V := V) s lam).symm ∘
      schwartzToSobolevH (m := m) (V := V) 0 lam) ⊆
      Set.range (schwartzToSobolevH (m := m) (V := V) s lam) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (hiso g).symm⟩
  exact Dense.mono hrange
    ((sobolevBesselToZero (m := m) (V := V) s lam).symm.surjective.denseRange.comp h0
      (sobolevBesselToZero (m := m) (V := V) s lam).symm.continuous)

lemma schwartzFourierToSobolevH_denseRange (s : ℤ) (lam : ℝ) :
    DenseRange (schwartzFourierToSobolevH (m := m) (V := V) s lam) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hsurj : Function.Surjective (SchwartzMap.fourierTransformCLM (V := EucSpace m) (E := V) ℂ) :=
    (FourierTransform.fourierEquiv ℂ 𝓢(EucSpace m, V)).surjective
  exact (schwartzToSobolevH_denseRange s lam).comp hsurj.denseRange
    (schwartzToSobolevH s lam).continuous

/-- Embed a smooth compactly supported function `f ∈ C_c^∞(ℝ^m, V)` into `SobolevH m V s lam`. -/
def ccInfToSobolevH (s : ℤ) (lam : ℝ) (f : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    SobolevH m V s lam :=
  schwartzFourierToSobolevH s lam (hf_supp.toSchwartzMap hf_cd)

lemma sobolevToL2_ccInfToSobolevH (lam : ℝ) (f : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    sobolevToL2 m V lam (ccInfToSobolevH 0 lam f hf_cd hf_supp) =
      (hf_supp.toSchwartzMap hf_cd).toLp 2 :=
  sobolevToL2_schwartzFourierToSobolevH lam (hf_supp.toSchwartzMap hf_cd)

lemma ccInfToSobolevH_zero (lam : ℝ) (f : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    sobolevZeroEquiv m V lam (ccInfToSobolevH 0 lam f hf_cd hf_supp) =
      (letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
       Lp.fourierTransformₗᵢ (EucSpace m) V ((hf_supp.toSchwartzMap hf_cd).toLp 2)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  unfold ccInfToSobolevH schwartzFourierToSobolevH
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply]
  rw [sobolevZeroEquiv_schwartzToSobolevH, ← SchwartzMap.toLp_fourier_eq]
  rfl

lemma sobolevEmbed_ccInfToSobolevH {s t : ℤ} (hst : t ≤ s) (lam : ℝ) (f : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    sobolevEmbed s t hst (lam := lam) (ccInfToSobolevH s lam f hf_cd hf_supp) =
      ccInfToSobolevH t lam f hf_cd hf_supp :=
  sobolevEmbed_schwartzFourierToSobolevH hst lam _

lemma sobolevDeriv_schwartzFourierToSobolevH (a : Fin m) (s : ℤ) (lam : ℝ)
    (f : 𝓢(EucSpace m, V)) :
    sobolevDeriv a s lam (schwartzFourierToSobolevH s lam f) =
      schwartzFourierToSobolevH (s - 1) lam
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f) := by
  apply sobolevH_ext_ae
  filter_upwards [sobolevDeriv_coeFn (V := V) a s lam (schwartzFourierToSobolevH s lam f),
    schwartzFourierToSobolevH_coeFn (V := V) s lam f,
    schwartzFourierToSobolevH_coeFn (V := V) (s - 1) lam _] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : Function.HasTemperateGrowth
      (fun x : EucSpace m ↦ inner ℝ x (EuclideanSpace.single a (1 : ℝ))) := by
    have : (fun x : EucSpace m ↦ inner ℝ x (EuclideanSpace.single a (1 : ℝ))) =
        fun x ↦ (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))) x := by
      ext x; rw [real_inner_comm]; rfl
    rw [this]
    exact (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply htemp]
  have hinner : inner ℝ ξ (EuclideanSpace.single a (1 : ℝ)) = ξ a := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hinner, ← Complex.coe_smul, smul_smul]

lemma sobolevDeriv_ccInfToSobolevH (a : Fin m) (s : ℤ) (lam : ℝ) (f : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hdf_cd : ContDiff ℝ ∞ (eucPartial a f)) (hdf_supp : HasCompactSupport (eucPartial a f)) :
    sobolevDeriv a s lam (ccInfToSobolevH s lam f hf_cd hf_supp) =
      ccInfToSobolevH (s - 1) lam (eucPartial a f) hdf_cd hdf_supp := by
  unfold ccInfToSobolevH
  rw [sobolevDeriv_schwartzFourierToSobolevH]
  refine congrArg (schwartzFourierToSobolevH (s - 1) lam) ?_
  ext x
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single a (1 : ℝ)) _ x

lemma inner_ccInfToSobolevH_zero (lam : ℝ) (f g : EucSpace m → V)
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ⟪ccInfToSobolevH 0 lam f hf_cd hf_supp, ccInfToSobolevH 0 lam g hg_cd hg_supp⟫_ℂ =
      ∫ x, ⟪f x, g x⟫_ℂ := by
  rw [← (sobolevToL2 m V lam).inner_map_map,
    sobolevToL2_ccInfToSobolevH, sobolevToL2_ccInfToSobolevH, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hf_supp.toSchwartzMap hf_cd).coeFn_toLp 2 volume,
    (hg_supp.toSchwartzMap hg_cd).coeFn_toLp 2 volume] with x hx1 hx2
  rw [hx1, hx2]; rfl

/-- Density of `C_c^∞(ℝ^m, V)` inside `SobolevH m V s lam` for every `s : ℤ` and `lam : ℝ`. -/
theorem ccInfToSobolevH_dense (s : ℤ) (lam : ℝ) :
    Dense {u : SobolevH m V s lam |
      ∃ (f : EucSpace m → V) (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f),
        u = ccInfToSobolevH s lam f hf_cd hf_supp} := by
  have h1 : Dense (schwartzFourierToSobolevH (m := m) (V := V) s lam ''
      {f : 𝓢(EucSpace m, V) | HasCompactSupport (f : EucSpace m → V)}) :=
    (schwartzFourierToSobolevH_denseRange s lam).dense_image
      (schwartzFourierToSobolevH s lam).continuous SchwartzMap.dense_hasCompactSupport
  refine h1.mono ?_
  rintro _ ⟨f, hf_supp, rfl⟩
  exact ⟨(f : EucSpace m → V), f.smooth ⊤, hf_supp, rfl⟩

-- === SECTION 2: C_c^∞ Multiplication Operator and λ^{-1/2} Commutator Bound ===

/-- Supremum operator norm `sup_x ‖A x‖` of an operator-valued field `A : ℝ^m → (V →L[ℂ] V)`. -/
def supNormOp (A : EucSpace m → (V →L[ℂ] V)) : ℝ :=
  ⨆ x : EucSpace m, ‖A x‖

omit [FiniteDimensional ℂ V] in
lemma supNormOp_nonneg (A : EucSpace m → (V →L[ℂ] V)) : 0 ≤ supNormOp A :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma bddAbove_norm_range_of_hasCompactSupport {W : Type*} [NormedAddCommGroup W]
    {F : EucSpace m → W} (hF_cont : Continuous F) (hF_supp : HasCompactSupport F) :
    BddAbove (Set.range fun x ↦ ‖F x‖) := by
  have hK : IsCompact (tsupport F) := hF_supp
  rcases (tsupport F).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : x ∉ tsupport F := by simp [hemp]
    have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hF_cont.norm.continuousOn
    refine ⟨max ‖F x₀‖ 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ tsupport F
    · exact (hx₀ hx).trans (le_max_left _ _)
    · have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]

omit [FiniteDimensional ℂ V] in
lemma norm_le_supNormOp {A : EucSpace m → (V →L[ℂ] V)} (hA_cont : Continuous A)
    (hA_supp : HasCompactSupport A) (x : EucSpace m) :
    ‖A x‖ ≤ supNormOp A :=
  le_ciSup (bddAbove_norm_range_of_hasCompactSupport hA_cont hA_supp) x

omit [FiniteDimensional ℂ V] in
lemma supNormOp_le {A : EucSpace m → (V →L[ℂ] V)} {M : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ M) : supNormOp A ≤ M :=
  ciSup_le hA

/-- Scalar multiplication field `x ↦ χ x • id_V`. -/
def scalarMulOp (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (χ : EucSpace m → ℂ) : EucSpace m → (V →L[ℂ] V) :=
  fun x ↦ χ x • ContinuousLinearMap.id ℂ V

lemma scalarMulOp_contDiff {χ : EucSpace m → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (scalarMulOp V χ) :=
  hχ.smul contDiff_const

lemma scalarMulOp_hasCompactSupport {χ : EucSpace m → ℂ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (scalarMulOp V χ) :=
  hχ.mono (fun x hx ↦ by
    intro h0
    exact hx (by simp [scalarMulOp, h0]))

lemma norm_scalarMulOp_le (χ : EucSpace m → ℂ) (x : EucSpace m) :
    ‖scalarMulOp V χ x‖ ≤ ‖χ x‖ := by
  unfold scalarMulOp
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- Real-linear continuous adjoint map on `V →L[ℂ] V`. -/
def adjointRealCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  { toLinearMap :=
      { toFun := fun T ↦ ContinuousLinearMap.adjoint T
        map_add' := fun T₁ T₂ ↦ map_add ContinuousLinearMap.adjoint T₁ T₂
        map_smul' := fun c T ↦ by
          change ContinuousLinearMap.adjoint ((c : ℂ) • T) = (c : ℂ) • ContinuousLinearMap.adjoint T
          rw [map_smulₛₗ]
          simp }
    cont := ContinuousLinearMap.adjoint.continuous }

lemma adjoint_op_contDiff {A : EucSpace m → (V →L[ℂ] V)} (hA_cd : ContDiff ℝ ∞ A) :
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    ContDiff ℝ ∞ (fun x ↦ ContinuousLinearMap.adjoint (A x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact (adjointRealCLM V).contDiff.comp hA_cd

lemma adjoint_op_hasCompactSupport {A : EucSpace m → (V →L[ℂ] V)} (hA_supp : HasCompactSupport A) :
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    HasCompactSupport (fun x ↦ ContinuousLinearMap.adjoint (A x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact hA_supp.mono (fun x hx h0 ↦ hx (by
    change ContinuousLinearMap.adjoint (A x) = 0
    rw [h0, map_zero]))

lemma supNormOp_adjoint (A : EucSpace m → (V →L[ℂ] V)) :
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    supNormOp (fun x ↦ ContinuousLinearMap.adjoint (A x)) = supNormOp A := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  unfold supNormOp
  congr 1
  ext x
  exact ContinuousLinearMap.adjoint.norm_map (A x)

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma eucPartial_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Fin m) {F : EucSpace m → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (eucPartial a F) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ W (EuclideanSpace.single a (1 : ℝ))).contDiff.comp h1

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma eucPartial_hasCompactSupport {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Fin m) {F : EucSpace m → W} (hF : HasCompactSupport F) :
    HasCompactSupport (eucPartial a F) := by
  refine HasCompactSupport.of_support_subset_isCompact hF fun x hx ↦ ?_
  by_contra hnot
  have hev : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have h0 : fderiv ℝ F x = 0 := by
    rw [hev.fderiv_eq]
    simp
  exact hx (by simp [eucPartial, h0])

/-- Continuous `ℝ`-linear map restricting complex-linear operators to real-linear operators. -/
def restrictScalarsCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    (V →L[ℂ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun T ↦ by
      change ‖T.restrictScalars ℝ‖ ≤ 1 * ‖T‖
      rw [one_mul, ContinuousLinearMap.norm_restrictScalars]

omit [FiniteDimensional ℂ V] in
lemma contDiff_clm_apply_complex {A : EucSpace m → (V →L[ℂ] V)} {f : EucSpace m → V}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ A x (f x)) :=
  ((restrictScalarsCLM V).contDiff.comp hA).clm_apply hf

omit [FiniteDimensional ℂ V] in
lemma contDiff_clm_comp_complex {A B : EucSpace m → (V →L[ℂ] V)}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x ↦ (A x).comp (B x)) := by
  let compBil : (V →L[ℂ] V) →L[ℝ] ((V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V)) :=
    LinearMap.mkContinuous
      { toFun := fun S ↦
          LinearMap.mkContinuous
            { toFun := fun T ↦ S.comp T
              map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.comp_add S T₁ T₂
              map_smul' := fun c T ↦ by
                ext v; simp [ContinuousLinearMap.comp_apply] }
            ‖S‖ fun T ↦ ContinuousLinearMap.opNorm_comp_le S T
        map_add' := fun S₁ S₂ ↦ by ext T v; simp
        map_smul' := fun c S ↦ by ext T v; simp }
      1 fun S ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun T ↦ ?_
        exact ContinuousLinearMap.opNorm_comp_le S T
  exact (compBil.contDiff.comp hA).clm_apply hB

/-- Pointwise multiplication of a Schwartz function by `A ∈ C_c^∞(ℝ^m, V →L[ℂ] V)`. -/
def mulSchwartz (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) :
    𝓢(EucSpace m, V) →ₗ[ℂ] 𝓢(EucSpace m, V) where
  toFun f :=
    HasCompactSupport.toSchwartzMap
      (hA_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
      (contDiff_clm_apply_complex hA_cd (f.smooth ⊤))
  map_add' f g := by
    ext x
    simp [HasCompactSupport.toSchwartzMap_toFun, map_add]
  map_smul' c f := by
    ext x
    simp [HasCompactSupport.toSchwartzMap_toFun, map_smul]

omit [FiniteDimensional ℂ V] in
@[simp]
lemma mulSchwartz_apply (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (f : 𝓢(EucSpace m, V)) (x : EucSpace m) :
    mulSchwartz A hA_cd hA_supp f x = A x (f x) :=
  HasCompactSupport.toSchwartzMap_toFun
    (hA_supp.mono fun y hy h0 ↦ hy (by simp [h0]))
    (contDiff_clm_apply_complex hA_cd (f.smooth ⊤)) x

omit [FiniteDimensional ℂ V] in
lemma lineDerivOp_mulSchwartz (a : Fin m) (A : EucSpace m → (V →L[ℂ] V))
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A) (f : 𝓢(EucSpace m, V)) :
    LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) (mulSchwartz A hA_cd hA_supp f) =
      mulSchwartz A hA_cd hA_supp
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f) +
      mulSchwartz (eucPartial a A) (eucPartial_contDiff a hA_cd)
        (eucPartial_hasCompactSupport a hA_supp) f := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply, mulSchwartz_apply,
    mulSchwartz_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hA_diff : HasFDerivAt A (fderiv ℝ A x) x :=
    (hA_cd.differentiable (by simp) x).hasFDerivAt
  have hAr_diff : HasFDerivAt (fun y ↦ (A y).restrictScalars ℝ)
      ((restrictScalarsCLM V).comp (fderiv ℝ A x)) x :=
    (restrictScalarsCLM V).hasFDerivAt.comp x hA_diff
  have hf_diff : HasFDerivAt (f : EucSpace m → V) (fderiv ℝ (f : EucSpace m → V) x) x :=
    ((f.smooth ⊤).differentiable (by simp) x).hasFDerivAt
  have hprod := hAr_diff.clm_apply hf_diff
  have hfun : (mulSchwartz A hA_cd hA_supp f : EucSpace m → V) =
      fun y ↦ (A y).restrictScalars ℝ (f y) := by
    ext y; exact mulSchwartz_apply A hA_cd hA_supp f y
  rw [hfun, hprod.fderiv]
  simp [eucPartial, restrictScalarsCLM]
  rfl

/-- Exact Minkowski inequality in `ℝ × (Fin m → ℝ)` preserving the leading constant. -/
private lemma sqrt_sq_add_sum_add_sq_le {x : ℝ} {y z : Fin m → ℝ}
    (hy : ∀ a, 0 ≤ y a) (hz : ∀ a, 0 ≤ z a) :
    Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a + z a) ^ 2) ≤
      Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) + Real.sqrt (∑ a : Fin m, (z a) ^ 2) := by
  have h1 : 0 ≤ x ^ 2 + ∑ a : Fin m, (y a + z a) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ x ^ 2 + ∑ a : Fin m, (y a) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ ∑ a : Fin m, (z a) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_sq : (∑ a : Fin m, y a * z a) ^ 2 ≤
      (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (z a) ^ 2) := by
    calc (∑ a : Fin m, y a * z a) ^ 2
        ≤ (∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (z a) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y z
      _ ≤ (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (z a) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) h3
  have hcs : ∑ a : Fin m, y a * z a ≤
      Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) * Real.sqrt (∑ a : Fin m, (z a) ^ 2) := by
    have hnn : 0 ≤ ∑ a : Fin m, y a * z a :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hy a) (hz a)
    have hrhs_nn : 0 ≤ Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) *
        Real.sqrt (∑ a : Fin m, (z a) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (∑ a : Fin m, y a * z a) ^ 2 ≤
        (Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) * Real.sqrt (∑ a : Fin m, (z a) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2, Real.sq_sqrt h3]
      exact hcs_sq
    nlinarith
  have hexpand : x ^ 2 + ∑ a : Fin m, (y a + z a) ^ 2 =
      (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) + (∑ a : Fin m, (z a) ^ 2) +
        2 * ∑ a : Fin m, y a * z a := by
    have hterm : ∀ a : Fin m, (y a + z a) ^ 2 = (y a) ^ 2 + (z a) ^ 2 + 2 * (y a * z a) :=
      fun a ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hsq_le : (Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a + z a) ^ 2)) ^ 2 ≤
      (Real.sqrt (x ^ 2 + ∑ a : Fin m, (y a) ^ 2) + Real.sqrt (∑ a : Fin m, (z a) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt h1, add_sq, Real.sq_sqrt h2, Real.sq_sqrt h3, hexpand]
    linarith
  nlinarith [Real.sqrt_nonneg (x ^ 2 + ∑ a : Fin m, (y a + z a) ^ 2),
    Real.sqrt_nonneg (x ^ 2 + ∑ a : Fin m, (y a) ^ 2),
    Real.sqrt_nonneg (∑ a : Fin m, (z a) ^ 2)]

lemma norm_mulSchwartz_sobolevH_zero (A : EucSpace m → (V →L[ℂ] V))
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    ‖schwartzFourierToSobolevH 0 lam (mulSchwartz A hA_cd hA_supp f)‖ ≤
      supNormOp A * ‖schwartzFourierToSobolevH 0 lam f‖ := by
  have hnorm_l2 : ∀ g : 𝓢(EucSpace m, V),
      ‖schwartzFourierToSobolevH (V := V) 0 lam g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := fun g ↦ by
    rw [← (sobolevToL2 m V lam).norm_map, sobolevToL2_schwartzFourierToSobolevH]
    have h1 : (‖g.toLp 2 (μ := volume)‖ ^ 2 : ℝ) =
        (⟪g.toLp 2 (μ := volume), g.toLp 2 (μ := volume)⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖g.toLp 2 (μ := volume)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, L2.inner_def,
      show (∫ x, ⟪(g.toLp 2 (μ := volume)) x, (g.toLp 2 (μ := volume)) x⟫_ℂ).re =
        Complex.reCLM (∫ x, ⟪(g.toLp 2 (μ := volume)) x, (g.toLp 2 (μ := volume)) x⟫_ℂ) from rfl,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    change (⟪(g.toLp 2 (μ := volume)) x, (g.toLp 2 (μ := volume)) x⟫_ℂ).re = ‖g x‖ ^ 2
    rw [hx, inner_self_eq_norm_sq_to_K]
    change ((‖g x‖ : ℂ) ^ 2).re = ‖g x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ‖schwartzFourierToSobolevH 0 lam (mulSchwartz A hA_cd hA_supp f)‖ ^ 2 ≤
      (supNormOp A * ‖schwartzFourierToSobolevH 0 lam f‖) ^ 2 := by
    rw [hnorm_l2, mul_pow, hnorm_l2, ← integral_const_mul]
    refine integral_mono_ae
      ((mulSchwartz A hA_cd hA_supp f).memLp 2 volume |>.integrable_norm_pow two_ne_zero)
      (((f.memLp 2 volume).integrable_norm_pow two_ne_zero).const_mul _)
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mulSchwartz_apply, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (ContinuousLinearMap.le_opNorm (A x) (f x)).trans
      (mul_le_mul_of_nonneg_right (norm_le_supNormOp hA_cd.continuous hA_supp x) (norm_nonneg _))
  nlinarith [norm_nonneg (schwartzFourierToSobolevH 0 lam (mulSchwartz A hA_cd hA_supp f)),
    mul_nonneg (supNormOp_nonneg A) (norm_nonneg (schwartzFourierToSobolevH 0 lam f))]

private lemma norm_sobolevDeriv_succ_schwartzFourier (a : Fin m) (s : ℤ) (lam : ℝ)
    (f : 𝓢(EucSpace m, V)) :
    ‖sobolevDeriv a (s + 1) lam (schwartzFourierToSobolevH (s + 1) lam f)‖ =
      ‖schwartzFourierToSobolevH s lam
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f)‖ := by
  have hsq : ‖sobolevDeriv a (s + 1) lam (schwartzFourierToSobolevH (s + 1) lam f)‖ ^ 2 =
      ‖schwartzFourierToSobolevH s lam
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f)‖ ^ 2 := by
    rw [sobolevDeriv_schwartzFourierToSobolevH, norm_sq_sobolevH_eq, norm_sq_sobolevH_eq]
    refine integral_congr_ae ?_
    filter_upwards [schwartzFourierToSobolevH_coeFn (V := V) (s + 1 - 1) lam _,
      schwartzFourierToSobolevH_coeFn (V := V) s lam _] with ξ h1 h2
    rw [h1, h2, add_sub_cancel_right]
  nlinarith [norm_nonneg (sobolevDeriv a (s + 1) lam (schwartzFourierToSobolevH (s + 1) lam f)),
    norm_nonneg (schwartzFourierToSobolevH s lam
      (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f))]

private lemma norm_sobolevH_cast_succ (k : ℕ) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    ‖schwartzFourierToSobolevH (V := V) ((k + 1 : ℕ) : ℤ) lam f‖ =
      ‖schwartzFourierToSobolevH (V := V) ((k : ℤ) + 1) lam f‖ := by
  have h : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
  rw [h]

/-- Inductive `λ`-weighted norm bound on `𝓢` for all `k : ℕ`, with exact leading constant
`supNormOp A` and lower-order commutator term `C * (√(max lam 1))⁻¹` independent of `lam`. -/
theorem exists_mulSchwartz_sobolevH_nat_bound (k : ℕ) :
    ∀ (A : EucSpace m → (V →L[ℂ] V)) (_hA_cd : ContDiff ℝ ∞ A) (_hA_supp : HasCompactSupport A),
      ∃ C ≥ 0, ∀ (lam : ℝ) (f : 𝓢(EucSpace m, V)),
        ‖schwartzFourierToSobolevH (k : ℤ) lam (mulSchwartz A _hA_cd _hA_supp f)‖ ≤
          (supNormOp A + C * (Real.sqrt (max lam 1))⁻¹) *
            ‖schwartzFourierToSobolevH (k : ℤ) lam f‖ := by
  induction k with
  | zero =>
    intro A hA_cd hA_supp
    refine ⟨0, le_rfl, fun lam f ↦ ?_⟩
    simpa using norm_mulSchwartz_sobolevH_zero A hA_cd hA_supp lam f
  | succ k ih =>
    intro A hA_cd hA_supp
    obtain ⟨CA, hCA_nn, hCA⟩ := ih A hA_cd hA_supp
    have hda : ∀ a : Fin m, ∃ Ca ≥ 0, ∀ (lam : ℝ) (f : 𝓢(EucSpace m, V)),
        ‖schwartzFourierToSobolevH (k : ℤ) lam
          (mulSchwartz (eucPartial a A) (eucPartial_contDiff a hA_cd)
            (eucPartial_hasCompactSupport a hA_supp) f)‖ ≤
          (supNormOp (eucPartial a A) + Ca * (Real.sqrt (max lam 1))⁻¹) *
            ‖schwartzFourierToSobolevH (k : ℤ) lam f‖ :=
      fun a ↦ ih (eucPartial a A) (eucPartial_contDiff a hA_cd)
        (eucPartial_hasCompactSupport a hA_supp)
    choose Ca hCa_nn hCa using hda
    let Ka : Fin m → ℝ := fun a ↦ supNormOp (eucPartial a A) + Ca a
    have hKa_nn : ∀ a, 0 ≤ Ka a := fun a ↦ add_nonneg (supNormOp_nonneg _) (hCa_nn a)
    refine ⟨CA + Real.sqrt (∑ a : Fin m, (Ka a) ^ 2),
      add_nonneg hCA_nn (Real.sqrt_nonneg _), fun lam f ↦ ?_⟩
    rw [norm_sobolevH_cast_succ, norm_sobolevH_cast_succ]
    set lam' := max lam 1
    have hlam'_ge1 : 1 ≤ lam' := le_max_right lam 1
    have hlam'_pos : 0 < lam' := lt_of_lt_of_le zero_lt_one hlam'_ge1
    have hsqrt_ge1 : 1 ≤ Real.sqrt lam' := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam'_ge1
    have hinv_le1 : (Real.sqrt lam')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
    have hinv_nn : 0 ≤ (Real.sqrt lam')⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    set M := supNormOp A + CA * (Real.sqrt lam')⁻¹
    have hM_nn : 0 ≤ M := add_nonneg (supNormOp_nonneg A) (mul_nonneg hCA_nn hinv_nn)
    set u := schwartzFourierToSobolevH ((k : ℤ) + 1) lam f
    set w := schwartzFourierToSobolevH ((k : ℤ) + 1) lam (mulSchwartz A hA_cd hA_supp f)
    have hsucc_w := sobolevH_norm_sq_succ (V := V) (k : ℤ) lam w
    have hsucc_u := sobolevH_norm_sq_succ (V := V) (k : ℤ) lam u
    have hw_eq : ‖w‖ = Real.sqrt (lam' * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) w‖ ^ 2 +
        ∑ a : Fin m, ‖sobolevDeriv a ((k : ℤ) + 1) lam w‖ ^ 2) := by
      rw [← hsucc_w, Real.sqrt_sq (norm_nonneg _)]
    have hu_eq : ‖u‖ = Real.sqrt (lam' * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖ ^ 2 +
        ∑ a : Fin m, ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖ ^ 2) := by
      rw [← hsucc_u, Real.sqrt_sq (norm_nonneg _)]
    have h0_bound : ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) w‖ ≤
        M * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖ := by
      simpa [w, u, sobolevEmbed_schwartzFourierToSobolevH] using hCA lam f
    have hd_bound : ∀ a : Fin m,
        ‖sobolevDeriv a ((k : ℤ) + 1) lam w‖ ≤
          M * ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖ +
          Ka a * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖ := fun a ↦ by
      rw [norm_sobolevDeriv_succ_schwartzFourier, norm_sobolevDeriv_succ_schwartzFourier,
        lineDerivOp_mulSchwartz, map_add]
      refine (norm_add_le _ _).trans (add_le_add (hCA lam _) ?_)
      have h1 := hCa a lam f
      have h2 : supNormOp (eucPartial a A) + Ca a * (Real.sqrt lam')⁻¹ ≤ Ka a := by
        dsimp only [Ka]; nlinarith [hCa_nn a, hinv_le1]
      rw [sobolevEmbed_schwartzFourierToSobolevH]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hstep1 : ‖w‖ ≤
        Real.sqrt ((Real.sqrt lam' * (M * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖)) ^ 2 +
          ∑ a : Fin m, (M * ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖ +
            Ka a * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖) ^ 2) := by
      rw [hw_eq]
      refine Real.sqrt_le_sqrt (add_le_add ?_ (Finset.sum_le_sum fun a _ ↦ ?_))
      · rw [mul_pow, Real.sq_sqrt hlam'_pos.le]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h0_bound 2) hlam'_pos.le
      · exact pow_le_pow_left₀ (norm_nonneg _) (hd_bound a) 2
    have hmink := sqrt_sq_add_sum_add_sq_le
      (x := Real.sqrt lam' * (M * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖))
      (y := fun a ↦ M * ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖)
      (fun a ↦ mul_nonneg hM_nn (norm_nonneg _))
      (z := fun a ↦ Ka a * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖)
      (fun a ↦ mul_nonneg (hKa_nn a) (norm_nonneg _))
    have hterm1 : Real.sqrt
        ((Real.sqrt lam' * (M * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖)) ^ 2 +
          ∑ a : Fin m, (M * ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖) ^ 2) = M * ‖u‖ := by
      have hfactor :
          (Real.sqrt lam' * (M * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖)) ^ 2 +
            ∑ a : Fin m, (M * ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖) ^ 2 =
            M ^ 2 * (lam' * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖ ^ 2 +
              ∑ a : Fin m, ‖sobolevDeriv a ((k : ℤ) + 1) lam u‖ ^ 2) := by
        simp_rw [mul_pow, Real.sq_sqrt hlam'_pos.le, ← Finset.mul_sum]
        ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nn, ← hu_eq]
    have hterm2 : Real.sqrt (∑ a : Fin m,
        (Ka a * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖) ^ 2) ≤
        Real.sqrt (∑ a : Fin m, (Ka a) ^ 2) * (Real.sqrt lam')⁻¹ * ‖u‖ := by
      have hfactor : ∑ a : Fin m, (Ka a * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖) ^ 2 =
          (∑ a : Fin m, (Ka a) ^ 2) * ‖sobolevEmbed ((k : ℤ) + 1) (k : ℤ) (by omega) u‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
      rw [hfactor, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hstep := norm_sobolevEmbed_le (V := V) ((k : ℤ) + 1) (k : ℤ) (by omega) (lam := lam) u
      have hexp : (max lam 1) ^ ((((k : ℤ) - ((k : ℤ) + 1) : ℤ) : ℝ) / 2) =
          (Real.sqrt (max lam 1))⁻¹ := by
        have hsub : (k : ℤ) - ((k : ℤ) + 1) = -1 := by ring
        rw [hsub, Int.cast_neg, Int.cast_one, neg_div,
          Real.rpow_neg hlam'_pos.le, Real.sqrt_eq_rpow]
      rwa [hexp] at hstep
    calc ‖w‖ ≤ M * ‖u‖ + Real.sqrt (∑ a : Fin m, (Ka a) ^ 2) * (Real.sqrt lam')⁻¹ * ‖u‖ := by
          have := hstep1.trans hmink
          rw [hterm1] at this
          linarith
      _ = (supNormOp A + (CA + Real.sqrt (∑ a : Fin m, (Ka a) ^ 2)) * (Real.sqrt lam')⁻¹) *
            ‖u‖ := by dsimp only [M]; ring

/-- Nonnegative-order multiplication operator `sobolevMulNat A k lam : H^k_λ →L H^k_λ`. -/
def sobolevMulNat (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (k : ℕ) (lam : ℝ) :
    SobolevH m V (k : ℤ) lam →L[ℂ] SobolevH m V (k : ℤ) lam :=
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  ((schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap.comp
    (mulSchwartz A hA_cd hA_supp)).extendOfNorm
      (schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap

lemma sobolevMulNat_schwartzFourier (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (k : ℕ) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    sobolevMulNat A hA_cd hA_supp k lam (schwartzFourierToSobolevH (k : ℤ) lam f) =
      schwartzFourierToSobolevH (k : ℤ) lam (mulSchwartz A hA_cd hA_supp f) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  obtain ⟨C, _, hC⟩ := exists_mulSchwartz_sobolevH_nat_bound (V := V) k A hA_cd hA_supp
  exact LinearMap.extendOfNorm_eq
    (f := (schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap.comp (mulSchwartz A hA_cd hA_supp))
    (e := (schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap)
    (schwartzFourierToSobolevH_denseRange (k : ℤ) lam)
    ⟨supNormOp A + C * (Real.sqrt (max lam 1))⁻¹, fun g ↦ hC lam g⟩ f

lemma norm_sobolevMulNat_le_of_bound (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (k : ℕ) (lam : ℝ) {B : ℝ}
    (hB : ∀ f : 𝓢(EucSpace m, V),
      ‖schwartzFourierToSobolevH (k : ℤ) lam (mulSchwartz A hA_cd hA_supp f)‖ ≤
        B * ‖schwartzFourierToSobolevH (k : ℤ) lam f‖)
    (u : SobolevH m V (k : ℤ) lam) :
    ‖sobolevMulNat A hA_cd hA_supp k lam u‖ ≤ B * ‖u‖ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact LinearMap.norm_extendOfNorm_apply_le
    (f := (schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap.comp (mulSchwartz A hA_cd hA_supp))
    (e := (schwartzFourierToSobolevH (k : ℤ) lam).toLinearMap)
    (schwartzFourierToSobolevH_denseRange (k : ℤ) lam) B hB u

/-- Smooth compactly supported multiplication operator `sobolevMul A s lam : H^s_λ →L H^s_λ`
for ALL integer orders `s : ℤ` (direct extension for `s ≥ 0`, Bessel duality for `s < 0`). -/
def sobolevMul (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (s : ℤ) (lam : ℝ) :
    SobolevH m V s lam →L[ℂ] SobolevH m V s lam :=
  match s with
  | Int.ofNat k => sobolevMulNat A hA_cd hA_supp k lam
  | Int.negSucc k =>
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let Astar : EucSpace m → (V →L[ℂ] V) := fun x ↦ ContinuousLinearMap.adjoint (A x)
    let Jpos : SobolevH m V ((k + 1 : ℕ) : ℤ) lam ≃ₗᵢ[ℂ] SobolevH m V 0 lam :=
      sobolevBesselToZero ((k + 1 : ℕ) : ℤ) lam
    let Jneg : SobolevH m V (Int.negSucc k) lam ≃ₗᵢ[ℂ] SobolevH m V 0 lam :=
      sobolevBesselToZero (Int.negSucc k) lam
    let T0 : SobolevH m V 0 lam →L[ℂ] SobolevH m V 0 lam :=
      Jpos.toLinearIsometry.toContinuousLinearMap.comp
        ((sobolevMulNat Astar (adjoint_op_contDiff hA_cd)
          (adjoint_op_hasCompactSupport hA_supp) (k + 1) lam).comp
          Jpos.symm.toLinearIsometry.toContinuousLinearMap)
    Jneg.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.adjoint T0).comp Jneg.toLinearIsometry.toContinuousLinearMap)

/-- Pairing identity `⟪J_s (𝓕 f), J_{-s} (𝓕 g)⟫_{H^0} = ∫ ⟪f x, g x⟫_ℂ` on Schwartz functions. -/
lemma inner_sobolevBesselToZero_schwartzFourier (s : ℤ) (lam : ℝ)
    (f g : 𝓢(EucSpace m, V)) :
    ⟪sobolevBesselToZero s lam (schwartzFourierToSobolevH s lam f),
      sobolevBesselToZero (-s) lam (schwartzFourierToSobolevH (-s) lam g)⟫_ℂ =
      ∫ x, ⟪f x, g x⟫_ℂ := by
  have hfreq :
      ⟪sobolevBesselToZero s lam (schwartzFourierToSobolevH s lam f),
        sobolevBesselToZero (-s) lam (schwartzFourierToSobolevH (-s) lam g)⟫_ℂ =
        ⟪schwartzFourierToSobolevH 0 lam f, schwartzFourierToSobolevH 0 lam g⟫_ℂ := by
    rw [inner_sobolevH_eq, inner_sobolevH_eq]
    refine integral_congr_ae ?_
    filter_upwards [sobolevBesselToZero_coeFn (V := V) s lam (schwartzFourierToSobolevH s lam f),
      sobolevBesselToZero_coeFn (V := V) (-s) lam (schwartzFourierToSobolevH (-s) lam g),
      schwartzFourierToSobolevH_coeFn (V := V) s lam f,
      schwartzFourierToSobolevH_coeFn (V := V) (-s) lam g,
      schwartzFourierToSobolevH_coeFn (V := V) 0 lam f,
      schwartzFourierToSobolevH_coeFn (V := V) 0 lam g] with ξ h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, sobolevWeight_zero, one_smul, one_smul,
      inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, ← mul_assoc]
    have hmul : ((((sobolevBase m lam ξ) ^ ((s : ℝ) / 2) : ℝ) : ℂ)) *
        ((((sobolevBase m lam ξ) ^ (((-s : ℤ) : ℝ) / 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (sobolevBase_pos m lam ξ)]
      have h0 : (s : ℝ) / 2 + ((-s : ℤ) : ℝ) / 2 = 0 := by push_cast; ring
      rw [h0, Real.rpow_zero, Complex.ofReal_one]
    rw [hmul, one_mul]
  rw [hfreq, ← (sobolevToL2 m V lam).inner_map_map,
    sobolevToL2_schwartzFourierToSobolevH, sobolevToL2_schwartzFourierToSobolevH, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hx1 hx2
  rw [hx1, hx2]

/-- Compatibility of `sobolevMul` with spatial multiplication on Schwartz functions for all `s`. -/
theorem sobolevMul_schwartzFourier (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (s : ℤ) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    sobolevMul A hA_cd hA_supp s lam (schwartzFourierToSobolevH s lam f) =
      schwartzFourierToSobolevH s lam (mulSchwartz A hA_cd hA_supp f) := by
  cases s with
  | ofNat k => exact sobolevMulNat_schwartzFourier A hA_cd hA_supp k lam f
  | negSucc k =>
    let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let Astar : EucSpace m → (V →L[ℂ] V) := fun x ↦ ContinuousLinearMap.adjoint (A x)
    let Jpos := sobolevBesselToZero (m := m) (V := V) ((k + 1 : ℕ) : ℤ) lam
    let Jneg := sobolevBesselToZero (m := m) (V := V) (Int.negSucc k) lam
    apply Jneg.injective
    apply ext_inner_right ℂ
    have hdense : DenseRange (fun g : 𝓢(EucSpace m, V) ↦
        Jpos (schwartzFourierToSobolevH ((k + 1 : ℕ) : ℤ) lam g)) :=
      Jpos.surjective.denseRange.comp
        (schwartzFourierToSobolevH_denseRange ((k + 1 : ℕ) : ℤ) lam) Jpos.continuous
    intro v
    have hcont1 : Continuous (fun w : SobolevH m V 0 lam ↦
        ⟪Jneg (sobolevMul A hA_cd hA_supp (Int.negSucc k) lam
          (schwartzFourierToSobolevH (Int.negSucc k) lam f)), w⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hcont2 : Continuous (fun w : SobolevH m V 0 lam ↦
        ⟪Jneg (schwartzFourierToSobolevH (Int.negSucc k) lam
          (mulSchwartz A hA_cd hA_supp f)), w⟫_ℂ) :=
      continuous_const.inner continuous_id
    refine DenseRange.induction_on hdense v (isClosed_eq hcont1 hcont2) fun g ↦ ?_
    have hneg : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := rfl
    let Mstar := sobolevMulNat Astar (adjoint_op_contDiff hA_cd)
      (adjoint_op_hasCompactSupport hA_supp) (k + 1) lam
    let T0 : SobolevH m V 0 lam →L[ℂ] SobolevH m V 0 lam :=
      Jpos.toLinearIsometry.toContinuousLinearMap.comp
        (Mstar.comp Jpos.symm.toLinearIsometry.toContinuousLinearMap)
    change ⟪Jneg (Jneg.symm (ContinuousLinearMap.adjoint T0 (Jneg
      (schwartzFourierToSobolevH (Int.negSucc k) lam f)))),
      Jpos (schwartzFourierToSobolevH ((k + 1 : ℕ) : ℤ) lam g)⟫_ℂ = _
    rw [Jneg.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
    change ⟪Jneg (schwartzFourierToSobolevH (Int.negSucc k) lam f),
      Jpos (Mstar (Jpos.symm (Jpos (schwartzFourierToSobolevH ((k + 1 : ℕ) : ℤ) lam g))))⟫_ℂ = _
    rw [Jpos.symm_apply_apply, sobolevMulNat_schwartzFourier]
    have hpair1 := inner_sobolevBesselToZero_schwartzFourier (V := V) (Int.negSucc k) lam f
      (mulSchwartz Astar (adjoint_op_contDiff hA_cd) (adjoint_op_hasCompactSupport hA_supp) g)
    have hpair2 := inner_sobolevBesselToZero_schwartzFourier (V := V) (Int.negSucc k) lam
      (mulSchwartz A hA_cd hA_supp f) g
    rw [hneg] at hpair1 hpair2
    rw [hpair1, hpair2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [mulSchwartz_apply, Astar, ContinuousLinearMap.adjoint_inner_right]

/-- Uniform `λ`-weighted operator norm bound for `sobolevMul A s lam` for all `s : ℤ`:
`‖sobolevMul A s lam u‖ ≤ (supNormOp A + C * (√(max lam 1))⁻¹) * ‖u‖`, `C` independent of `lam`. -/
theorem exists_norm_sobolevMul_le (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (s : ℤ) :
    ∃ C ≥ 0, ∀ (lam : ℝ) (u : SobolevH m V s lam),
      ‖sobolevMul A hA_cd hA_supp s lam u‖ ≤
        (supNormOp A + C * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ := by
  cases s with
  | ofNat k =>
    obtain ⟨C, hC_nn, hC⟩ := exists_mulSchwartz_sobolevH_nat_bound (V := V) k A hA_cd hA_supp
    exact ⟨C, hC_nn, fun lam u ↦
      norm_sobolevMulNat_le_of_bound A hA_cd hA_supp k lam (hC lam) u⟩
  | negSucc k =>
    let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let Astar : EucSpace m → (V →L[ℂ] V) := fun x ↦ ContinuousLinearMap.adjoint (A x)
    obtain ⟨C, hC_nn, hC⟩ := exists_mulSchwartz_sobolevH_nat_bound (V := V) (k + 1) Astar
      (adjoint_op_contDiff hA_cd) (adjoint_op_hasCompactSupport hA_supp)
    refine ⟨C, hC_nn, fun lam u ↦ ?_⟩
    let Jpos := sobolevBesselToZero (m := m) (V := V) ((k + 1 : ℕ) : ℤ) lam
    let Jneg := sobolevBesselToZero (m := m) (V := V) (Int.negSucc k) lam
    let Mstar := sobolevMulNat Astar (adjoint_op_contDiff hA_cd)
      (adjoint_op_hasCompactSupport hA_supp) (k + 1) lam
    let T0 : SobolevH m V 0 lam →L[ℂ] SobolevH m V 0 lam :=
      Jpos.toLinearIsometry.toContinuousLinearMap.comp
        (Mstar.comp Jpos.symm.toLinearIsometry.toContinuousLinearMap)
    have hB_nn : 0 ≤ supNormOp A + C * (Real.sqrt (max lam 1))⁻¹ :=
      add_nonneg (supNormOp_nonneg A) (mul_nonneg hC_nn (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hT0_norm : ‖T0‖ ≤ supNormOp A + C * (Real.sqrt (max lam 1))⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound T0 hB_nn fun v ↦ ?_
      change ‖Jpos (Mstar (Jpos.symm v))‖ ≤ _
      rw [Jpos.norm_map]
      have h1 := norm_sobolevMulNat_le_of_bound Astar (adjoint_op_contDiff hA_cd)
        (adjoint_op_hasCompactSupport hA_supp) (k + 1) lam (hC lam) (Jpos.symm v)
      rw [supNormOp_adjoint, Jpos.symm.norm_map] at h1
      exact h1
    change ‖Jneg.symm ((ContinuousLinearMap.adjoint T0) (Jneg u))‖ ≤ _
    rw [Jneg.symm.norm_map]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, Jneg.norm_map]
    exact mul_le_mul_of_nonneg_right hT0_norm (norm_nonneg u)

lemma sobolevMul_ccInf (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (s : ℤ) (lam : ℝ)
    (f : EucSpace m → V) (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hAf_cd : ContDiff ℝ ∞ (fun x ↦ A x (f x))) (hAf_supp : HasCompactSupport (fun x ↦ A x (f x))) :
    sobolevMul A hA_cd hA_supp s lam (ccInfToSobolevH s lam f hf_cd hf_supp) =
      ccInfToSobolevH s lam (fun x ↦ A x (f x)) hAf_cd hAf_supp := by
  unfold ccInfToSobolevH
  rw [sobolevMul_schwartzFourier]
  refine congrArg (schwartzFourierToSobolevH s lam) ?_
  ext x
  simp [mulSchwartz_apply, HasCompactSupport.toSchwartzMap_toFun]

lemma sobolevEmbed_comp_sobolevMul (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) {s t : ℤ} (hst : t ≤ s) (lam : ℝ) :
    (sobolevEmbed (m := m) (V := V) s t hst (lam := lam)).comp (sobolevMul A hA_cd hA_supp s lam) =
      (sobolevMul A hA_cd hA_supp t lam).comp (sobolevEmbed s t hst (lam := lam)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange s lam) u
    (isClosed_eq ((sobolevEmbed s t hst).comp (sobolevMul A hA_cd hA_supp s lam)).continuous
      ((sobolevMul A hA_cd hA_supp t lam).comp (sobolevEmbed s t hst)).continuous) fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sobolevMul_schwartzFourier,
    sobolevEmbed_schwartzFourierToSobolevH]

lemma sobolevChangeLam_comp_sobolevMul (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A)
    (hA_supp : HasCompactSupport A) (s : ℤ) (lam₁ lam₂ : ℝ) :
    (sobolevChangeLam (m := m) (V := V) s lam₁ lam₂).toContinuousLinearMap.comp
      (sobolevMul A hA_cd hA_supp s lam₁) =
      (sobolevMul A hA_cd hA_supp s lam₂).comp
        (sobolevChangeLam s lam₁ lam₂).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange s lam₁) u
    (isClosed_eq ((sobolevChangeLam s lam₁ lam₂).toContinuousLinearMap.comp
      (sobolevMul A hA_cd hA_supp s lam₁)).continuous
      ((sobolevMul A hA_cd hA_supp s lam₂).comp
        (sobolevChangeLam s lam₁ lam₂).toContinuousLinearMap).continuous) fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sobolevMul_schwartzFourier, sobolevChangeLam_schwartzFourierToSobolevH]

/-- Leibniz rule: `∂_a (A u) = A (∂_a u) + (∂_a A) u` on `SobolevH m V s lam` for all `s : ℤ`. -/
theorem sobolevDeriv_comp_sobolevMul (a : Fin m) (A : EucSpace m → (V →L[ℂ] V))
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A) (s : ℤ) (lam : ℝ) :
    (sobolevDeriv (m := m) (V := V) a s lam).comp (sobolevMul A hA_cd hA_supp s lam) =
      (sobolevMul A hA_cd hA_supp (s - 1) lam).comp (sobolevDeriv a s lam) +
      (sobolevMul (eucPartial a A) (eucPartial_contDiff a hA_cd)
        (eucPartial_hasCompactSupport a hA_supp) (s - 1) lam).comp
        (sobolevEmbed s (s - 1) (by omega) (lam := lam)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange s lam) u
    (isClosed_eq ((sobolevDeriv a s lam).comp (sobolevMul A hA_cd hA_supp s lam)).continuous
      (((sobolevMul A hA_cd hA_supp (s - 1) lam).comp (sobolevDeriv a s lam) +
        (sobolevMul (eucPartial a A) (eucPartial_contDiff a hA_cd)
          (eucPartial_hasCompactSupport a hA_supp) (s - 1) lam).comp
          (sobolevEmbed s (s - 1) (by omega) (lam := lam))).continuous)) fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    sobolevMul_schwartzFourier, sobolevDeriv_schwartzFourierToSobolevH,
    sobolevEmbed_schwartzFourierToSobolevH, lineDerivOp_mulSchwartz, map_add]

lemma sobolevMul_comp_sobolevMul (A B : EucSpace m → (V →L[ℂ] V))
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (hB_cd : ContDiff ℝ ∞ B) (hB_supp : HasCompactSupport B)
    (s : ℤ) (lam : ℝ) :
    (sobolevMul A hA_cd hA_supp s lam).comp (sobolevMul B hB_cd hB_supp s lam) =
      sobolevMul (fun x ↦ (A x).comp (B x)) (contDiff_clm_comp_complex hA_cd hB_cd)
        (hA_supp.mono fun x hx h0 ↦ hx (by simp [h0])) s lam := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange s lam) u
    (isClosed_eq ((sobolevMul A hA_cd hA_supp s lam).comp
      (sobolevMul B hB_cd hB_supp s lam)).continuous
      (sobolevMul _ _ _ s lam).continuous) fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sobolevMul_schwartzFourier]
  refine congrArg (schwartzFourierToSobolevH s lam) ?_
  ext x
  simp [mulSchwartz_apply]

lemma sobolevMul_congr {A B : EucSpace m → (V →L[ℂ] V)} (hAB : A = B)
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (hB_cd : ContDiff ℝ ∞ B) (hB_supp : HasCompactSupport B)
    (s : ℤ) (lam : ℝ) :
    sobolevMul A hA_cd hA_supp s lam = sobolevMul B hB_cd hB_supp s lam := by
  subst hAB; rfl

/-- Spatial `L²` pointwise multiplication by `A ∈ C_c^∞(ℝ^m, V →L[ℂ] V)`. -/
lemma sobolevToL2_sobolevMul_zero_ae (A : EucSpace m → (V →L[ℂ] V))
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A) (lam : ℝ)
    (u : SobolevH m V 0 lam) :
    (sobolevToL2 m V lam (sobolevMul A hA_cd hA_supp 0 lam u) : EucSpace m → V) =ᵐ[volume]
      fun x ↦ A x (sobolevToL2 m V lam u x) := by
  have hmem : ∀ v : Lp V 2 (volume : Measure (EucSpace m)),
      MemLp (fun x ↦ A x (v x)) 2 volume := fun v ↦ by
    have hmeas : AEStronglyMeasurable (fun x ↦ A x (v x)) volume :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).continuous.comp_aestronglyMeasurable
        (hA_cd.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable v))
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul (supNormOp A ^ 2)).mono'
      (hmeas.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (ContinuousLinearMap.le_opNorm (A x) (v x)).trans
      (mul_le_mul_of_nonneg_right (norm_le_supNormOp hA_cd.continuous hA_supp x) (norm_nonneg _))
  let l2Mul : Lp V 2 (volume : Measure (EucSpace m)) →L[ℂ]
      Lp V 2 (volume : Measure (EucSpace m)) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (hmem v).toLp (fun x ↦ A x (v x))
        map_add' := fun v₁ v₂ ↦ Lp.ext (by
          filter_upwards [MemLp.coeFn_toLp (hmem (v₁ + v₂)),
            Lp.coeFn_add ((hmem v₁).toLp _) ((hmem v₂).toLp _),
            MemLp.coeFn_toLp (hmem v₁), MemLp.coeFn_toLp (hmem v₂),
            Lp.coeFn_add v₁ v₂] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add])
        map_smul' := fun c v ↦ Lp.ext (by
          filter_upwards [MemLp.coeFn_toLp (hmem (c • v)),
            Lp.coeFn_smul c ((hmem v).toLp _), MemLp.coeFn_toLp (hmem v),
            Lp.coeFn_smul c v] with x h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]) }
      (supNormOp A) fun v ↦ by
        have hsq : ‖(hmem v).toLp (fun x ↦ A x (v x))‖ ^ 2 ≤ (supNormOp A * ‖v‖) ^ 2 := by
          have hL2_norm : ∀ w : Lp V 2 (volume : Measure (EucSpace m)),
              ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 := fun w ↦ by
            have h1 : (‖w‖ ^ 2 : ℝ) = (⟪w, w⟫_ℂ).re := by
              rw [inner_self_eq_norm_sq_to_K]
              change _ = ((‖w‖ : ℂ) ^ 2).re
              rw [← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h1, L2.inner_def,
              show (∫ x, ⟪w x, w x⟫_ℂ).re = Complex.reCLM (∫ x, ⟪w x, w x⟫_ℂ) from rfl,
              ← Complex.reCLM.integral_comp_comm (L2.integrable_inner w w)]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            change (⟪w x, w x⟫_ℂ).re = ‖w x‖ ^ 2
            rw [inner_self_eq_norm_sq_to_K]
            change ((‖w x‖ : ℂ) ^ 2).re = ‖w x‖ ^ 2
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hL2_norm, mul_pow, hL2_norm, ← integral_const_mul]
          have hcoe := MemLp.coeFn_toLp (hmem v)
          rw [integral_congr_ae (by filter_upwards [hcoe] with x hx; rw [hx])]
          refine integral_mono_ae ((hmem v).integrable_norm_pow two_ne_zero)
            (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul _)
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact (ContinuousLinearMap.le_opNorm (A x) (v x)).trans
            (mul_le_mul_of_nonneg_right (norm_le_supNormOp hA_cd.continuous hA_supp x)
              (norm_nonneg _))
        change ‖(hmem v).toLp (fun x ↦ A x (v x))‖ ≤ supNormOp A * ‖v‖
        nlinarith [norm_nonneg ((hmem v).toLp (fun x ↦ A x (v x))),
          mul_nonneg (supNormOp_nonneg A) (norm_nonneg v)]
  have heq : sobolevToL2 m V lam (sobolevMul A hA_cd hA_supp 0 lam u) =
      l2Mul (sobolevToL2 m V lam u) := by
    refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange 0 lam) u
      (isClosed_eq ((sobolevToL2 m V lam).continuous.comp
        (sobolevMul A hA_cd hA_supp 0 lam).continuous)
        (l2Mul.continuous.comp (sobolevToL2 m V lam).continuous)) fun f ↦ ?_
    rw [sobolevMul_schwartzFourier, sobolevToL2_schwartzFourierToSobolevH,
      sobolevToL2_schwartzFourierToSobolevH]
    apply Lp.ext
    filter_upwards [(mulSchwartz A hA_cd hA_supp f).coeFn_toLp 2 volume,
      MemLp.coeFn_toLp (hmem (f.toLp 2)), f.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1]
    change (mulSchwartz A hA_cd hA_supp f) x =
      ((hmem (f.toLp 2)).toLp (fun y ↦ A y ((f.toLp 2 (μ := volume)) y))) x
    rw [h2, h3, mulSchwartz_apply]
  rw [heq]
  exact MemLp.coeFn_toLp (hmem (sobolevToL2 m V lam u))

-- === SECTION 3: Sobolev Embedding Theorem (H^s ↪ C^k and ⋂_s H^s ↪ C^∞) ===

/-- Unit-modulus bound `‖exp (2π i r)‖ = 1` for real `r`. -/
private lemma norm_cexp_two_pi_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Unit-modulus bound `‖exp (-2π i r)‖ = 1` for real `r`. -/
private lemma norm_cexp_neg_two_pi_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (-2 * Real.pi * Complex.I * (r : ℂ)) = ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Weighted Young inequality `a * b ≤ t * a ^ 2 + t⁻¹ * b ^ 2` for `t > 0`. -/
private lemma mul_le_young {t a b : ℝ} (ht : 0 < t) :
    a * b ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
  have h1 : 0 ≤ (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
  have hsq1 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hsq2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
  have hexp : (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 =
      t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * (a * b) := by
    calc (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2
        = (Real.sqrt t) ^ 2 * a ^ 2 + ((Real.sqrt t)⁻¹) ^ 2 * b ^ 2 -
            2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (a * b) := by ring
      _ = t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * (a * b) := by rw [hsq1, hsq2, hrt, mul_one]
  linarith [sq_nonneg a, sq_nonneg b, mul_nonneg ht.le (sq_nonneg a),
    mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg b)]

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- Generalized parametric differentiation of the inverse Fourier integral
`x ↦ ∫ ξ, exp(2π i ⟪x, ξ⟫) • g ξ` for any complex Banach target `W`. -/
theorem contDiff_fourierInvIntegral (k : ℕ) :
    ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
      (g : EucSpace m → W), AEStronglyMeasurable g volume →
      (∀ j ≤ k, Integrable (fun ξ : EucSpace m ↦ ‖ξ‖ ^ j * ‖g ξ‖) volume) →
      ContDiff ℝ k (fun x : EucSpace m ↦
        ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g ξ) := by
  induction k with
  | zero =>
    intro W _ _ _ g hg_meas hg_int
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_of_dominated (bound := fun ξ ↦ ‖g ξ‖) ?_ ?_ ?_ ?_
    · intro x
      exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hg_meas
    · intro x
      filter_upwards with ξ
      rw [norm_smul, norm_cexp_two_pi_I_mul_ofReal, one_mul]
    · simpa using hg_int 0 le_rfl
    · filter_upwards with ξ
      fun_prop
  | succ k ih =>
    intro W _ _ _ g hg_meas hg_int
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
    let G : EucSpace m → (EucSpace m →L[ℝ] W) := fun ξ ↦
      (innerSL ℝ ξ).smulRight ((2 * Real.pi * Complex.I) • g ξ)
    have hsmul_cont : Continuous (fun p : (EucSpace m →L[ℝ] ℝ) × W ↦ p.1.smulRight p.2) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := EucSpace m) (F := W)).continuous
    have hinner_meas : AEStronglyMeasurable (fun ξ : EucSpace m ↦ innerSL ℝ ξ) volume :=
      (innerSL ℝ : EucSpace m →L[ℝ] (EucSpace m →L[ℝ] ℝ)).continuous.aestronglyMeasurable
    have hG_meas : AEStronglyMeasurable G volume := by
      have hG_eq : G = (fun p : (EucSpace m →L[ℝ] ℝ) × W ↦ p.1.smulRight p.2) ∘
          fun ξ ↦ (innerSL ℝ ξ, (2 * Real.pi * Complex.I) • g ξ) := rfl
      rw [hG_eq]
      exact hsmul_cont.comp_aestronglyMeasurable (hinner_meas.prodMk (hg_meas.const_smul _))
    have hFDeriv : ∀ x : EucSpace m,
        HasFDerivAt
          (fun y : EucSpace m ↦
            ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)) • g ξ)
          (∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • G ξ) x := by
      intro x
      have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := (volume : Measure (EucSpace m)))
        (F := fun y ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)) • g ξ)
        (F' := fun y ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)) • G ξ)
        (bound := fun ξ ↦ (2 * Real.pi) * (‖ξ‖ * ‖g ξ‖))
        (s := Set.univ) (x₀ := x) Filter.univ_mem
      refine h1 ?_ ?_ ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hg_meas
      · refine (hg_int 0 (Nat.zero_le _)).mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).smul hg_meas)
          (ae_of_all _ fun ξ ↦ ?_)
        simp [norm_smul, norm_cexp_two_pi_I_mul_ofReal]
      · have hexp_meas : AEStronglyMeasurable
            (fun ξ : EucSpace m ↦ Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)))
            volume :=
          Continuous.aestronglyMeasurable (by fun_prop)
        exact hexp_meas.smul hG_meas
      · filter_upwards with ξ y _
        rw [norm_smul, norm_cexp_two_pi_I_mul_ofReal, one_mul]
        dsimp only [G]
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul]
        have hpi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
          simp [Complex.norm_I, abs_of_pos Real.pi_pos]
        rw [hpi]; ring_nf; exact le_rfl
      · simpa only [pow_one] using (hg_int 1 (by omega)).const_mul (2 * Real.pi)
      · filter_upwards with ξ y _
        have hlin : HasFDerivAt (fun z : EucSpace m ↦ inner ℝ z ξ) (innerSL ℝ ξ) y := by
          have heq : (fun z : EucSpace m ↦ inner ℝ z ξ) = innerSL ℝ ξ := by
            ext z; rw [real_inner_comm]; rfl
          rw [heq]
          exact (innerSL ℝ ξ).hasFDerivAt
        have harg : HasFDerivAt
            (fun z : EucSpace m ↦ (2 * Real.pi * Complex.I) * (inner ℝ z ξ : ℂ))
            ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) y := by
          have hof := Complex.ofRealCLM.hasFDerivAt.comp y hlin
          exact hof.const_smul (2 * Real.pi * Complex.I)
        have hexp : HasFDerivAt
            (fun z : EucSpace m ↦ Complex.exp (2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)) •
              ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) y := by
          have he := ((Complex.hasDerivAt_exp
            (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ))).hasFDerivAt.restrictScalars ℝ).comp
              y harg
          have hderiv_eq :
              ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp
                (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)))).restrictScalars ℝ).comp
                  ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) =
              Complex.exp (2 * Real.pi * Complex.I * (inner ℝ y ξ : ℂ)) •
                ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) := by
            ext v
            simp [mul_assoc, mul_comm]
          rw [← hderiv_eq]
          exact he
        have hsm := hexp.smul_const (g ξ)
        convert hsm using 1
        ext v
        simp only [G, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
        rw [← Complex.coe_smul (inner ℝ ξ v), smul_smul, smul_smul]
        congr 1
        ring
    refine ⟨fun x ↦ (hFDeriv x).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
    have hfderiv_eq :
        fderiv ℝ (fun x : EucSpace m ↦
            ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g ξ) =
          fun x ↦ ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • G ξ := by
      ext x v
      rw [(hFDeriv x).fderiv]
    rw [hfderiv_eq]
    refine ih G hG_meas fun j hj ↦ ?_
    have hint1 : Integrable (fun ξ : EucSpace m ↦ (2 * Real.pi) * (‖ξ‖ ^ (j + 1) * ‖g ξ‖)) volume :=
      (hg_int (j + 1) (by omega)).const_mul (2 * Real.pi)
    refine hint1.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_meas.norm)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    dsimp only [G]
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul]
    have hpi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    rw [hpi, pow_succ]
    nlinarith [pow_nonneg (norm_nonneg ξ) j, norm_nonneg ξ, norm_nonneg (g ξ), Real.pi_pos]

/-- Moment integrability for `u : SobolevH m V s lam` when `m < 2 (s - k)`. -/
lemma integrable_norm_pow_mul_sobolevH {s : ℤ} {k : ℕ} {lam : ℝ}
    (hsk : (m : ℝ) < 2 * ((s : ℝ) - (k : ℝ))) (u : SobolevH m V s lam) {j : ℕ} (hj : j ≤ k) :
    Integrable (fun ξ : EucSpace m ↦ ‖ξ‖ ^ j * ‖u ξ‖) volume := by
  have hs_gt_k : (k : ℝ) < (s : ℝ) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hs_nonneg : (0 : ℤ) ≤ s := by
    have : (0 : ℝ) ≤ (s : ℝ) := le_trans (Nat.cast_nonneg k) hs_gt_k.le
    exact_mod_cast this
  have hmeas_u : AEStronglyMeasurable (u : EucSpace m → V) volume :=
    (Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam)
  have hint_a : Integrable (fun ξ : EucSpace m ↦
      (1 + ‖ξ‖ ^ 2) ^ (-((s : ℝ) - (k : ℝ)))) volume := by
    have hm : (Module.finrank ℝ (EucSpace m) : ℝ) < 2 * ((s : ℝ) - (k : ℝ)) := by
      simpa using hsk
    have h := integrable_rpow_neg_one_add_norm_sq (E := EucSpace m)
      (μ := (volume : Measure (EucSpace m))) (r := 2 * ((s : ℝ) - (k : ℝ))) hm
    refine h.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; congr 1; ring
  have hint_b : Integrable (fun ξ : EucSpace m ↦ sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2) volume :=
    integrable_sobolevWeight_mul_norm_sq u
  refine ((hint_a.add hint_b).div_const 2).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas_u.norm)
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hge1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hnorm_j : ‖ξ‖ ^ j ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
    have hle1 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
      simpa [Real.sqrt_sq (norm_nonneg ξ)] using Real.sqrt_le_sqrt hsq
    calc ‖ξ‖ ^ j ≤ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) hle1 j
      _ = (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]; congr 1; ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by
            have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
            linarith)
  set a : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-((s : ℝ) - (k : ℝ)) / 2)
  set b : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) * ‖u ξ‖
  have hab : ‖ξ‖ ^ j * ‖u ξ‖ ≤ a * b := by
    have hmul : a * (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      dsimp only [a]
      rw [← Real.rpow_add h1]
      congr 1; ring
    calc ‖ξ‖ ^ j * ‖u ξ‖
        ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖u ξ‖ :=
          mul_le_mul_of_nonneg_right hnorm_j (norm_nonneg _)
      _ = a * b := by rw [← hmul]; dsimp only [b]; ring
  have ha_sq : a ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-((s : ℝ) - (k : ℝ))) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    congr 1; push_cast; ring
  have hb_sq : b ^ 2 ≤ sobolevWeight m s lam ξ * ‖u ξ‖ ^ 2 := by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    have hexp : (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact zpow_le_zpow_left₀ hs_nonneg h1.le (one_add_norm_sq_le_sobolevBase m lam ξ)
  have hamgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  dsimp only [Pi.add_apply]
  linarith

/-- Spatial representation of `u : SobolevH m V s lam` via the inverse Fourier integral matches
`sobolevToL2 (sobolevEmbed s 0 _ u)` almost everywhere whenever `m < 2 s`. -/
lemma sobolevToL2_eq_ae_fourierInvIntegral {s : ℤ} {lam : ℝ}
    (hs : (m : ℝ) < 2 * (s : ℝ)) (u : SobolevH m V s lam) :
    have hs0 : (0 : ℤ) ≤ s := by
      have : (0 : ℝ) < (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact_mod_cast this.le
    (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u) : EucSpace m → V) =ᵐ[volume]
      fun x ↦ ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • u ξ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hs0 : (0 : ℤ) ≤ s := by
    have : (0 : ℝ) < (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast this.le
  -- Pick a sequence of Schwartz functions `g_n → u` in `SobolevH m V s lam`:
  have hdense := schwartzToSobolevH_denseRange (m := m) (V := V) s lam
  have hex : ∀ n : ℕ, ∃ g : 𝓢(EucSpace m, V),
      ‖schwartzToSobolevH (V := V) s lam g - u‖ < ((n + 1 : ℝ)⁻¹) := fun n ↦ by
    have hmem : u ∈ closure (Set.range (schwartzToSobolevH (m := m) (V := V) s lam)) :=
      hdense u
    obtain ⟨_, ⟨g, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ((n + 1 : ℝ)⁻¹) (by positivity)
    exact ⟨g, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose g hg using hex
  have hg_tendsto : Tendsto (fun n ↦ schwartzToSobolevH (V := V) s lam (g n)) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hg n).trans ?_
    have h1 : ε⁻¹ < (n + 1 : ℝ) := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (inv_lt_comm₀ hε (by positivity)).mp h1
  -- Convergence in `L²` of `sobolevToL2 (sobolevEmbed s 0 hs0 (schwartzToSobolevH s lam (g n)))`:
  have hl2_tendsto : Tendsto (fun n ↦
      sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
        (schwartzToSobolevH (V := V) s lam (g n))))
      atTop (𝓝 (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u))) :=
    ((sobolevToL2 m V lam).continuous.comp (sobolevEmbed s 0 hs0).continuous).tendsto u |>.comp
      hg_tendsto
  -- Extract an a.e.-convergent subsequence from `L²` convergence:
  have hmeas_tendsto : TendstoInMeasure volume
      (fun n ↦ (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
        (schwartzToSobolevH (V := V) s lam (g n))) : EucSpace m → V))
      atTop (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u) : EucSpace m → V) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have hnorm : Tendsto (fun n ↦
        ‖sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
          (schwartzToSobolevH (V := V) s lam (g n))) -
        sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u)‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hl2_tendsto
    have heq : ∀ n, eLpNorm
        ((sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
            (schwartzToSobolevH (V := V) s lam (g n))) : EucSpace m → V) -
          (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u) : EucSpace m → V))
        2 volume = ENNReal.ofReal
          ‖sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
              (schwartzToSobolevH (V := V) s lam (g n))) -
            sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u)‖ := fun n ↦ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    simp_rw [heq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  -- Uniform convergence of inverse Fourier integrals `f_n x → f x` via AM-GM `L¹` estimate:
  have hint_a : Integrable (fun ξ : EucSpace m ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))) volume := by
    have hm : (Module.finrank ℝ (EucSpace m) : ℝ) < 2 * (s : ℝ) := by simpa using hs
    have h := integrable_rpow_neg_one_add_norm_sq (E := EucSpace m)
      (μ := (volume : Measure (EucSpace m))) (r := 2 * (s : ℝ)) hm
    refine h.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; congr 1; ring
  set IA : ℝ := ∫ ξ : EucSpace m, (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))
  have hIA : 0 ≤ IA := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hl1_tendsto : Tendsto (fun n ↦ ∫ ξ : EucSpace m, ‖g n ξ - u ξ‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (2 * (IA + 1)) := by positivity
    set t : ℝ := ε / (2 * (IA + 1))
    have ht_pos : 0 < t := hε'
    have hdiff_tendsto : Tendsto (fun n ↦ ‖schwartzToSobolevH (V := V) s lam (g n) - u‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto
      simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp h0
    rw [Metric.tendsto_atTop] at hdiff_tendsto
    obtain ⟨N, hN⟩ := hdiff_tendsto (t * ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hwn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hwn
    have hdiff_int : Integrable (fun ξ ↦ ‖g n ξ - u ξ‖) volume := by
      have hu1 : Integrable (fun ξ ↦ ‖u ξ‖) volume := by
        simpa using integrable_norm_pow_mul_sobolevH (k := 0) (by simpa using hs) u le_rfl
      have hgn1 : Integrable (fun ξ ↦ ‖g n ξ‖) volume := (g n).integrable.norm
      refine (hgn1.add hu1).mono' (((g n).continuous.aestronglyMeasurable.sub
        ((Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam))).norm)
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
    have hcoe_sub : ((schwartzToSobolevH (V := V) s lam (g n) - u : SobolevH m V s lam) :
        EucSpace m → V) =ᵐ[volume] fun ξ ↦ g n ξ - u ξ := by
      filter_upwards [(ae_sobolevMeasure_iff m s lam).mp
          (Lp.coeFn_sub (schwartzToSobolevH (V := V) s lam (g n)) u),
        schwartzToSobolevH_coeFn (V := V) s lam (g n)] with ξ h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hbd_int : ∫ ξ : EucSpace m, ‖g n ξ - u ξ‖ ≤
        t * IA + t⁻¹ * ‖schwartzToSobolevH (V := V) s lam (g n) - u‖ ^ 2 := by
      rw [norm_sq_sobolevH_eq]
      have heq_sq : ∫ ξ, sobolevWeight m s lam ξ *
          ‖(schwartzToSobolevH (V := V) s lam (g n) - u) ξ‖ ^ 2 =
          ∫ ξ, sobolevWeight m s lam ξ * ‖g n ξ - u ξ‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [hcoe_sub] with ξ hξ; rw [hξ])
      rw [heq_sq, ← integral_const_mul, ← integral_const_mul, ← integral_add
        (hint_a.const_mul t)
        (((integrable_sobolevWeight_mul_norm_sq
          (schwartzToSobolevH (V := V) s lam (g n) - u)).congr
            (by filter_upwards [hcoe_sub] with ξ hξ; rw [hξ])).const_mul t⁻¹)]
      refine integral_mono_ae hdiff_int ((hint_a.const_mul t).add
        (((integrable_sobolevWeight_mul_norm_sq
          (schwartzToSobolevH (V := V) s lam (g n) - u)).congr
            (by filter_upwards [hcoe_sub] with ξ hξ; rw [hξ])).const_mul t⁻¹))
        (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      set a : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ) / 2)
      set b : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) * ‖g n ξ - u ξ‖
      have hab : ‖g n ξ - u ξ‖ = a * b := by
        dsimp only [a, b]
        rw [← mul_assoc, ← Real.rpow_add h1, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
      have ha_sq : a ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ)) := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
        congr 1; push_cast; ring
      have hb_sq : b ^ 2 ≤ sobolevWeight m s lam ξ * ‖g n ξ - u ξ‖ ^ 2 := by
        dsimp only [b]
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
        have hexp : (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_intCast]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact zpow_le_zpow_left₀ hs0 h1.le (one_add_norm_sq_le_sobolevBase m lam ξ)
      calc ‖g n ξ - u ξ‖ = a * b := hab
        _ ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := mul_le_young ht_pos
        _ ≤ t * (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ)) +
              t⁻¹ * (sobolevWeight m s lam ξ * ‖g n ξ - u ξ‖ ^ 2) :=
            add_le_add (le_of_eq (by rw [ha_sq]))
              (mul_le_mul_of_nonneg_left hb_sq (inv_nonneg.mpr ht_pos.le))
    have htIA : t * IA < ε / 2 := by
      dsimp only [t]
      have hIA1 : 0 < IA + 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have htinv : t⁻¹ * ‖schwartzToSobolevH (V := V) s lam (g n) - u‖ ^ 2 < ε / 2 := by
      have h1 : t⁻¹ * (t * ε / 2) = ε / 2 := by field_simp [ht_pos.ne']
      calc t⁻¹ * ‖schwartzToSobolevH (V := V) s lam (g n) - u‖ ^ 2
          < t⁻¹ * (t * ε / 2) := mul_lt_mul_of_pos_left hwn (inv_pos.mpr ht_pos)
        _ = ε / 2 := h1
    linarith
  -- Identify `sobolevToL2 (sobolevEmbed s 0 hs0 (schwartzToSobolevH s lam (g n)))` with `𝓕⁻`:
  have hgn_eq : ∀ n : ℕ,
      (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
        (schwartzToSobolevH (V := V) s lam (g n))) : EucSpace m → V) =ᵐ[volume]
        fun x ↦ ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g n ξ := fun n ↦ by
    have h1 : sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
        (schwartzToSobolevH (V := V) s lam (g n))) = (𝓕⁻ (g n)).toLp 2 := by
      have hemb : sobolevEmbed s 0 hs0 (lam := lam) (schwartzToSobolevH (V := V) s lam (g n)) =
          schwartzToSobolevH 0 lam (g n) := by
        apply sobolevH_ext_ae
        filter_upwards [sobolevEmbed_coeFn (V := V) s 0 hs0 _,
          schwartzToSobolevH_coeFn (V := V) s lam (g n),
          schwartzToSobolevH_coeFn (V := V) 0 lam (g n)] with ξ h1 h2 h3
        rw [h1, h2, h3]
      rw [hemb]
      unfold sobolevToL2
      simp only [LinearIsometryEquiv.trans_apply]
      change (Lp.fourierTransformₗᵢ (EucSpace m) V).symm
        (sobolevZeroEquiv m V lam (schwartzToSobolevH 0 lam (g n))) = (𝓕⁻ (g n)).toLp 2
      rw [sobolevZeroEquiv_schwartzToSobolevH]
      exact SchwartzMap.toLp_fourierInv_eq (g n)
    rw [h1]
    filter_upwards [(𝓕⁻ (g n)).coeFn_toLp 2 volume] with x hx
    rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, real_inner_comm]
    congr 2
    push_cast; ring
  -- Combine a.e. convergence along `ns` with pointwise convergence of the Fourier integrals:
  filter_upwards [hns_ae, ae_all_iff.mpr hgn_eq] with x hx_ae hx_gn
  have hpt : Tendsto (fun n ↦
      ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g n ξ)
      atTop (𝓝 (∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • u ξ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hl1_tendsto
    have hu_int : Integrable (fun ξ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • u ξ) volume := by
      have hu1 : Integrable (fun ξ ↦ ‖u ξ‖) volume := by
        simpa using integrable_norm_pow_mul_sobolevH (k := 0) (by simpa using hs) u le_rfl
      refine hu1.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul
        ((Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam)))
        (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_smul, norm_cexp_two_pi_I_mul_ofReal, one_mul]
    have hg_int' : Integrable (fun ξ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g n ξ) volume := by
      refine (g n).integrable.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul
        (g n).continuous.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_smul, norm_cexp_two_pi_I_mul_ofReal, one_mul]
    rw [← integral_sub hg_int' hu_int]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← smul_sub, norm_smul, norm_cexp_two_pi_I_mul_ofReal, one_mul]
  have hpt_sub := hpt.comp hns_mono.tendsto_atTop
  have hcongr : (fun n ↦ (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam)
      (schwartzToSobolevH (V := V) s lam (g (ns n)))) : EucSpace m → V) x) =
      (fun n ↦ ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • g (ns n) ξ) := by
    ext n; exact hx_gn (ns n)
  rw [hcongr] at hx_ae
  exact tendsto_nhds_unique hx_ae hpt_sub

/-- **Sobolev Embedding Theorem (`H^s ↪ C^k`)**: if `m < 2 (s - k)`, every `u ∈ SobolevH m V s lam`
agrees a.e. in spatial `L²` with a `ContDiff ℝ k` function `f : EucSpace m → V`. -/
theorem sobolev_embedding_contDiff {s : ℤ} {k : ℕ} {lam : ℝ}
    (hsk : (m : ℝ) < 2 * ((s : ℝ) - (k : ℝ))) (u : SobolevH m V s lam) :
    have hs0 : (0 : ℤ) ≤ s := by
      have : (0 : ℝ) ≤ (s : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast this
    ∃ f : EucSpace m → V, ContDiff ℝ k f ∧
      (sobolevToL2 m V lam (sobolevEmbed s 0 hs0 (lam := lam) u) : EucSpace m → V) =ᵐ[volume]
        f := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hs0 : (0 : ℤ) ≤ s := by
    have : (0 : ℝ) ≤ (s : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast this
  refine ⟨fun x ↦ ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • u ξ, ?_, ?_⟩
  · exact contDiff_fourierInvIntegral k (u : EucSpace m → V)
      ((Lp.aestronglyMeasurable u).mono_ac (volume_ac_sobolevMeasure m s lam))
      (fun j hj ↦ integrable_norm_pow_mul_sobolevH hsk u hj)
  · have hs_gt : (m : ℝ) < 2 * (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sobolevToL2_eq_ae_fourierInvIntegral hs_gt u

/-- **All-order Sobolev smoothness (`⋂_s H^s ↪ C^∞`)**: if `u₀ ∈ L²(ℝ^m, V)` admits lifts
`u_s ∈ SobolevH m V s 1` for every `s : ℕ`, then `u₀` agrees a.e. with a `ContDiff ℝ ∞` function. -/
theorem contDiff_infty_of_forall_sobolevH (u₀ : Lp V 2 (volume : Measure (EucSpace m)))
    (hlift : ∀ s : ℕ, ∃ u : SobolevH m V (s : ℤ) 1,
      sobolevToL2 m V 1 (sobolevEmbed (s : ℤ) 0 (Int.natCast_nonneg s) (lam := 1) u) = u₀) :
    ∃ f : EucSpace m → V, ContDiff ℝ ∞ f ∧ (u₀ : EucSpace m → V) =ᵐ[volume] f := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  choose us hus using hlift
  let f : EucSpace m → V := fun x ↦
    ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • us (m + 1) ξ
  have hae_eq : ∀ s : ℕ, (us s : EucSpace m → V) =ᵐ[volume] (us (m + 1) : EucSpace m → V) := by
    intro s
    have h0 : sobolevEmbed (s : ℤ) 0 (Int.natCast_nonneg s) (lam := 1) (us s) =
        sobolevEmbed ((m + 1 : ℕ) : ℤ) 0 (Int.natCast_nonneg (m + 1)) (lam := 1) (us (m + 1)) :=
      (sobolevToL2 m V 1).injective (by rw [hus s, hus (m + 1)])
    filter_upwards [sobolevEmbed_coeFn (V := V) (s : ℤ) 0 (Int.natCast_nonneg s) (us s),
      sobolevEmbed_coeFn (V := V) ((m + 1 : ℕ) : ℤ) 0 (Int.natCast_nonneg (m + 1)) (us (m + 1))]
      with ξ h1 h2
    rw [← h1, ← h2, h0]
  refine ⟨f, ?_, ?_⟩
  · rw [contDiff_infty]
    intro k
    have hf_eq : f = fun x ↦
        ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • us (m + k + 1) ξ := by
      ext x
      refine integral_congr_ae ?_
      filter_upwards [hae_eq (m + k + 1)] with ξ hξ
      rw [hξ]
    rw [hf_eq]
    have hsk : (m : ℝ) < 2 * ((((m + k + 1 : ℕ) : ℤ) : ℝ) - (k : ℝ)) := by
      push_cast; linarith
    exact contDiff_fourierInvIntegral k (us (m + k + 1) : EucSpace m → V)
      ((Lp.aestronglyMeasurable (us (m + k + 1))).mono_ac
        (volume_ac_sobolevMeasure m ((m + k + 1 : ℕ) : ℤ) 1))
      (fun j hj ↦ integrable_norm_pow_mul_sobolevH hsk (us (m + k + 1)) hj)
  · rw [← hus (m + 1)]
    have hgt : (m : ℝ) < 2 * ((((m + 1 : ℕ) : ℤ) : ℝ)) := by push_cast; linarith
    exact sobolevToL2_eq_ae_fourierInvIntegral hgt (us (m + 1))

-- === SECTION 4: Rellich–Kondrachov Compactness Theorem ===

/-- Lipschitz bound `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real `a, b`. -/
private lemma norm_cexp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hdiff : ∀ t : ℝ, HasDerivAt γ (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
    simpa [γ, one_mul] using h1.cexp
  have hnorm : ∀ t : ℝ, ‖deriv γ t‖ ≤ 1 := fun t ↦ by
    rw [(hdiff t).deriv, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hdiff t).differentiableAt)
    (fun t _ ↦ hnorm t) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [γ, one_mul, Real.norm_eq_abs] using hlip

/-- Fourier transform of `χ • u₀` equals the continuous Bochner integral
`W(ξ) = ∫ x, exp(-2π i ⟪x, ξ⟫) • (χ x • u₀ x)` almost everywhere. -/
private lemma sobolevMul_scalar_eq_ae_fourierIntegral (χ : EucSpace m → ℂ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) (lam : ℝ)
    (u : SobolevH m V 0 lam) :
    (sobolevMul (scalarMulOp V χ) (scalarMulOp_contDiff hχ_cd)
        (scalarMulOp_hasCompactSupport hχ_supp) 0 lam u : EucSpace m → V) =ᵐ[volume]
      fun ξ ↦ ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
        (χ x • (sobolevToL2 m V lam u x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let A := scalarMulOp V χ
  have hA_cd := scalarMulOp_contDiff (V := V) hχ_cd
  have hA_supp := scalarMulOp_hasCompactSupport (V := V) hχ_supp
  -- Approximate `u` by `schwartzFourierToSobolevH 0 lam (f n)` in `H^0`:
  have hdense := schwartzFourierToSobolevH_denseRange (m := m) (V := V) 0 lam
  have hex : ∀ n : ℕ, ∃ f : 𝓢(EucSpace m, V),
      ‖schwartzFourierToSobolevH (V := V) 0 lam f - u‖ < ((n + 1 : ℝ)⁻¹) := fun n ↦ by
    obtain ⟨_, ⟨f, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hdense u) ((n + 1 : ℝ)⁻¹) (by positivity)
    exact ⟨f, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose f hf using hex
  have hf_tendsto :
      Tendsto (fun n ↦ schwartzFourierToSobolevH (V := V) 0 lam (f n)) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hf n).trans ?_
    have h1 : ε⁻¹ < (n + 1 : ℝ) := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (inv_lt_comm₀ hε (by positivity)).mp h1
  -- Convergence of `sobolevMul A 0 lam (schwartzFourier (f n)) → sobolevMul A 0 lam u` in `H^0`:
  have hmul_tendsto : Tendsto (fun n ↦
      sobolevMul A hA_cd hA_supp 0 lam (schwartzFourierToSobolevH (V := V) 0 lam (f n)))
      atTop (𝓝 (sobolevMul A hA_cd hA_supp 0 lam u)) :=
    (sobolevMul A hA_cd hA_supp 0 lam).continuous.tendsto u |>.comp hf_tendsto
  have hmeas_tendsto : TendstoInMeasure volume
      (fun n ↦ (sobolevMul A hA_cd hA_supp 0 lam
        (schwartzFourierToSobolevH (V := V) 0 lam (f n)) : EucSpace m → V))
      atTop (sobolevMul A hA_cd hA_supp 0 lam u : EucSpace m → V) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hmul_tendsto
    have heq : ∀ n, eLpNorm
        ((sobolevMul A hA_cd hA_supp 0 lam
            (schwartzFourierToSobolevH (V := V) 0 lam (f n)) : EucSpace m → V) -
          (sobolevMul A hA_cd hA_supp 0 lam u : EucSpace m → V)) 2 volume =
        ENNReal.ofReal ‖sobolevMul A hA_cd hA_supp 0 lam
            (schwartzFourierToSobolevH (V := V) 0 lam (f n)) -
          sobolevMul A hA_cd hA_supp 0 lam u‖ := fun n ↦ by
      have hsub := (ae_sobolevMeasure_iff m 0 lam).mp (Lp.coeFn_sub
        (sobolevMul A hA_cd hA_supp 0 lam (schwartzFourierToSobolevH (V := V) 0 lam (f n)))
        (sobolevMul A hA_cd hA_supp 0 lam u))
      have hmeas_eq :
          eLpNorm ((sobolevMul A hA_cd hA_supp 0 lam
              (schwartzFourierToSobolevH (V := V) 0 lam (f n)) -
            sobolevMul A hA_cd hA_supp 0 lam u : SobolevH m V 0 lam) : EucSpace m → V) 2 volume =
          eLpNorm ((sobolevMul A hA_cd hA_supp 0 lam
              (schwartzFourierToSobolevH (V := V) 0 lam (f n)) -
            sobolevMul A hA_cd hA_supp 0 lam u : SobolevH m V 0 lam) : EucSpace m → V)
            2 (sobolevMeasure m 0 lam) := by
        have h0 := sobolevMeasure_zero m lam
        exact congrArg (fun μ ↦ eLpNorm
          ((sobolevMul A hA_cd hA_supp 0 lam
              (schwartzFourierToSobolevH (V := V) 0 lam (f n)) -
            sobolevMul A hA_cd hA_supp 0 lam u : SobolevH m V 0 lam) : EucSpace m → V) 2 μ) h0.symm
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← hmeas_eq,
        eLpNorm_congr_ae hsub]
    simp_rw [heq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  -- `L¹` convergence of `χ • f_n → χ • sobolevToL2 u`:
  have hχ_l2 : Integrable (fun x : EucSpace m ↦ ‖χ x‖ ^ 2) volume :=
    (hχ_supp.toSchwartzMap hχ_cd |>.memLp 2 volume).integrable_norm_pow two_ne_zero
  set Iχ : ℝ := ∫ x : EucSpace m, ‖χ x‖ ^ 2
  have hIχ : 0 ≤ Iχ := integral_nonneg fun _ ↦ sq_nonneg _
  have hl1_tendsto : Tendsto (fun n ↦
      ∫ x : EucSpace m, ‖χ x • f n x - χ x • (sobolevToL2 m V lam u x)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set t : ℝ := ε / (2 * (Iχ + 1))
    have ht_pos : 0 < t := by positivity
    have hdiff_tendsto : Tendsto (fun n ↦
        ‖schwartzFourierToSobolevH (V := V) 0 lam (f n) - u‖ ^ 2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp
        (tendsto_iff_norm_sub_tendsto_zero.mp hf_tendsto)
    rw [Metric.tendsto_atTop] at hdiff_tendsto
    obtain ⟨N, hN⟩ := hdiff_tendsto (t * ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hwn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hwn
    have hl2_sq : ‖schwartzFourierToSobolevH (V := V) 0 lam (f n) - u‖ ^ 2 =
        ∫ x : EucSpace m, ‖f n x - sobolevToL2 m V lam u x‖ ^ 2 := by
      rw [← (sobolevToL2 m V lam).norm_map, map_sub, sobolevToL2_schwartzFourierToSobolevH]
      have h1 : (‖(f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u‖ ^ 2 : ℝ) =
          (⟪(f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u,
            (f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change _ = ((‖(f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u‖ : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, L2.inner_def,
        show (∫ x, ⟪((f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u) x,
          ((f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u) x⟫_ℂ).re =
          Complex.reCLM _ from rfl,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((f n).toLp 2 (μ := volume)) (sobolevToL2 m V lam u),
        (f n).coeFn_toLp 2 volume] with x h1' h2'
      change (⟪((f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u) x,
        ((f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u) x⟫_ℂ).re = _
      rw [h1', Pi.sub_apply, h2', inner_self_eq_norm_sq_to_K]
      change ((‖f n x - sobolevToL2 m V lam u x‖ : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hint_diff_sq : Integrable (fun x : EucSpace m ↦ ‖f n x - sobolevToL2 m V lam u x‖ ^ 2)
        volume := by
      have h1 := (Lp.memLp ((f n).toLp 2 (μ := volume) - sobolevToL2 m V lam u)).integrable_norm_pow
        two_ne_zero
      refine h1.congr ?_
      filter_upwards [Lp.coeFn_sub ((f n).toLp 2 (μ := volume)) (sobolevToL2 m V lam u),
        (f n).coeFn_toLp 2 volume] with x h1' h2'
      rw [h1', Pi.sub_apply, h2']
    have hint_l1 : Integrable (fun x : EucSpace m ↦
        ‖χ x • f n x - χ x • (sobolevToL2 m V lam u x)‖) volume := by
      refine ((hχ_l2.const_mul t).add (hint_diff_sq.const_mul t⁻¹)).mono'
        (((hχ_cd.continuous.aestronglyMeasurable.smul (f n).continuous.aestronglyMeasurable).sub
          (hχ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))).norm)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), ← smul_sub, norm_smul]
      dsimp only [Pi.add_apply]
      exact mul_le_young ht_pos
    have hbd : ∫ x, ‖χ x • f n x - χ x • (sobolevToL2 m V lam u x)‖ ≤
        t * Iχ + t⁻¹ * ‖schwartzFourierToSobolevH (V := V) 0 lam (f n) - u‖ ^ 2 := by
      rw [hl2_sq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hχ_l2.const_mul t) (hint_diff_sq.const_mul t⁻¹)]
      refine integral_mono_ae hint_l1 ((hχ_l2.const_mul t).add (hint_diff_sq.const_mul t⁻¹))
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [← smul_sub, norm_smul]
      exact mul_le_young ht_pos
    have htIχ : t * Iχ < ε / 2 := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have htinv : t⁻¹ * ‖schwartzFourierToSobolevH (V := V) 0 lam (f n) - u‖ ^ 2 < ε / 2 := by
      have h1 : t⁻¹ * (t * ε / 2) = ε / 2 := by field_simp [ht_pos.ne']
      calc t⁻¹ * ‖schwartzFourierToSobolevH (V := V) 0 lam (f n) - u‖ ^ 2
          < t⁻¹ * (t * ε / 2) := mul_lt_mul_of_pos_left hwn (inv_pos.mpr ht_pos)
        _ = ε / 2 := h1
    linarith
  -- Identify `sobolevMul A 0 lam (schwartzFourier (f n))` with Fourier integral of `χ • f n`:
  have hfn_eq : ∀ n : ℕ,
      (sobolevMul A hA_cd hA_supp 0 lam
        (schwartzFourierToSobolevH (V := V) 0 lam (f n)) : EucSpace m → V) =ᵐ[volume]
        fun ξ ↦ ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
          (χ x • f n x) := fun n ↦ by
    rw [sobolevMul_schwartzFourier]
    filter_upwards [schwartzFourierToSobolevH_coeFn (V := V) 0 lam
      (mulSchwartz A hA_cd hA_supp (f n))] with ξ hξ
    rw [hξ, SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, mulSchwartz_apply]
    simp only [A, scalarMulOp, smul_apply, ContinuousLinearMap.id_apply]
    congr 2
    push_cast; ring
  -- Combine a.e. convergence along `ns` with uniform convergence of Fourier integrals:
  filter_upwards [hns_ae, ae_all_iff.mpr hfn_eq] with ξ hξ_ae hξ_fn
  have hpt : Tendsto (fun n ↦
      ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • (χ x • f n x))
      atTop (𝓝 (∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
        (χ x • (sobolevToL2 m V lam u x)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hl1_tendsto
    have hu_int : Integrable (fun x ↦
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
          (χ x • sobolevToL2 m V lam u x)) volume := by
      have hdom := (hχ_l2.add
        ((Lp.memLp (sobolevToL2 m V lam u)).integrable_norm_pow two_ne_zero)).div_const 2
      refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul
        (hχ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)))
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, norm_cexp_neg_two_pi_I_mul_ofReal, one_mul, norm_smul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖χ x‖ - ‖sobolevToL2 m V lam u x‖)]
    have hfn_int : Integrable (fun x ↦
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • (χ x • f n x)) volume := by
      have hdom := (hχ_l2.add (((f n).memLp 2 volume).integrable_norm_pow two_ne_zero)).div_const 2
      refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul
        (hχ_cd.continuous.aestronglyMeasurable.smul (f n).continuous.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, norm_cexp_neg_two_pi_I_mul_ofReal, one_mul, norm_smul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖χ x‖ - ‖f n x‖)]
    rw [← integral_sub hfn_int hu_int]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← smul_sub, norm_smul, norm_cexp_neg_two_pi_I_mul_ofReal, one_mul]
  have hpt_sub := hpt.comp hns_mono.tendsto_atTop
  have hcongr : (fun n ↦ (sobolevMul A hA_cd hA_supp 0 lam
      (schwartzFourierToSobolevH (V := V) 0 lam (f (ns n))) : EucSpace m → V) ξ) =
      (fun n ↦ ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
        (χ x • f (ns n) x)) := by
    ext n; exact hξ_fn (ns n)
  rw [hcongr] at hξ_ae
  exact tendsto_nhds_unique hξ_ae hpt_sub

/-- **Rellich–Kondrachov Compactness Theorem**: for any smooth compactly supported cutoff
`χ ∈ C_c^∞(ℝ^m, ℂ)` and `s ≥ 0`, multiplication by `χ` followed by the embedding `H^{s+1}_λ ↪ H^s_λ`
is a compact linear operator. -/
theorem rellich_kondrachov_compact (χ : EucSpace m → ℂ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (s : ℤ) (hs : 0 ≤ s) (lam : ℝ) :
    IsCompactOperator
      ((sobolevEmbed (m := m) (V := V) (lam := lam) (s + 1) s (by omega)).comp
        (sobolevMul (scalarMulOp V χ) (scalarMulOp_contDiff hχ_cd)
          (scalarMulOp_hasCompactSupport hχ_supp) (s + 1) lam)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  let A := scalarMulOp V χ
  have hA_cd := scalarMulOp_contDiff (V := V) hχ_cd
  have hA_supp := scalarMulOp_hasCompactSupport (V := V) hχ_supp
  let Mχ : SobolevH m V (s + 1) lam →L[ℂ] SobolevH m V (s + 1) lam :=
    sobolevMul A hA_cd hA_supp (s + 1) lam
  let T : SobolevH m V (s + 1) lam →L[ℂ] SobolevH m V s lam :=
    (sobolevEmbed (s + 1) s (by omega) (lam := lam)).comp Mχ
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one, ?_⟩
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- Uniform bounds on `Mχ u` in `H^{s+1}` and `u₀` in `L²`:
  set C₁ : ℝ := ‖Mχ‖ + 1
  have hC₁_pos : 0 < C₁ := by linarith [norm_nonneg Mχ]
  set C₀ : ℝ := ‖sobolevEmbed (m := m) (V := V) (s + 1) 0 (by omega) (lam := lam)‖ + 1
  have hC₀_pos : 0 < C₀ := by
    linarith [norm_nonneg (sobolevEmbed (m := m) (V := V) (s + 1) 0 (by omega) (lam := lam))]
  have hχ_l2 : Integrable (fun x : EucSpace m ↦ ‖χ x‖ ^ 2) volume :=
    (hχ_supp.toSchwartzMap hχ_cd |>.memLp 2 volume).integrable_norm_pow two_ne_zero
  set Iχ : ℝ := ∫ x : EucSpace m, ‖χ x‖ ^ 2
  have hIχ : 0 ≤ Iχ := integral_nonneg fun _ ↦ sq_nonneg _
  set M₁ : ℝ := (Iχ + C₀ ^ 2) / 2
  have hM₁ : 0 ≤ M₁ := by positivity
  -- Bound `‖x‖` on `tsupport χ`:
  obtain ⟨Rχ, hRχ⟩ := (hχ_supp.isBounded).subset_closedBall (0 : EucSpace m)
  set Rχ' : ℝ := max Rχ 0
  have hRχ'_nn : 0 ≤ Rχ' := le_max_right _ _
  have hsupp_norm : ∀ x, χ x ≠ 0 → ‖x‖ ≤ Rχ' := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : EucSpace m) Rχ :=
      hRχ (subset_tsupport χ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  -- Choose cutoff radius `R > 0` for the high-frequency tail:
  set R : ℝ := Real.sqrt (((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2) + 1
  have hR_pos : 0 < R := by positivity
  have htail_coeff : (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ * (2 * C₁) ^ 2 < (ε / 2) ^ 2 := by
    have h1 : ((4 * C₁ / ε) ^ 2 + 1) < (2 * Real.pi) ^ 2 * R ^ 2 := by
      have hsq_r : ((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2 < R ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2) :=
          Real.sqrt_nonneg _
        have hsq : Real.sqrt (((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2) ^ 2 =
            ((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2 :=
          Real.sq_sqrt (by positivity)
        dsimp only [R]
        nlinarith
      have hpi_pos : 0 < (2 * Real.pi) ^ 2 := by positivity
      calc ((4 * C₁ / ε) ^ 2 + 1)
          = (2 * Real.pi) ^ 2 * (((4 * C₁ / ε) ^ 2 + 1) / (2 * Real.pi) ^ 2) := by
            field_simp [hpi_pos.ne']
        _ < (2 * Real.pi) ^ 2 * R ^ 2 := mul_lt_mul_of_pos_left hsq_r hpi_pos
    have hden_pos : 0 < max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2 := by
      have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
      positivity
    rw [inv_mul_lt_iff₀ hden_pos]
    have h2 : (2 * C₁) ^ 2 < (ε / 2) ^ 2 * ((4 * C₁ / ε) ^ 2 + 1) := by
      have heq : (ε / 2) ^ 2 * (4 * C₁ / ε) ^ 2 = (2 * C₁) ^ 2 := by
        field_simp [hε.ne']; ring
      nlinarith [sq_pos_of_pos (half_pos hε)]
    have hl : 0 ≤ max lam 1 := le_trans zero_le_one (le_max_right lam 1)
    nlinarith [sq_pos_of_pos (half_pos hε)]
  -- Continuous Fourier representative `W u ξ` for `u ∈ closedBall 0 1`:
  let u0 : SobolevH m V (s + 1) lam → Lp V 2 (volume : Measure (EucSpace m)) := fun u ↦
    sobolevToL2 m V lam (sobolevEmbed (s + 1) 0 (by omega) (lam := lam) u)
  let W : SobolevH m V (s + 1) lam → EucSpace m → V := fun u ξ ↦
    ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • (χ x • u0 u x)
  have hu0_norm : ∀ u ∈ Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1,
      ‖u0 u‖ ≤ C₀ := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    dsimp only [u0]
    rw [(sobolevToL2 m V lam).norm_map]
    refine (ContinuousLinearMap.le_opNorm _ u).trans ?_
    calc ‖sobolevEmbed (m := m) (V := V) (s + 1) 0 (by omega) (lam := lam)‖ * ‖u‖
        ≤ ‖sobolevEmbed (m := m) (V := V) (s + 1) 0 (by omega) (lam := lam)‖ * 1 :=
          mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ C₀ := by dsimp only [C₀]; linarith
  have hL2_sq : ∀ v : Lp V 2 (volume : Measure (EucSpace m)), ∫ x, ‖v x‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    have h1 : (‖v‖ ^ 2 : ℝ) = (⟪v, v⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖v‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, L2.inner_def,
      show (∫ x, ⟪v x, v x⟫_ℂ).re = Complex.reCLM (∫ x, ⟪v x, v x⟫_ℂ) from rfl,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner v v)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).symm
    change (⟪v x, v x⟫_ℂ).re = ‖v x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖v x‖ : ℂ) ^ 2).re = ‖v x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hW_int : ∀ (u : SobolevH m V (s + 1) lam) (ξ : EucSpace m),
      Integrable (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
        (χ x • u0 u x)) volume := fun u ξ ↦ by
    have hdom := (hχ_l2.add ((Lp.memLp (u0 u)).integrable_norm_pow two_ne_zero)).div_const 2
    refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul
      (hχ_cd.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, norm_cexp_neg_two_pi_I_mul_ofReal, one_mul, norm_smul]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖χ x‖ - ‖u0 u x‖)]
  have hW_bound : ∀ u ∈ Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1,
      ∀ ξ : EucSpace m, ‖W u ξ‖ ≤ M₁ := fun u hu ξ ↦ by
    have hdom_int := (hχ_l2.add ((Lp.memLp (u0 u)).integrable_norm_pow two_ne_zero)).div_const 2
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ x, ‖Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) •
          (χ x • u0 u x)‖ ≤ ∫ x, (‖χ x‖ ^ 2 + ‖u0 u x‖ ^ 2) / 2 := by
      refine integral_mono_ae (hW_int u ξ).norm hdom_int (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [norm_smul, norm_cexp_neg_two_pi_I_mul_ofReal, one_mul, norm_smul]
      nlinarith [sq_nonneg (‖χ x‖ - ‖u0 u x‖)]
    refine hle.trans ?_
    rw [integral_div, integral_add hχ_l2 ((Lp.memLp (u0 u)).integrable_norm_pow two_ne_zero),
      hL2_sq]
    have hnu := hu0_norm u hu
    have hsq : ‖u0 u‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnu 2
    dsimp only [M₁, Iχ]
    linarith
  set L : ℝ := 2 * Real.pi * Rχ' * M₁
  have hL_nn : 0 ≤ L := by positivity
  have hW_lip : ∀ u ∈ Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1,
      ∀ ξ η : EucSpace m, ‖W u ξ - W u η‖ ≤ L * ‖ξ - η‖ := fun u hu ξ η ↦ by
    dsimp only [W]
    rw [← integral_sub (hW_int u ξ) (hW_int u η)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int := ((hχ_l2.add
      ((Lp.memLp (u0 u)).integrable_norm_pow two_ne_zero)).div_const 2).const_mul
      (2 * Real.pi * Rχ' * ‖ξ - η‖)
    have hle : ∫ x, ‖Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) • (χ x • u0 u x) -
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x η : ℂ)) • (χ x • u0 u x)‖ ≤
        ∫ x, (2 * Real.pi * Rχ' * ‖ξ - η‖) * ((‖χ x‖ ^ 2 + ‖u0 u x‖ ^ 2) / 2) := by
      refine integral_mono_ae ((hW_int u ξ).sub (hW_int u η)).norm hdom_int (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [← sub_smul, norm_smul, norm_smul]
      by_cases hχx : χ x = 0
      · rw [hχx, norm_zero, zero_mul, mul_zero]; positivity
      · have hxdiff : ‖Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) -
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x η : ℂ))‖ ≤
            2 * Real.pi * Rχ' * ‖ξ - η‖ := by
          have ha : -2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ) =
              ((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have hb : -2 * Real.pi * Complex.I * (inner ℝ x η : ℂ) =
              ((-2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha, hb]
          refine (norm_cexp_I_mul_sub_le _ _).trans ?_
          have hlin : -2 * Real.pi * inner ℝ x ξ - (-2 * Real.pi * inner ℝ x η) =
              -(2 * Real.pi * inner ℝ x (ξ - η)) := by rw [inner_sub_right]; ring
          rw [hlin, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          calc 2 * Real.pi * |inner ℝ x (ξ - η)|
              ≤ 2 * Real.pi * (‖x‖ * ‖ξ - η‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x (ξ - η)) (by positivity)
            _ ≤ 2 * Real.pi * (Rχ' * ‖ξ - η‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hsupp_norm x hχx) (norm_nonneg _)) (by positivity)
            _ = 2 * Real.pi * Rχ' * ‖ξ - η‖ := by ring
        have hamgm : ‖χ x‖ * ‖u0 u x‖ ≤ (‖χ x‖ ^ 2 + ‖u0 u x‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖χ x‖ - ‖u0 u x‖)]
        exact mul_le_mul hxdiff hamgm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    refine hle.trans ?_
    rw [integral_const_mul, integral_div,
      integral_add hχ_l2 ((Lp.memLp (u0 u)).integrable_norm_pow two_ne_zero), hL2_sq]
    have hsq : ‖u0 u‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu0_norm u hu) 2
    dsimp only [L, M₁, Iχ]
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi * Rχ' by positivity) (norm_nonneg (ξ - η))]
  -- Show `(T u : EucSpace m → V) =ᵐ[volume] W u`:
  have hT_ae : ∀ u : SobolevH m V (s + 1) lam, (T u : EucSpace m → V) =ᵐ[volume] W u := fun u ↦ by
    have h1 := sobolevEmbed_comp_sobolevMul A hA_cd hA_supp (s := s + 1) (t := 0) (by omega) lam
    have h1u : sobolevEmbed (s + 1) 0 (by omega) (lam := lam) (Mχ u) =
        sobolevMul A hA_cd hA_supp 0 lam (sobolevEmbed (s + 1) 0 (by omega) (lam := lam) u) :=
      ContinuousLinearMap.ext_iff.mp h1 u
    have h2 := sobolevMul_scalar_eq_ae_fourierIntegral χ hχ_cd hχ_supp lam
      (sobolevEmbed (s + 1) 0 (by omega) (lam := lam) u)
    filter_upwards [sobolevEmbed_coeFn (V := V) (s + 1) s (by omega) (Mχ u),
      sobolevEmbed_coeFn (V := V) (s + 1) 0 (by omega) (Mχ u), h2] with ξ ha hb hc
    change (sobolevEmbed (s + 1) s (by omega) (lam := lam) (Mχ u) : EucSpace m → V) ξ = W u ξ
    rw [ha, ← hb, h1u, hc]
  -- Apply Arzelà–Ascoli on the compact ball `B_R = closedBall 0 R`:
  let BR : Set (EucSpace m) := Metric.closedBall 0 R
  have hBR_cpt : IsCompact BR := isCompact_closedBall 0 R
  let : CompactSpace BR := isCompact_iff_compactSpace.mp hBR_cpt
  let toBCF : (u : Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1) → (BR →ᵇ V) := fun u ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun ξ : BR ↦ W u.val ξ.val,
        (LipschitzWith.of_dist_le_mul (K := ⟨L, hL_nn⟩) fun ξ η ↦ by
          change dist (W u.val ξ.val) (W u.val η.val) ≤ L * dist ξ η
          rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
          exact hW_lip u.val u.property ξ.val η.val).continuous⟩
      (2 * M₁) fun ξ η ↦ by
        calc dist (W u.val ξ.val) (W u.val η.val) ≤ ‖W u.val ξ.val‖ + ‖W u.val η.val‖ := by
              rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ M₁ + M₁ := add_le_add (hW_bound u.val u.property ξ.val)
              (hW_bound u.val u.property η.val)
          _ = 2 * M₁ := by ring
  let AR : Set (BR →ᵇ V) := Set.range toBCF
  have hAR_cpt : IsCompact (closure AR) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : V) M₁)
      (isCompact_closedBall 0 M₁) AR ?_ ?_
    · rintro _ ξ ⟨u, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hW_bound u.val u.property ξ.val
    · intro ξ
      rw [Metric.equicontinuousAt_iff]
      intro δ hδ
      refine ⟨δ / (L + 1), by positivity, fun η hξη f ↦ ?_⟩
      rcases f.property with ⟨u, hu⟩
      rw [← hu]
      change dist (W u.val ξ.val) (W u.val η.val) < δ
      rw [dist_eq_norm]
      refine (hW_lip u.val u.property ξ.val η.val).trans_lt ?_
      have hdist : ‖ξ.val - η.val‖ < δ / (L + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hξη
      calc L * ‖ξ.val - η.val‖ ≤ L * (δ / (L + 1)) :=
            mul_le_mul_of_nonneg_left hdist.le hL_nn
        _ < (L + 1) * (δ / (L + 1)) := by
            have : 0 < δ / (L + 1) := by positivity
            nlinarith
        _ = δ := mul_div_cancel₀ δ (by linarith)
  have hAR_tb : TotallyBounded AR := hAR_cpt.totallyBounded.subset subset_closure
  -- Integrate weight `sobolevWeight m s lam` on compact `BR`:
  have hwt_int : IntegrableOn (sobolevWeight m s lam) BR volume :=
    (continuous_sobolevWeight m s lam).continuousOn.integrableOn_compact hBR_cpt
  set MR : ℝ := ∫ ξ in BR, sobolevWeight m s lam ξ
  have hMR : 0 ≤ MR :=
    setIntegral_nonneg hBR_cpt.measurableSet fun _ _ ↦ sobolevWeight_nonneg _ _ _ _
  set δ : ℝ := ε / (2 * Real.sqrt (MR + 1))
  have hδ_pos : 0 < δ := by positivity
  -- Extract a finite `(δ / 2)`-net for `AR` and snap centers into `AR`:
  obtain ⟨F₁, hF₁_fin, hF₁_cov⟩ := Metric.totallyBounded_iff.mp hAR_tb (δ / 2) (half_pos hδ_pos)
  let F₁' : Set (BR →ᵇ V) := {g ∈ F₁ | (AR ∩ Metric.ball g (δ / 2)).Nonempty}
  have hF₁'_fin : F₁'.Finite := hF₁_fin.subset fun _ hg ↦ hg.1
  classical
  let snap : (BR →ᵇ V) → SobolevH m V (s + 1) lam := fun g ↦
    if h : ∃ u : Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1,
        toBCF u ∈ Metric.ball g (δ / 2) then
      (Classical.choose h).val
    else 0
  refine ⟨(fun g ↦ T (snap g)) '' F₁', hF₁'_fin.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hmem_AR : toBCF ⟨u, hu⟩ ∈ AR := ⟨⟨u, hu⟩, rfl⟩
  have hcov := hF₁_cov hmem_AR
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
  obtain ⟨g, hgF, hdist_g⟩ := hcov
  have hgF' : g ∈ F₁' := ⟨hgF, ⟨toBCF ⟨u, hu⟩, hmem_AR, Metric.mem_ball.mpr hdist_g⟩⟩
  refine Set.mem_iUnion₂.mpr ⟨T (snap g), Set.mem_image_of_mem _ hgF', ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hex_g : ∃ v : Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1,
      toBCF v ∈ Metric.ball g (δ / 2) := ⟨⟨u, hu⟩, Metric.mem_ball.mpr hdist_g⟩
  set v : SobolevH m V (s + 1) lam := snap g
  have hv_mem : v ∈ Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1 := by
    dsimp only [v, snap]; simp only [hex_g, ↓reduceDIte]; exact (Classical.choose hex_g).property
  have hv_ball : dist (toBCF ⟨v, hv_mem⟩) g < δ / 2 := by
    have hch : toBCF (Classical.choose hex_g) ∈ Metric.ball g (δ / 2) := Classical.choose_spec hex_g
    rw [Metric.mem_ball] at hch
    have hsub : (⟨v, hv_mem⟩ : Metric.closedBall (0 : SobolevH m V (s + 1) lam) 1) =
        Classical.choose hex_g :=
      Subtype.ext (by dsimp only [v, snap]; simp only [hex_g, ↓reduceDIte])
    rwa [hsub]
  have hW_close : ∀ ξ ∈ BR, ‖W u ξ - W v ξ‖ ≤ δ := fun ξ hξ ↦ by
    have h1 : dist ((toBCF ⟨u, hu⟩) ⟨ξ, hξ⟩) ((toBCF ⟨v, hv_mem⟩) ⟨ξ, hξ⟩) ≤
        dist (toBCF ⟨u, hu⟩) (toBCF ⟨v, hv_mem⟩) :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨ξ, hξ⟩ : BR)
    have h2 : dist (toBCF ⟨u, hu⟩) (toBCF ⟨v, hv_mem⟩) ≤ δ := by
      calc dist (toBCF ⟨u, hu⟩) (toBCF ⟨v, hv_mem⟩)
          ≤ dist (toBCF ⟨u, hu⟩) g + dist g (toBCF ⟨v, hv_mem⟩) := dist_triangle _ _ _
        _ = dist (toBCF ⟨u, hu⟩) g + dist (toBCF ⟨v, hv_mem⟩) g := by rw [dist_comm g]
        _ ≤ δ / 2 + δ / 2 := add_le_add hdist_g.le hv_ball.le
        _ = δ := add_halves δ
    simpa [toBCF, dist_eq_norm] using h1.trans h2
  -- Split `‖T u - T v‖ ^ 2 = ∫_{BR} + ∫_{BRᶜ}`:
  have hsq_lt : ‖T u - T v‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_sobolevH_eq]
    have hint_diff : Integrable (fun ξ ↦ sobolevWeight m s lam ξ * ‖(T u - T v) ξ‖ ^ 2) volume :=
      integrable_sobolevWeight_mul_norm_sq (T u - T v)
    rw [← integral_add_compl hBR_cpt.measurableSet hint_diff]
    have hcoe_sub : ((T u - T v : SobolevH m V s lam) : EucSpace m → V) =ᵐ[volume]
        fun ξ ↦ W u ξ - W v ξ := by
      filter_upwards [(ae_sobolevMeasure_iff m s lam).mp (Lp.coeFn_sub (T u) (T v)),
        hT_ae u, hT_ae v] with ξ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hlow : ∫ ξ in BR, sobolevWeight m s lam ξ * ‖(T u - T v) ξ‖ ^ 2 < (ε / 2) ^ 2 := by
      have heq_low : ∫ ξ in BR, sobolevWeight m s lam ξ * ‖(T u - T v) ξ‖ ^ 2 =
          ∫ ξ in BR, sobolevWeight m s lam ξ * ‖W u ξ - W v ξ‖ ^ 2 :=
        setIntegral_congr_ae hBR_cpt.measurableSet
          (by filter_upwards [hcoe_sub] with ξ hξ _; rw [hξ])
      rw [heq_low]
      have hle : ∫ ξ in BR, sobolevWeight m s lam ξ * ‖W u ξ - W v ξ‖ ^ 2 ≤
          ∫ ξ in BR, sobolevWeight m s lam ξ * δ ^ 2 := by
        refine setIntegral_mono_on ?_ (hwt_int.mul_const (δ ^ 2)) hBR_cpt.measurableSet
          fun ξ hξ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hW_close ξ hξ) 2) (sobolevWeight_nonneg _ _ _ _)
        exact (hint_diff.integrableOn).congr_fun_ae
          (ae_restrict_of_ae (by filter_upwards [hcoe_sub] with ξ hξ; rw [hξ]))
      refine hle.trans_lt ?_
      rw [integral_mul_const]
      have hδ_sq : MR * δ ^ 2 < (ε / 2) ^ 2 := by
        dsimp only [δ]
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ MR + 1)]
        have hMR1 : 0 < MR + 1 := by linarith
        have hlt : MR * (ε ^ 2 / (2 ^ 2 * (MR + 1))) < (MR + 1) * (ε ^ 2 / (2 ^ 2 * (MR + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        refine hlt.trans_eq ?_
        field_simp [hMR1.ne']
      exact hδ_sq
    have hhigh : ∫ ξ in BRᶜ, sobolevWeight m s lam ξ * ‖(T u - T v) ξ‖ ^ 2 < (ε / 2) ^ 2 := by
      have hcoe_M : ((T u - T v : SobolevH m V s lam) : EucSpace m → V) =ᵐ[volume]
          ((Mχ (u - v) : SobolevH m V (s + 1) lam) : EucSpace m → V) := by
        rw [← map_sub]
        exact sobolevEmbed_coeFn (V := V) (s + 1) s (by omega) (Mχ (u - v))
      have heq_hi : ∫ ξ in BRᶜ, sobolevWeight m s lam ξ * ‖(T u - T v) ξ‖ ^ 2 =
          ∫ ξ in BRᶜ, sobolevWeight m s lam ξ * ‖Mχ (u - v) ξ‖ ^ 2 :=
        setIntegral_congr_ae hBR_cpt.measurableSet.compl
          (by filter_upwards [hcoe_M] with ξ hξ _; rw [hξ])
      rw [heq_hi]
      have hden_pos : 0 < max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2 := by
        have hl : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
        positivity
      have hle1 : ∫ ξ in BRᶜ, sobolevWeight m s lam ξ * ‖Mχ (u - v) ξ‖ ^ 2 ≤
          ∫ ξ in BRᶜ, (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ *
            (sobolevWeight m (s + 1) lam ξ * ‖Mχ (u - v) ξ‖ ^ 2) := by
        refine setIntegral_mono_on
          ((hint_diff.integrableOn).congr_fun_ae
            (ae_restrict_of_ae (by filter_upwards [hcoe_M] with ξ hξ; rw [hξ])))
          (((integrable_sobolevWeight_mul_norm_sq (Mχ (u - v))).const_mul _).integrableOn)
          hBR_cpt.measurableSet.compl fun ξ hξ ↦ ?_
        have hR_lt : R < ‖ξ‖ := by
          simp only [BR, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
          exact hξ
        have hbase_ge : max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2 ≤ sobolevBase m lam ξ := by
          unfold sobolevBase
          have hsq : R ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hR_lt.le 2
          nlinarith [sq_nonneg (2 * Real.pi)]
        have hwt_rel : sobolevWeight m s lam ξ ≤
            (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ * sobolevWeight m (s + 1) lam ξ := by
          rw [sobolevWeight_add, sobolevWeight_eq_base, sobolevWeight_eq_base, zpow_one,
            inv_mul_eq_div, le_div_iff₀ hden_pos, mul_comm (sobolevBase m lam ξ ^ s)]
          have h1 : (sobolevBase m lam ξ) ^ s * (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2) ≤
              (sobolevBase m lam ξ) ^ s * sobolevBase m lam ξ :=
            mul_le_mul_of_nonneg_left hbase_ge (sobolevWeight_nonneg m s lam ξ)
          linarith
        calc sobolevWeight m s lam ξ * ‖Mχ (u - v) ξ‖ ^ 2
            ≤ ((max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ * sobolevWeight m (s + 1) lam ξ) *
                ‖Mχ (u - v) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hwt_rel (sq_nonneg _)
          _ = (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ *
                (sobolevWeight m (s + 1) lam ξ * ‖Mχ (u - v) ξ‖ ^ 2) := by ring
      have hle2 : ∫ ξ in BRᶜ, (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ *
            (sobolevWeight m (s + 1) lam ξ * ‖Mχ (u - v) ξ‖ ^ 2) ≤
          (max lam 1 + (2 * Real.pi) ^ 2 * R ^ 2)⁻¹ * ‖Mχ (u - v)‖ ^ 2 := by
        rw [integral_const_mul, norm_sq_sobolevH_eq]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
        exact setIntegral_le_integral (integrable_sobolevWeight_mul_norm_sq (Mχ (u - v)))
          (ae_of_all _ fun ξ ↦ mul_nonneg (sobolevWeight_nonneg _ _ _ _) (sq_nonneg _))
      have hM_norm : ‖Mχ (u - v)‖ ≤ 2 * C₁ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hu hv_mem
        calc ‖Mχ (u - v)‖ ≤ ‖Mχ‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm Mχ (u - v)
          _ ≤ ‖Mχ‖ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_left (norm_sub_le u v) (norm_nonneg Mχ)
          _ ≤ ‖Mχ‖ * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hu hv_mem) (norm_nonneg Mχ)
          _ ≤ 2 * C₁ := by dsimp only [C₁]; linarith
      have hM_sq : ‖Mχ (u - v)‖ ^ 2 ≤ (2 * C₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM_norm 2
      exact (hle1.trans hle2).trans_lt
        ((mul_le_mul_of_nonneg_left hM_sq (inv_nonneg.mpr hden_pos.le)).trans_lt htail_coeff)
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (T u - T v), hε]

-- === SECTION 5: Variable-Coefficient Elliptic Operators with Scalar Principal Symbol, ===
-- === Local Gårding Inequality and Interior Elliptic Regularity of All Orders ===

/-- Variable-coefficient second-order strongly elliptic operator with scalar real symmetric
principal symbol `-∑_{a,b} Ginv(x)_{ab} ∂_a ∂_b + ∑_a B_a(x) ∂_a + C(x)` on `U ⊆ ℝ^m`. -/
structure ScalarEllipticData (m : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (U : Set (EucSpace m)) where
  /-- Smooth real symmetric positive-definite inverse metric matrix `Ginv(x)`. -/
  Ginv : EucSpace m → Matrix (Fin m) (Fin m) ℝ
  Ginv_smooth : ∀ a b : Fin m, ContDiffOn ℝ ∞ (fun x ↦ Ginv x a b) U
  Ginv_symm : ∀ x ∈ U, (Ginv x).IsSymm
  Ginv_pos : ∀ x ∈ U, ∃ c > 0, ∀ v : Fin m → ℝ,
    c * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * Ginv x a b * v b
  /-- Smooth first-order operator-valued coefficients `B_a(x) ∈ End_ℂ(V)`. -/
  B : Fin m → EucSpace m → (V →L[ℂ] V)
  B_smooth : ∀ a, ContDiffOn ℝ ∞ (B a) U
  /-- Smooth zeroth-order operator-valued coefficient `C(x) ∈ End_ℂ(V)`. -/
  C : EucSpace m → (V →L[ℂ] V)
  C_smooth : ContDiffOn ℝ ∞ C U

/-- Classical differential action `L.apply u x` of `ScalarEllipticData`. -/
def ScalarEllipticData.apply {U : Set (EucSpace m)} (L : ScalarEllipticData m V U)
    (u : EucSpace m → V) (x : EucSpace m) : V :=
  - ∑ a : Fin m, ∑ b : Fin m, ((L.Ginv x a b : ℝ) : ℂ) • eucSecondPartial a b u x +
    ∑ a : Fin m, L.B a x (eucPartial a u x) +
    L.C x (u x)

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- Multiplying a smooth function on an open set `U` by a cutoff supported inside `U`
yields a globally smooth compactly supported function on `ℝ^m`. -/
lemma contDiff_smul_of_tsupport_subset_open {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set (EucSpace m)} (hU : IsOpen U) {χ : EucSpace m → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_sub : tsupport χ ⊆ U)
    {F : EucSpace m → W} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiff ℝ ∞ (fun x ↦ χ x • F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ_cd.contDiffAt).smul (hF.contDiffAt (hU.mem_nhds hx))
  · have hnot : x ∉ tsupport χ := fun h ↦ hx (hχ_sub h)
    have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev0 : (fun y ↦ χ y • F y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq hev0

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma hasCompactSupport_smul_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {χ : EucSpace m → ℝ} (hχ_supp : HasCompactSupport χ) (F : EucSpace m → W) :
    HasCompactSupport (fun x ↦ χ x • F x) :=
  hχ_supp.mono fun x hx h0 ↦ hx (by simp [h0])

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
lemma hasCompactSupport_ofReal_mul {χ : EucSpace m → ℝ} (hχ_supp : HasCompactSupport χ)
    (f : EucSpace m → ℝ) :
    HasCompactSupport (fun x ↦ ((χ x * f x : ℝ) : ℂ)) :=
  hχ_supp.mono fun x hx h0 ↦ hx (by simp [h0])

/-- Pointwise Hermitian coercivity of a real symmetric positive-definite matrix acting on `V^m`. -/
lemma real_symm_pos_inner_re_ge {G : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (hG : ∀ v : Fin m → ℝ, c * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * G a b * v b)
    (w : Fin m → V) :
    c * ∑ a : Fin m, ‖w a‖ ^ 2 ≤
      (∑ a : Fin m, ∑ b : Fin m, ((G a b : ℝ) : ℂ) * ⟪w b, w a⟫_ℂ).re := by
  let e := stdOrthonormalBasis ℂ V
  have hnorm_exp : ∀ a : Fin m, ‖w a‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℂ V),
        ((⟪e k, w a⟫_ℂ).re ^ 2 + (⟪e k, w a⟫_ℂ).im ^ 2) := fun a ↦ by
    have h1 := e.sum_sq_norm_inner_right (w a)
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hinner_re : ∀ a b : Fin m,
      (((G a b : ℝ) : ℂ) * ⟪w b, w a⟫_ℂ).re =
        ∑ k : Fin (Module.finrank ℂ V),
          (G a b * ((⟪e k, w b⟫_ℂ).re * (⟪e k, w a⟫_ℂ).re) +
            G a b * ((⟪e k, w b⟫_ℂ).im * (⟪e k, w a⟫_ℂ).im)) := fun a b ↦ by
    rw [Complex.re_ofReal_mul]
    have hparse : ⟪w b, w a⟫_ℂ =
        ∑ k : Fin (Module.finrank ℂ V), (starRingEnd ℂ (⟪e k, w b⟫_ℂ)) * ⟪e k, w a⟫_ℂ := by
      have h1 := e.sum_inner_mul_inner (w b) (w a)
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_conj_symm]
    rw [hparse, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum, hinner_re, hnorm_exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrhs_swap :
      ∑ a : Fin m, ∑ b : Fin m, ∑ k : Fin (Module.finrank ℂ V),
        (G a b * ((⟪e k, w b⟫_ℂ).re * (⟪e k, w a⟫_ℂ).re) +
          G a b * ((⟪e k, w b⟫_ℂ).im * (⟪e k, w a⟫_ℂ).im)) =
      ∑ k : Fin (Module.finrank ℂ V),
        (∑ a : Fin m, ∑ b : Fin m, (⟪e k, w a⟫_ℂ).re * G a b * (⟪e k, w b⟫_ℂ).re +
          ∑ a : Fin m, ∑ b : Fin m, (⟪e k, w a⟫_ℂ).im * G a b * (⟪e k, w b⟫_ℂ).im) := by
    trans (∑ a : Fin m, ∑ k : Fin (Module.finrank ℂ V), ∑ b : Fin m,
        (G a b * ((⟪e k, w b⟫_ℂ).re * (⟪e k, w a⟫_ℂ).re) +
          G a b * ((⟪e k, w b⟫_ℂ).im * (⟪e k, w a⟫_ℂ).im)))
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrhs_swap]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hre := hG (fun a ↦ (⟪e k, w a⟫_ℂ).re)
  have him := hG (fun a ↦ (⟪e k, w a⟫_ℂ).im)
  have hsum_add : ∑ a : Fin m, c * ((⟪e k, w a⟫_ℂ).re ^ 2 + (⟪e k, w a⟫_ℂ).im ^ 2) =
      c * ∑ a : Fin m, (⟪e k, w a⟫_ℂ).re ^ 2 + c * ∑ a : Fin m, (⟪e k, w a⟫_ℂ).im ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_add]
  linarith

omit [FiniteDimensional ℂ V] in
/-- Integration by parts for complex inner products of Schwartz functions on `ℝ^m`. -/
lemma integral_inner_lineDerivOp_left (a : Fin m) (f g : 𝓢(EucSpace m, V)) :
    ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x, g x⟫_ℂ =
      - ∫ x, ⟪f x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g x⟫_ℂ := by
  let B : V →L[ℝ] V →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦
          LinearMap.mkContinuous
            { toFun := fun w ↦ ⟪v, w⟫_ℂ
              map_add' := fun w₁ w₂ ↦ inner_add_right v w₁ w₂
              map_smul' := fun r w ↦ by
                change ⟪v, (r : ℂ) • w⟫_ℂ = (r : ℂ) * ⟪v, w⟫_ℂ
                rw [inner_smul_right] }
            ‖v‖ fun w ↦ norm_inner_le_norm v w
        map_add' := fun v₁ v₂ ↦ by ext w; exact inner_add_left v₁ v₂ w
        map_smul' := fun r v ↦ by
          ext w
          change ⟪(r : ℂ) • v, w⟫_ℂ = (r : ℂ) * ⟪v, w⟫_ℂ
          rw [inner_smul_left]; simp }
      1 fun v ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ norm_inner_le_norm v w
  have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure (EucSpace m))) f g B (EuclideanSpace.single a (1 : ℝ))
  have h1 : ∫ x, B (f x) (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g x) =
      ∫ x, ⟪f x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g x⟫_ℂ := rfl
  have h2 : ∫ x, B (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x) (g x) =
      ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x, g x⟫_ℂ := rfl
  rw [h1, h2] at hibp
  simpa using congrArg Neg.neg hibp.symm

/-- **Local Gårding Inequality**: around every point `x₀ ∈ U`, there exist `r > 0`, `c > 0`, and
`C₀ ≥ 0` with `Metric.ball x₀ r ⊆ U` such that every `u ∈ C_c^∞(Metric.ball x₀ r, V)` satisfies
`c * ‖u‖²_{H^1_1} ≤ Re ∫ ⟪L u, u⟫ + C₀ * ‖u‖²_{H^0_1}`. -/
theorem local_garding_inequality {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {x₀ : EucSpace m} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ c > 0, ∃ C₀ ≥ 0, Metric.ball x₀ r ⊆ U ∧
      ∀ (u : EucSpace m → V) (hu_cd : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
        tsupport u ⊆ Metric.ball x₀ r →
        c * ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 ≤
          (∫ x, ⟪L.apply u x, u x⟫_ℂ).re +
            C₀ * ‖ccInfToSobolevH 0 1 u hu_cd hu_supp‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hG₀⟩ := L.Ginv_pos x₀ hx₀
  -- Choose `r > 0` with `closedBall x₀ (2 * r) ⊆ U` and small oscillation of `L.Ginv`:
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcont_ab : ∀ a b : Fin m, ContinuousAt (fun x ↦ L.Ginv x a b) x₀ := fun a b ↦
    (L.Ginv_smooth a b).continuousOn.continuousAt (hU.mem_nhds hx₀)
  set tol : ℝ := c₀ / (2 * ((m : ℝ) ^ 2 + 1))
  have htol_pos : 0 < tol := by positivity
  have hrad_ab : ∀ a b : Fin m, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ,
      |L.Ginv x a b - L.Ginv x₀ a b| ≤ tol := fun a b ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_ab a b) tol htol_pos
    exact ⟨δ, hδ_pos, fun x hx ↦ (hδ (Metric.mem_ball.mp hx)).le⟩
  choose δab hδab_pos hδab using hrad_ab
  have hr_ex : ∃ r > 0, Metric.closedBall x₀ (2 * r) ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ a b : Fin m, |L.Ginv x a b - L.Ginv x₀ a b| ≤ tol := by
    by_cases hm0 : m = 0
    · refine ⟨r₁ / 3, by positivity, ?_, fun x _ a ↦ Fin.elim0 (hm0 ▸ a)⟩
      intro x hx
      apply hr₁_sub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hx
      linarith
    · have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
        have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
        exact Finset.univ_nonempty
      set δmin := Finset.univ.inf' hne fun p : Fin m × Fin m ↦ δab p.1 p.2
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_inf'_iff]
        intro p _; exact hδab_pos p.1 p.2
      refine ⟨min (r₁ / 3) δmin, lt_min (by positivity) hδmin_pos, ?_, fun x hx a b ↦ ?_⟩
      · intro x hx
        apply hr₁_sub
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hx
        have hle : min (r₁ / 3) δmin ≤ r₁ / 3 := min_le_left _ _
        linarith
      · apply hδab a b x
        rw [Metric.mem_ball] at hx ⊢
        have hle1 : min (r₁ / 3) δmin ≤ δmin := min_le_right _ _
        have hle2 : δmin ≤ δab a b := Finset.inf'_le (f := fun p : Fin m × Fin m ↦ δab p.1 p.2)
          (Finset.mem_univ (a, b))
        linarith
  obtain ⟨r, hr_pos, hcb_sub, hosc⟩ := hr_ex
  -- Build smooth bump `χ` equal to `1` on `closedBall x₀ r` and supported inside `U`:
  let χb : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr_pos, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (χb : EucSpace m → ℝ) := χb.contDiff
  have hχ_supp : HasCompactSupport (χb : EucSpace m → ℝ) := χb.hasCompactSupport
  have hχ_sub : tsupport (χb : EucSpace m → ℝ) ⊆ U := by
    intro x hx
    apply hcb_sub
    have h1 : x ∈ Metric.closedBall x₀ (3 * r / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1 ⊢
    linarith
  have hχ_one : ∀ x ∈ Metric.closedBall x₀ r, χb x = 1 := fun x hx ↦
    χb.one_of_mem_closedBall hx
  -- Cut off `Ginv`, `B`, `C` globally using `χb`:
  let Gcut : Fin m → Fin m → EucSpace m → ℝ := fun a b x ↦ χb x * L.Ginv x a b
  have hGcut_cd : ∀ a b, ContDiff ℝ ∞ (Gcut a b) := fun a b ↦
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.Ginv_smooth a b)
  have hGcut_supp : ∀ a b, HasCompactSupport (Gcut a b) := fun a b ↦
    hasCompactSupport_smul_right hχ_supp _
  let Bcut : Fin m → EucSpace m → (V →L[ℂ] V) := fun a x ↦ χb x • L.B a x
  have hBcut_cd : ∀ a, ContDiff ℝ ∞ (Bcut a) := fun a ↦
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a)
  have hBcut_supp : ∀ a, HasCompactSupport (Bcut a) := fun a ↦
    hasCompactSupport_smul_right hχ_supp _
  let Ccut : EucSpace m → (V →L[ℂ] V) := fun x ↦ χb x • L.C x
  have hCcut_cd : ContDiff ℝ ∞ Ccut :=
    contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth
  have hCcut_supp : HasCompactSupport Ccut :=
    hasCompactSupport_smul_right hχ_supp _
  -- Uniform finite bounds on `∂_a Gcut`, `Bcut`, `Ccut`:
  set MC : ℝ := supNormOp Ccut
  have hMC_nn : 0 ≤ MC := supNormOp_nonneg _
  let dGSup : Fin m → Fin m → ℝ := fun a b ↦ ⨆ y : EucSpace m, ‖eucPartial a (Gcut a b) y‖
  have hdGSup_ge : ∀ a b x, |eucPartial a (Gcut a b) x| ≤ dGSup a b := fun a b x ↦ by
    simpa [dGSup, Real.norm_eq_abs] using
      le_ciSup (bddAbove_norm_range_of_hasCompactSupport
        (eucPartial_contDiff a (hGcut_cd a b)).continuous
        (eucPartial_hasCompactSupport a (hGcut_supp a b))) x
  have hdGSup_nn : ∀ a b, 0 ≤ dGSup a b := fun a b ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  set M₁ : ℝ := ∑ a : Fin m, (supNormOp (Bcut a) + ∑ b : Fin m, dGSup b a)
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun a _ ↦
    add_nonneg (supNormOp_nonneg _) (Finset.sum_nonneg fun b _ ↦ hdGSup_nn b a)
  -- Coercivity constant `c = c₀ / 4` and lower-order constant `C₀`:
  set c : ℝ := c₀ / 4
  have hc_pos : 0 < c := by positivity
  set t : ℝ := c₀ / (4 * (M₁ + 1))
  have ht_pos : 0 < t := by positivity
  set C₀ : ℝ := MC + M₁ * t⁻¹ + c
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨r, hr_pos, c, hc_pos, C₀, hC₀_nn,
    (Metric.ball_subset_closedBall.trans fun x hx ↦ hcb_sub (by
      rw [Metric.mem_closedBall] at hx ⊢; linarith)), ?_⟩
  intro u hu_cd hu_supp hu_sub
  let uS : 𝓢(EucSpace m, V) := hu_supp.toSchwartzMap hu_cd
  have huS_apply : ∀ x, uS x = u x := fun x ↦ HasCompactSupport.toSchwartzMap_toFun hu_supp hu_cd x
  have hdu_cd : ∀ a : Fin m, ContDiff ℝ ∞ (eucPartial a u) := fun a ↦ eucPartial_contDiff a hu_cd
  have hdu_supp : ∀ a : Fin m, HasCompactSupport (eucPartial a u) := fun a ↦
    eucPartial_hasCompactSupport a hu_supp
  -- Pointwise coercivity of `Ginv x` on `ball x₀ r` with constant `c₀ / 2`:
  have hG_coerc : ∀ x ∈ Metric.ball x₀ r, ∀ v : Fin m → ℝ,
      (c₀ / 2) * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * L.Ginv x a b * v b := fun x hx v ↦ by
    have hdiff : |∑ a : Fin m, ∑ b : Fin m, v a * (L.Ginv x a b - L.Ginv x₀ a b) * v b| ≤
        (c₀ / 2) * ∑ i, (v i) ^ 2 := by
      have h1 : |∑ a : Fin m, ∑ b : Fin m, v a * (L.Ginv x a b - L.Ginv x₀ a b) * v b| ≤
          ∑ a : Fin m, ∑ b : Fin m, |v a| * tol * |v b| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hosc x hx a b) (abs_nonneg _)) (abs_nonneg _)
      have h2 : ∑ a : Fin m, ∑ b : Fin m, |v a| * tol * |v b| =
          tol * (∑ a : Fin m, |v a|) ^ 2 := by
        have : ∀ a : Fin m, ∑ b : Fin m, |v a| * tol * |v b| =
            tol * (|v a| * ∑ b : Fin m, |v b|) := fun a ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have h3 : (∑ a : Fin m, |v a|) ^ 2 ≤ (m : ℝ) * ∑ a : Fin m, (v a) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ ↦ (1 : ℝ)) (fun a ↦ |v a|)
        simpa [sq_abs] using hcs
      have htol_m : tol * (m : ℝ) ≤ c₀ / 2 := by
        dsimp only [tol]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith
      calc |∑ a : Fin m, ∑ b : Fin m, v a * (L.Ginv x a b - L.Ginv x₀ a b) * v b|
          ≤ tol * (∑ a : Fin m, |v a|) ^ 2 := h2 ▸ h1
        _ ≤ tol * ((m : ℝ) * ∑ a : Fin m, (v a) ^ 2) := mul_le_mul_of_nonneg_left h3 htol_pos.le
        _ = (tol * (m : ℝ)) * ∑ a : Fin m, (v a) ^ 2 := by ring
        _ ≤ (c₀ / 2) * ∑ a : Fin m, (v a) ^ 2 :=
            mul_le_mul_of_nonneg_right htol_m (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsplit : ∑ a : Fin m, ∑ b : Fin m, v a * L.Ginv x a b * v b =
        ∑ a : Fin m, ∑ b : Fin m, v a * L.Ginv x₀ a b * v b +
        ∑ a : Fin m, ∑ b : Fin m, v a * (L.Ginv x a b - L.Ginv x₀ a b) * v b := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h0 := hG₀ v
    have hneg := neg_le_of_abs_le hdiff
    linarith
  -- Express `L.apply u x` in terms of global `C_c^∞` coefficients `Gcut`, `Bcut`, `Ccut`:
  have happly_eq : ∀ x : EucSpace m,
      L.apply u x =
        - ∑ a : Fin m, ∑ b : Fin m, ((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x +
        ∑ a : Fin m, Bcut a x (eucPartial a u x) + Ccut x (u x) := fun x ↦ by
    by_cases hx : x ∈ tsupport u
    · have hball : x ∈ Metric.ball x₀ r := hu_sub hx
      have h1 : χb x = 1 := hχ_one x (Metric.ball_subset_closedBall hball)
      simp [ScalarEllipticData.apply, Gcut, Bcut, Ccut, h1]
    · have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hu0 : u x = 0 := hev.eq_of_nhds
      have hdu0 : ∀ b : Fin m, eucPartial b u x = 0 := fun b ↦ by
        simp [eucPartial, hev.fderiv_eq]
      have hd2u0 : ∀ a b : Fin m, eucSecondPartial a b u x = 0 := fun a b ↦ by
        have hev_b : eucPartial b u =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev.eventuallyEq_nhds] with y hy
          simp [eucPartial, hy.fderiv_eq]
        simp [eucSecondPartial, eucPartial, hev_b.fderiv_eq]
      simp [ScalarEllipticData.apply, hu0, hdu0, hd2u0]
  -- Integration by parts on each `(a, b)` principal term:
  have hibp_ab : ∀ a b : Fin m,
      (∫ x, ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) =
        (∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) +
        (∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ) := by
    intro a b
    let fS : 𝓢(EucSpace m, V) := LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) uS
    let gS : 𝓢(EucSpace m, V) :=
      mulSchwartz (scalarMulOp V (fun x ↦ ((Gcut a b x : ℝ) : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp (hGcut_cd a b)))
        (scalarMulOp_hasCompactSupport
          ((hGcut_supp a b).mono fun x hx h0 ↦ hx (by simp [h0]))) uS
    have hfS_apply : ∀ x, fS x = eucPartial b u x := fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have heq : (uS : EucSpace m → V) = u := funext huS_apply
      rw [heq]; rfl
    have hdfS_apply : ∀ x,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x =
          eucSecondPartial a b u x := fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have heq : (fS : EucSpace m → V) = eucPartial b u := funext hfS_apply
      rw [heq]; rfl
    have hgS_apply : ∀ x, gS x = ((Gcut a b x : ℝ) : ℂ) • u x := fun x ↦ by
      simp [gS, mulSchwartz_apply, scalarMulOp, huS_apply]
    have hdgS_apply : ∀ x,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gS x =
          ((Gcut a b x : ℝ) : ℂ) • eucPartial a u x +
          ((eucPartial a (Gcut a b) x : ℝ) : ℂ) • u x := fun x ↦ by
      dsimp only [gS]
      rw [lineDerivOp_mulSchwartz, add_apply, mulSchwartz_apply, mulSchwartz_apply]
      have h1 :
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) uS x = eucPartial a u x := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have heq : (uS : EucSpace m → V) = u := funext huS_apply
        rw [heq]; rfl
      have h2 : eucPartial a (scalarMulOp V (fun y ↦ ((Gcut a b y : ℝ) : ℂ))) x (uS x) =
          ((eucPartial a (Gcut a b) x : ℝ) : ℂ) • u x := by
        have hdiff : HasFDerivAt (fun y ↦ ((Gcut a b y : ℝ) : ℂ))
            (Complex.ofRealCLM.comp (fderiv ℝ (Gcut a b) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x
            ((hGcut_cd a b).differentiable (by simp) x).hasFDerivAt
        have hdiff_op : HasFDerivAt (scalarMulOp V (fun y ↦ ((Gcut a b y : ℝ) : ℂ)))
            ((Complex.ofRealCLM.comp (fderiv ℝ (Gcut a b) x)).smulRight
              (ContinuousLinearMap.id ℂ V)) x :=
          hdiff.smul_const (ContinuousLinearMap.id ℂ V)
        rw [eucPartial, hdiff_op.fderiv]
        simp [huS_apply, eucPartial]
      simp only [scalarMulOp, smul_apply, ContinuousLinearMap.id_apply, h1, h2]
    have hibp := integral_inner_lineDerivOp_left a fS gS
    have hlhs : ∫ x, ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ =
        - ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) fS x, gS x⟫_ℂ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hdfS_apply, hgS_apply, neg_smul, inner_neg_left, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    rw [hlhs, hibp, neg_neg]
    have hint1 : Integrable (fun x ↦ ((Gcut a b x : ℝ) : ℂ) *
        ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) volume := by
      have hcont : Continuous (fun x ↦ ((Gcut a b x : ℝ) : ℂ) *
          ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) :=
        (Complex.continuous_ofReal.comp (hGcut_cd a b).continuous).mul
          ((hdu_cd b).continuous.inner (hdu_cd a).continuous)
      exact hcont.integrable_of_hasCompactSupport
        ((hGcut_supp a b).mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint2 : Integrable (fun x ↦ ((eucPartial a (Gcut a b) x : ℝ) : ℂ) *
        ⟪eucPartial b u x, u x⟫_ℂ) volume := by
      have hcont : Continuous (fun x ↦ ((eucPartial a (Gcut a b) x : ℝ) : ℂ) *
          ⟪eucPartial b u x, u x⟫_ℂ) :=
        (Complex.continuous_ofReal.comp (eucPartial_contDiff a (hGcut_cd a b)).continuous).mul
          ((hdu_cd b).continuous.inner hu_cd.continuous)
      exact hcont.integrable_of_hasCompactSupport
        ((eucPartial_hasCompactSupport a (hGcut_supp a b)).mono fun x hx h0 ↦ hx (by simp [h0]))
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hfS_apply, hdgS_apply, inner_add_right, inner_smul_right, inner_smul_right]
  -- Expand `∫ ⟪L.apply u x, u x⟫_ℂ`:
  have hint_p : ∀ a b : Fin m, Integrable
      (fun x ↦ ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) volume := fun a b ↦ by
    have hcont : Continuous
        (fun x ↦ ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) :=
      (((Complex.continuous_ofReal.comp (hGcut_cd a b).continuous).neg).smul
        (eucPartial_contDiff a (hdu_cd b)).continuous).inner hu_cd.continuous
    exact hcont.integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_B : ∀ a : Fin m, Integrable (fun x ↦ ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ) volume :=
    fun a ↦ by
      have hcont : Continuous (fun x ↦ ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ) :=
        (contDiff_clm_apply_complex (hBcut_cd a) (hdu_cd a)).continuous.inner hu_cd.continuous
      exact hcont.integrable_of_hasCompactSupport
        (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_C : Integrable (fun x ↦ ⟪Ccut x (u x), u x⟫_ℂ) volume := by
    have hcont : Continuous (fun x ↦ ⟪Ccut x (u x), u x⟫_ℂ) :=
      (contDiff_clm_apply_complex hCcut_cd hu_cd).continuous.inner hu_cd.continuous
    exact hcont.integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hL_split :
      (∫ x, ⟪L.apply u x, u x⟫_ℂ) =
        (∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) +
        (∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ) +
        (∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ) +
        (∫ x, ⟪Ccut x (u x), u x⟫_ℂ) := by
    have h1 : (fun x ↦ ⟪L.apply u x, u x⟫_ℂ) =
        fun x ↦ ((∑ a : Fin m, ∑ b : Fin m,
            ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) +
          (∑ a : Fin m, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ)) +
          ⟪Ccut x (u x), u x⟫_ℂ := by
      ext x
      rw [happly_eq, inner_add_left, inner_add_left, inner_neg_left,
        sum_inner, sum_inner, ← Finset.sum_neg_distrib]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [neg_smul, inner_neg_left]
    have hint_P_sum : Integrable (fun x ↦ ∑ a : Fin m, ∑ b : Fin m,
        ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) volume :=
      integrable_finset_sum_aux Finset.univ fun a _ ↦
        integrable_finset_sum_aux Finset.univ fun b _ ↦ hint_p a b
    have hint_B_sum : Integrable (fun x ↦ ∑ a : Fin m,
        ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ) volume :=
      integrable_finset_sum_aux Finset.univ fun a _ ↦ hint_B a
    have hint_PB : Integrable (fun x ↦
        (∑ a : Fin m, ∑ b : Fin m, ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) +
        (∑ a : Fin m, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ)) volume :=
      hint_P_sum.add hint_B_sum
    rw [h1, integral_add hint_PB hint_C, integral_add hint_P_sum hint_B_sum,
      integral_finset_sum_aux Finset.univ fun a _ ↦
        integrable_finset_sum_aux Finset.univ fun b _ ↦ hint_p a b,
      integral_finset_sum_aux Finset.univ fun a _ ↦ hint_B a]
    have hsum_p :
        (∑ a : Fin m, ∫ x, ∑ b : Fin m,
          ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) =
        (∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) +
        (∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ) := by
      have hinner : ∀ a : Fin m,
          (∫ x, ∑ b : Fin m, ⟪-((Gcut a b x : ℝ) : ℂ) • eucSecondPartial a b u x, u x⟫_ℂ) =
            (∑ b : Fin m, ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) +
            (∑ b : Fin m,
              ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ) := fun a ↦ by
        rw [integral_finset_sum_aux Finset.univ fun b _ ↦ hint_p a b]
        simp_rw [hibp_ab a, Finset.sum_add_distrib]
      simp_rw [hinner, Finset.sum_add_distrib]
    rw [hsum_p]
  -- Helper: `L²` norm squared of `u` and `eucPartial a u`:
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
  have hnorm_du : ∀ a : Fin m,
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
      (∫ x, ‖u x‖ ^ 2) + ∑ a : Fin m, ∫ x, ‖eucPartial a u x‖ ^ 2 := by
    have hsucc := sobolevH_norm_sq_succ (V := V) 0 1 (ccInfToSobolevH 1 1 u hu_cd hu_supp)
    change ‖ccInfToSobolevH 1 1 u hu_cd hu_supp‖ ^ 2 =
        max 1 1 * ‖sobolevEmbed 1 0 (by omega) (ccInfToSobolevH 1 1 u hu_cd hu_supp)‖ ^ 2 +
        ∑ a : Fin m, ‖sobolevDeriv a 1 1 (ccInfToSobolevH 1 1 u hu_cd hu_supp)‖ ^ 2 at hsucc
    rw [max_self, one_mul, sobolevEmbed_ccInfToSobolevH] at hsucc
    rw [hsucc, hnorm_u0]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ hnorm_du a
  -- Bound the principal term from below by `(c₀ / 2) * ∑_a ∫ ‖∂_a u‖²`:
  have hint_du_sq : ∀ a : Fin m, Integrable (fun x ↦ ‖eucPartial a u x‖ ^ 2) volume := fun a ↦
    ((hdu_cd a).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hdu_supp a).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_u_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
    (hu_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_G : ∀ a b : Fin m, Integrable
      (fun x ↦ ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ) volume := fun a b ↦
    ((Complex.continuous_ofReal.comp (hGcut_cd a b).continuous).mul
      ((hdu_cd b).continuous.inner (hdu_cd a).continuous)).integrable_of_hasCompactSupport
        ((hGcut_supp a b).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hprinc_ge :
      (c₀ / 2) * ∑ a : Fin m, ∫ x, ‖eucPartial a u x‖ ^ 2 ≤
        (∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ).re := by
    have hsum_eq :
        ∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ =
        ∫ x, ∑ a : Fin m, ∑ b : Fin m,
          ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ := by
      rw [integral_finset_sum_aux Finset.univ fun a _ ↦
        integrable_finset_sum_aux Finset.univ fun b _ ↦ hint_G a b]
      exact Finset.sum_congr rfl fun a _ ↦
        (integral_finset_sum_aux Finset.univ fun b _ ↦ hint_G a b).symm
    rw [hsum_eq, show (∫ x, ∑ a : Fin m, ∑ b : Fin m,
        ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ).re =
        Complex.reCLM _ from rfl,
      ← Complex.reCLM.integral_comp_comm
        (integrable_finset_sum_aux Finset.univ fun a _ ↦
          integrable_finset_sum_aux Finset.univ fun b _ ↦ hint_G a b),
      ← integral_finset_sum_aux Finset.univ fun a _ ↦ hint_du_sq a, ← integral_const_mul]
    refine integral_mono_ae
      ((integrable_finset_sum_aux Finset.univ fun a _ ↦ hint_du_sq a).const_mul _)
      (Complex.reCLM.integrable_comp
        (integrable_finset_sum_aux Finset.univ fun a _ ↦
          integrable_finset_sum_aux Finset.univ fun b _ ↦ hint_G a b))
      (ae_of_all _ fun x ↦ ?_)
    change (c₀ / 2) * ∑ a : Fin m, ‖eucPartial a u x‖ ^ 2 ≤
      (∑ a : Fin m, ∑ b : Fin m,
        ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ).re
    by_cases hx : x ∈ tsupport u
    · have hball : x ∈ Metric.ball x₀ r := hu_sub hx
      have h1 : χb x = 1 := hχ_one x (Metric.ball_subset_closedBall hball)
      simp only [Gcut, h1, one_mul]
      exact real_symm_pos_inner_re_ge (hG_coerc x hball) (fun a ↦ eucPartial a u x)
    · have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hdu0 : ∀ a : Fin m, eucPartial a u x = 0 := fun a ↦ by
        simp [eucPartial, hev.fderiv_eq]
      simp [hdu0]
  -- Bound the lower-order terms from above using `mul_le_young`:
  have hlow_dG : ∀ a b : Fin m,
      |((∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re)| ≤
        dGSup a b * (t * (∫ x, ‖eucPartial b u x‖ ^ 2) + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) := fun a b ↦ by
    have hre_le : |(∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re| ≤
        ‖∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ‖ :=
      Complex.abs_re_le_norm _
    refine hre_le.trans ((norm_integral_le_integral_norm _).trans ?_)
    have hint_lhs : Integrable (fun x ↦
        ‖((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ‖) volume :=
      (((Complex.continuous_ofReal.comp (eucPartial_contDiff a (hGcut_cd a b)).continuous).mul
        ((hdu_cd b).continuous.inner hu_cd.continuous)).integrable_of_hasCompactSupport
          (hu_supp.mono fun x hx h0 ↦ hx (by simp [h0]))).norm
    have hle := integral_mono_ae hint_lhs
      ((((hint_du_sq b).const_mul t).add (hint_u_sq.const_mul t⁻¹)).const_mul (dGSup a b))
      (ae_of_all _ fun x ↦ ?_)
    · simp only [Pi.add_apply] at hle
      rw [integral_const_mul, integral_add ((hint_du_sq b).const_mul t) (hint_u_sq.const_mul t⁻¹),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    · dsimp only [Pi.add_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |eucPartial a (Gcut a b) x| * ‖⟪eucPartial b u x, u x⟫_ℂ‖
          ≤ dGSup a b * (‖eucPartial b u x‖ * ‖u x‖) :=
            mul_le_mul (hdGSup_ge a b x) (norm_inner_le_norm _ _) (norm_nonneg _) (hdGSup_nn a b)
        _ ≤ dGSup a b * (t * ‖eucPartial b u x‖ ^ 2 + t⁻¹ * ‖u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_young ht_pos) (hdGSup_nn a b)
  have hlow_B : ∀ a : Fin m,
      |(∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re| ≤
        supNormOp (Bcut a) * (t * (∫ x, ‖eucPartial a u x‖ ^ 2) + t⁻¹ * (∫ x, ‖u x‖ ^ 2)) :=
    fun a ↦ by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hle := integral_mono_ae (hint_B a).norm
      ((((hint_du_sq a).const_mul t).add (hint_u_sq.const_mul t⁻¹)).const_mul (supNormOp (Bcut a)))
      (ae_of_all _ fun x ↦ ?_)
    · simp only [Pi.add_apply] at hle
      rw [integral_const_mul, integral_add ((hint_du_sq a).const_mul t) (hint_u_sq.const_mul t⁻¹),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    · dsimp only [Pi.add_apply]
      calc ‖⟪Bcut a x (eucPartial a u x), u x⟫_ℂ‖
          ≤ ‖Bcut a x (eucPartial a u x)‖ * ‖u x‖ := norm_inner_le_norm _ _
        _ ≤ (supNormOp (Bcut a) * ‖eucPartial a u x‖) * ‖u x‖ :=
            mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right
                  (norm_le_supNormOp (hBcut_cd a).continuous (hBcut_supp a) x) (norm_nonneg _)))
              (norm_nonneg _)
        _ = supNormOp (Bcut a) * (‖eucPartial a u x‖ * ‖u x‖) := by ring
        _ ≤ supNormOp (Bcut a) * (t * ‖eucPartial a u x‖ ^ 2 + t⁻¹ * ‖u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_young ht_pos) (supNormOp_nonneg _)
  have hlow_C : |(∫ x, ⟪Ccut x (u x), u x⟫_ℂ).re| ≤ MC * ∫ x, ‖u x‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hle := integral_mono_ae hint_C.norm (hint_u_sq.const_mul MC) (ae_of_all _ fun x ↦ ?_)
    · rwa [integral_const_mul] at hle
    · dsimp only
      calc ‖⟪Ccut x (u x), u x⟫_ℂ‖
          ≤ ‖Ccut x (u x)‖ * ‖u x‖ := norm_inner_le_norm _ _
        _ ≤ (MC * ‖u x‖) * ‖u x‖ :=
            mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right
                  (norm_le_supNormOp hCcut_cd.continuous hCcut_supp x) (norm_nonneg _)))
              (norm_nonneg _)
        _ = MC * ‖u x‖ ^ 2 := by ring
  -- Combine all bounds:
  set Sgrad : ℝ := ∑ a : Fin m, ∫ x, ‖eucPartial a u x‖ ^ 2
  have hSgrad_nn : 0 ≤ Sgrad := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set Su : ℝ := ∫ x, ‖u x‖ ^ 2
  have hSu_nn : 0 ≤ Su := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_low :
      |(∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re| +
      |(∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re| ≤
        M₁ * t * Sgrad + M₁ * t⁻¹ * Su := by
    have h1 : |(∑ a : Fin m, ∑ b : Fin m,
          ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re| ≤
        ∑ a : Fin m, ∑ b : Fin m, dGSup a b * (t * (∫ x, ‖eucPartial b u x‖ ^ 2) + t⁻¹ * Su) := by
      rw [Complex.re_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [Complex.re_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ hlow_dG a b)
    have h2 : |(∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re| ≤
        ∑ a : Fin m, supNormOp (Bcut a) * (t * (∫ x, ‖eucPartial a u x‖ ^ 2) + t⁻¹ * Su) := by
      rw [Complex.re_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ hlow_B a)
    have h1_le :
        ∑ a : Fin m, ∑ b : Fin m, dGSup a b * (t * (∫ x, ‖eucPartial b u x‖ ^ 2) + t⁻¹ * Su) ≤
        (∑ a : Fin m, ∑ b : Fin m, dGSup b a) * (t * Sgrad + t⁻¹ * Su) := by
      rw [Finset.sum_comm]
      have hterm : ∀ b : Fin m,
          ∑ a : Fin m, dGSup a b * (t * (∫ x, ‖eucPartial b u x‖ ^ 2) + t⁻¹ * Su) ≤
            (∑ a : Fin m, dGSup a b) * (t * Sgrad + t⁻¹ * Su) := fun b ↦ by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
          (Finset.sum_nonneg fun a _ ↦ hdGSup_nn a b)
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        exact Finset.single_le_sum (f := fun i : Fin m ↦ ∫ x, ‖eucPartial i u x‖ ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ b)
      exact (Finset.sum_le_sum fun b _ ↦ hterm b).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
    have h2_le :
        ∑ a : Fin m, supNormOp (Bcut a) * (t * (∫ x, ‖eucPartial a u x‖ ^ 2) + t⁻¹ * Su) ≤
        (∑ a : Fin m, supNormOp (Bcut a)) * (t * Sgrad + t⁻¹ * Su) := by
      have hterm : ∀ a : Fin m,
          supNormOp (Bcut a) * (t * (∫ x, ‖eucPartial a u x‖ ^ 2) + t⁻¹ * Su) ≤
            supNormOp (Bcut a) * (t * Sgrad + t⁻¹ * Su) := fun a ↦ by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (supNormOp_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        exact Finset.single_le_sum (f := fun i : Fin m ↦ ∫ x, ‖eucPartial i u x‖ ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ a)
      exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
    have hM1_eq : ∑ a : Fin m, supNormOp (Bcut a) + ∑ a : Fin m, ∑ b : Fin m, dGSup b a = M₁ := by
      dsimp only [M₁]; rw [Finset.sum_add_distrib]
    have hcomb :
        (∑ a : Fin m, ∑ b : Fin m, dGSup b a) * (t * Sgrad + t⁻¹ * Su) +
        (∑ a : Fin m, supNormOp (Bcut a)) * (t * Sgrad + t⁻¹ * Su) =
          M₁ * t * Sgrad + M₁ * t⁻¹ * Su := by
      rw [← hM1_eq]; ring
    linarith [h1, h2, h1_le, h2_le, hcomb]
  have hM1t : M₁ * t ≤ c₀ / 4 := by
    dsimp only [t]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hM₁_nn, hc₀]
  have hre_split : (∫ x, ⟪L.apply u x, u x⟫_ℂ).re =
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ((Gcut a b x : ℝ) : ℂ) * ⟪eucPartial b u x, eucPartial a u x⟫_ℂ).re +
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re +
      (∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re +
      (∫ x, ⟪Ccut x (u x), u x⟫_ℂ).re := by
    rw [hL_split, Complex.add_re, Complex.add_re, Complex.add_re]
  rw [hH1_sq, hnorm_u0, hre_split]
  have hneg2 : -((∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re +
      (∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re) ≤
      M₁ * t * Sgrad + M₁ * t⁻¹ * Su := by
    have h1 := neg_abs_le (∑ a : Fin m, ∑ b : Fin m,
      ∫ x, ((eucPartial a (Gcut a b) x : ℝ) : ℂ) * ⟪eucPartial b u x, u x⟫_ℂ).re
    have h2 := neg_abs_le (∑ a : Fin m, ∫ x, ⟪Bcut a x (eucPartial a u x), u x⟫_ℂ).re
    linarith
  have hnegC := neg_abs_le (∫ x, ⟪Ccut x (u x), u x⟫_ℂ).re
  have hgrad_err : M₁ * t * Sgrad ≤ (c₀ / 4) * Sgrad :=
    mul_le_mul_of_nonneg_right hM1t hSgrad_nn
  change c * (Su + Sgrad) ≤ _
  dsimp only [c, C₀]
  linarith [hprinc_ge, hlow_C, hneg2, hnegC, hgrad_err]

-- === SECTION 5.2: Globalized Perturbation Operator and λ-Neumann Invertibility ===

/-- Globalized perturbation operator `L_glob(s, lam) : H^{s+2}_λ →L H^s_λ`, frozen at `x₀ ∈ U`
using a smooth compactly supported cutoff `χ` supported inside `U`. On functions supported in
`{χ = 1}`, it equals `max lam 1 • u + L.apply u`. -/
def globalizedEllipticOp {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (s : ℤ) (lam : ℝ) :
    SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam :=
  constEllipticOp (L.Ginv x₀) s lam
    - ∑ a : Fin m, ∑ b : Fin m,
        (sobolevMul
          (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
              ((L.Ginv_smooth a b).sub contDiffOn_const))))
          (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
          s lam).comp
          ((sobolevEmbed (s + 1 - 1) s (by omega) (lam := lam)).comp
            ((sobolevDeriv a (s + 1) lam).comp
              ((sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)).comp
                (sobolevDeriv b (s + 2) lam))))
    + ∑ a : Fin m,
        (sobolevMul (fun x ↦ χ x • L.B a x)
          (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
          (hasCompactSupport_smul_right hχ_supp _) s lam).comp
          ((sobolevEmbed (s + 2 - 1) s (by omega) (lam := lam)).comp (sobolevDeriv a (s + 2) lam))
    + (sobolevMul (fun x ↦ χ x • L.C x)
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
        (hasCompactSupport_smul_right hχ_supp _) s lam).comp
        (sobolevEmbed (s + 2) s (by omega) (lam := lam))

/-- Action of `globalizedEllipticOp` on Schwartz functions equals spatial differential action
`max lam 1 • f + L_glob_spatial f`. -/
lemma globalizedEllipticOp_schwartzFourier {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (s : ℤ) (lam : ℝ) (f : 𝓢(EucSpace m, V)) :
    globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam
        (schwartzFourierToSobolevH (s + 2) lam f) =
      ((max lam 1 : ℝ) : ℂ) • schwartzFourierToSobolevH s lam f
      - ∑ a : Fin m, ∑ b : Fin m,
          ((L.Ginv x₀ a b : ℝ) : ℂ) •
            schwartzFourierToSobolevH s lam
              (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
                (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f))
      - ∑ a : Fin m, ∑ b : Fin m,
          schwartzFourierToSobolevH s lam
            (mulSchwartz
              (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
              (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
                (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
                  ((L.Ginv_smooth a b).sub contDiffOn_const))))
              (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
              (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
                (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f)))
      + ∑ a : Fin m,
          schwartzFourierToSobolevH s lam
            (mulSchwartz (fun x ↦ χ x • L.B a x)
              (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
              (hasCompactSupport_smul_right hχ_supp _)
              (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f))
      + schwartzFourierToSobolevH s lam
          (mulSchwartz (fun x ↦ χ x • L.C x)
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
            (hasCompactSupport_smul_right hχ_supp _) f) := by
  simp only [globalizedEllipticOp, constEllipticOp, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    sobolevEmbed_schwartzFourierToSobolevH, sobolevDeriv_schwartzFourierToSobolevH,
    sobolevMul_schwartzFourier]

lemma globalizedEllipticOp_comp_embed {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    {s t : ℤ} (hst : t ≤ s) (lam : ℝ) :
    (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam).comp
      (sobolevEmbed (s + 2) (t + 2) (by omega) (lam := lam)) =
    (sobolevEmbed s t hst (lam := lam)).comp
      (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange (s + 2) lam) u
    (isClosed_eq ((globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam).comp
        (sobolevEmbed (s + 2) (t + 2) (by omega))).continuous
      ((sobolevEmbed s t hst).comp
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam)).continuous) fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sobolevEmbed_schwartzFourierToSobolevH,
    globalizedEllipticOp_schwartzFourier, map_add, map_sub, map_smul, map_sum]

lemma globalizedEllipticOp_changeLam {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (s : ℤ) (lam₁ lam₂ : ℝ) (u : SobolevH m V (s + 2) lam₁) :
    globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam₂
        (sobolevChangeLam (s + 2) lam₁ lam₂ u) =
      sobolevChangeLam s lam₁ lam₂
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam₁ u +
          ((max lam₂ 1 - max lam₁ 1 : ℝ) : ℂ) • sobolevEmbed (s + 2) s (by omega) u) := by
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange (s + 2) lam₁) u
    (isClosed_eq ((globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam₂).continuous.comp
        (sobolevChangeLam (s + 2) lam₁ lam₂).continuous)
      ((sobolevChangeLam s lam₁ lam₂).continuous.comp
        ((globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam₁).continuous.add
          ((sobolevEmbed (s + 2) s (by omega)).continuous.const_smul
            ((max lam₂ 1 - max lam₁ 1 : ℝ) : ℂ))))) fun f ↦ ?_
  simp only [sobolevChangeLam_schwartzFourierToSobolevH, globalizedEllipticOp_schwartzFourier,
    sobolevEmbed_schwartzFourierToSobolevH, map_add, map_sub, map_smul, map_sum]
  rw [Complex.ofReal_sub, sub_smul]
  abel

/-- **`λ`-Neumann Series Elliptic Inversion**: when the oscillation of `χ * (Ginv - Ginv x₀)` is
uniformly small relative to the ellipticity constant `c₀` at `x₀`, `globalizedEllipticOp` is a
continuous linear equivalence `H^{s+2}_λ ≃L H^s_λ` for all sufficiently large `lam`. -/
theorem exists_globalizedEllipticOp_equiv {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {x₀ : EucSpace m}
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * L.Ginv x₀ a b * v b)
    (hsmall : ∀ a b : Fin m, ∀ x : EucSpace m,
      |χ x * (L.Ginv x a b - L.Ginv x₀ a b)| ≤ (4 * ((m : ℝ) ^ 2 + 1) * max 1 c₀⁻¹)⁻¹)
    (s : ℤ) :
    ∃ lam₀ ≥ (1 : ℝ), ∀ lam ≥ lam₀,
      ∃ E : SobolevH m V (s + 2) lam ≃L[ℂ] SobolevH m V s lam,
        (E : SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam) =
          globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  set M₀ : ℝ := max 1 c₀⁻¹
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left 1 c₀⁻¹
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  -- Extract `lam`-independent commutator constants for all `sobolevMul` terms:
  have hC2_ex : ∀ a b : Fin m, ∃ C ≥ 0, ∀ (lam : ℝ) (u : SobolevH m V s lam),
      ‖sobolevMul (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
          (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
            ((L.Ginv_smooth a b).sub contDiffOn_const))))
        (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
        s lam u‖ ≤
      (supNormOp (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ))) +
        C * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ := fun a b ↦
    exists_norm_sobolevMul_le _ _ _ s
  choose C2 hC2_nn hC2 using hC2_ex
  have hC1_ex : ∀ a : Fin m, ∃ C ≥ 0, ∀ (lam : ℝ) (u : SobolevH m V s lam),
      ‖sobolevMul (fun x ↦ χ x • L.B a x)
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
        (hasCompactSupport_smul_right hχ_supp _) s lam u‖ ≤
      (supNormOp (fun x ↦ χ x • L.B a x) + C * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ := fun a ↦
    exists_norm_sobolevMul_le _ _ _ s
  choose C1 hC1_nn hC1 using hC1_ex
  obtain ⟨C0, hC0_nn, hC0⟩ := exists_norm_sobolevMul_le (V := V)
    (fun x ↦ χ x • L.C x)
    (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
    (hasCompactSupport_smul_right hχ_supp _) s
  -- Aggregate all `λ^{-1/2}` lower-order constants into one `K ≥ 0`:
  set K : ℝ := (∑ a : Fin m, ∑ b : Fin m, C2 a b) +
      (∑ a : Fin m, (supNormOp (fun x ↦ χ x • L.B a x) + C1 a)) +
      (supNormOp (fun x ↦ χ x • L.C x) + C0)
  have hK_nn : 0 ≤ K := add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC2_nn _ _)
      (Finset.sum_nonneg fun a _ ↦ add_nonneg (supNormOp_nonneg _) (hC1_nn a)))
    (add_nonneg (supNormOp_nonneg _) hC0_nn)
  set lam₀ : ℝ := max 1 ((4 * M₀ * (K + 1)) ^ 2)
  refine ⟨lam₀, le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hmax_eq : max lam 1 = lam := max_eq_left hlam_ge1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hsqrt_ge : 4 * M₀ * (K + 1) ≤ Real.sqrt lam := by
    have hsq : (4 * M₀ * (K + 1)) ^ 2 ≤ lam := (le_max_right _ _).trans hlam
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * M₀ * (K + 1))] using Real.sqrt_le_sqrt hsq
  have hinv_le1 : (Real.sqrt (max lam 1))⁻¹ ≤ 1 := by
    rw [hmax_eq]
    exact inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1)
  have hinv_lt : K * (Real.sqrt (max lam 1))⁻¹ < (4 * M₀)⁻¹ := by
    rw [hmax_eq, mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
    have h1 : K < K + 1 := lt_add_one K
    have h2 : (4 * M₀)⁻¹ * (4 * M₀ * (K + 1)) = K + 1 := by field_simp [hM₀_pos.ne']
    have h3 : (4 * M₀)⁻¹ * (4 * M₀ * (K + 1)) ≤ (4 * M₀)⁻¹ * Real.sqrt lam :=
      mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    linarith
  -- Perturbation `R := L_glob - P₀`:
  let P₀ : SobolevH m V (s + 2) lam ≃L[ℂ] SobolevH m V s lam :=
    constEllipticEquiv (L.Ginv x₀) hc₀ hG₀ s lam
  let R : SobolevH m V (s + 2) lam →L[ℂ] SobolevH m V s lam :=
    globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam - constEllipticOp (L.Ginv x₀) s lam
  have hR_norm : ‖R‖ < (2 * M₀)⁻¹ := by
    have hR_le : ∀ u : SobolevH m V (s + 2) lam,
        ‖R u‖ ≤ ((4 * M₀)⁻¹ + K * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ := fun u ↦ by
      have hR_eq : R u =
          - ∑ a : Fin m, ∑ b : Fin m,
              sobolevMul
                (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
                (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
                  (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
                    ((L.Ginv_smooth a b).sub contDiffOn_const))))
                (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
                s lam
                (sobolevEmbed (s + 1 - 1) s (by omega)
                  (sobolevDeriv a (s + 1) lam
                    (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (sobolevDeriv b (s + 2) lam u))))
          + ∑ a : Fin m,
              sobolevMul (fun x ↦ χ x • L.B a x)
                (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
                (hasCompactSupport_smul_right hχ_supp _) s lam
                (sobolevEmbed (s + 2 - 1) s (by omega) (sobolevDeriv a (s + 2) lam u))
          + sobolevMul (fun x ↦ χ x • L.C x)
              (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
              (hasCompactSupport_smul_right hχ_supp _) s lam
              (sobolevEmbed (s + 2) s (by omega) u) := by
        simp only [R, globalizedEllipticOp, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
          FunLike.coe_sum, Finset.sum_apply]
        abel
      rw [hR_eq]
      -- Bound each of the 3 pieces:
      have h2_piece : ∀ a b : Fin m,
          ‖sobolevMul
              (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
              (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
                (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
                  ((L.Ginv_smooth a b).sub contDiffOn_const))))
              (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
              s lam
              (sobolevEmbed (s + 1 - 1) s (by omega)
                (sobolevDeriv a (s + 1) lam
                  (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (sobolevDeriv b (s + 2) lam u))))‖ ≤
            ((4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹ + C2 a b * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ :=
        fun a b ↦ by
        have hsup : supNormOp (scalarMulOp V
            (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ))) ≤
            (4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹ := by
          refine supNormOp_le fun x ↦ (norm_scalarMulOp_le _ x).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hsmall a b x
        have hdu : ‖sobolevEmbed (s + 1 - 1) s (by omega) (lam := lam)
            (sobolevDeriv a (s + 1) lam
              (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)
                (sobolevDeriv b (s + 2) lam u)))‖ ≤ ‖u‖ := by
          have h1 := norm_sobolevEmbed_le (V := V) (s + 1 - 1) s (by omega) (lam := lam)
            (sobolevDeriv a (s + 1) lam
              (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)
                (sobolevDeriv b (s + 2) lam u)))
          have h2 := norm_sobolevDeriv_le a (s + 1) lam
            (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (lam := lam)
              (sobolevDeriv b (s + 2) lam u))
          have h3 := norm_sobolevEmbed_le (V := V) (s + 2 - 1) (s + 1) (by omega) (lam := lam)
            (sobolevDeriv b (s + 2) lam u)
          have h4 := norm_sobolevDeriv_le b (s + 2) lam u
          have hz1 : ((s - (s + 1 - 1) : ℤ) : ℝ) / 2 = 0 := by push_cast; ring
          have hz2 : (((s + 1) - (s + 2 - 1) : ℤ) : ℝ) / 2 = 0 := by push_cast; ring
          rw [hz1, Real.rpow_zero, one_mul] at h1
          rw [hz2, Real.rpow_zero, one_mul] at h3
          linarith
        refine (hC2 a b lam _).trans ?_
        have hnn : 0 ≤ (4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹ + C2 a b * (Real.sqrt (max lam 1))⁻¹ := by
          have := hC2_nn a b; positivity
        exact (mul_le_mul_of_nonneg_right (add_le_add hsup le_rfl) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hdu hnn)
      have h1_piece : ∀ a : Fin m,
          ‖sobolevMul (fun x ↦ χ x • L.B a x)
              (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
              (hasCompactSupport_smul_right hχ_supp _) s lam
              (sobolevEmbed (s + 2 - 1) s (by omega) (sobolevDeriv a (s + 2) lam u))‖ ≤
            (supNormOp (fun x ↦ χ x • L.B a x) + C1 a) * (Real.sqrt (max lam 1))⁻¹ * ‖u‖ :=
        fun a ↦ by
        have hdu : ‖sobolevEmbed (s + 2 - 1) s (by omega) (lam := lam)
            (sobolevDeriv a (s + 2) lam u)‖ ≤ (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
          have h1 := norm_sobolevEmbed_le (V := V) (s + 2 - 1) s (by omega) (lam := lam)
            (sobolevDeriv a (s + 2) lam u)
          have h2 := norm_sobolevDeriv_le a (s + 2) lam u
          have hexp : (max lam 1) ^ (((s - (s + 2 - 1) : ℤ) : ℝ) / 2) =
              (Real.sqrt (max lam 1))⁻¹ := by
            have hsub : s - (s + 2 - 1) = -1 := by ring
            rw [hsub, Int.cast_neg, Int.cast_one, neg_div,
              Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
          rw [hexp] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        refine (hC1 a lam _).trans ?_
        have hle : supNormOp (fun x ↦ χ x • L.B a x) + C1 a * (Real.sqrt (max lam 1))⁻¹ ≤
            supNormOp (fun x ↦ χ x • L.B a x) + C1 a := by
          nlinarith [hC1_nn a, hinv_le1]
        have hnn : 0 ≤ supNormOp (fun x ↦ χ x • L.B a x) + C1 a :=
          add_nonneg (supNormOp_nonneg _) (hC1_nn a)
        calc (supNormOp (fun x ↦ χ x • L.B a x) + C1 a * (Real.sqrt (max lam 1))⁻¹) *
              ‖sobolevEmbed (s + 2 - 1) s (by omega) (sobolevDeriv a (s + 2) lam u)‖
            ≤ (supNormOp (fun x ↦ χ x • L.B a x) + C1 a) * ((Real.sqrt (max lam 1))⁻¹ * ‖u‖) :=
              mul_le_mul hle hdu (norm_nonneg _) hnn
          _ = (supNormOp (fun x ↦ χ x • L.B a x) + C1 a) * (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
              ring
      have h0_piece :
          ‖sobolevMul (fun x ↦ χ x • L.C x)
              (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
              (hasCompactSupport_smul_right hχ_supp _) s lam
              (sobolevEmbed (s + 2) s (by omega) u)‖ ≤
            (supNormOp (fun x ↦ χ x • L.C x) + C0) * (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
        have hdu : ‖sobolevEmbed (s + 2) s (by omega) (lam := lam) u‖ ≤
            (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
          refine (sobolevEmbed_two_step_norm_le s u).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
          have hge1 : 1 ≤ Real.sqrt (max lam 1) :=
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (max lam 1) := Real.sqrt_le_sqrt (le_max_right lam 1)
          have hle_sq : Real.sqrt (max lam 1) ≤ max lam 1 := by
            have hsq := Real.sq_sqrt (le_trans zero_le_one (le_max_right lam 1))
            nlinarith
          exact inv_anti₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right lam 1)))
            hle_sq
        refine (hC0 lam _).trans ?_
        have hle : supNormOp (fun x ↦ χ x • L.C x) + C0 * (Real.sqrt (max lam 1))⁻¹ ≤
            supNormOp (fun x ↦ χ x • L.C x) + C0 := by nlinarith [hC0_nn, hinv_le1]
        have hnn : 0 ≤ supNormOp (fun x ↦ χ x • L.C x) + C0 :=
          add_nonneg (supNormOp_nonneg _) hC0_nn
        calc (supNormOp (fun x ↦ χ x • L.C x) + C0 * (Real.sqrt (max lam 1))⁻¹) *
              ‖sobolevEmbed (s + 2) s (by omega) u‖
            ≤ (supNormOp (fun x ↦ χ x • L.C x) + C0) * ((Real.sqrt (max lam 1))⁻¹ * ‖u‖) :=
              mul_le_mul hle hdu (norm_nonneg _) hnn
          _ = (supNormOp (fun x ↦ χ x • L.C x) + C0) * (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by ring
      have hsum_2 :
          ∑ a : Fin m, ∑ b : Fin m,
              ((4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹ + C2 a b * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ ≤
            ((4 * M₀)⁻¹ + (∑ a : Fin m, ∑ b : Fin m, C2 a b) * (Real.sqrt (max lam 1))⁻¹) *
              ‖u‖ := by
        simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (norm_nonneg u)
        have hle_m : (m : ℝ) * ((m : ℝ) * (4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹) ≤ (4 * M₀)⁻¹ := by
          have hpos : 0 < 4 * ((m : ℝ) ^ 2 + 1) * M₀ := by positivity
          rw [← mul_assoc, ← sq, mul_inv_le_iff₀ hpos]
          have : (4 * M₀)⁻¹ * (4 * ((m : ℝ) ^ 2 + 1) * M₀) = (m : ℝ) ^ 2 + 1 := by
            field_simp [hM₀_pos.ne']
          linarith
        exact hle_m
      have hsum_1 :
          ∑ a : Fin m, (supNormOp (fun x ↦ χ x • L.B a x) + C1 a) * (Real.sqrt (max lam 1))⁻¹ *
              ‖u‖ =
            (∑ a : Fin m, (supNormOp (fun x ↦ χ x • L.B a x) + C1 a)) *
              (Real.sqrt (max lam 1))⁻¹ * ‖u‖ := by
        simp_rw [← Finset.sum_mul]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h0_piece).trans ?_)
      rw [norm_neg]
      have htri2 : ‖∑ a : Fin m, ∑ b : Fin m,
          sobolevMul
            (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
            (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
              (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
                ((L.Ginv_smooth a b).sub contDiffOn_const))))
            (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
            s lam
            (sobolevEmbed (s + 1 - 1) s (by omega)
              (sobolevDeriv a (s + 1) lam
                (sobolevEmbed (s + 2 - 1) (s + 1) (by omega) (sobolevDeriv b (s + 2) lam u))))‖ ≤
          ∑ a : Fin m, ∑ b : Fin m,
            ((4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹ + C2 a b * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ h2_piece a b))
      have htri1 : ‖∑ a : Fin m,
          sobolevMul (fun x ↦ χ x • L.B a x)
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
            (hasCompactSupport_smul_right hχ_supp _) s lam
            (sobolevEmbed (s + 2 - 1) s (by omega) (sobolevDeriv a (s + 2) lam u))‖ ≤
          ∑ a : Fin m, (supNormOp (fun x ↦ χ x • L.B a x) + C1 a) *
            (Real.sqrt (max lam 1))⁻¹ * ‖u‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ h1_piece a)
      have hK_eq :
          ((4 * M₀)⁻¹ + (∑ a : Fin m, ∑ b : Fin m, C2 a b) * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ +
            (∑ a : Fin m, (supNormOp (fun x ↦ χ x • L.B a x) + C1 a)) *
              (Real.sqrt (max lam 1))⁻¹ * ‖u‖ +
            (supNormOp (fun x ↦ χ x • L.C x) + C0) * (Real.sqrt (max lam 1))⁻¹ * ‖u‖ =
          ((4 * M₀)⁻¹ + K * (Real.sqrt (max lam 1))⁻¹) * ‖u‖ := by
        dsimp only [K]; ring
      refine (add_le_add (add_le_add (htri2.trans hsum_2) (htri1.trans_eq hsum_1))
        le_rfl).trans_eq hK_eq
    have hnorm_R : ‖R‖ ≤ (4 * M₀)⁻¹ + K * (Real.sqrt (max lam 1))⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound R (by positivity) hR_le
    have hhalf : (4 * M₀)⁻¹ + (4 * M₀)⁻¹ = (2 * M₀)⁻¹ := by field_simp [hM₀_pos.ne']; ring
    linarith
  -- Neumann series inversion of `1 + R ∘L P₀.symm` on `SobolevH m V s lam`:
  let Q : SobolevH m V s lam →L[ℂ] SobolevH m V s lam :=
    -(R.comp P₀.symm.toContinuousLinearMap)
  have hQ_lt : ‖Q‖ < 1 := by
    have h1 : ‖Q‖ ≤ ‖R‖ * ‖(P₀.symm : SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam)‖ := by
      rw [norm_neg]; exact ContinuousLinearMap.opNorm_comp_le R _
    have hPinv : ‖(P₀.symm : SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam)‖ ≤ M₀ :=
      opNorm_constEllipticEquiv_symm_le (L.Ginv x₀) hc₀ hG₀ s lam
    have h2 : ‖R‖ * ‖(P₀.symm : SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam)‖ <
        (2 * M₀)⁻¹ * M₀ := by
      calc ‖R‖ * ‖(P₀.symm : SobolevH m V s lam →L[ℂ] SobolevH m V (s + 2) lam)‖
          ≤ ‖R‖ * M₀ := mul_le_mul_of_nonneg_left hPinv (norm_nonneg R)
        _ < (2 * M₀)⁻¹ * M₀ := mul_lt_mul_of_pos_right hR_norm hM₀_pos
    have h3 : (2 * M₀)⁻¹ * M₀ = 2⁻¹ := by field_simp [hM₀_pos.ne']
    linarith
  let U_unit : (SobolevH m V s lam →L[ℂ] SobolevH m V s lam)ˣ := Units.oneSub Q hQ_lt
  let E_unit : SobolevH m V s lam ≃L[ℂ] SobolevH m V s lam :=
    { toLinearEquiv :=
        { toFun := U_unit.val
          invFun := U_unit.inv
          map_add' := U_unit.val.map_add
          map_smul' := U_unit.val.map_smul
          left_inv := fun x ↦ by
            have h := congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V s lam ↦ T x)
              U_unit.inv_mul
            exact h
          right_inv := fun x ↦ by
            have h := congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V s lam ↦ T x)
              U_unit.mul_inv
            exact h }
      continuous_toFun := U_unit.val.continuous
      continuous_invFun := U_unit.inv.continuous }
  refine ⟨P₀.trans E_unit, ?_⟩
  ext1 u
  have hval : (U_unit.val : SobolevH m V s lam →L[ℂ] SobolevH m V s lam) =
      ContinuousLinearMap.id ℂ _ + R.comp P₀.symm.toContinuousLinearMap := by
    change 1 - (-(R.comp P₀.symm.toContinuousLinearMap)) = _
    rw [sub_neg_eq_add]; rfl
  change U_unit.val (P₀ u) = globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam u
  rw [hval]
  simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, P₀.symm_apply_apply]
  change constEllipticOp (L.Ginv x₀) s lam u +
    (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub s lam u -
      constEllipticOp (L.Ginv x₀) s lam u) = _
  abel

-- === SECTION 5.3: Commutator, Interior Elliptic Regularity Step, and C^∞ Regularity ===

lemma sobolevChangeLam_sobolevEmbed {s t : ℤ} (hst : t ≤ s) (lam₁ lam₂ : ℝ)
    (u : SobolevH m V s lam₁) :
    sobolevChangeLam t lam₁ lam₂ (sobolevEmbed s t hst (lam := lam₁) u) =
      sobolevEmbed s t hst (lam := lam₂) (sobolevChangeLam s lam₁ lam₂ u) := by
  apply sobolevH_ext_ae
  exact (sobolevChangeLam_coeFn t lam₁ lam₂ _).trans
    ((sobolevEmbed_coeFn s t hst u).trans
      ((sobolevChangeLam_coeFn s lam₁ lam₂ u).symm.trans
        (sobolevEmbed_coeFn s t hst _).symm))

lemma sobolevChangeLam_symm_eq (s : ℤ) (lam₁ lam₂ : ℝ) (u : SobolevH m V s lam₂) :
    (sobolevChangeLam (m := m) (V := V) s lam₁ lam₂).symm u =
      sobolevChangeLam s lam₂ lam₁ u :=
  rfl

lemma eucPartial_scalarMulOp (a : Fin m) {ψ : EucSpace m → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) :
    eucPartial a (scalarMulOp V ψ) = scalarMulOp V (eucPartial a ψ) := by
  ext x v
  have hdiff : HasFDerivAt (scalarMulOp V ψ)
      ((fderiv ℝ ψ x).smulRight (ContinuousLinearMap.id ℂ V)) x :=
    ((hψ_cd.differentiable (by simp) x).hasFDerivAt).smul_const (ContinuousLinearMap.id ℂ V)
  rw [eucPartial, hdiff.fderiv]
  simp [eucPartial, scalarMulOp]

/-- First-order commutator operator `[globalizedEllipticOp, ψ] : H^{t+2}_λ →L H^{t+1}_λ` for a
smooth compactly supported scalar cutoff `ψ : ℝ^m → ℂ`. -/
def globalizedEllipticCommOp {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (_hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (ψ : EucSpace m → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (t : ℤ) (lam : ℝ) :
    SobolevH m V (t + 2) lam →L[ℂ] SobolevH m V (t + 1) lam :=
  let Gglob : Fin m → Fin m → EucSpace m → ℝ := fun a b x ↦
    L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b)
  let hGglob_cd : ∀ a b, ContDiff ℝ ∞ (Gglob a b) := fun a b ↦
    contDiff_const.add (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
      ((L.Ginv_smooth a b).sub contDiffOn_const))
  (- ∑ a : Fin m, ∑ b : Fin m,
      ((sobolevMul
          (scalarMulOp V (fun x ↦ ((Gglob a b x : ℝ) : ℂ) * eucPartial a ψ x))
          (scalarMulOp_contDiff ((Complex.ofRealCLM.contDiff.comp (hGglob_cd a b)).mul
            (eucPartial_contDiff a hψ_cd)))
          (scalarMulOp_hasCompactSupport
            ((eucPartial_hasCompactSupport a hψ_supp).mono fun x hx h0 ↦ hx (by simp [h0])))
          (t + 1) lam).comp
          ((sobolevEmbed (t + 2 - 1) (t + 1) (by omega) (lam := lam)).comp
            (sobolevDeriv b (t + 2) lam))
       + (sobolevMul
          (scalarMulOp V (fun x ↦ ((Gglob a b x : ℝ) : ℂ) * eucPartial b ψ x))
          (scalarMulOp_contDiff ((Complex.ofRealCLM.contDiff.comp (hGglob_cd a b)).mul
            (eucPartial_contDiff b hψ_cd)))
          (scalarMulOp_hasCompactSupport
            ((eucPartial_hasCompactSupport b hψ_supp).mono fun x hx h0 ↦ hx (by simp [h0])))
          (t + 1) lam).comp
          ((sobolevEmbed (t + 2 - 1) (t + 1) (by omega) (lam := lam)).comp
            (sobolevDeriv a (t + 2) lam))
       + (sobolevMul
          (scalarMulOp V (fun x ↦ ((Gglob a b x : ℝ) : ℂ) * eucSecondPartial a b ψ x))
          (scalarMulOp_contDiff ((Complex.ofRealCLM.contDiff.comp (hGglob_cd a b)).mul
            (eucPartial_contDiff a (eucPartial_contDiff b hψ_cd))))
          (scalarMulOp_hasCompactSupport
            ((eucPartial_hasCompactSupport a (eucPartial_hasCompactSupport b hψ_supp)).mono
              fun x hx h0 ↦ hx (by simp [eucSecondPartial, h0])))
          (t + 1) lam).comp
          (sobolevEmbed (t + 2) (t + 1) (by omega) (lam := lam))))
  + ∑ a : Fin m,
      (sobolevMul
        (fun x ↦ eucPartial a ψ x • (χ x • L.B a x))
        ((eucPartial_contDiff a hψ_cd).smul
          (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a)))
        ((eucPartial_hasCompactSupport a hψ_supp).mono fun x hx h0 ↦ hx (by simp [h0]))
        (t + 1) lam).comp
        (sobolevEmbed (t + 2) (t + 1) (by omega) (lam := lam))

/-- Commutator identity: `L_glob (ψ v) - ψ (L_glob v) = embed (commOp v)` in `H^t_λ`. -/
lemma globalizedEllipticOp_comm_scalarMul {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (ψ : EucSpace m → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (t : ℤ) (lam : ℝ) (v : SobolevH m V (t + 2) lam) :
    globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
        (sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
          (scalarMulOp_hasCompactSupport hψ_supp) (t + 2) lam v) -
      sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) t lam
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam v) =
      sobolevEmbed (t + 1) t (by omega) (lam := lam)
        (globalizedEllipticCommOp hU L x₀ χ hχ_cd hχ_supp hχ_sub ψ hψ_cd hψ_supp t lam v) := by
  let Lglob := globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
  let Mψ2 := sobolevMul (V := V) (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
    (scalarMulOp_hasCompactSupport hψ_supp) (t + 2) lam
  let Mψ0 := sobolevMul (V := V) (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
    (scalarMulOp_hasCompactSupport hψ_supp) t lam
  let Ccomm := globalizedEllipticCommOp hU L x₀ χ hχ_cd hχ_supp hχ_sub ψ hψ_cd hψ_supp t lam
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange (t + 2) lam) v
    (isClosed_eq ((Lglob.comp Mψ2).continuous.sub (Mψ0.comp Lglob).continuous)
      ((sobolevEmbed (t + 1) t (by omega) (lam := lam)).comp Ccomm).continuous) fun f ↦ ?_
  simp only [sobolevMul_schwartzFourier, globalizedEllipticOp_schwartzFourier,
    globalizedEllipticCommOp, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    sobolevEmbed_schwartzFourierToSobolevH, sobolevDeriv_schwartzFourierToSobolevH,
    map_add, map_sub, map_neg, map_smul, map_sum]
  -- Move every linear combination inside `schwartzFourierToSobolevH t lam`:
  simp only [← map_smul, ← map_sum, ← map_neg, ← map_add, ← map_sub]
  refine congrArg (schwartzFourierToSobolevH t lam) ?_
  ext x
  have hd_add : ∀ (a : Fin m) (g₁ g₂ : 𝓢(EucSpace m, V)),
      LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) (g₁ + g₂) x =
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g₁ x +
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g₂ x := fun a g₁ g₂ ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : ((g₁ + g₂ : 𝓢(EucSpace m, V)) : EucSpace m → V) =
        (g₁ : EucSpace m → V) + (g₂ : EucSpace m → V) := rfl
    rw [hfun, fderiv_add ((g₁.smooth ⊤).differentiable (by simp) x)
      ((g₂.smooth ⊤).differentiable (by simp) x)]
    rfl
  have hd1 : ∀ (a : Fin m) (g : 𝓢(EucSpace m, V)),
      LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
        (mulSchwartz (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
          (scalarMulOp_hasCompactSupport hψ_supp) g) =
      mulSchwartz (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp)
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g) +
      mulSchwartz (scalarMulOp V (eucPartial a ψ))
        (scalarMulOp_contDiff (eucPartial_contDiff a hψ_cd))
        (scalarMulOp_hasCompactSupport (eucPartial_hasCompactSupport a hψ_supp)) g := fun a g ↦ by
    rw [lineDerivOp_mulSchwartz]
    congr 1
    ext y
    simp [mulSchwartz_apply, eucPartial_scalarMulOp a hψ_cd]
  have hd2 : ∀ a b : Fin m,
      LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
        (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ))
          (mulSchwartz (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
            (scalarMulOp_hasCompactSupport hψ_supp) f)) x =
      ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
        (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x +
      eucPartial a ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
      eucPartial b ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
      eucSecondPartial a b ψ x • f x := fun a b ↦ by
    rw [hd1 b f, hd_add, hd1 a, lineDerivOp_mulSchwartz]
    simp only [add_apply, mulSchwartz_apply, scalarMulOp, smul_apply,
      ContinuousLinearMap.id_apply, eucPartial_scalarMulOp a (eucPartial_contDiff b hψ_cd)]
    unfold eucSecondPartial
    abel
  simp only [add_apply, sub_apply, neg_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    mulSchwartz_apply, scalarMulOp, ContinuousLinearMap.id_apply]
  simp_rw [hd2, hd1]
  simp only [add_apply, mulSchwartz_apply, scalarMulOp, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Finset.smul_sum, smul_sub]
  -- Cancel the zeroth-order `max lam 1`, `C`, and leading second/first-order terms pointwise:
  have h1 : ∀ a : Fin m,
      χ x • (ψ x • (L.B a x) (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x) +
          eucPartial a ψ x • (L.B a x) (f x)) -
        ψ x • (χ x • (L.B a x) (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x)) =
      eucPartial a ψ x • (χ x • (L.B a x) (f x)) := fun a ↦ by
    rw [smul_add, ← Complex.coe_smul (χ x), ← Complex.coe_smul (χ x), ← Complex.coe_smul (χ x),
      ← Complex.coe_smul (χ x)]
    module
  have h2 : ∀ a b : Fin m,
      ((L.Ginv x₀ a b : ℝ) : ℂ) •
          (ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x +
            eucPartial a ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
            eucPartial b ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
            eucSecondPartial a b ψ x • f x) +
      (((χ x : ℝ) : ℂ) * (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) •
          (ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x +
            eucPartial a ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
            eucPartial b ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
            eucSecondPartial a b ψ x • f x) -
      (ψ x • (((L.Ginv x₀ a b : ℝ) : ℂ) •
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x) +
       ψ x • ((((χ x : ℝ) : ℂ) * (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) •
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x)) =
      ((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
          (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucPartial a ψ x) •
        LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
      ((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
          (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucPartial b ψ x) •
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
      ((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
          (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucSecondPartial a b ψ x) •
        f x := fun a b ↦ by
    simp only [smul_add, smul_smul, add_mul]
    module
  have hBsum :
      (∑ a : Fin m, (χ x • (ψ x • (L.B a x)
          (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x)) +
            χ x • (eucPartial a ψ x • (L.B a x) (f x)))) -
      (∑ a : Fin m, ψ x • (χ x • (L.B a x)
          (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x))) =
      ∑ a : Fin m, eucPartial a ψ x • (χ x • (L.B a x) (f x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa only [smul_add] using h1 a
  have hGsum :
      (∑ a : Fin m, ∑ b : Fin m, ((L.Ginv x₀ a b : ℝ) : ℂ) •
          (ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x +
            eucPartial a ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
            eucPartial b ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
            eucSecondPartial a b ψ x • f x)) +
      (∑ a : Fin m, ∑ b : Fin m,
          (((χ x : ℝ) : ℂ) * (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) •
          (ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x +
            eucPartial a ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
            eucPartial b ψ x • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
            eucSecondPartial a b ψ x • f x)) -
      ((∑ a : Fin m, ∑ b : Fin m, ψ x • (((L.Ginv x₀ a b : ℝ) : ℂ) •
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x)) +
       (∑ a : Fin m, ∑ b : Fin m, ψ x •
          ((((χ x : ℝ) : ℂ) * (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) •
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x))) =
      ∑ a : Fin m, ∑ b : Fin m,
        (((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
            (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucPartial a ψ x) •
          LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f x +
        ((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
            (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucPartial b ψ x) •
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x +
        ((((L.Ginv x₀ a b : ℝ) : ℂ) + ((χ x : ℝ) : ℂ) *
            (((L.Ginv x a b : ℝ) : ℂ) - ((L.Ginv x₀ a b : ℝ) : ℂ))) * eucSecondPartial a b ψ x) •
          f x) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simpa [mul_smul] using h2 a b
  have hC_eq : χ x • (ψ x • (L.C x) (f x)) = ψ x • (χ x • (L.C x) (f x)) := by
    rw [← Complex.coe_smul (χ x), ← Complex.coe_smul (χ x), smul_smul, smul_smul, mul_comm]
  have hgoal := congrArg₂ (fun p q ↦ -p + q) hGsum hBsum
  simp only [smul_add, smul_smul, hC_eq] at hgoal ⊢
  abel_nf at hgoal ⊢
  exact hgoal

/-- Locality of `globalizedEllipticOp`: if `η =ᶠ[𝓝 x] 1` wherever `ψ x ≠ 0`, then
`ψ • L_glob (η • v) = ψ • L_glob v`. -/
lemma sobolevMul_globalizedEllipticOp_sobolevMul_eq {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (ψ η : EucSpace m → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_one : ∀ x, ψ x ≠ 0 → η =ᶠ[𝓝 x] 1)
    (t : ℤ) (lam : ℝ) (v : SobolevH m V (t + 2) lam) :
    sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) t lam
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
          (sobolevMul (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
            (scalarMulOp_hasCompactSupport hη_supp) (t + 2) lam v)) =
      sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) t lam
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam v) := by
  let Lglob := globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
  let Mψ := sobolevMul (V := V) (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
    (scalarMulOp_hasCompactSupport hψ_supp) t lam
  let Mη := sobolevMul (V := V) (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
    (scalarMulOp_hasCompactSupport hη_supp) (t + 2) lam
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange (t + 2) lam) v
    (isClosed_eq ((Mψ.comp (Lglob.comp Mη)).continuous) ((Mψ.comp Lglob).continuous)) fun f ↦ ?_
  simp only [sobolevMul_schwartzFourier, globalizedEllipticOp_schwartzFourier,
    map_add, map_sub, map_smul, map_sum]
  simp only [← map_smul, ← map_sum, ← map_add, ← map_sub]
  refine congrArg (schwartzFourierToSobolevH t lam) ?_
  ext x
  by_cases hψx : ψ x = 0
  · simp [add_apply, sub_apply, smul_apply, mulSchwartz_apply, scalarMulOp, hψx]
  · have hev : η =ᶠ[𝓝 x] 1 := hη_one x hψx
    have hη1 : η x = 1 := hev.eq_of_nhds
    let ηf : 𝓢(EucSpace m, V) := mulSchwartz (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
      (scalarMulOp_hasCompactSupport hη_supp) f
    have hev_f : (ηf : EucSpace m → V) =ᶠ[𝓝 x] (f : EucSpace m → V) := by
      filter_upwards [hev] with y hy
      simp [ηf, mulSchwartz_apply, scalarMulOp, hy]
    have h1 : ∀ a : Fin m,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) ηf x =
          LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) f x := fun a ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        hev_f.fderiv_eq]
    have h2 : ∀ a b : Fin m,
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
          (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) ηf) x =
        LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
          (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f) x := fun a b ↦ by
      have hev_b :
          (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) ηf : EucSpace m → V) =ᶠ[𝓝 x]
          (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f : EucSpace m → V) := by
        filter_upwards [hev_f.eventuallyEq_nhds] with y hy
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          hy.fderiv_eq]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        hev_b.fderiv_eq]
    simp only [add_apply, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      mulSchwartz_apply, scalarMulOp, ContinuousLinearMap.id_apply]
    simp only [show mulSchwartz (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
        (scalarMulOp_hasCompactSupport hη_supp) f = ηf from rfl, h1, h2, hη1, one_smul]

/-- **Interior Elliptic Regularity Step (Local)**: if `u ∈ H^{t+2}_1` and `ψ • L_glob u ∈ H^{t+1}_1`
under the small-oscillation hypothesis on `χ`, then `ψ • u` lifts to `H^{t+3}_1`. -/
theorem interior_elliptic_regularity_step_local {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {x₀ : EucSpace m}
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * L.Ginv x₀ a b * v b)
    (hsmall : ∀ a b : Fin m, ∀ x : EucSpace m,
      |χ x * (L.Ginv x a b - L.Ginv x₀ a b)| ≤ (4 * ((m : ℝ) ^ 2 + 1) * max 1 c₀⁻¹)⁻¹)
    (ψ : EucSpace m → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (t : ℤ) (u : SobolevH m V (t + 2) 1) (f' : SobolevH m V (t + 1) 1)
    (hEq : sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) t 1
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t 1 u) =
      sobolevEmbed (t + 1) t (by omega) (lam := 1) f') :
    ∃ w : SobolevH m V (t + 3) 1,
      sobolevEmbed (t + 3) (t + 2) (by omega) (lam := 1) w =
        sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
          (scalarMulOp_hasCompactSupport hψ_supp) (t + 2) 1 u := by
  obtain ⟨lam₁, hlam₁_ge, hE₁⟩ :=
    exists_globalizedEllipticOp_equiv hU L χ hχ_cd hχ_supp hχ_sub hc₀ hG₀ hsmall t
  obtain ⟨lam₂, hlam₂_ge, hE₂⟩ :=
    exists_globalizedEllipticOp_equiv hU L χ hχ_cd hχ_supp hχ_sub hc₀ hG₀ hsmall (t + 1)
  set lam : ℝ := max lam₁ lam₂
  obtain ⟨E_t, hE_t⟩ := hE₁ lam (le_max_left _ _)
  obtain ⟨E_t1, hE_t1⟩ := hE₂ lam (le_max_right _ _)
  let ψu : SobolevH m V (t + 2) 1 :=
    sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
      (scalarMulOp_hasCompactSupport hψ_supp) (t + 2) 1 u
  -- Compute `L_glob t 1 (ψu)` as an element of `H^{t+1}_1` embedded into `H^t_1`:
  let g1 : SobolevH m V (t + 1) 1 :=
    f' + globalizedEllipticCommOp hU L x₀ χ hχ_cd hχ_supp hχ_sub ψ hψ_cd hψ_supp t 1 u +
      ((max lam 1 - max (1 : ℝ) 1 : ℝ) : ℂ) • sobolevEmbed (t + 2) (t + 1) (by omega) (lam := 1) ψu
  have hL_ψu : globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t 1 ψu +
      ((max lam 1 - max (1 : ℝ) 1 : ℝ) : ℂ) • sobolevEmbed (t + 2) t (by omega) (lam := 1) ψu =
      sobolevEmbed (t + 1) t (by omega) (lam := 1) g1 := by
    have hcomm := globalizedEllipticOp_comm_scalarMul hU L x₀ χ hχ_cd hχ_supp hχ_sub
      ψ hψ_cd hψ_supp t 1 u
    have h1 : globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t 1 ψu =
        sobolevEmbed (t + 1) t (by omega) (lam := 1) f' +
        sobolevEmbed (t + 1) t (by omega) (lam := 1)
          (globalizedEllipticCommOp hU L x₀ χ hχ_cd hχ_supp hχ_sub ψ hψ_cd hψ_supp t 1 u) := by
      have hsub := sub_eq_iff_eq_add.mp hcomm
      rw [hEq] at hsub
      exact hsub.trans (add_comm _ _)
    have hemb_comp : sobolevEmbed (t + 2) t (by omega) (lam := 1) ψu =
        sobolevEmbed (t + 1) t (by omega) (lam := 1)
          (sobolevEmbed (t + 2) (t + 1) (by omega) (lam := 1) ψu) := by
      have h := congrArg (fun T : SobolevH m V (t + 2) 1 →L[ℂ] SobolevH m V t 1 ↦ T ψu)
        (sobolevEmbed_comp (m := m) (V := V) (s := t + 2) (t := t + 1) (r := t)
          (by omega) (by omega) (lam := 1))
      exact h.symm
    dsimp only [g1]
    rw [map_add, map_add, map_smul, ← hemb_comp, h1]
  -- Move to `lam` and invert `E_t1 : H^{t+3}_lam ≃L H^{t+1}_lam`:
  let g_lam : SobolevH m V (t + 1) lam := sobolevChangeLam (t + 1) 1 lam g1
  let w_lam : SobolevH m V (t + 3) lam :=
    sobolevEmbed ((t + 1) + 2) (t + 3) (by omega) (lam := lam) (E_t1.symm g_lam)
  have hLw : globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
      (sobolevEmbed (t + 3) (t + 2) (by omega) (lam := lam) w_lam) =
      globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t lam
        (sobolevChangeLam (t + 2) 1 lam ψu) := by
    have hcomp_w : sobolevEmbed (t + 3) (t + 2) (by omega) (lam := lam) w_lam =
        sobolevEmbed ((t + 1) + 2) (t + 2) (by omega) (lam := lam) (E_t1.symm g_lam) := by
      dsimp only [w_lam]
      have h := congrArg (fun T : SobolevH m V ((t + 1) + 2) lam →L[ℂ] SobolevH m V (t + 2) lam ↦
          T (E_t1.symm g_lam))
        (sobolevEmbed_comp (m := m) (V := V) (s := (t + 1) + 2) (t := t + 3) (r := t + 2)
          (by omega) (by omega) (lam := lam))
      exact h
    have hcomm_emb := congrArg
      (fun T : SobolevH m V ((t + 1) + 2) lam →L[ℂ] SobolevH m V t lam ↦ T (E_t1.symm g_lam))
      (globalizedEllipticOp_comp_embed hU L x₀ χ hχ_cd hχ_supp hχ_sub
        (s := t + 1) (t := t) (by omega) lam)
    simp only [ContinuousLinearMap.comp_apply] at hcomm_emb
    have hE_app : globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (t + 1) lam
        (E_t1.symm g_lam) = g_lam := by
      rw [← hE_t1]
      exact E_t1.apply_symm_apply g_lam
    rw [hcomp_w, hcomm_emb, hE_app]
    rw [globalizedEllipticOp_changeLam, hL_ψu, sobolevChangeLam_sobolevEmbed]
  have hEq_lam : sobolevEmbed (t + 3) (t + 2) (by omega) (lam := lam) w_lam =
      sobolevChangeLam (t + 2) 1 lam ψu := by
    apply E_t.injective
    have h1 : (E_t : SobolevH m V (t + 2) lam →L[ℂ] SobolevH m V t lam)
        (sobolevEmbed (t + 3) (t + 2) (by omega) (lam := lam) w_lam) =
        (E_t : SobolevH m V (t + 2) lam →L[ℂ] SobolevH m V t lam)
        (sobolevChangeLam (t + 2) 1 lam ψu) := by
      rw [hE_t]; exact hLw
    exact h1
  refine ⟨sobolevChangeLam (t + 3) lam 1 w_lam, ?_⟩
  rw [← sobolevChangeLam_sobolevEmbed (by omega) lam 1 w_lam, hEq_lam]
  exact (sobolevChangeLam (t + 2) 1 lam).symm_apply_apply ψu

/-- **Interior Elliptic Regularity Step** (with `η ≡ 1` on `supp ψ`): if `u ∈ H^{t+2}_1` and
`ψ • L_glob (η • u) ∈ H^{t+1}_1`, then `ψ • u` lifts to `H^{t+3}_1`. -/
theorem interior_elliptic_regularity_step {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {x₀ : EucSpace m}
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * L.Ginv x₀ a b * v b)
    (hsmall : ∀ a b : Fin m, ∀ x : EucSpace m,
      |χ x * (L.Ginv x a b - L.Ginv x₀ a b)| ≤ (4 * ((m : ℝ) ^ 2 + 1) * max 1 c₀⁻¹)⁻¹)
    (ψ η : EucSpace m → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_one : ∀ x, ψ x ≠ 0 → η x = 1)
    (t : ℤ) (u : SobolevH m V (t + 2) 1) (f' : SobolevH m V (t + 1) 1)
    (hEq : sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) t 1
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t 1
          (sobolevMul (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
            (scalarMulOp_hasCompactSupport hη_supp) (t + 2) 1 u)) =
      sobolevEmbed (t + 1) t (by omega) (lam := 1) f') :
    ∃ w : SobolevH m V (t + 3) 1,
      sobolevEmbed (t + 3) (t + 2) (by omega) (lam := 1) w =
        sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
          (scalarMulOp_hasCompactSupport hψ_supp) (t + 2) 1 u := by
  obtain ⟨w, hw⟩ := interior_elliptic_regularity_step_local hU L χ hχ_cd hχ_supp hχ_sub
    hc₀ hG₀ hsmall ψ hψ_cd hψ_supp t
    (sobolevMul (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
      (scalarMulOp_hasCompactSupport hη_supp) (t + 2) 1 u) f' hEq
  refine ⟨w, hw.trans ?_⟩
  have hcomp := congrArg (fun T : SobolevH m V (t + 2) 1 →L[ℂ] SobolevH m V (t + 2) 1 ↦ T u)
    (sobolevMul_comp_sobolevMul (scalarMulOp V ψ) (scalarMulOp V η)
      (scalarMulOp_contDiff hψ_cd) (scalarMulOp_hasCompactSupport hψ_supp)
      (scalarMulOp_contDiff hη_cd) (scalarMulOp_hasCompactSupport hη_supp) (t + 2) 1)
  have hfun : (fun x ↦ (scalarMulOp V ψ x).comp (scalarMulOp V η x)) = scalarMulOp V ψ := by
    ext x v
    by_cases h0 : ψ x = 0
    · simp [scalarMulOp, h0]
    · simp [scalarMulOp, hη_one x h0]
  exact hcomp.trans (congrArg (fun T : SobolevH m V (t + 2) 1 →L[ℂ] SobolevH m V (t + 2) 1 ↦ T u)
    (sobolevMul_congr hfun _ _ _ _ (t + 2) 1))

/-- Weak `H^1` solution of `L u = f` on an open set `U ⊆ ℝ^m`, obtained by integrating by parts
once against every smooth compactly supported test function `φ ∈ C_c^∞(U, V)`. -/
def IsWeakEllipticSol {U : Set (EucSpace m)} (L : ScalarEllipticData m V U)
    (u : SobolevH m V 1 1) (f : EucSpace m → V) : Prop :=
  ∀ (φ : EucSpace m → V) (_hφ_cd : ContDiff ℝ ∞ φ) (_hφ_supp : HasCompactSupport φ),
    tsupport φ ⊆ U →
    (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a φ x +
            ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φ x⟫_ℂ) +
      (∑ a : Fin m,
        ∫ x, ⟪L.B a x (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φ x⟫_ℂ) +
      (∫ x, ⟪L.C x (sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x), φ x⟫_ℂ) =
    ∫ x, ⟪f x, φ x⟫_ℂ

lemma inner_sobolevBesselToZero_sobolevMul_neg_one
    (A : EucSpace m → (V →L[ℂ] V)) (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    (lam : ℝ) (v : SobolevH m V (-1) lam) (w : SobolevH m V 1 lam) :
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    ⟪sobolevBesselToZero (-1) lam (sobolevMul A hA_cd hA_supp (-1) lam v),
      sobolevBesselToZero 1 lam w⟫_ℂ =
      ⟪sobolevBesselToZero (-1) lam v,
        sobolevBesselToZero 1 lam
          (sobolevMul (fun x ↦ ContinuousLinearMap.adjoint (A x))
            (adjoint_op_contDiff hA_cd) (adjoint_op_hasCompactSupport hA_supp) 1 lam w)⟫_ℂ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let Astar : EucSpace m → (V →L[ℂ] V) := fun x ↦ ContinuousLinearMap.adjoint (A x)
  let Jpos := sobolevBesselToZero (m := m) (V := V) 1 lam
  let Jneg := sobolevBesselToZero (m := m) (V := V) (-1) lam
  let Mstar := sobolevMulNat Astar (adjoint_op_contDiff hA_cd)
    (adjoint_op_hasCompactSupport hA_supp) 1 lam
  let T0 : SobolevH m V 0 lam →L[ℂ] SobolevH m V 0 lam :=
    Jpos.toLinearIsometry.toContinuousLinearMap.comp
      (Mstar.comp Jpos.symm.toLinearIsometry.toContinuousLinearMap)
  change ⟪Jneg (Jneg.symm (ContinuousLinearMap.adjoint T0 (Jneg v))), Jpos w⟫_ℂ = _
  rw [Jneg.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪Jneg v, Jpos (Mstar (Jpos.symm (Jpos w)))⟫_ℂ = _
  rw [Jpos.symm_apply_apply]
  rfl

lemma inner_sobolevBesselToZero_sobolevEmbed_zero_neg_one (lam : ℝ)
    (v : SobolevH m V 0 lam) (g : 𝓢(EucSpace m, V)) :
    ⟪sobolevBesselToZero (-1) lam (sobolevEmbed 0 (-1) (by omega) (lam := lam) v),
      sobolevBesselToZero 1 lam (schwartzFourierToSobolevH 1 lam g)⟫_ℂ =
      ⟪sobolevToL2 m V lam v, g.toLp 2 (μ := volume)⟫_ℂ := by
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange 0 lam) v
    (isClosed_eq
      (((sobolevBesselToZero (-1) lam).continuous.comp
        (sobolevEmbed 0 (-1) (by omega) (lam := lam)).continuous).inner continuous_const)
      ((sobolevToL2 m V lam).continuous.inner continuous_const)) fun h ↦ ?_
  rw [sobolevEmbed_schwartzFourierToSobolevH]
  have h1 := inner_sobolevBesselToZero_schwartzFourier (V := V) (-1) lam h g
  change ⟪sobolevBesselToZero (-1) lam (schwartzFourierToSobolevH (-1) lam h),
    sobolevBesselToZero 1 lam (schwartzFourierToSobolevH 1 lam g)⟫_ℂ = ∫ x, ⟪h x, g x⟫_ℂ at h1
  rw [h1, sobolevToL2_schwartzFourierToSobolevH, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hx1 hx2
  rw [hx1, hx2]

private lemma continuous_sobolevToL2_sobolevDeriv1 (a : Fin m) :
    Continuous (fun v : SobolevH m V 1 1 ↦ sobolevToL2 m V 1 (sobolevDeriv a 1 1 v)) := by
  let f : SobolevH m V 1 1 →L[ℂ] SobolevH m V 0 1 := sobolevDeriv a 1 1
  exact (sobolevToL2 m V 1).continuous.comp f.continuous

private lemma continuous_weak_elliptic_rhs
    (uL2 : SobolevH m V 1 1 → Lp V 2 (volume : Measure (EucSpace m))) (hu : Continuous uL2)
    (dL2 : Fin m → SobolevH m V 1 1 → Lp V 2 (volume : Measure (EucSpace m)))
    (hd : ∀ a, Continuous (dL2 a))
    (w₀ wC : Lp V 2 (volume : Measure (EucSpace m)))
    (wG : Fin m → Fin m → Lp V 2 (volume : Measure (EucSpace m)))
    (wB : Fin m → Lp V 2 (volume : Measure (EucSpace m))) :
    Continuous (fun v : SobolevH m V 1 1 ↦
      ⟪uL2 v, w₀⟫_ℂ +
      (∑ a : Fin m, ∑ b : Fin m, ⟪dL2 b v, wG a b⟫_ℂ) +
      (∑ a : Fin m, ⟪dL2 a v, wB a⟫_ℂ) +
      ⟪uL2 v, wC⟫_ℂ) := by
  have hsum_cont : ∀ (s : Finset (Fin m)) (F : Fin m → SobolevH m V 1 1 → ℂ),
      (∀ i ∈ s, Continuous (F i)) → Continuous (fun v ↦ ∑ i ∈ s, F i v) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
  have hci : ∀ (f : SobolevH m V 1 1 → Lp V 2 (volume : Measure (EucSpace m)))
      (w : Lp V 2 (volume : Measure (EucSpace m))),
      Continuous f → Continuous (fun v ↦ ⟪f v, w⟫_ℂ) := fun f w hf ↦
    hf.inner (continuous_const (y := w))
  refine (((hci uL2 w₀ hu).add
    (hsum_cont Finset.univ
      (fun a v ↦ ∑ b : Fin m, ⟪dL2 b v, wG a b⟫_ℂ)
      fun a _ ↦ hsum_cont Finset.univ
        (fun b v ↦ ⟪dL2 b v, wG a b⟫_ℂ)
        fun b _ ↦ hci (dL2 b) (wG a b) (hd b))).add
    (hsum_cont Finset.univ
      (fun a v ↦ ⟪dL2 a v, wB a⟫_ℂ)
      fun a _ ↦ hci (dL2 a) (wB a) (hd a))).add
    (hci uL2 wC hu)

private lemma inner_globalizedEllipticOp_neg_one_schwartz
    {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (h φ : 𝓢(EucSpace m, V)) :
    ⟪sobolevBesselToZero (-1) 1
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1
          (schwartzFourierToSobolevH 1 1 h)),
      sobolevBesselToZero 1 1 (schwartzFourierToSobolevH 1 1 φ)⟫_ℂ =
      (∫ x, ⟪sobolevToL2 m V 1
        (sobolevEmbed 1 0 (by omega) (lam := 1) (schwartzFourierToSobolevH 1 1 h)) x, φ x⟫_ℂ) +
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 (schwartzFourierToSobolevH 1 1 h)) x,
          (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
            eucPartial a (φ : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x)⟫_ℂ) +
      (∑ a : Fin m,
        ∫ x, ⟪(χ x • L.B a x)
          (sobolevToL2 m V 1 (sobolevDeriv a 1 1 (schwartzFourierToSobolevH 1 1 h)) x), φ x⟫_ℂ) +
      (∫ x, ⟪(χ x • L.C x) (sobolevToL2 m V 1
        (sobolevEmbed 1 0 (by omega) (lam := 1) (schwartzFourierToSobolevH 1 1 h)) x),
        φ x⟫_ℂ) := by
  have hL := globalizedEllipticOp_schwartzFourier hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 h
  change globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1
      (schwartzFourierToSobolevH 1 1 h) = _ at hL
  rw [hL, map_add, map_add, map_sub, map_sub, map_smul, map_sum, map_sum, map_sum]
  simp only [map_sum, map_smul, inner_add_left, inner_sub_left, inner_smul_left, sum_inner,
    max_self, Complex.ofReal_one, map_one, one_mul]
  have hpair : ∀ g : 𝓢(EucSpace m, V),
      ⟪sobolevBesselToZero (-1) 1 (schwartzFourierToSobolevH (-1) 1 g),
        sobolevBesselToZero 1 1 (schwartzFourierToSobolevH 1 1 φ)⟫_ℂ = ∫ x, ⟪g x, φ x⟫_ℂ :=
    fun g ↦ inner_sobolevBesselToZero_schwartzFourier (V := V) (-1) 1 g φ
  simp_rw [hpair, Complex.conj_ofReal]
  have h0_rhs : ∫ x, ⟪sobolevToL2 m V 1
      (sobolevEmbed 1 0 (by omega) (lam := 1) (schwartzFourierToSobolevH 1 1 h)) x, φ x⟫_ℂ =
      ∫ x, ⟪h x, φ x⟫_ℂ := by
    rw [sobolevEmbed_schwartzFourierToSobolevH, sobolevToL2_schwartzFourierToSobolevH]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp 2 volume] with x hx; rw [hx]
  have hC_rhs : ∫ x, ⟪(χ x • L.C x) (sobolevToL2 m V 1
      (sobolevEmbed 1 0 (by omega) (lam := 1) (schwartzFourierToSobolevH 1 1 h)) x), φ x⟫_ℂ =
      ∫ x, ⟪(mulSchwartz (fun x ↦ χ x • L.C x)
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth)
        (hasCompactSupport_smul_right hχ_supp _) h) x, φ x⟫_ℂ := by
    rw [sobolevEmbed_schwartzFourierToSobolevH, sobolevToL2_schwartzFourierToSobolevH]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp 2 volume] with x hx
    rw [hx, mulSchwartz_apply]
  have hB_rhs : ∀ a : Fin m,
      ∫ x, ⟪(χ x • L.B a x)
        (sobolevToL2 m V 1 (sobolevDeriv a 1 1 (schwartzFourierToSobolevH 1 1 h)) x), φ x⟫_ℂ =
      ∫ x, ⟪(mulSchwartz (fun x ↦ χ x • L.B a x)
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a))
        (hasCompactSupport_smul_right hχ_supp _)
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) h)) x, φ x⟫_ℂ := fun a ↦ by
    rw [sobolevDeriv_schwartzFourierToSobolevH]
    change ∫ x, ⟪(χ x • L.B a x) (sobolevToL2 m V 1
      (schwartzFourierToSobolevH 0 1 (LineDeriv.lineDerivOp _ h)) x), φ x⟫_ℂ = _
    rw [sobolevToL2_schwartzFourierToSobolevH]
    refine integral_congr_ae ?_
    filter_upwards [(LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) h).coeFn_toLp 2 volume]
      with x hx
    rw [hx, mulSchwartz_apply]
  have hG_ibp : ∀ a b : Fin m,
      - (((L.Ginv x₀ a b : ℝ) : ℂ) *
          ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) h) x, φ x⟫_ℂ) -
        (∫ x, ⟪mulSchwartz
          (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
              ((L.Ginv_smooth a b).sub contDiffOn_const))))
          (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
          (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) h)) x, φ x⟫_ℂ) =
      ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 (schwartzFourierToSobolevH 1 1 h)) x,
        (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
          eucPartial a (φ : EucSpace m → V) x +
        ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x)⟫_ℂ := by
    intro a b
    let hb := LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) h
    have hibp1 := integral_inner_lineDerivOp_left a hb φ
    let gχ : 𝓢(EucSpace m, V) := mulSchwartz
      (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
      (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
          ((L.Ginv_smooth a b).sub contDiffOn_const))))
      (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _)) φ
    have hibp2 := integral_inner_lineDerivOp_left a hb gχ
    have h2_eq :
        ∫ x, ⟪mulSchwartz
          (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
              ((L.Ginv_smooth a b).sub contDiffOn_const))))
          (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
          (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) hb) x, φ x⟫_ℂ =
        ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) hb x, gχ x⟫_ℂ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [gχ, mulSchwartz_apply, scalarMulOp, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    rw [h2_eq, hibp1, hibp2]
    have hdgχ : ∀ x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gχ x =
        ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) • eucPartial a (φ : EucSpace m → V) x +
        ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x :=
      fun x ↦ by
      dsimp only [gχ]
      have hGdiff_cd : ContDiff ℝ ∞
          (fun y : EucSpace m ↦ ((χ y * (L.Ginv y a b - L.Ginv x₀ a b) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
          ((L.Ginv_smooth a b).sub contDiffOn_const))
      rw [lineDerivOp_mulSchwartz, add_apply, mulSchwartz_apply, mulSchwartz_apply,
        eucPartial_scalarMulOp a hGdiff_cd]
      simp only [scalarMulOp, smul_apply, ContinuousLinearMap.id_apply]
      have hld : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ x =
          eucPartial a (φ : EucSpace m → V) x :=
        SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single a (1 : ℝ)) φ x
      have hof : eucPartial a (fun y ↦ ((χ y * (L.Ginv y a b - L.Ginv x₀ a b) : ℝ) : ℂ)) x =
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) := by
        have hdiff : HasFDerivAt
            (fun y ↦ ((χ y * (L.Ginv y a b - L.Ginv x₀ a b) : ℝ) : ℂ))
            (Complex.ofRealCLM.comp
              (fderiv ℝ (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x
            ((contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
              ((L.Ginv_smooth a b).sub contDiffOn_const)).differentiable (by simp) x).hasFDerivAt
        rw [eucPartial, hdiff.fderiv]
        simp [eucPartial]
      rw [hld, hof]
    have hint1 : Integrable
        (fun x ↦ ((L.Ginv x₀ a b : ℝ) : ℂ) *
          ⟪hb x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ x⟫_ℂ) volume := by
      have h1 := L2.integrable_inner (𝕜 := ℂ) (hb.toLp 2 (μ := volume))
        ((LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ).toLp 2 (μ := volume))
      refine (h1.const_mul ((L.Ginv x₀ a b : ℝ) : ℂ)).congr ?_
      filter_upwards [hb.coeFn_toLp 2 volume,
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ).coeFn_toLp 2 volume]
        with x hx1 hx2
      rw [hx1, hx2]
    have hint2 : Integrable
        (fun x ↦ ⟪hb x, LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gχ x⟫_ℂ)
        volume := by
      have h1 := L2.integrable_inner (𝕜 := ℂ) (hb.toLp 2 (μ := volume))
        ((LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gχ).toLp 2 (μ := volume))
      refine h1.congr ?_
      filter_upwards [hb.coeFn_toLp 2 volume,
        (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) gχ).coeFn_toLp 2 volume]
        with x hx1 hx2
      rw [hx1, hx2]
    rw [mul_neg, neg_neg, sub_neg_eq_add, ← integral_const_mul, ← integral_add hint1 hint2]
    rw [sobolevDeriv_schwartzFourierToSobolevH]
    change ∫ x, _ = ∫ x, ⟪sobolevToL2 m V 1 (schwartzFourierToSobolevH 0 1 hb) x, _⟫_ℂ
    rw [sobolevToL2_schwartzFourierToSobolevH]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp 2 volume] with x hx
    rw [hx, hdgχ, SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single a (1 : ℝ)) φ x,
      Complex.ofReal_add, add_smul, add_assoc]
    simp only [inner_add_right, inner_smul_right]
    rfl
  rw [h0_rhs, hC_rhs]
  simp_rw [hB_rhs]
  have hGsum :
      - (∑ a : Fin m, ∑ b : Fin m, ((L.Ginv x₀ a b : ℝ) : ℂ) *
          ∫ x, ⟪LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
              (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) h) x, φ x⟫_ℂ) -
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪mulSchwartz
          (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
            (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
              ((L.Ginv_smooth a b).sub contDiffOn_const))))
          (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
          (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ))
            (LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) h)) x, φ x⟫_ℂ) =
      ∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 (schwartzFourierToSobolevH 1 1 h)) x,
          (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
            eucPartial a (φ : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x)⟫_ℂ := by
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hG_ibp a b
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc (∫ x, ⟪h x, φ x⟫_ℂ), ← sub_eq_add_neg, hGsum]

/-- `H^{-1}`–`H^1` pairing formula for `globalizedEllipticOp (-1) 1` against any Schwartz test
function `φ`. -/
lemma inner_sobolevBesselToZero_globalizedEllipticOp_neg_one
    {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (u : SobolevH m V 1 1) (φ : 𝓢(EucSpace m, V)) :
    ⟪sobolevBesselToZero (-1) 1
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 u),
      sobolevBesselToZero 1 1 (schwartzFourierToSobolevH 1 1 φ)⟫_ℂ =
      (∫ x, ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x, φ x⟫_ℂ) +
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
          (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
            eucPartial a (φ : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x)⟫_ℂ) +
      (∑ a : Fin m,
        ∫ x, ⟪(χ x • L.B a x) (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φ x⟫_ℂ) +
      (∫ x, ⟪(χ x • L.C x) (sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x),
        φ x⟫_ℂ) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let dGφ : Fin m → Fin m → 𝓢(EucSpace m, V) := fun a b ↦
    ((L.Ginv x₀ a b : ℝ) : ℂ) • LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ +
    mulSchwartz
      (scalarMulOp V (fun x ↦ ((χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ)))
      (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
        (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
          ((L.Ginv_smooth a b).sub contDiffOn_const))))
      (scalarMulOp_hasCompactSupport (hasCompactSupport_ofReal_mul hχ_supp _))
      (LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ) +
    mulSchwartz
      (scalarMulOp V (fun x ↦
        ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ)))
      (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp
        (eucPartial_contDiff a (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub
          ((L.Ginv_smooth a b).sub contDiffOn_const)))))
      (scalarMulOp_hasCompactSupport
        ((eucPartial_hasCompactSupport a
            (hasCompactSupport_smul_right hχ_supp (fun y ↦ L.Ginv y a b - L.Ginv x₀ a b))).mono
          fun x hx h0 ↦ hx (by simp only [smul_eq_mul] at h0; simp [h0])))
      φ
  let Bstarφ : Fin m → 𝓢(EucSpace m, V) := fun a ↦
    mulSchwartz (fun x ↦ ContinuousLinearMap.adjoint (χ x • L.B a x))
      (adjoint_op_contDiff (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub (L.B_smooth a)))
      (adjoint_op_hasCompactSupport (hasCompactSupport_smul_right hχ_supp _)) φ
  let Cstarφ : 𝓢(EucSpace m, V) :=
    mulSchwartz (fun x ↦ ContinuousLinearMap.adjoint (χ x • L.C x))
      (adjoint_op_contDiff (contDiff_smul_of_tsupport_subset_open hU hχ_cd hχ_sub L.C_smooth))
      (adjoint_op_hasCompactSupport (hasCompactSupport_smul_right hχ_supp _)) φ
  have hdGφ_apply : ∀ (a b : Fin m) (x : EucSpace m),
      dGφ a b x =
        ((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
          eucPartial a (φ : EucSpace m → V) x +
        ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x := by
    intro a b x
    simp only [dGφ, add_apply, smul_apply, mulSchwartz_apply, scalarMulOp,
      ContinuousLinearMap.id_apply, Complex.ofReal_add, add_smul]
    have hld : LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) φ x =
        eucPartial a (φ : EucSpace m → V) x :=
      SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single a (1 : ℝ)) φ x
    rw [hld]
  have hrhs_eq : ∀ v : SobolevH m V 1 1,
      (∫ x, ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) v) x, φ x⟫_ℂ) +
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 v) x,
          (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
            eucPartial a (φ : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φ x)⟫_ℂ) +
      (∑ a : Fin m,
        ∫ x, ⟪(χ x • L.B a x) (sobolevToL2 m V 1 (sobolevDeriv a 1 1 v) x), φ x⟫_ℂ) +
      (∫ x, ⟪(χ x • L.C x) (sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) v) x),
        φ x⟫_ℂ) =
      ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) v), φ.toLp 2 (μ := volume)⟫_ℂ +
      (∑ a : Fin m, ∑ b : Fin m,
        ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 v), (dGφ a b).toLp 2 (μ := volume)⟫_ℂ) +
      (∑ a : Fin m,
        ⟪sobolevToL2 m V 1 (sobolevDeriv a 1 1 v), (Bstarφ a).toLp 2 (μ := volume)⟫_ℂ) +
      ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) v),
        Cstarφ.toLp 2 (μ := volume)⟫_ℂ := fun v ↦ by
    congr 1
    · congr 1
      · congr 1
        · rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [φ.coeFn_toLp 2 volume] with x hx; rw [hx]
        · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(dGφ a b).coeFn_toLp 2 volume] with x hx; rw [hx, hdGφ_apply]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Bstarφ a).coeFn_toLp 2 volume] with x hx
        rw [hx]; simp [Bstarφ, mulSchwartz_apply, ContinuousLinearMap.adjoint_inner_right]
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Cstarφ.coeFn_toLp 2 volume] with x hx
      rw [hx]; simp [Cstarφ, mulSchwartz_apply, ContinuousLinearMap.adjoint_inner_right]
  refine Eq.trans ?_ (hrhs_eq u).symm
  have hcont_lhs : Continuous (fun v : SobolevH m V 1 1 ↦
      ⟪sobolevBesselToZero (-1) 1
          (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 v),
        sobolevBesselToZero 1 1 (schwartzFourierToSobolevH 1 1 φ)⟫_ℂ) := by
    let T : SobolevH m V 1 1 →L[ℂ] SobolevH m V 0 1 :=
      (sobolevBesselToZero (-1) 1).toLinearIsometry.toContinuousLinearMap.comp
        ((globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1).comp
          (sobolevEmbed 1 ((-1 : ℤ) + 2) (by omega) (lam := 1)))
    have hTeq : (fun v : SobolevH m V 1 1 ↦
        sobolevBesselToZero (-1) 1
          (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 v)) = T := by
      ext1 v
      exact congrArg (fun z ↦ sobolevBesselToZero (-1) 1
          (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 z))
        (sobolevH_ext_ae (sobolevEmbed_coeFn 1 ((-1 : ℤ) + 2) (by omega) v).symm)
    have hT_cont : Continuous (fun v : SobolevH m V 1 1 ↦
        sobolevBesselToZero (-1) 1
          (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 v)) := by
      rw [hTeq]; exact T.continuous
    exact hT_cont.inner continuous_const
  have hcont_rhs := continuous_weak_elliptic_rhs
    (fun v ↦ sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) v))
    ((sobolevToL2 m V 1).continuous.comp (sobolevEmbed 1 0 (by omega) (lam := 1)).continuous)
    (fun a v ↦ sobolevToL2 m V 1 (sobolevDeriv a 1 1 v))
    continuous_sobolevToL2_sobolevDeriv1
    (φ.toLp 2 (μ := volume)) (Cstarφ.toLp 2 (μ := volume))
    (fun a b ↦ (dGφ a b).toLp 2 (μ := volume)) (fun a ↦ (Bstarφ a).toLp 2 (μ := volume))
  refine DenseRange.induction_on (schwartzFourierToSobolevH_denseRange 1 1) u
    (isClosed_eq hcont_lhs hcont_rhs) fun h ↦ ?_
  rw [← hrhs_eq (schwartzFourierToSobolevH 1 1 h)]
  exact inner_globalizedEllipticOp_neg_one_schwartz hU L x₀ χ hχ_cd hχ_supp hχ_sub h φ

/-- Bridge from weak `H^1` solution `IsWeakEllipticSol L u f` to an exact equation in `H^{-1}_1`
after multiplying by a cutoff `ψ` supported inside `{χ = 1}`. -/
lemma weak_sol_globalized_eq {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) (x₀ : EucSpace m)
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (ψ : EucSpace m → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ U)
    (hχ_one : ∀ x ∈ tsupport ψ, χ =ᶠ[𝓝 x] 1)
    {u : SobolevH m V 1 1} {f : EucSpace m → V} (hf_cd : ContDiffOn ℝ ∞ f U)
    (hsol : IsWeakEllipticSol L u f) :
    sobolevMul (scalarMulOp V (fun x ↦ (ψ x : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hψ_cd))
        (scalarMulOp_hasCompactSupport (hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0])))
        (-1) 1
        (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub (-1) 1 u) =
      sobolevEmbed 0 (-1) (by omega) (lam := 1)
        (sobolevMul (scalarMulOp V (fun x ↦ (ψ x : ℂ)))
            (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hψ_cd))
            (scalarMulOp_hasCompactSupport (hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0])))
            0 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) +
          ccInfToSobolevH 0 1 (fun x ↦ ψ x • f x)
            (contDiff_smul_of_tsupport_subset_open hU hψ_cd hψ_sub hf_cd)
            (hasCompactSupport_smul_right hψ_supp f)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let Jneg := sobolevBesselToZero (m := m) (V := V) (-1) 1
  let Jpos := sobolevBesselToZero (m := m) (V := V) 1 1
  have hψC_cd : ContDiff ℝ ∞ (fun x : EucSpace m ↦ (ψ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ_cd
  have hψC_supp : HasCompactSupport (fun x : EucSpace m ↦ (ψ x : ℂ)) :=
    hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0])
  apply Jneg.injective
  apply ext_inner_right ℂ
  have hdense : DenseRange (fun g : 𝓢(EucSpace m, V) ↦
      Jpos (schwartzFourierToSobolevH 1 1 g)) :=
    Jpos.surjective.denseRange.comp (schwartzFourierToSobolevH_denseRange 1 1) Jpos.continuous
  intro v
  refine DenseRange.induction_on hdense v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    fun g ↦ ?_
  have hadj : (fun x : EucSpace m ↦
      ContinuousLinearMap.adjoint (scalarMulOp V (fun y ↦ (ψ y : ℂ)) x)) =
      scalarMulOp V (fun y ↦ (ψ y : ℂ)) := by
    ext1 x
    apply ContinuousLinearMap.ext; intro w
    apply ext_inner_left ℂ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [scalarMulOp, smul_apply, ContinuousLinearMap.id_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [inner_sobolevBesselToZero_sobolevMul_neg_one]
  rw [sobolevMul_congr hadj _ _ (scalarMulOp_contDiff hψC_cd)
    (scalarMulOp_hasCompactSupport hψC_supp), sobolevMul_schwartzFourier]
  let φS : 𝓢(EucSpace m, V) := mulSchwartz (scalarMulOp V (fun x ↦ (ψ x : ℂ)))
    (scalarMulOp_contDiff hψC_cd) (scalarMulOp_hasCompactSupport hψC_supp) g
  have hφS_apply : ∀ x, φS x = (ψ x : ℂ) • g x := fun x ↦ by
    simp [φS, mulSchwartz_apply, scalarMulOp]
  have hφS_supp : HasCompactSupport (φS : EucSpace m → V) :=
    hψ_supp.mono fun x hx h0 ↦ hx (by simp [hφS_apply, h0])
  have hφS_tsupp : tsupport (φS : EucSpace m → V) ⊆ tsupport ψ :=
    closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [hφS_apply, h0]))
      isClosed_closure
  have hφS_sub : tsupport (φS : EucSpace m → V) ⊆ U := hφS_tsupp.trans hψ_sub
  rw [inner_sobolevBesselToZero_globalizedEllipticOp_neg_one,
    inner_sobolevBesselToZero_sobolevEmbed_zero_neg_one]
  -- Match the globalized coefficients with `L`'s coefficients on `tsupport φS`:
  have hG_match : ∀ a b : Fin m,
      ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
        (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
          eucPartial a (φS : EucSpace m → V) x +
        ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φS x)⟫_ℂ =
      ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
        ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a (φS : EucSpace m → V) x +
        ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φS x⟫_ℂ := fun a b ↦ by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (φS : EucSpace m → V)
    · have hχev : χ =ᶠ[𝓝 x] 1 := hχ_one x (hφS_tsupp hx)
      have hχx : χ x = 1 := hχev.eq_of_nhds
      have hGev : (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) =ᶠ[𝓝 x]
          (fun y ↦ L.Ginv y a b - L.Ginv x₀ a b) := by
        filter_upwards [hχev] with y hy; simp [hy]
      have hdG : eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x =
          eucPartial a (fun y ↦ L.Ginv y a b) x := by
        rw [eucPartial, eucPartial, hGev.fderiv_eq]
        have hd : HasFDerivAt (fun y ↦ L.Ginv y a b) (fderiv ℝ (fun y ↦ L.Ginv y a b) x) x :=
          (((L.Ginv_smooth a b).contDiffAt (hU.mem_nhds (hφS_sub hx))).differentiableAt
            (by simp)).hasFDerivAt
        have hsub : HasFDerivAt (fun y ↦ L.Ginv y a b - L.Ginv x₀ a b)
            (fderiv ℝ (fun y ↦ L.Ginv y a b) x - 0) x :=
          hd.sub (hasFDerivAt_const (L.Ginv x₀ a b) x)
        rw [hsub.fderiv, sub_zero]
      simp [hχx, hdG]
    · have hev : (φS : EucSpace m → V) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have h0 : φS x = 0 := hev.eq_of_nhds
      have hd0 : eucPartial a (φS : EucSpace m → V) x = 0 := by simp [eucPartial, hev.fderiv_eq]
      simp [h0, hd0]
  have hB_match : ∀ a : Fin m,
      ∫ x, ⟪(χ x • L.B a x) (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φS x⟫_ℂ =
      ∫ x, ⟪L.B a x (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φS x⟫_ℂ := fun a ↦ by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (φS : EucSpace m → V)
    · have hχx : χ x = 1 := (hχ_one x (hφS_tsupp hx)).eq_of_nhds
      simp [hχx]
    · have h0 : φS x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hC_match :
      ∫ x, ⟪(χ x • L.C x)
        (sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x), φS x⟫_ℂ =
      ∫ x, ⟪L.C x
        (sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x), φS x⟫_ℂ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (φS : EucSpace m → V)
    · have hχx : χ x = 1 := (hχ_one x (hφS_tsupp hx)).eq_of_nhds
      simp [hχx]
    · have h0 : φS x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hG_sum :
      (∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
          (((L.Ginv x₀ a b + χ x * (L.Ginv x a b - L.Ginv x₀ a b) : ℝ) : ℂ) •
            eucPartial a (φS : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ χ y * (L.Ginv y a b - L.Ginv x₀ a b)) x : ℝ) : ℂ) • φS x)⟫_ℂ) =
      ∑ a : Fin m, ∑ b : Fin m,
        ∫ x, ⟪sobolevToL2 m V 1 (sobolevDeriv b 1 1 u) x,
          ((L.Ginv x a b : ℝ) : ℂ) • eucPartial a (φS : EucSpace m → V) x +
          ((eucPartial a (fun y ↦ L.Ginv y a b) x : ℝ) : ℂ) • φS x⟫_ℂ :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hG_match a b
  have hB_sum :
      (∑ a : Fin m,
        ∫ x, ⟪(χ x • L.B a x) (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φS x⟫_ℂ) =
      ∑ a : Fin m,
        ∫ x, ⟪L.B a x (sobolevToL2 m V 1 (sobolevDeriv a 1 1 u) x), φS x⟫_ℂ :=
    Finset.sum_congr rfl fun a _ ↦ hB_match a
  rw [hG_sum, hB_sum, hC_match]
  have hweak := hsol (φS : EucSpace m → V) (φS.smooth ⊤) hφS_supp hφS_sub
  rw [add_assoc (∫ x, ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x, φS x⟫_ℂ),
    add_assoc (∫ x, ⟪sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x, φS x⟫_ℂ),
    hweak]
  rw [map_add, inner_add_left, L2.inner_def, L2.inner_def, sobolevToL2_ccInfToSobolevH]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [sobolevToL2_sobolevMul_zero_ae (scalarMulOp V (fun x ↦ (ψ x : ℂ)))
      (scalarMulOp_contDiff hψC_cd) (scalarMulOp_hasCompactSupport hψC_supp) 1
      (sobolevEmbed 1 0 (by omega) (lam := 1) u), g.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, hφS_apply]
    simp only [scalarMulOp, smul_apply, ContinuousLinearMap.id_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · refine integral_congr_ae ?_
    filter_upwards [((hasCompactSupport_smul_right hψ_supp f).toSchwartzMap
        (contDiff_smul_of_tsupport_subset_open hU hψ_cd hψ_sub hf_cd)).coeFn_toLp 2 volume,
      g.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, HasCompactSupport.toSchwartzMap_toFun, hφS_apply]
    change ⟪f x, (ψ x : ℂ) • g x⟫_ℂ = ⟪(ψ x : ℂ) • f x, g x⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma sobolevEmbed_apply_comp {s t r : ℤ} (hrt : r ≤ t) (hts : t ≤ s) {lam : ℝ}
    (u : SobolevH m V s lam) :
    sobolevEmbed t r hrt (lam := lam) (sobolevEmbed s t hts (lam := lam) u) =
      sobolevEmbed s r (hrt.trans hts) (lam := lam) u :=
  congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V r lam ↦ T u)
    (sobolevEmbed_comp hrt hts)

private lemma sobolevMul_scalar_comp_eq_left {ψ η : EucSpace m → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_one : ∀ x, ψ x ≠ 0 → η x = 1) (s : ℤ) (lam : ℝ) (u : SobolevH m V s lam) :
    sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) s lam
        (sobolevMul (scalarMulOp V η) (scalarMulOp_contDiff hη_cd)
          (scalarMulOp_hasCompactSupport hη_supp) s lam u) =
      sobolevMul (scalarMulOp V ψ) (scalarMulOp_contDiff hψ_cd)
        (scalarMulOp_hasCompactSupport hψ_supp) s lam u := by
  have hcomp := congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V s lam ↦ T u)
    (sobolevMul_comp_sobolevMul (scalarMulOp V ψ) (scalarMulOp V η)
      (scalarMulOp_contDiff hψ_cd) (scalarMulOp_hasCompactSupport hψ_supp)
      (scalarMulOp_contDiff hη_cd) (scalarMulOp_hasCompactSupport hη_supp) s lam)
  have hfun : (fun x ↦ (scalarMulOp V ψ x).comp (scalarMulOp V η x)) = scalarMulOp V ψ := by
    ext x v
    by_cases h0 : ψ x = 0
    · simp [scalarMulOp, h0]
    · simp [scalarMulOp, hη_one x h0]
  exact hcomp.trans (congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V s lam ↦ T u)
    (sobolevMul_congr hfun _ _ _ _ s lam))

private lemma sobolevEmbed_apply_sobolevMul {A : EucSpace m → (V →L[ℂ] V)}
    (hA_cd : ContDiff ℝ ∞ A) (hA_supp : HasCompactSupport A)
    {s t : ℤ} (hst : t ≤ s) (lam : ℝ) (u : SobolevH m V s lam) :
    sobolevEmbed s t hst (lam := lam) (sobolevMul A hA_cd hA_supp s lam u) =
      sobolevMul A hA_cd hA_supp t lam (sobolevEmbed s t hst (lam := lam) u) :=
  congrArg (fun T : SobolevH m V s lam →L[ℂ] SobolevH m V t lam ↦ T u)
    (sobolevEmbed_comp_sobolevMul A hA_cd hA_supp hst lam)

/-- Single induction step of the local bootstrap for a weak solution `IsWeakEllipticSol L u f`. -/
private lemma interior_elliptic_regularity_boot_step {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {x₀ : EucSpace m}
    (χ : EucSpace m → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hG₀ : ∀ v : Fin m → ℝ, c₀ * ∑ i, (v i) ^ 2 ≤ ∑ a, ∑ b, v a * L.Ginv x₀ a b * v b)
    (hsmall : ∀ a b : Fin m, ∀ x : EucSpace m,
      |χ x * (L.Ginv x a b - L.Ginv x₀ a b)| ≤ (4 * ((m : ℝ) ^ 2 + 1) * max 1 c₀⁻¹)⁻¹)
    {u : SobolevH m V 1 1} {f : EucSpace m → V} (hf_cd : ContDiffOn ℝ ∞ f U)
    (hsol : IsWeakEllipticSol L u f)
    (η ψ : EucSpace m → ℝ)
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U)
    (hχ_one : ∀ x ∈ tsupport ψ, χ =ᶠ[𝓝 x] 1)
    (hη_one : ∀ x ∈ tsupport ψ, η =ᶠ[𝓝 x] 1)
    (k : ℕ) (vk : SobolevH m V ((k : ℤ) + 1) 1)
    (hvk : sobolevEmbed ((k : ℤ) + 1) 1 (by omega) (lam := 1) vk =
      sobolevMul (scalarMulOp V (fun x ↦ (η x : ℂ)))
        (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hη_cd))
        (scalarMulOp_hasCompactSupport (hη_supp.mono fun x hx h0 ↦ hx (by simp [h0]))) 1 1 u) :
    ∃ vnext : SobolevH m V (((k + 1 : ℕ) : ℤ) + 1) 1,
      sobolevEmbed (((k + 1 : ℕ) : ℤ) + 1) 1 (by omega) (lam := 1) vnext =
        sobolevMul (scalarMulOp V (fun x ↦ (ψ x : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp hψ_cd))
          (scalarMulOp_hasCompactSupport
            (hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))) 1 1 u := by
  let t : ℤ := (k : ℤ) - 1
  let vk_t : SobolevH m V (t + 2) 1 :=
    sobolevEmbed ((k : ℤ) + 1) (t + 2) (by omega) (lam := 1) vk
  let ψC : EucSpace m → ℂ := fun x ↦ (ψ x : ℂ)
  let ηC : EucSpace m → ℂ := fun x ↦ (η x : ℂ)
  have hψC_cd : ContDiff ℝ ∞ ψC := Complex.ofRealCLM.contDiff.comp hψ_cd
  have hψC_supp : HasCompactSupport ψC := hψ_supp.mono fun x hx h0 ↦ hx (by simp [ψC, h0])
  have hηC_cd : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη_cd
  have hηC_supp : HasCompactSupport ηC := hη_supp.mono fun x hx h0 ↦ hx (by simp [ηC, h0])
  have hηC_one_pt : ∀ x, ψC x ≠ 0 → ηC x = 1 := fun x hx ↦ by
    have hmem : x ∈ tsupport ψ := subset_closure fun h0 ↦ hx (by simp [ψC, h0])
    simp [ηC, (hη_one x hmem).eq_of_nhds]
  have hηC_one_ev : ∀ x, ψC x ≠ 0 → ηC =ᶠ[𝓝 x] 1 := fun x hx ↦ by
    have hmem : x ∈ tsupport ψ := subset_closure fun h0 ↦ hx (by simp [ψC, h0])
    filter_upwards [hη_one x hmem] with y hy
    simp [ηC, hy]
  let f' : SobolevH m V (t + 1) 1 :=
    sobolevMul (scalarMulOp V ψC) (scalarMulOp_contDiff hψC_cd)
        (scalarMulOp_hasCompactSupport hψC_supp) (t + 1) 1
        (sobolevEmbed ((k : ℤ) + 1) (t + 1) (by omega) (lam := 1) vk) +
      ccInfToSobolevH (t + 1) 1 (fun x ↦ ψ x • f x)
        (contDiff_smul_of_tsupport_subset_open hU hψ_cd hψ_sub hf_cd)
        (hasCompactSupport_smul_right hψ_supp f)
  have hEq_step :
      sobolevMul (scalarMulOp V ψC) (scalarMulOp_contDiff hψC_cd)
          (scalarMulOp_hasCompactSupport hψC_supp) t 1
          (globalizedEllipticOp hU L x₀ χ hχ_cd hχ_supp hχ_sub t 1 vk_t) =
        sobolevEmbed (t + 1) t (by omega) (lam := 1) f' := by
    apply sobolevEmbed_injective t (-1) (by omega) (lam := 1)
    rw [sobolevEmbed_apply_sobolevMul]
    have hL_emb := congrArg (fun T ↦ T vk_t)
      (globalizedEllipticOp_comp_embed hU L x₀ χ hχ_cd hχ_supp hχ_sub
        (s := t) (t := -1) (by omega) 1)
    simp only [ContinuousLinearMap.comp_apply] at hL_emb
    rw [← hL_emb]
    have hvk_emb : sobolevEmbed (t + 2) ((-1 : ℤ) + 2) (by omega) (lam := 1) vk_t =
        sobolevMul (scalarMulOp V ηC) (scalarMulOp_contDiff hηC_cd)
          (scalarMulOp_hasCompactSupport hηC_supp) ((-1 : ℤ) + 2) 1
          (sobolevEmbed 1 ((-1 : ℤ) + 2) (by omega) (lam := 1) u) := by
      dsimp only [vk_t]
      rw [sobolevEmbed_apply_comp,
        ← sobolevEmbed_apply_comp (s := (k : ℤ) + 1) (t := 1) (r := (-1 : ℤ) + 2)
          (by omega) (by omega),
        hvk, sobolevEmbed_apply_sobolevMul]
    rw [hvk_emb]
    rw [sobolevMul_globalizedEllipticOp_sobolevMul_eq hU L x₀ χ hχ_cd hχ_supp hχ_sub
      ψC ηC hψC_cd hψC_supp hηC_cd hηC_supp hηC_one_ev (-1) 1
      (sobolevEmbed 1 ((-1 : ℤ) + 2) (by omega) (lam := 1) u)]
    have hu_emb : sobolevEmbed 1 ((-1 : ℤ) + 2) (by omega) (lam := 1) u = u :=
      sobolevH_ext_ae (sobolevEmbed_coeFn 1 ((-1 : ℤ) + 2) (by omega) u)
    rw [hu_emb]
    rw [weak_sol_globalized_eq hU L x₀ χ hχ_cd hχ_supp hχ_sub
      ψ hψ_cd hψ_supp hψ_sub hχ_one hf_cd hsol]
    rw [sobolevEmbed_apply_comp, ← sobolevEmbed_apply_comp (s := t + 1) (t := 0) (r := -1)
      (by omega) (by omega)]
    congr 1
    dsimp only [f']
    rw [map_add, sobolevEmbed_ccInfToSobolevH, sobolevEmbed_apply_sobolevMul]
    congr 1
    rw [sobolevEmbed_apply_comp,
      ← sobolevEmbed_apply_comp (s := (k : ℤ) + 1) (t := 1) (r := 0) (by omega) (by omega),
      hvk, sobolevEmbed_apply_sobolevMul,
      sobolevMul_scalar_comp_eq_left hψC_cd hψC_supp hηC_cd hηC_supp hηC_one_pt]
  obtain ⟨w, hw⟩ := interior_elliptic_regularity_step_local hU L χ hχ_cd hχ_supp hχ_sub
    hc₀ hG₀ hsmall ψC hψC_cd hψC_supp t vk_t f' hEq_step
  refine ⟨sobolevEmbed (t + 3) (((k + 1 : ℕ) : ℤ) + 1) (by omega) (lam := 1) w, ?_⟩
  rw [sobolevEmbed_apply_comp,
    ← sobolevEmbed_apply_comp (s := t + 3) (t := t + 2) (r := 1) (by omega) (by omega),
    hw, sobolevEmbed_apply_sobolevMul]
  dsimp only [vk_t]
  rw [sobolevEmbed_apply_comp, hvk,
    sobolevMul_scalar_comp_eq_left hψC_cd hψC_supp hηC_cd hηC_supp hηC_one_pt]

/-- Local `C^∞` representative on a ball around a point `x₀ ∈ U` for a weak `H^1` solution. -/
private lemma interior_elliptic_regularity_local {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {u : SobolevH m V 1 1} {f : EucSpace m → V}
    (hf_cd : ContDiffOn ℝ ∞ f U) (hsol : IsWeakEllipticSol L u f)
    {x₀ : EucSpace m} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, Metric.ball x₀ r ⊆ U ∧
      ∃ g : EucSpace m → V, ContDiff ℝ ∞ g ∧
        ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ r →
          sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x = g x := by
  obtain ⟨c₀, hc₀, hG₀⟩ := L.Ginv_pos x₀ hx₀
  set M₀ : ℝ := max 1 c₀⁻¹
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set tol : ℝ := (4 * ((m : ℝ) ^ 2 + 1) * M₀)⁻¹
  have htol_pos : 0 < tol := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hrad_ab : ∀ a b : Fin m, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ,
      |L.Ginv x a b - L.Ginv x₀ a b| ≤ tol := fun a b ↦ by
    have hcont := (L.Ginv_smooth a b).continuousOn.continuousAt (hU.mem_nhds hx₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont tol htol_pos
    exact ⟨δ, hδ_pos, fun x hx ↦ (hδ (Metric.mem_ball.mp hx)).le⟩
  choose δab hδab_pos hδab using hrad_ab
  have hr_ex : ∃ r > 0, Metric.closedBall x₀ (2 * r) ⊆ U ∧
      ∀ x ∈ Metric.closedBall x₀ (2 * r), ∀ a b : Fin m,
        |L.Ginv x a b - L.Ginv x₀ a b| ≤ tol := by
    by_cases hm0 : m = 0
    · refine ⟨r₁ / 3, by positivity, ?_, fun x _ a ↦ Fin.elim0 (hm0 ▸ a)⟩
      intro x hx
      apply hr₁_sub
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; linarith
    · have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
        have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
        exact Finset.univ_nonempty
      set δmin := Finset.univ.inf' hne fun p : Fin m × Fin m ↦ δab p.1 p.2
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_inf'_iff]; intro p _; exact hδab_pos p.1 p.2
      refine ⟨min (r₁ / 3) (δmin / 3), lt_min (by positivity) (by positivity), ?_,
        fun x hx a b ↦ ?_⟩
      · intro x hx
        apply hr₁_sub
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx
        have hle : min (r₁ / 3) (δmin / 3) ≤ r₁ / 3 := min_le_left _ _
        linarith
      · apply hδab a b x
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx
        have hle1 : min (r₁ / 3) (δmin / 3) ≤ δmin / 3 := min_le_right _ _
        have hle2 : δmin ≤ δab a b := Finset.inf'_le (f := fun p : Fin m × Fin m ↦ δab p.1 p.2)
          (Finset.mem_univ (a, b))
        linarith
  obtain ⟨r, hr_pos, hcb_sub, hosc⟩ := hr_ex
  -- Outer globalization bump `χb` equal to `1` on `closedBall x₀ r`:
  let χb : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr_pos, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (χb : EucSpace m → ℝ) := χb.contDiff
  have hχ_supp : HasCompactSupport (χb : EucSpace m → ℝ) := χb.hasCompactSupport
  have hχ_sub : tsupport (χb : EucSpace m → ℝ) ⊆ U := fun x hx ↦ by
    apply hcb_sub
    have h1 : x ∈ Metric.closedBall x₀ (3 * r / 2) := by
      simpa [χb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1 ⊢; linarith
  have hsmall : ∀ a b : Fin m, ∀ x : EucSpace m,
      |χb x * (L.Ginv x a b - L.Ginv x₀ a b)| ≤ (4 * ((m : ℝ) ^ 2 + 1) * max 1 c₀⁻¹)⁻¹ := by
    intro a b x
    by_cases hx : x ∈ Metric.closedBall x₀ (3 * r / 2)
    · rw [abs_mul]
      have hχle : |χb x| ≤ 1 := by
        rw [abs_of_nonneg χb.nonneg]; exact χb.le_one
      have hcb : x ∈ Metric.closedBall x₀ (2 * r) := by
        rw [Metric.mem_closedBall] at hx ⊢; linarith
      exact (mul_le_mul_of_nonneg_right hχle (abs_nonneg _)).trans
        (by rw [one_mul]; exact hosc x hcb a b)
    · have h0 : χb x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        simpa [χb, ContDiffBump.tsupport_eq] using hx
      rw [h0, zero_mul, abs_zero]
      exact htol_pos.le
  -- Nested sequence of smooth bumps `ηb k` shrinking toward `closedBall x₀ (r / 4)`:
  let ηb : ℕ → ContDiffBump x₀ := fun k ↦
    ⟨r / 4 + r / (4 * (2 : ℝ) ^ k), r / 4 + 3 * r / (8 * (2 : ℝ) ^ k),
      by positivity, by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlt : r / (4 * (2 : ℝ) ^ k) < 3 * r / (8 * (2 : ℝ) ^ k) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith⟩
  have hη_tsupp : ∀ k, tsupport (ηb k : EucSpace m → ℝ) ⊆ Metric.ball x₀ r := fun k x hx ↦ by
    have h1 : x ∈ Metric.closedBall x₀ (r / 4 + 3 * r / (8 * (2 : ℝ) ^ k)) := by
      simpa [ηb, ContDiffBump.tsupport_eq] using hx
    rw [Metric.mem_closedBall] at h1
    rw [Metric.mem_ball]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hdiv : 3 * r / (8 * (2 : ℝ) ^ k) ≤ 3 * r / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have hη_subU : ∀ k, tsupport (ηb k : EucSpace m → ℝ) ⊆ U := fun k x hx ↦
    hcb_sub (by
      have h1 := hη_tsupp k hx
      rw [Metric.mem_ball] at h1; rw [Metric.mem_closedBall]; linarith)
  have hχ_one_η : ∀ k, ∀ x ∈ tsupport (ηb k : EucSpace m → ℝ), (χb : EucSpace m → ℝ) =ᶠ[𝓝 x] 1 :=
    fun k x hx ↦ by
      have hball : x ∈ Metric.ball x₀ r := hη_tsupp k hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
      exact χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hη_nest : ∀ k, ∀ x ∈ tsupport (ηb (k + 1) : EucSpace m → ℝ),
      (ηb k : EucSpace m → ℝ) =ᶠ[𝓝 x] 1 := fun k x hx ↦ by
    have h1 : x ∈ Metric.closedBall x₀ (r / 4 + 3 * r / (8 * (2 : ℝ) ^ (k + 1))) := by
      simpa [ηb, ContDiffBump.tsupport_eq] using hx
    have hball : x ∈ Metric.ball x₀ (r / 4 + r / (4 * (2 : ℝ) ^ k)) := by
      rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt : 3 * r / (8 * (2 : ℝ) ^ (k + 1)) < r / (4 * (2 : ℝ) ^ k) := by
        rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
    exact (ηb k).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  -- Inductive bootstrap via `interior_elliptic_regularity_boot_step`:
  have hboot : ∀ k : ℕ, ∃ v : SobolevH m V ((k : ℤ) + 1) 1,
      sobolevEmbed ((k : ℤ) + 1) 1 (by omega) (lam := 1) v =
        sobolevMul (scalarMulOp V (fun x ↦ ((ηb k x : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp (ηb k).contDiff))
          (scalarMulOp_hasCompactSupport
            ((ηb k).hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [h0]))) 1 1 u := by
    intro k
    induction k with
    | zero =>
      refine ⟨sobolevMul (scalarMulOp V (fun x ↦ ((ηb 0 x : ℝ) : ℂ)))
          (scalarMulOp_contDiff (Complex.ofRealCLM.contDiff.comp (ηb 0).contDiff))
          (scalarMulOp_hasCompactSupport
            ((ηb 0).hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [h0]))) 1 1 u, ?_⟩
      change sobolevEmbed 1 1 le_rfl (lam := 1) _ = _
      rw [sobolevEmbed_refl]; rfl
    | succ k ih =>
      obtain ⟨vk, hvk⟩ := ih
      exact interior_elliptic_regularity_boot_step hU L χb hχ_cd hχ_supp hχ_sub
        hc₀ hG₀ hsmall hf_cd hsol (ηb k) (ηb (k + 1))
        (ηb k).contDiff (ηb k).hasCompactSupport
        (ηb (k + 1)).contDiff (ηb (k + 1)).hasCompactSupport (hη_subU (k + 1))
        (hχ_one_η (k + 1)) (hη_nest k) k vk hvk
  -- Final cutoff `ψinf` supported inside `closedBall x₀ (r / 4)` where ALL `ηb k ≡ 1`:
  let ψinf : ContDiffBump x₀ := ⟨r / 8, r / 4, by positivity, by linarith⟩
  let ψinfC : EucSpace m → ℂ := fun x ↦ ((ψinf x : ℝ) : ℂ)
  have hψinf_cd : ContDiff ℝ ∞ ψinfC := Complex.ofRealCLM.contDiff.comp ψinf.contDiff
  have hψinf_supp : HasCompactSupport ψinfC :=
    ψinf.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [ψinfC, h0])
  let u_cut : SobolevH m V 0 1 :=
    sobolevMul (scalarMulOp V ψinfC) (scalarMulOp_contDiff hψinf_cd)
      (scalarMulOp_hasCompactSupport hψinf_supp) 0 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u)
  have hall_H : ∀ s : ℕ, ∃ v : SobolevH m V (s : ℤ) 1,
      sobolevEmbed (s : ℤ) 0 (Int.natCast_nonneg s) (lam := 1) v = u_cut := fun s ↦ by
    obtain ⟨vs, hvs⟩ := hboot s
    refine ⟨sobolevEmbed ((s : ℤ) + 1) (s : ℤ) (by omega) (lam := 1)
      (sobolevMul (scalarMulOp V ψinfC) (scalarMulOp_contDiff hψinf_cd)
        (scalarMulOp_hasCompactSupport hψinf_supp) ((s : ℤ) + 1) 1 vs), ?_⟩
    rw [sobolevEmbed_apply_comp, sobolevEmbed_apply_sobolevMul,
      ← sobolevEmbed_apply_comp (s := (s : ℤ) + 1) (t := 1) (r := 0) (by omega) (by omega),
      hvs, sobolevEmbed_apply_sobolevMul]
    exact sobolevMul_scalar_comp_eq_left hψinf_cd hψinf_supp
      (Complex.ofRealCLM.contDiff.comp (ηb s).contDiff)
      ((ηb s).hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [h0]))
      (fun x hx ↦ by
        have hx_cb : x ∈ Metric.closedBall x₀ (r / 4) := by
          have hmem : x ∈ tsupport (ψinf : EucSpace m → ℝ) :=
            subset_closure fun h0 ↦ hx (by simp [ψinfC, h0])
          simpa [ψinf, ContDiffBump.tsupport_eq] using hmem
        have h1s : ηb s x = 1 := (ηb s).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall] at hx_cb ⊢
          have hpos : (0 : ℝ) < r / (4 * (2 : ℝ) ^ s) := by positivity
          dsimp only [ηb]
          linarith)
        simp [h1s]) 0 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u)
  obtain ⟨g, hg_cd, hg_ae⟩ := contDiff_infty_of_forall_sobolevH (sobolevToL2 m V 1 u_cut)
    fun s ↦ by
      obtain ⟨v, hv⟩ := hall_H s
      exact ⟨v, congrArg (sobolevToL2 m V 1) hv⟩
  refine ⟨r / 8, by positivity, fun x hx ↦ hcb_sub (by
    rw [Metric.mem_ball] at hx; rw [Metric.mem_closedBall]; linarith), g, hg_cd, ?_⟩
  filter_upwards [hg_ae, sobolevToL2_sobolevMul_zero_ae (scalarMulOp V ψinfC)
    (scalarMulOp_contDiff hψinf_cd) (scalarMulOp_hasCompactSupport hψinf_supp) 1
    (sobolevEmbed 1 0 (by omega) (lam := 1) u)] with x hgx hmulx hxball
  have hψ1 : ψinf x = 1 := ψinf.one_of_mem_closedBall (Metric.ball_subset_closedBall hxball)
  have hmul_eq : sobolevToL2 m V 1 u_cut x =
      sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x := by
    rw [hmulx]; simp [scalarMulOp, ψinfC, hψ1]
  exact hmul_eq.symm.trans hgx

/-- **Interior `C^∞` Elliptic Regularity Theorem**: every weak `H^1` solution `u` of `L u = f` on
an open set `U ⊆ ℝ^m` with `f ∈ C^∞(U, V)` agrees a.e. on `U` with a `C^∞(U, V)` function `g`. -/
theorem interior_elliptic_regularity_infty {U : Set (EucSpace m)} (hU : IsOpen U)
    (L : ScalarEllipticData m V U) {u : SobolevH m V 1 1} {f : EucSpace m → V}
    (hf_cd : ContDiffOn ℝ ∞ f U) (hsol : IsWeakEllipticSol L u f) :
    ∃ g : EucSpace m → V, ContDiffOn ℝ ∞ g U ∧
      ∀ᵐ x ∂volume, x ∈ U →
        sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u) x = g x := by
  let u₀ : Lp V 2 (volume : Measure (EucSpace m)) :=
    sobolevToL2 m V 1 (sobolevEmbed 1 0 (by omega) (lam := 1) u)
  -- Glue local smooth representatives over a countable open cover of `U`:
  choose rLoc hrLoc_pos hrLoc_sub gLoc hgLoc_cd hgLoc_ae using fun p : U ↦
    interior_elliptic_regularity_local hU L hf_cd hsol p.property
  let B : U → Set (EucSpace m) := fun p ↦ Metric.ball p.val (rLoc p)
  have hB_open : ∀ p : U, IsOpen (B p) := fun _ ↦ Metric.isOpen_ball
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable B hB_open
  have hU_eq : U = ⋃ p ∈ T, B p := by
    rw [hT_union]
    ext x
    simp only [Set.mem_iUnion, B]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, Metric.mem_ball_self (hrLoc_pos ⟨x, hx⟩)⟩,
      fun ⟨p, hp⟩ ↦ hrLoc_sub p hp⟩
  have hT_ae : ∀ᵐ x ∂volume, ∀ p ∈ T, x ∈ B p → u₀ x = gLoc p x :=
    (ae_ball_iff hT_count).mpr fun p _ ↦ hgLoc_ae p
  -- On every pairwise overlap `B p ∩ B q`, continuous functions agreeing a.e. agree everywhere:
  have hoverlap : ∀ p ∈ T, ∀ q ∈ T, ∀ x ∈ B p ∩ B q, gLoc p x = gLoc q x := by
    intro p hp q hq x hx
    by_contra hne
    let W : Set (EucSpace m) := {y ∈ B p ∩ B q | gLoc p y ≠ gLoc q y}
    have hW_open : IsOpen W :=
      ((hB_open p).inter (hB_open q)).inter
        (isClosed_eq (hgLoc_cd p).continuous (hgLoc_cd q).continuous).isOpen_compl
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hx, hne⟩
    have hW_zero : volume W = 0 := by
      refine measure_mono_null (t := {y | ¬ (∀ r ∈ T, y ∈ B r → u₀ y = gLoc r y)}) ?_
        (ae_iff.mp hT_ae)
      intro y ⟨⟨hyp, hyq⟩, hyne⟩ hall
      exact hyne ((hall p hp hyp).symm.trans (hall q hq hyq))
    exact hW_pos.ne' hW_zero
  -- Define the glued function `g : EucSpace m → V`:
  classical
  let g : EucSpace m → V := fun x ↦
    if hx : ∃ p ∈ T, x ∈ B p then gLoc hx.choose x else 0
  have hg_eq_on : ∀ p ∈ T, ∀ x ∈ B p, g x = gLoc p x := fun p hp x hx ↦ by
    have hex : ∃ q ∈ T, x ∈ B q := ⟨p, hp, hx⟩
    dsimp only [g]
    simp only [hex, dite_true]
    exact hoverlap hex.choose hex.choose_spec.1 p hp x ⟨hex.choose_spec.2, hx⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hxU
    rw [hU_eq, Set.mem_iUnion₂] at hxU
    obtain ⟨p, hp, hxp⟩ := hxU
    have hev : g =ᶠ[𝓝 x] gLoc p := by
      filter_upwards [(hB_open p).mem_nhds hxp] with y hy
      exact hg_eq_on p hp y hy
    exact ((hgLoc_cd p).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · filter_upwards [hT_ae] with x hx hxU
    rw [hU_eq, Set.mem_iUnion₂] at hxU
    obtain ⟨p, hp, hxp⟩ := hxU
    rw [hg_eq_on p hp x hxp]
    exact hx p hp hxp

end InnerAndNorm

end HodgeConjecture.Cohomology
