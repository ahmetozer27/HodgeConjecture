/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.PoincareMayerVietoris
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Phase 21, Module 1: Hermitian-Projector Euclidean Embedding & Finite Good Covers on All Smooth
# Projective Varieties

This module proves the **Universal Finite Good-Cover Theorem** and the **Unconditional Full `C^∞`
de Rham Isomorphism** for **EVERY** smooth projective variety `X / Spec ℂ`:

1. **Global Hermitian-Projector Embedding of `ℙ^N_ℂ(ℂ)` into Euclidean Space**
   (`projSpaceHermitianEmbed`):
   - Maps `[v] ∈ ℙ^N_ℂ(ℂ)` to the rank-1 Hermitian orthogonal projector
     `π([v])_{j,k} = (v_j * conj(v_k)) / (∑_c |v_c|²)` in
     `projSpaceEmbedSpace N := PiLp 2 (fun _ : Fin (N + 1) × Fin (N + 1) ↦ ℂ)`.
   - Proves exact chart formula (`projSpaceHermitianEmbed_apply_chart`), injectivity
     (`projSpaceHermitianEmbed_injective`), continuity (`continuous_projSpaceHermitianEmbed`),
     closed embedding (`isClosedEmbedding_projSpaceHermitianEmbed`), global `C^∞` smoothness in
     every affine chart (`projSpaceHermitianEmbed_contDiffOn_chart`), and injectivity of the real
     differential at every point (`projSpaceHermitianEmbed_fderiv_injective`) via an explicit
     smooth left inverse.
2. **Global Smooth Closed Immersion of Every Smooth Projective `X(ℂ)` into Euclidean Space**
   (`smoothProjectiveEuclideanEmbed`):
   - Composes any `e : ProjectiveEmbedding toSpecC` with `projSpaceHermitianEmbed` to obtain a
     topological closed embedding (`isClosedEmbedding_smoothProjectiveEuclideanEmbed`) that is
     locally `C^∞` (`smoothProjectiveEuclideanEmbed_contDiffAt`) with injective real differential
     (`smoothProjectiveEuclideanEmbed_fderiv_injective`) in every chart of
     `smoothProjectiveChartedSpace d toSpecC`.
3. **Second-Derivative Hessian Convexity & Finite Convex-Ball Good Cover**
   (`exists_goodCover_smoothProjective`):
   - Proves `convexOn_norm_sq_sub_of_hessian` via Mathlib's `convexOn_of_deriv2_nonneg` on line
     segments `γ(t) = u₀ + t • (u₁ - u₀)`.
   - Constructs local convex-ball charts (`exists_local_convex_ball_chart`) around every point
     `x ∈ X(ℂ)` and extracts a finite Euclidean-ball cover whose nonempty finite intersections are
     diffeomorphic to nonempty convex open subsets of `Fin d → ℂ`, hence smoothly contractible to
     `PUnit.{u + 1}` (`exists_goodCover_smoothProjective`).
4. **Unconditional Full `C^∞` de Rham Isomorphism for Every Smooth Projective `X / Spec ℂ`**:
   - Plugs `exists_goodCover_smoothProjective` into `PoincareMayerVietoris`'s good-cover machinery
     to export `smoothProjective_cinfDeRhamToSmoothSingular_bijective`,
     `smoothProjective_singularToSmoothSingular_bijective`, `smoothProjective_deRhamIso`, and
     `SmoothProjectiveHodgePackage.exists_goodCover` / `SmoothProjectiveHodgePackage.deRhamIso`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace
open Set Filter Function
open scoped Manifold ContDiff BigOperators RealInnerProductSpace LinearAlgebra.Projectivization

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: ℙ^N_ℂ(ℂ) İçin Global Hermit Projektör Öklid Gömülmesi ===

/-- Real Euclidean ambient space `M_{N+1}(ℂ) ≅ ℝ^{2(N+1)²}` equipped with the Frobenius (Hilbert–
Schmidt) `L²` inner product. -/
abbrev projSpaceEmbedSpace (N : ℕ) :=
  PiLp 2 (fun _ : Fin (N + 1) × Fin (N + 1) ↦ ℂ)

/-- Continuous `ℝ`-linear equivalence identifying `projSpaceEmbedSpace N` with the coordinate space
`Fin (N + 1) × Fin (N + 1) → ℂ`. -/
def projSpaceEmbedCLE (N : ℕ) :
    projSpaceEmbedSpace N ≃L[ℝ] (Fin (N + 1) × Fin (N + 1) → ℂ) :=
  { WithLp.linearEquiv 2 ℝ (Fin (N + 1) × Fin (N + 1) → ℂ) with
    continuous_toFun := PiLp.continuous_ofLp 2 _
    continuous_invFun := PiLp.continuous_toLp 2 _ }

@[simp]
lemma projSpaceEmbedCLE_apply (N : ℕ) (M : projSpaceEmbedSpace N) :
    projSpaceEmbedCLE N M = WithLp.equiv 2 (Fin (N + 1) × Fin (N + 1) → ℂ) M :=
  rfl

@[simp]
lemma projSpaceEmbedCLE_symm_apply (N : ℕ) (f : Fin (N + 1) × Fin (N + 1) → ℂ) :
    (projSpaceEmbedCLE N).symm f = (WithLp.equiv 2 (Fin (N + 1) × Fin (N + 1) → ℂ)).symm f :=
  rfl

/-- Hermitian rank-1 orthogonal projector embedding on `ComplexProjectiveSpace N = ℂℙ^N`:
`[v] ↦ ((v_j * conj(v_k)) / (∑_c |v_c|²))_{j,k}`. -/
def cpnHermitianProj (N : ℕ) : ComplexProjectiveSpace N → projSpaceEmbedSpace N :=
  Projectivization.lift
    (fun v ↦
      (WithLp.equiv 2 (Fin (N + 1) × Fin (N + 1) → ℂ)).symm (fun p ↦
        (v.val p.1 * starRingEnd ℂ (v.val p.2)) /
          ((∑ c : Fin (N + 1), Complex.normSq (v.val c) : ℝ) : ℂ)))
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := by
        intro h0
        apply a.property
        rw [ht, h0, zero_smul]
      have hnt_pos : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht0
      have hntC : ((Complex.normSq t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hnt_pos.ne'
      congr 1
      funext p
      have ha : a.val = t • b.val := ht
      have hnum : a.val p.1 * starRingEnd ℂ (a.val p.2) =
          ((Complex.normSq t : ℝ) : ℂ) * (b.val p.1 * starRingEnd ℂ (b.val p.2)) := by
        rw [ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
        calc
          t * b.val p.1 * (starRingEnd ℂ t * starRingEnd ℂ (b.val p.2))
            = (t * starRingEnd ℂ t) * (b.val p.1 * starRingEnd ℂ (b.val p.2)) := by ring
          _ = ((Complex.normSq t : ℝ) : ℂ) * (b.val p.1 * starRingEnd ℂ (b.val p.2)) := by
              rw [Complex.mul_conj]
      have hden : ((∑ c : Fin (N + 1), Complex.normSq (a.val c) : ℝ) : ℂ) =
          ((Complex.normSq t : ℝ) : ℂ) *
            ((∑ c : Fin (N + 1), Complex.normSq (b.val c) : ℝ) : ℂ) := by
        have hsum : (∑ c : Fin (N + 1), Complex.normSq (a.val c)) =
            Complex.normSq t * ∑ c : Fin (N + 1), Complex.normSq (b.val c) := by
          rw [ha]
          exact euclideanNormSq_smul t b.val
        rw [hsum, Complex.ofReal_mul]
      rw [hnum, hden, mul_div_mul_left _ _ hntC])

/-- **Global Hermitian-Projector Embedding of `ℙ^N_ℂ(ℂ)` into Euclidean Space**:
sends `x ∈ ℙ^N_ℂ(ℂ)` to the rank-1 Hermitian orthogonal projector in `projSpaceEmbedSpace N`. -/
def projSpaceHermitianEmbed (N : ℕ) :
    ComplexPoints (projSpaceToSpecC.{u} N) → projSpaceEmbedSpace N :=
  fun x ↦ cpnHermitianProj N (projSpaceCanonicalHomeomorph.{u} N x)

/-- Exact formula for `projSpaceHermitianEmbed N` on the `i`-th standard affine chart
`(projSpaceOpenChart N i).symm w`. -/
theorem projSpaceHermitianEmbed_apply_chart (N : ℕ) (i : Fin (N + 1)) (w : Fin N → ℂ) :
    projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm w) =
      (WithLp.equiv 2 (Fin (N + 1) × Fin (N + 1) → ℂ)).symm (fun p ↦
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.1 *
          starRingEnd ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.2)) /
        ((∑ c : Fin (N + 1),
          Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) : ℝ) : ℂ)) := by
  let v : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [v] at this
  have hcanon :
      projSpaceCanonicalHomeomorph.{u} N ((projSpaceOpenChart.{u} N i).symm w) =
        Projectivization.mk ℂ v hv_ne := by
    rw [projSpaceOpenChart_symm_apply]
    exact (projComplexPointsEquiv.{u} N).apply_symm_apply (Projectivization.mk ℂ v hv_ne)
  dsimp only [projSpaceHermitianEmbed]
  rw [hcanon]
  rfl

/-- `cpnHermitianProj N` is injective on `ℂℙ^N`. -/
lemma cpnHermitianProj_injective (N : ℕ) : Function.Injective (cpnHermitianProj N) := by
  intro x y hxy
  induction x using Projectivization.ind with
  | h v hv =>
    induction y using Projectivization.ind with
    | h w hw =>
      have hcoord : ∀ p : Fin (N + 1) × Fin (N + 1),
          (v p.1 * starRingEnd ℂ (v p.2)) / ((euclideanNormSq v : ℝ) : ℂ) =
          (w p.1 * starRingEnd ℂ (w p.2)) / ((euclideanNormSq w : ℝ) : ℂ) := by
        intro p
        have h1 := congrArg (fun M ↦ projSpaceEmbedCLE N M p) hxy
        simpa [cpnHermitianProj, euclideanNormSq] using h1
      obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      have hnv : ((euclideanNormSq v : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (euclideanNormSq_pos hv).ne'
      have hnw : ((euclideanNormSq w : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (euclideanNormSq_pos hw).ne'
      have hvi_conj : starRingEnd ℂ (v i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hvi
      have hdiag : (v i * starRingEnd ℂ (v i)) / ((euclideanNormSq v : ℝ) : ℂ) ≠ 0 :=
        div_ne_zero (mul_ne_zero hvi hvi_conj) hnv
      have hwi : w i ≠ 0 := by
        intro h0
        have heq := hcoord (i, i)
        rw [h0, zero_mul, zero_div] at heq
        exact hdiag heq
      have hwi_conj : starRingEnd ℂ (w i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hwi
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v i / w i, ?_⟩
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have hratio : v j / v i = w j / w i := by
        have h1 : ((v j * starRingEnd ℂ (v i)) / ((euclideanNormSq v : ℝ) : ℂ)) /
            ((v i * starRingEnd ℂ (v i)) / ((euclideanNormSq v : ℝ) : ℂ)) =
            ((w j * starRingEnd ℂ (w i)) / ((euclideanNormSq w : ℝ) : ℂ)) /
            ((w i * starRingEnd ℂ (w i)) / ((euclideanNormSq w : ℝ) : ℂ)) := by
          rw [hcoord (j, i), hcoord (i, i)]
        rw [div_div_div_cancel_right₀ hnv, div_div_div_cancel_right₀ hnw,
          mul_div_mul_right _ _ hvi_conj, mul_div_mul_right _ _ hwi_conj] at h1
        exact h1
      have hvj : v j = (w j / w i) * v i := (div_eq_iff hvi).mp hratio
      rw [hvj]
      ring

/-- **Injectivity of `projSpaceHermitianEmbed`**. -/
theorem projSpaceHermitianEmbed_injective (N : ℕ) :
    Function.Injective (projSpaceHermitianEmbed.{u} N) :=
  (cpnHermitianProj_injective N).comp (projSpaceCanonicalHomeomorph.{u} N).injective

/-- Continuity of `cpnHermitianProj N` on `ℂℙ^N`. -/
lemma continuous_cpnHermitianProj (N : ℕ) : Continuous (cpnHermitianProj N) := by
  rw [Projectivization.continuous_iff]
  change Continuous (fun v : { w : Fin (N + 1) → ℂ // w ≠ 0 } ↦
    (projSpaceEmbedCLE N).symm (fun p ↦
      (v.val p.1 * starRingEnd ℂ (v.val p.2)) / ((euclideanNormSq v.val : ℝ) : ℂ)))
  refine (projSpaceEmbedCLE N).symm.continuous.comp (continuous_pi fun p ↦ ?_)
  have hden_ne : ∀ v : { w : Fin (N + 1) → ℂ // w ≠ 0 },
      ((euclideanNormSq v.val : ℝ) : ℂ) ≠ 0 := fun v ↦
    Complex.ofReal_ne_zero.mpr (euclideanNormSq_pos v.property).ne'
  refine Continuous.div ?_ ?_ hden_ne
  · exact ((continuous_apply p.1).comp continuous_subtypeVal).mul
      (Complex.continuous_conj.comp ((continuous_apply p.2).comp continuous_subtypeVal))
  · exact Complex.continuous_ofReal.comp
      ((continuous_euclideanNormSq N).comp continuous_subtypeVal)

/-- **Continuity of `projSpaceHermitianEmbed`**. -/
theorem continuous_projSpaceHermitianEmbed (N : ℕ) :
    Continuous (projSpaceHermitianEmbed.{u} N) :=
  (continuous_cpnHermitianProj N).comp (projSpaceCanonicalHomeomorph.{u} N).continuous

/-- **Closed Embedding Theorem for `projSpaceHermitianEmbed`**:
`ℙ^N_ℂ(ℂ)` embeds as a compact closed submanifold of Euclidean space `projSpaceEmbedSpace N`. -/
theorem isClosedEmbedding_projSpaceHermitianEmbed (N : ℕ) :
    IsClosedEmbedding (projSpaceHermitianEmbed.{u} N) :=
  (continuous_projSpaceHermitianEmbed.{u} N).isClosedEmbedding
    (projSpaceHermitianEmbed_injective.{u} N)

/-- Helper: the real `C^∞` smoothness of every coordinate `w ↦ insertNth i 1 w m`. -/
private lemma contDiff_real_insertNth_coord {N : ℕ} (i m : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦ (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w) m) :=
  ((contDiff_insertNth_coord i m).restrict_scalars ℝ).of_le (by simp)

/-- Helper: strict positivity of the Hermitian norm-squared denominator on an affine chart. -/
private lemma insertNth_normSq_sum_pos {N : ℕ} (i : Fin (N + 1)) (w : Fin N → ℂ) :
    0 < ∑ c : Fin (N + 1), Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) := by
  have hi : (1 : ℝ) ≤
      ∑ c : Fin (N + 1), Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) := by
    have hle := Finset.single_le_sum
      (f := fun c : Fin (N + 1) ↦
        Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c))
      (fun c _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
    simpa using hle
  linarith

/-- **Global `C^∞` Smoothness of `projSpaceHermitianEmbed` in Every Standard Affine Chart**. -/
theorem projSpaceHermitianEmbed_contDiffOn_chart (N : ℕ) (i : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦
      projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm w)) := by
  have hEq :
      (fun w : Fin N → ℂ ↦
        projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm w)) =
      fun w ↦ (projSpaceEmbedCLE N).symm (fun p ↦
        (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.1 *
          Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.2)) /
        (∑ c : Fin (N + 1),
          Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c *
            Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c))) := by
    funext w
    rw [projSpaceHermitianEmbed_apply_chart.{u} N i w]
    change (projSpaceEmbedCLE N).symm _ = (projSpaceEmbedCLE N).symm _
    congr 1
    funext p
    have hden :
        ((∑ c : Fin (N + 1),
          Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) : ℝ) : ℂ) =
        ∑ c : Fin (N + 1),
          Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c *
            Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact (Complex.mul_conj _).symm
    rw [hden]
    rfl
  rw [hEq]
  refine (projSpaceEmbedCLE N).symm.contDiff.comp (contDiff_pi.mpr fun p ↦ ?_)
  have hnum : ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦
      Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.1 *
        Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w p.2)) :=
    (contDiff_real_insertNth_coord i p.1).mul
      (Complex.conjCLE.contDiff.comp (contDiff_real_insertNth_coord i p.2))
  have hden : ContDiff ℝ ∞ (fun w : Fin N → ℂ ↦
      ∑ c : Fin (N + 1),
        Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c *
          Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c)) :=
    ContDiff.sum fun c _ ↦
      (contDiff_real_insertNth_coord i c).mul
        (Complex.conjCLE.contDiff.comp (contDiff_real_insertNth_coord i c))
  have hden_ne : ∀ w : Fin N → ℂ,
      (∑ c : Fin (N + 1),
        Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c *
          Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c)) ≠ 0 := by
    intro w
    have hden_eq :
        (∑ c : Fin (N + 1),
          Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c *
            Complex.conjCLE (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c)) =
        ((∑ c : Fin (N + 1),
          Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) w c) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact Complex.mul_conj _
    rw [hden_eq]
    exact Complex.ofReal_ne_zero.mpr (insertNth_normSq_sum_pos i w).ne'
  simp_rw [div_eq_mul_inv]
  refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
  exact hnum.contDiffAt.mul
    (((contDiffAt_inv ℂ (hden_ne w)).restrict_scalars ℝ).comp w hden.contDiffAt)

/-- **Injectivity of the Real Differential of `projSpaceHermitianEmbed` in Every Affine Chart**
(proved via the explicit smooth left inverse `M ↦ (M_{i.succAbove k, i} / M_{i, i})_k`). -/
theorem projSpaceHermitianEmbed_fderiv_injective (N : ℕ) (i : Fin (N + 1)) (w : Fin N → ℂ) :
    Function.Injective
      (fderiv ℝ (fun u : Fin N → ℂ ↦
        projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm u)) w) := by
  let f : (Fin N → ℂ) → projSpaceEmbedSpace N :=
    fun u ↦ projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm u)
  let L : projSpaceEmbedSpace N → (Fin N → ℂ) :=
    fun M k ↦ projSpaceEmbedCLE N M (i.succAbove k, i) / projSpaceEmbedCLE N M (i, i)
  have hf_diff : DifferentiableAt ℝ f w :=
    (projSpaceHermitianEmbed_contDiffOn_chart.{u} N i).differentiable (by simp) w
  have hdiag_ne : projSpaceEmbedCLE N (f w) (i, i) ≠ 0 := by
    change WithLp.equiv 2 _ (projSpaceHermitianEmbed.{u} N ((projSpaceOpenChart.{u} N i).symm w))
      (i, i) ≠ 0
    rw [projSpaceHermitianEmbed_apply_chart.{u} N i w]
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, map_one, mul_one]
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (insertNth_normSq_sum_pos i w).ne')
  have hL_diff : DifferentiableAt ℝ L (f w) := by
    rw [differentiableAt_pi]
    intro k
    have hnum : ContDiffAt ℝ ∞
        (fun M : projSpaceEmbedSpace N ↦ projSpaceEmbedCLE N M (i.succAbove k, i)) (f w) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) × Fin (N + 1) ↦ ℂ)
        (i.succAbove k, i)).comp (projSpaceEmbedCLE N).toContinuousLinearMap).contDiff.contDiffAt
    have hden : ContDiffAt ℝ ∞
        (fun M : projSpaceEmbedSpace N ↦ projSpaceEmbedCLE N M (i, i)) (f w) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) × Fin (N + 1) ↦ ℂ)
        (i, i)).comp (projSpaceEmbedCLE N).toContinuousLinearMap).contDiff.contDiffAt
    have hinv : ContDiffAt ℝ ∞
        (fun M : projSpaceEmbedSpace N ↦ (projSpaceEmbedCLE N M (i, i))⁻¹) (f w) :=
      ((contDiffAt_inv ℂ hdiag_ne).restrict_scalars ℝ).comp (f w) hden
    have hcd : ContDiffAt ℝ ∞ (fun M : projSpaceEmbedSpace N ↦ L M k) (f w) := by
      simpa only [L, div_eq_mul_inv] using hnum.mul hinv
    exact hcd.differentiableAt (by simp)
  have hcomp_id : L ∘ f = id := by
    funext u k
    change projSpaceEmbedCLE N (projSpaceHermitianEmbed.{u} N
      ((projSpaceOpenChart.{u} N i).symm u)) (i.succAbove k, i) /
      projSpaceEmbedCLE N (projSpaceHermitianEmbed.{u} N
        ((projSpaceOpenChart.{u} N i).symm u)) (i, i) = u k
    rw [projSpaceHermitianEmbed_apply_chart.{u} N i u]
    simp only [projSpaceEmbedCLE_apply, Equiv.apply_symm_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, map_one, mul_one]
    have hden_ne :
        ((∑ c : Fin (N + 1),
          Complex.normSq (Fin.insertNth (α := fun _ ↦ ℂ) i (1 : ℂ) u c) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (insertNth_normSq_sum_pos i u).ne'
    rw [div_div_div_cancel_right₀ hden_ne, div_one]
  have hfd : (fderiv ℝ L (f w)).comp (fderiv ℝ f w) = ContinuousLinearMap.id ℝ (Fin N → ℂ) := by
    rw [← fderiv_comp w hL_diff hf_diff, hcomp_id, fderiv_id]
  intro u v huv
  have h1 := congrArg (fderiv ℝ L (f w)) huv
  have hu := congrArg (fun T : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) ↦ T u) hfd
  have hv := congrArg (fun T : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) ↦ T v) hfd
  exact hu.symm.trans (h1.trans hv)

-- === BÖLÜM 2: Her Düzgün Projektif Varyete İçin Global Düzgün Kapalı Öklid Gömülmesi ===

/-- **Global Smooth Euclidean Embedding of a Smooth Projective Variety `X(ℂ)`**:
composes `e : X ↪ ℙ^N_ℂ` with the Hermitian-projector embedding `ℙ^N_ℂ(ℂ) ↪ projSpaceEmbedSpace N`.
-/
def smoothProjectiveEuclideanEmbed {X : Scheme.{u}} {toSpecC : X ⟶ SpecComplex.{u}}
    (e : ProjectiveEmbedding toSpecC) :
    ComplexPoints toSpecC → projSpaceEmbedSpace e.ambientDim :=
  fun x ↦ projSpaceHermitianEmbed.{u} e.ambientDim (ComplexPoints.map e.hom e.comm x)

/-- **Closed Embedding Theorem for `smoothProjectiveEuclideanEmbed`**:
for every projective embedding `e : X ↪ ℙ^N_ℂ`, `smoothProjectiveEuclideanEmbed e` is a
topological closed embedding of `X(ℂ)` into Euclidean space `projSpaceEmbedSpace e.ambientDim`. -/
theorem isClosedEmbedding_smoothProjectiveEuclideanEmbed {X : Scheme.{u}}
    {toSpecC : X ⟶ SpecComplex.{u}} [IsProjectiveOverSpecC toSpecC]
    (e : ProjectiveEmbedding toSpecC) :
    IsClosedEmbedding (smoothProjectiveEuclideanEmbed e) :=
  (isClosedEmbedding_projSpaceHermitianEmbed.{u} e.ambientDim).comp
    (isClosedEmbedding_map_of_isClosedImmersion e.hom e.comm)

/-- **Local `C^∞` Smoothness of `smoothProjectiveEuclideanEmbed` in Every Chart of `X(ℂ)`**. -/
theorem smoothProjectiveEuclideanEmbed_contDiffAt {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∀ {c : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ)},
      c ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) →
      ∀ {w : Fin d → ℂ}, w ∈ c.target →
        ContDiffAt ℝ ∞ (fun u ↦ smoothProjectiveEuclideanEmbed e (c.symm u)) w := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  intro c hc w hw
  let N := e.ambientDim
  let eImm := e.holomorphicImmersion (d := d)
  let y := ComplexPoints.map e.hom e.comm (c.symm w)
  let i := (exists_chart_projComplexPoint y).choose
  let e₂ := projSpaceOpenChart.{u} N i
  have hy : y ∈ e₂.source := (exists_chart_projComplexPoint y).choose_spec
  have he₂ : e₂ ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
  let g : (Fin d → ℂ) → (Fin N → ℂ) := e₂ ∘ ComplexPoints.map e.hom e.comm ∘ c.symm
  let h : (Fin N → ℂ) → projSpaceEmbedSpace N :=
    fun u ↦ projSpaceHermitianEmbed.{u} N (e₂.symm u)
  have hopen :
      IsOpen (c.target ∩ c.symm ⁻¹' (ComplexPoints.map e.hom e.comm ⁻¹' e₂.source)) :=
    c.isOpen_inter_preimage_symm
      (e₂.open_source.preimage (continuous_map_of_isProjective e.hom e.comm))
  have hg_cd : ContDiffAt ℝ ∞ g w := by
    have hcdC : ContDiffOn ℂ ω g
        (c.target ∩ c.symm ⁻¹' (ComplexPoints.map e.hom e.comm ⁻¹' e₂.source)) :=
      eImm.toHolomorphicMap.contDiffOn_inCharts hc he₂
    exact ((hcdC.contDiffAt (hopen.mem_nhds ⟨hw, hy⟩)).restrict_scalars ℝ).of_le (by simp)
  have hh_cd : ContDiffAt ℝ ∞ h (g w) :=
    (projSpaceHermitianEmbed_contDiffOn_chart.{u} N i).contDiffAt
  have hev : (fun u ↦ smoothProjectiveEuclideanEmbed e (c.symm u)) =ᶠ[𝓝 w] (h ∘ g) := by
    filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with u hu
    change projSpaceHermitianEmbed.{u} N (ComplexPoints.map e.hom e.comm (c.symm u)) =
      projSpaceHermitianEmbed.{u} N (e₂.symm (e₂ (ComplexPoints.map e.hom e.comm (c.symm u))))
    rw [e₂.left_inv hu.2]
  exact (hh_cd.comp w hg_cd).congr_of_eventuallyEq hev

/-- **Injectivity of the Real Differential of `smoothProjectiveEuclideanEmbed` in Every Chart of
`X(ℂ)`**. -/
theorem smoothProjectiveEuclideanEmbed_fderiv_injective {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    ∀ {c : OpenPartialHomeomorph (ComplexPoints toSpecC) (Fin d → ℂ)},
      c ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) →
      ∀ {w : Fin d → ℂ}, w ∈ c.target →
        Function.Injective (fderiv ℝ (fun u ↦ smoothProjectiveEuclideanEmbed e (c.symm u)) w) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  intro c hc w hw
  let N := e.ambientDim
  let eImm := e.holomorphicImmersion (d := d)
  let y := ComplexPoints.map e.hom e.comm (c.symm w)
  let i := (exists_chart_projComplexPoint y).choose
  let e₂ := projSpaceOpenChart.{u} N i
  have hy : y ∈ e₂.source := (exists_chart_projComplexPoint y).choose_spec
  have he₂ : e₂ ∈ atlas (Fin N → ℂ) (ComplexPoints (projSpaceToSpecC.{u} N)) := ⟨i, rfl⟩
  let g : (Fin d → ℂ) → (Fin N → ℂ) := e₂ ∘ ComplexPoints.map e.hom e.comm ∘ c.symm
  let h : (Fin N → ℂ) → projSpaceEmbedSpace N :=
    fun u ↦ projSpaceHermitianEmbed.{u} N (e₂.symm u)
  have hopen :
      IsOpen (c.target ∩ c.symm ⁻¹' (ComplexPoints.map e.hom e.comm ⁻¹' e₂.source)) :=
    c.isOpen_inter_preimage_symm
      (e₂.open_source.preimage (continuous_map_of_isProjective e.hom e.comm))
  have hg_diff : DifferentiableAt ℝ g w := by
    have hcdC : ContDiffOn ℂ ω g
        (c.target ∩ c.symm ⁻¹' (ComplexPoints.map e.hom e.comm ⁻¹' e₂.source)) :=
      eImm.toHolomorphicMap.contDiffOn_inCharts hc he₂
    exact ((hcdC.contDiffAt (hopen.mem_nhds ⟨hw, hy⟩)).restrict_scalars ℝ).differentiableAt
      (by simp)
  have hh_diff : DifferentiableAt ℝ h (g w) :=
    (projSpaceHermitianEmbed_contDiffOn_chart.{u} N i).differentiable (by simp) (g w)
  have hev : (fun u ↦ smoothProjectiveEuclideanEmbed e (c.symm u)) =ᶠ[𝓝 w] (h ∘ g) := by
    filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with u hu
    change projSpaceHermitianEmbed.{u} N (ComplexPoints.map e.hom e.comm (c.symm u)) =
      projSpaceHermitianEmbed.{u} N (e₂.symm (e₂ (ComplexPoints.map e.hom e.comm (c.symm u))))
    rw [e₂.left_inv hu.2]
  have hfd : fderiv ℝ (fun u ↦ smoothProjectiveEuclideanEmbed e (c.symm u)) w =
      (fderiv ℝ h (g w)).comp (fderiv ℝ g w) := by
    rw [hev.fderiv_eq, fderiv_comp w hh_diff hg_diff]
  rw [hfd]
  exact (projSpaceHermitianEmbed_fderiv_injective.{u} N i (g w)).comp
    (eImm.fderiv_injective c hc e₂ he₂ w hw hy)

-- === BÖLÜM 3: İkinci Türev (Hessian) Dışbükeyliği ve Sonlu İyi Örtü İnşası ===

/-- **Second-Derivative Hessian Convexity Theorem**:
if `F : E → H` is `C^∞` on an open convex set `B ⊆ E` with uniform first-derivative lower bound
`c₀ * ‖v‖ ≤ ‖DF(u) v‖`, uniform second-derivative upper bound `‖D²F(u)(v, v)‖ ≤ C * ‖v‖²`, and
`‖F(u) - p‖ * C ≤ c₀²` throughout `B`, then `u ↦ ‖F(u) - p‖²` is convex on `B`! -/
theorem convexOn_norm_sq_sub_of_hessian {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Set E} (hB_open : IsOpen B) (hB_conv : Convex ℝ B)
    {F : E → H} (hF : ContDiffOn ℝ ∞ F B)
    {c₀ C : ℝ} (hc₀ : 0 ≤ c₀) (p : H)
    (h1 : ∀ u ∈ B, ∀ v : E, c₀ * ‖v‖ ≤ ‖fderiv ℝ F u v‖)
    (h2 : ∀ u ∈ B, ∀ v : E, ‖fderiv ℝ (fderiv ℝ F) u v v‖ ≤ C * ‖v‖ ^ 2)
    (h3 : ∀ u ∈ B, ‖F u - p‖ * C ≤ c₀ ^ 2) :
    ConvexOn ℝ B (fun u ↦ ‖F u - p‖ ^ 2) := by
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) B := hF.fderiv_of_isOpen hB_open (by simp)
  refine ⟨hB_conv, fun u₀ hu₀ u₁ hu₁ a b ha hb hab ↦ ?_⟩
  let v : E := u₁ - u₀
  let γ : ℝ → E := fun t ↦ u₀ + t • v
  let g₁ : ℝ → H := fun t ↦ F (γ t) - p
  let g₂ : ℝ → H := fun t ↦ fderiv ℝ F (γ t) v
  let h : ℝ → ℝ := fun t ↦ ‖g₁ t‖ ^ 2
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦ by
    have hcomb := hB_conv hu₀ hu₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hEq : (1 - t) • u₀ + t • u₁ = γ t := by
      simp only [γ, v, sub_smul, one_smul, smul_sub]
      abel
    rwa [← hEq]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add u₀
  have hg₁_deriv : ∀ t, γ t ∈ B → HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have hF_diff : DifferentiableAt ℝ F (γ t) :=
      (hF.contDiffAt (hB_open.mem_nhds ht)).differentiableAt (by simp)
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const p
  have hh_deriv : ∀ t, γ t ∈ B → HasDerivAt h (2 * ⟪g₁ t, g₂ t⟫) t := fun t ht ↦
    (hg₁_deriv t ht).norm_sq
  have hg₂_deriv : ∀ t, γ t ∈ B → HasDerivAt g₂ (fderiv ℝ (fderiv ℝ F) (γ t) v v) t := fun t ht ↦ by
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (γ t) :=
      (hDF.contDiffAt (hB_open.mem_nhds ht)).differentiableAt (by simp)
    have h1d : HasDerivAt (fun s ↦ fderiv ℝ F (γ s)) (fderiv ℝ (fderiv ℝ F) (γ t) v) t :=
      hDF_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt t h1d
  have hderiv_eq : ∀ t, γ t ∈ B → deriv h =ᶠ[𝓝 t] fun s ↦ 2 * ⟪g₁ s, g₂ s⟫ := fun t ht ↦ by
    filter_upwards [(hB_open.preimage hγ_cont).mem_nhds ht] with s hs
    exact (hh_deriv s hs).deriv
  have hderiv2 : ∀ t, γ t ∈ B →
      HasDerivAt (deriv h)
        (2 * (⟪g₁ t, fderiv ℝ (fderiv ℝ F) (γ t) v v⟫ + ⟪g₂ t, g₂ t⟫)) t := fun t ht ↦ by
    have hraw : HasDerivAt (fun s ↦ 2 * ⟪g₁ s, g₂ s⟫)
        (2 * (⟪g₁ t, fderiv ℝ (fderiv ℝ F) (γ t) v v⟫ + ⟪g₂ t, g₂ t⟫)) t := by
      have hin := (hg₁_deriv t ht).inner ℝ (hg₂_deriv t ht)
      exact hin.const_mul 2
    exact hraw.congr_of_eventuallyEq (hderiv_eq t ht)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    have hg₁_cont : ContinuousOn g₁ (Set.Icc (0 : ℝ) 1) :=
      (hF.continuousOn.comp hγ_cont.continuousOn hγ_mem).sub continuousOn_const
    exact (hg₁_cont.norm).pow 2
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
    (hh_deriv t (hγ_mem t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hh_diff2 : DifferentiableOn ℝ (deriv h) (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
    (hderiv2 t (hγ_mem t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hh_d2_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv^[2] h t := by
    intro t ht
    have htB : γ t ∈ B := hγ_mem t (interior_subset ht)
    change 0 ≤ deriv (deriv h) t
    rw [(hderiv2 t htB).deriv, real_inner_self_eq_norm_sq]
    have h_cs : -(‖g₁ t‖ * ‖fderiv ℝ (fderiv ℝ F) (γ t) v v‖) ≤
        ⟪g₁ t, fderiv ℝ (fderiv ℝ F) (γ t) v v⟫ :=
      neg_le_of_abs_le (abs_real_inner_le_norm (g₁ t) (fderiv ℝ (fderiv ℝ F) (γ t) v v))
    have h_low : c₀ ^ 2 * ‖v‖ ^ 2 ≤ ‖g₂ t‖ ^ 2 := by
      have h1t : c₀ * ‖v‖ ≤ ‖g₂ t‖ := h1 (γ t) htB v
      have hsq : (c₀ * ‖v‖) ^ 2 ≤ ‖g₂ t‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc₀ (norm_nonneg v)) h1t 2
      simpa [mul_pow] using hsq
    have h_up : ‖g₁ t‖ * ‖fderiv ℝ (fderiv ℝ F) (γ t) v v‖ ≤ c₀ ^ 2 * ‖v‖ ^ 2 := by
      calc
        ‖g₁ t‖ * ‖fderiv ℝ (fderiv ℝ F) (γ t) v v‖
          ≤ ‖g₁ t‖ * (C * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h2 (γ t) htB v) (norm_nonneg _)
        _ = (‖g₁ t‖ * C) * ‖v‖ ^ 2 := by ring
        _ ≤ c₀ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (h3 (γ t) htB) (sq_nonneg _)
    linarith
  have hconv_h : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h :=
    convexOn_of_deriv2_nonneg (convex_Icc (0 : ℝ) 1) hh_cont hh_diff hh_diff2 hh_d2_nonneg
  have hineq := hconv_h.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hcomb : a • u₀ + b • u₁ = γ (a • (0 : ℝ) + b • (1 : ℝ)) := by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, γ, v]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul, smul_sub]
    abel
  have h0 : γ 0 = u₀ := by simp [γ]
  have h1_eq : γ 1 = u₁ := by simp [γ, v]
  simpa only [h, g₁, hcomb, h0, h1_eq, smul_eq_mul] using hineq

/-- Sublevel sets `{u ∈ B | ‖F u - p‖² < r²}` of a convex squared-distance function are convex. -/
lemma convex_sublevel_norm_sq {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Set E} {F : E → H} {p : H}
    (hconv : ConvexOn ℝ B (fun u ↦ ‖F u - p‖ ^ 2)) (r : ℝ) :
    Convex ℝ {u ∈ B | ‖F u - p‖ ^ 2 < r ^ 2} := by
  intro u₀ hu₀ u₁ hu₁ a b ha hb hab
  refine ⟨hconv.1 hu₀.1 hu₁.1 ha hb hab, ?_⟩
  have hle : ‖F (a • u₀ + b • u₁) - p‖ ^ 2 ≤
      a * ‖F u₀ - p‖ ^ 2 + b * ‖F u₁ - p‖ ^ 2 := hconv.2 hu₀.1 hu₁.1 ha hb hab
  have hlt : a * ‖F u₀ - p‖ ^ 2 + b * ‖F u₁ - p‖ ^ 2 < r ^ 2 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith [hu₁.2]
    · have h1 : a * ‖F u₀ - p‖ ^ 2 < a * r ^ 2 := mul_lt_mul_of_pos_left hu₀.2 ha_pos
      have h2 : b * ‖F u₁ - p‖ ^ 2 ≤ b * r ^ 2 := mul_le_mul_of_nonneg_left hu₁.2.le hb
      have hsum : a * r ^ 2 + b * r ^ 2 = r ^ 2 := by rw [← add_mul, hab, one_mul]
      linarith
  exact lt_of_le_of_lt hle hlt

/-- **Local Convex-Ball Chart Lemma**:
around every point `x ∈ X(ℂ)`, there exist radii `ρ, η > 0` such that on the chart ball
`B_x = Metric.ball (chartAt x x) ρ ⊆ c.target`, the Euclidean-ball preimage
`Φ⁻¹(B(Φ(x), 3η))` lies inside `c.symm '' B_x`, and for EVERY center `p ∈ B(Φ(x), 3η)`, the
squared Euclidean distance `u ↦ ‖Φ(c.symm u) - p‖²` is convex on `B_x`! -/
theorem exists_local_convex_ball_chart {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    (x : ComplexPoints toSpecC) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    let c := chartAt (Fin d → ℂ) x
    let Φ := smoothProjectiveEuclideanEmbed e
    ∃ (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
      Metric.ball (c x) ρ ⊆ c.target ∧
      Φ ⁻¹' Metric.ball (Φ x) (3 * η) ⊆ c.symm '' Metric.ball (c x) ρ ∧
      ∀ p ∈ Metric.ball (Φ x) (3 * η),
        ConvexOn ℝ (Metric.ball (c x) ρ) (fun u ↦ ‖Φ (c.symm u) - p‖ ^ 2) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  intro c Φ
  let w₀ : Fin d → ℂ := c x
  let F : (Fin d → ℂ) → projSpaceEmbedSpace e.ambientDim := fun u ↦ Φ (c.symm u)
  have hc : c ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ x
  have hx_src : x ∈ c.source := mem_chart_source _ x
  have hw₀ : w₀ ∈ c.target := c.map_source hx_src
  have hFw₀ : F w₀ = Φ x := by
    change Φ (c.symm (c x)) = Φ x
    rw [c.left_inv hx_src]
  have hF_cd : ContDiffOn ℝ ∞ F c.target := fun w hw ↦
    (smoothProjectiveEuclideanEmbed_contDiffAt e hc hw).contDiffWithinAt
  have hF_inj : Function.Injective (fderiv ℝ F w₀) :=
    smoothProjectiveEuclideanEmbed_fderiv_injective e hc hw₀
  obtain ⟨K, hK_pos, hK_anti⟩ :=
    LinearMap.exists_antilipschitzWith (fderiv ℝ F w₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr hF_inj)
  let c₁ : ℝ := (K : ℝ)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (NNReal.coe_pos.mpr hK_pos)
  have hlower0 : ∀ v : Fin d → ℂ, c₁ * ‖v‖ ≤ ‖fderiv ℝ F w₀ v‖ := fun v ↦ by
    have hdist : dist v 0 ≤ (K : ℝ) * dist (fderiv ℝ F w₀ v) (fderiv ℝ F w₀ 0) :=
      hK_anti.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at hdist
    have hK_real : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK_pos
    rw [inv_mul_le_iff₀ hK_real]
    exact hdist
  have hDF_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) c.target :=
    hF_cd.fderiv_of_isOpen c.open_target (by simp)
  have hD2F_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ F)) c.target :=
    hDF_cd.fderiv_of_isOpen c.open_target (by simp)
  have hF_contAt : ContinuousAt F w₀ :=
    hF_cd.continuousOn.continuousAt (c.open_target.mem_nhds hw₀)
  have hDF_contAt : ContinuousAt (fderiv ℝ F) w₀ :=
    hDF_cd.continuousOn.continuousAt (c.open_target.mem_nhds hw₀)
  have hD2F_contAt : ContinuousAt (fderiv ℝ (fderiv ℝ F)) w₀ :=
    hD2F_cd.continuousOn.continuousAt (c.open_target.mem_nhds hw₀)
  let C : ℝ := ‖fderiv ℝ (fderiv ℝ F) w₀‖ + 1
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := (c₁ / 2) ^ 2 / (4 * C)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp c.open_target w₀ hw₀
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_df⟩ :=
    Metric.continuousAt_iff.mp hDF_contAt (c₁ / 2) (half_pos hc₁_pos)
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_d2f⟩ := Metric.continuousAt_iff.mp hD2F_contAt 1 zero_lt_one
  obtain ⟨ρ₄, hρ₄_pos, hρ₄_f⟩ := Metric.continuousAt_iff.mp hF_contAt ε hε_pos
  let ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρ₃_pos hρ₄_pos)
  have hρ_sub : Metric.ball w₀ ρ ⊆ c.target :=
    (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))).trans hρ₁_sub
  have hS_eq : c.symm '' Metric.ball w₀ ρ = c.source ∩ c ⁻¹' Metric.ball w₀ ρ := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨c.map_target (hρ_sub hu), ?_⟩
      simpa [c.right_inv (hρ_sub hu)] using hu
    · rintro ⟨hz_src, hz_ball⟩
      exact ⟨c z, hz_ball, c.left_inv hz_src⟩
  have hS_open : IsOpen (c.symm '' Metric.ball w₀ ρ) := by
    rw [hS_eq]
    exact c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hΦ_closed : IsClosedEmbedding Φ := isClosedEmbedding_smoothProjectiveEuclideanEmbed e
  obtain ⟨V, hV_open, hV_pre⟩ := hΦ_closed.isInducing.isOpen_iff.mp hS_open
  have hΦx_V : Φ x ∈ V := by
    have hx_S : x ∈ c.symm '' Metric.ball w₀ ρ :=
      ⟨w₀, Metric.mem_ball_self hρ_pos, c.left_inv hx_src⟩
    rw [← hV_pre] at hx_S
    exact hx_S
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (Φ x) hΦx_V
  let η : ℝ := min ε (δ / 3)
  have hη_pos : 0 < η := lt_min hε_pos (by linarith)
  refine ⟨ρ, η, hρ_pos, hη_pos, hρ_sub, ?_, ?_⟩
  · have hball_sub : Metric.ball (Φ x) (3 * η) ⊆ V :=
      (Metric.ball_subset_ball (by
        have h1 : η ≤ δ / 3 := min_le_right _ _
        linarith)).trans hδ_sub
    calc
      Φ ⁻¹' Metric.ball (Φ x) (3 * η) ⊆ Φ ⁻¹' V := Set.preimage_mono hball_sub
      _ = c.symm '' Metric.ball w₀ ρ := hV_pre
  · intro p hp
    refine convexOn_norm_sq_sub_of_hessian Metric.isOpen_ball (convex_ball w₀ ρ)
      (hF_cd.mono hρ_sub) (c₀ := c₁ / 2) (C := C) (by linarith) p ?_ ?_ ?_
    · intro u hu v
      have hu2 : dist u w₀ < ρ₂ :=
        lt_of_lt_of_le (Metric.mem_ball.mp hu)
          (le_trans (min_le_left _ _) (min_le_right _ _))
      have hdiff_le : ‖fderiv ℝ F u - fderiv ℝ F w₀‖ ≤ c₁ / 2 :=
        (le_of_lt (by simpa [dist_eq_norm] using hρ₂_df hu2))
      have htri : ‖fderiv ℝ F w₀ v‖ ≤
          ‖fderiv ℝ F u v‖ + ‖(fderiv ℝ F u - fderiv ℝ F w₀) v‖ := by
        have hsub : fderiv ℝ F w₀ v =
            fderiv ℝ F u v - (fderiv ℝ F u - fderiv ℝ F w₀) v := by
          simp
        rw [hsub]
        exact norm_sub_le _ _
      have hbd : ‖(fderiv ℝ F u - fderiv ℝ F w₀) v‖ ≤ (c₁ / 2) * ‖v‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ v)
          (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg v))
      linarith [hlower0 v]
    · intro u hu v
      have hu3 : dist u w₀ < ρ₃ :=
        lt_of_lt_of_le (Metric.mem_ball.mp hu)
          (le_trans (min_le_right _ _) (min_le_left _ _))
      have hnorm_le : ‖fderiv ℝ (fderiv ℝ F) u‖ ≤ C := by
        have hd : ‖fderiv ℝ (fderiv ℝ F) u - fderiv ℝ (fderiv ℝ F) w₀‖ < 1 := by
          simpa [dist_eq_norm] using hρ₃_d2f hu3
        have htri : ‖fderiv ℝ (fderiv ℝ F) u‖ ≤
            ‖fderiv ℝ (fderiv ℝ F) u - fderiv ℝ (fderiv ℝ F) w₀‖ +
              ‖fderiv ℝ (fderiv ℝ F) w₀‖ := by
          simpa using norm_le_norm_sub_add (fderiv ℝ (fderiv ℝ F) u) (fderiv ℝ (fderiv ℝ F) w₀)
        linarith
      calc
        ‖fderiv ℝ (fderiv ℝ F) u v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) u v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖fderiv ℝ (fderiv ℝ F) u‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ = ‖fderiv ℝ (fderiv ℝ F) u‖ * ‖v‖ ^ 2 := by ring
        _ ≤ C * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)
    · intro u hu
      have hu4 : dist u w₀ < ρ₄ :=
        lt_of_lt_of_le (Metric.mem_ball.mp hu)
          (le_trans (min_le_right _ _) (min_le_right _ _))
      have hFu : ‖F u - Φ x‖ < ε := by
        simpa [dist_eq_norm, hFw₀] using hρ₄_f hu4
      have hp_dist : ‖Φ x - p‖ < 3 * η := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hp
      have hη_le : η ≤ ε := min_le_left _ _
      have hdist_le : ‖F u - p‖ ≤ 4 * ε := by
        have htri : ‖F u - p‖ ≤ ‖F u - Φ x‖ + ‖Φ x - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      have h4εC : 4 * ε * C = (c₁ / 2) ^ 2 := by
        dsimp only [ε]
        field_simp [hC_pos.ne']
      calc
        ‖F u - p‖ * C ≤ (4 * ε) * C := mul_le_mul_of_nonneg_right hdist_le hC_pos.le
        _ = (c₁ / 2) ^ 2 := h4εC

/-- Membership in a nonempty finite infimum of `Opens`. -/
private lemma mem_finset_inf_opens {M ι : Type*} [TopologicalSpace M]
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

/-- Conjugate a smooth contraction `M₂ ≃ PUnit` across a `C^∞` diffeomorphism `M₁ ≃ M₂`. -/
private def contractibleOfDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
        let := realProdChartedSpace ℝ E ℝ M₂
        let := isManifold_real_prod ℝ E ℝ M₂
        change bwd.toFun (e.left_inv.homotopy.toFun (0, fwd.toFun x)) =
          bwd.toFun (e.invFun.toFun PUnit.unit)
        rw [e.left_inv.map_zero (fwd.toFun x)]
        rfl
      map_one := fun x ↦ by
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

/-- An open subset `W ⊆ M` contained in a single chart `c ∈ atlas E M` whose chart image
`c.target ∩ c.symm ⁻¹' W` is convex and nonempty is smoothly contractible to `PUnit.{u + 1}`. -/
private def contractibleOfChartConvex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M)
    (W : Opens M) (hW_sub : (W : Set M) ⊆ c.source)
    (hconv : Convex ℝ (c.target ∩ c.symm ⁻¹' (W : Set M)))
    {z₀ : M} (hz₀ : z₀ ∈ W) :
    RealSmoothHomotopyEquiv E (Fin 0 → ℝ) W PUnit.{u + 1} := by
  let Ω_E : Opens E := ⟨c.target ∩ c.symm ⁻¹' (W : Set M), c.isOpen_inter_preimage_symm W.isOpen⟩
  let Ω : Opens (ULift.{u} E) := ⟨ULift.down ⁻¹' (Ω_E : Set E),
    Ω_E.isOpen.preimage continuous_uliftDown⟩
  have hmaps_fwd : ∀ x : W, ULift.up (c x.val) ∈ Ω := fun x ↦
    ⟨c.map_source (hW_sub x.prop), by
      change c.symm (c x.val) ∈ W
      rw [c.left_inv (hW_sub x.prop)]
      exact x.prop⟩
  let fwd : RealSmoothMap E E W Ω :=
    RealSmoothMap.ofLocalChart
      (fun x ↦ ⟨ULift.up (c x.val), hmaps_fwd x⟩)
      (Continuous.subtype_mk
        (continuous_uliftUp.comp
          (c.continuousOn_toFun.comp_continuous continuous_subtypeVal (fun x ↦ hW_sub x.prop)))
        hmaps_fwd)
      fun x ↦ by
        let y : Ω := ⟨ULift.up (c x.val), hmaps_fwd x⟩
        let eM := chartAt E x.val
        let e₁ := chartAt E x
        let e₂ := chartAt E y
        refine ⟨e₁, chart_mem_atlas E x, e₂, chart_mem_atlas E y,
          mem_chart_source E x, mem_chart_source E y, ?_⟩
        have hmem : e₁ x ∈ (eM.symm.trans c).source :=
          ⟨eM.map_source (mem_chart_source E x.val), by
            change eM.symm (eM x.val) ∈ c.source
            rw [eM.left_inv (mem_chart_source E x.val)]
            exact hW_sub x.prop⟩
        have hev : (e₂ ∘ (fun z : W ↦ (⟨ULift.up (c z.val), hmaps_fwd z⟩ : Ω)) ∘ e₁.symm) =ᶠ[
            𝓝 (e₁ x)] (eM.symm.trans c) := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source E x))] with u hu
          have hval : (e₁.symm u).val = eM.symm u := eM.subtypeRestr_symm_apply ⟨x⟩ hu
          change c (e₁.symm u).val = c (eM.symm u)
          rw [hval]
        exact ((realChartTransition_contDiffOn (chart_mem_atlas E x.val) hc).contDiffAt
          ((eM.symm.trans c).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
  let bwd : RealSmoothMap E E Ω W :=
    RealSmoothMap.ofLocalChart
      (fun y ↦ ⟨c.symm y.val.down, y.prop.2⟩)
      (Continuous.subtype_mk
        (c.continuousOn_invFun.comp_continuous
          (continuous_uliftDown.comp continuous_subtypeVal) fun y ↦ y.prop.1)
        fun y ↦ y.prop.2)
      fun y ↦ by
        let x : W := ⟨c.symm y.val.down, y.prop.2⟩
        let e₁ := chartAt E y
        let eM := chartAt E x.val
        let e₂ := chartAt E x
        refine ⟨e₁, chart_mem_atlas E y, e₂, chart_mem_atlas E x,
          mem_chart_source E y, mem_chart_source E x, ?_⟩
        have hmem : y.val.down ∈ (c.symm.trans eM).source :=
          ⟨y.prop.1, by
            change c.symm y.val.down ∈ eM.source
            exact mem_chart_source E x.val⟩
        have hev : (e₂ ∘ (fun z : Ω ↦ (⟨c.symm z.val.down, z.prop.2⟩ : W)) ∘ e₁.symm) =ᶠ[
            𝓝 (e₁ y)] (c.symm.trans eM) := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source E y))] with u hu
          have hsym : (e₁.symm u).val.down = u := e₁.right_inv hu
          change eM (c.symm (e₁.symm u).val.down) = eM (c.symm u)
          rw [hsym]
        exact ((realChartTransition_contDiffOn hc (chart_mem_atlas E x.val)).contDiffAt
          ((c.symm.trans eM).open_source.mem_nhds hmem)).congr_of_eventuallyEq hev
  have hstar : IsStarShaped ⟨ULift.up ⁻¹' (Ω : Set (ULift.{u} E)),
      Ω.isOpen.preimage continuous_uliftUp⟩ (c z₀) :=
    isStarShaped_of_convex (U := Ω_E) hconv ⟨c.map_source (hW_sub hz₀), by
      change c.symm (c z₀) ∈ W
      rw [c.left_inv (hW_sub hz₀)]
      exact hz₀⟩
  exact contractibleOfDiffeo fwd bwd (fun x ↦ Subtype.ext (c.left_inv (hW_sub x.prop)))
    (uliftStarShapedHomotopyEquiv.{u} Ω (c z₀) hstar)

/-- **Universal Finite Good-Cover Theorem for EVERY Smooth Projective Variety `X / Spec ℂ`**:
every smooth projective variety `X ⟶ Spec ℂ` of relative dimension `d` admits a finite open good
cover `U : Fin r → Opens (ComplexPoints toSpecC)` whose nonempty finite intersections are all
smoothly contractible to `PUnit.{u + 1}`! -/
theorem exists_goodCover_smoothProjective {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∃ (r : ℕ) (U : Fin r → Opens (ComplexPoints toSpecC)),
      IsGoodCover (Fin d → ℂ) r U := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  let := isManifold_real_infty d (ComplexPoints toSpecC)
  by_cases hne : Nonempty (ComplexPoints toSpecC)
  · let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
    let Φ := smoothProjectiveEuclideanEmbed e
    have hΦ_cont : Continuous Φ := (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).continuous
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
      apply half_pos
      rw [Finset.lt_inf'_iff]
      exact fun x _ ↦ hη_pos x
    have hr₀_le : ∀ x ∈ T, r₀ ≤ η x / 2 := fun x hx ↦
      div_le_div_of_nonneg_right (Finset.inf'_le η hx) (by norm_num)
    obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun y : ComplexPoints toSpecC ↦ Φ ⁻¹' Metric.ball (Φ y) r₀)
      (fun y ↦ Metric.isOpen_ball.preimage hΦ_cont)
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hr₀_pos⟩)
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let U : Fin S.card → Opens (ComplexPoints toSpecC) :=
      fun i ↦ ⟨Φ ⁻¹' Metric.ball (Φ (eS i).val) r₀, Metric.isOpen_ball.preimage hΦ_cont⟩
    refine ⟨S.card, U, ?_, ?_⟩
    · ext z
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨y, hyS, hyz⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ z))
      have hmem : z ∈ U (eS.symm ⟨y, hyS⟩) := by
        simpa [U] using hyz
      exact (Finset.le_sup (f := U) (Finset.mem_univ (eS.symm ⟨y, hyS⟩))) hmem
    · intro s hs ⟨z₀, hz₀⟩
      obtain ⟨x, hxT, hxz₀⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ z₀))
      have hz₀_dist : dist (Φ z₀) (Φ x) < η x := Metric.mem_ball.mp hxz₀
      have hcenter : ∀ i ∈ s, Φ (eS i).val ∈ Metric.ball (Φ x) (3 * η x) := fun i hi ↦ by
        have hz₀_i : dist (Φ z₀) (Φ (eS i).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z₀).mp hz₀ i hi)
        rw [Metric.mem_ball]
        have htri := dist_triangle (Φ (eS i).val) (Φ z₀) (Φ x)
        rw [dist_comm (Φ (eS i).val) (Φ z₀)] at htri
        linarith [hr₀_le x hxT, hη_pos x]
      let c := chartAt (Fin d → ℂ) x
      let B : Set (Fin d → ℂ) := Metric.ball (c x) (ρ x)
      have hW_ball : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.symm '' B := by
        intro z hz
        have hne_s : s.Nonempty := hs
        obtain ⟨i₀, hi₀⟩ := hne_s
        have hz_i₀ : dist (Φ z) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z).mp hz i₀ hi₀)
        have hz₀_i₀ : dist (Φ z₀) (Φ (eS i₀).val) < r₀ :=
          Metric.mem_ball.mp ((mem_finset_inf_opens hs U z₀).mp hz₀ i₀ hi₀)
        have hzx : Φ z ∈ Metric.ball (Φ x) (3 * η x) := by
          rw [Metric.mem_ball]
          have h1 := dist_triangle (Φ z) (Φ (eS i₀).val) (Φ x)
          have h2 := dist_triangle (Φ (eS i₀).val) (Φ z₀) (Φ x)
          rw [dist_comm (Φ (eS i₀).val) (Φ z₀)] at h2
          linarith [hr₀_le x hxT, hη_pos x]
        exact hpre_sub x hzx
      have hW_src : ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) ⊆ c.source := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := hW_ball hz
        exact c.map_target (hρ_sub x hu)
      have hΩ_eq :
          c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _) =
            B ∩ ⋂ i ∈ s, {u ∈ B | ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2} := by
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
            have hmem := (mem_finset_inf_opens hs U _).mp hu_W i hi
            simpa [dist_eq_norm] using Metric.mem_ball.mp hmem
          exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
        · rintro ⟨huB, hall⟩
          refine ⟨hρ_sub x huB, (mem_finset_inf_opens hs U (c.symm u)).mpr fun i hi ↦ ?_⟩
          have hsq : ‖Φ (c.symm u) - Φ (eS i).val‖ ^ 2 < r₀ ^ 2 := (hall i hi).2
          have hlt : ‖Φ (c.symm u) - Φ (eS i).val‖ < r₀ := by
            nlinarith [norm_nonneg (Φ (c.symm u) - Φ (eS i).val)]
          simpa [U, Metric.mem_ball, dist_eq_norm] using hlt
      have hΩ_conv :
          Convex ℝ (c.target ∩ c.symm ⁻¹' ((s.inf U : Opens (ComplexPoints toSpecC)) : Set _)) := by
        rw [hΩ_eq]
        refine (convex_ball (c x) (ρ x)).inter (convex_iInter fun i ↦ convex_iInter fun hi ↦ ?_)
        exact convex_sublevel_norm_sq (hconv_loc x (Φ (eS i).val) (hcenter i hi)) r₀
      exact ⟨contractibleOfChartConvex (chart_mem_atlas _ x) (s.inf U) hW_src hΩ_conv hz₀⟩
  · refine ⟨0, Fin.elim0, ?_, ?_⟩
    · ext x
      exact (hne ⟨x⟩).elim
    · intro _ _ ⟨x, _⟩
      exact (hne ⟨x⟩).elim

-- === BÖLÜM 4: Her Düzgün Projektif Varyete İçin Koşulsuz Tam C^∞ de Rham İzomorfizması ===

/-- **Unconditional Full `C^∞` de Rham Comparison Bijectivity for EVERY Smooth Projective Variety**:
`cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) k` is bijective in every degree `k : ℕ`! -/
theorem smoothProjective_cinfDeRhamToSmoothSingular_bijective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Function.Bijective (cinfDeRhamToSmoothSingular d (ComplexPoints toSpecC) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  obtain ⟨r, U, hgood⟩ := exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)
  exact cinfDeRhamToSmoothSingular_bijective_of_goodCover k hgood

/-- **Unconditional Rational-to-Smooth Singular Comparison Bijectivity for EVERY Smooth Projective
Variety**: `singularToSmoothSingular d (ComplexPoints toSpecC) k` is bijective in every degree
`k : ℕ`! -/
theorem smoothProjective_singularToSmoothSingular_bijective
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    Function.Bijective (singularToSmoothSingular d (ComplexPoints toSpecC) k) := by
  let := smoothProjectiveChartedSpace d toSpecC
  let := smoothProjectiveIsManifold d toSpecC
  obtain ⟨r, U, hgood⟩ := exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)
  exact singularToSmoothSingular_bijective_of_goodCover k hgood

/-- **UNCONDITIONAL FULL `C^∞` DE RHAM ISOMORPHISM FOR EVERY SMOOTH PROJECTIVE VARIETY**
(`H^k_{dR,C^∞}(X(ℂ), ℂ) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_{sing}(X(ℂ), ℚ)` for every `k : ℕ`)! -/
def smoothProjective_deRhamIso
    {X : Scheme.{u}} {d : ℕ} {toSpecC : X ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d toSpecC] [IsProjectiveOverSpecC toSpecC] (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    CInfDeRhamCohomology d (ComplexPoints toSpecC) k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecC)) k) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  deRhamIsomorphism_of_goodCover k
    (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec

end HodgeConjecture.Cohomology

namespace HodgeConjecture.Cycles.SmoothProjectiveHodgePackage

open HodgeConjecture.Cohomology

/-- **Universal Finite Good Cover on EVERY `SmoothProjectiveHodgePackage`**. -/
theorem exists_goodCover (X : SmoothProjectiveHodgePackage.{u}) :
    letI := X.chartedSpace
    letI := X.isManifold
    letI := isManifold_real_infty X.dim (ComplexPoints X.toSpecC)
    ∃ (r : ℕ) (U : Fin r → Opens (ComplexPoints X.toSpecC)),
      IsGoodCover (Fin X.dim → ℂ) r U :=
  exists_goodCover_smoothProjective (d := X.dim) (toSpecC := X.toSpecC)

/-- **Unconditional Full `C^∞` de Rham Isomorphism on EVERY `SmoothProjectiveHodgePackage`**:
canonical `ℂ`-linear isomorphism `H^k_{dR,C^∞}(X(ℂ), ℂ) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_{sing}(X(ℂ), ℚ)`! -/
def deRhamIso (X : SmoothProjectiveHodgePackage.{u}) (k : ℕ) :
    letI := X.chartedSpace
    letI := X.isManifold
    CInfDeRhamCohomology X.dim (ComplexPoints X.toSpecC) k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology X.analyticSpace k) :=
  smoothProjective_deRhamIso (d := X.dim) (toSpecC := X.toSpecC) k

end HodgeConjecture.Cycles.SmoothProjectiveHodgePackage
