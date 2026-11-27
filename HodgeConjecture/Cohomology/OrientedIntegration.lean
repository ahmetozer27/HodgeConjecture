/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ExteriorBidegreeDolbeault
public import HodgeConjecture.Cycles.CycleClassMap
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Oriented Manifold Integration, Stokes' Theorem, and Canonical de Rham Trace (Sub-phase 4A)

This file implements **Sub-phase 4A** of the Zero-Interface-Trap roadmap:
1. **Standard Complex-Oriented Real Basis & Holomorphic Orientation Preservation**:
   - Defines `realCoordEquiv N : (Fin (2 * N) → ℝ) ≃L[ℝ] (Fin N → ℂ)` and the canonical
     complex-oriented real basis `stdRealBasis N : Module.Basis (Fin (2 * N)) ℝ (Fin N → ℂ)`
     (`e_{2j} = Pi.single j 1`, `e_{2j+1} = Pi.single j Complex.I`), proving that
     `realCoordEquiv N` is measure-preserving (`measurePreserving_realCoordEquiv`).
   - Proves **`det_restrictScalars_complex`**: for every `ℂ`-linear endomorphism
     `A : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)`,
     `LinearMap.det (A.restrictScalars ℝ) = Complex.normSq (LinearMap.det A) ≥ 0`,
     hence every holomorphic chart transition has strictly positive real Jacobian determinant
     (`det_chartTransition_pos`).
   - Proves the top-form pullback determinant law `topAlt_compCLM_stdRealBasis`.
2. **`C^∞` Differential Forms & Finite Chart Partitions of Unity**:
   - Defines `CInfDifferentialForm N M k` (`ContDiffOn ℝ ∞`), canonical inclusion
     `SmoothDifferentialForm.toCInf`, exterior derivative `cinfExtDeriv`, scalar multiplication
     by smooth real functions `cinfSmulFun`, and extracts `FiniteChartPartitionOfUnity N M` on
     every compact Hausdorff complex manifold `M` directly from Mathlib's `SmoothPartitionOfUnity`.
3. **Canonical Oriented Manifold Integration (`∫_M`)**:
   - Constructs `manifoldIntegral N M : CInfDifferentialForm N M (2 * N) →ₗ[ℂ] ℂ` and
     `smoothManifoldIntegral N M : SmoothDifferentialForm N M (2 * N) →ₗ[ℂ] ℂ`.
   - Proves change-of-variables invariance (`chartIntegral_eq_of_support_subset`) via Mathlib's
     `MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul` and
     `det_chartTransition_pos`, complete **partition/atlas independence**
     (`manifoldIntegral_eq_sum_of_partition`), conjugation compatibility (`manifoldIntegral_conj`),
     and **strict positivity** on positive top forms (`manifoldIntegral_pos_of_pos`).
4. **Euclidean & Global Manifold Stokes' Theorem (`∫_M dη = 0`)**:
   - Proves `euclidean_stokes_eq_zero` directly from Mathlib's
     `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
   - Proves **`manifoldIntegral_cinfExtDeriv_eq_zero`** and
     **`smoothManifoldIntegral_extDeriv_eq_zero`** on every compact Hausdorff complex `N`-manifold
     (`1 ≤ N`).
5. **Canonical de Rham Cohomology, `deRhamTraceTop`, Projective Volume Positivity, & Bridge**:
   - Defines `DeRhamCohomology N M k` and the **canonical** `def deRhamTraceTop :
     DeRhamCohomology N M (2 * N) →ₗ[ℂ] ℂ` (descending `smoothManifoldIntegral` via Stokes).
   - Proves pointwise strict positivity of `(ω^n / n!)(stdRealBasis n)` for every real
     Kähler-positive `(1, 1)`-form `ω` via Gram–Schmidt unitary diagonalization and
     `det_restrictScalars_complex`, yielding **`inducedVolumeForm_integral_pos`**
     (`0 < (∫_M (ι^* ω_FS)^n / n!).re`), **`fubiniStudyVolumeForm_integral_pos`**,
     **`fubiniStudyVolumeClass_ne_zero`**, **`deRhamTraceTop_projSpace_ne_zero`**, and
     **`nontrivial_deRhamCohomology_top_projSpace`**.
   - Provides `DeRhamSingularTopBridge` connecting canonical `deRhamTraceTop` to
     `SmoothProjectiveHodgePackage.traceTop`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology
open MeasureTheory Set HodgeConjecture.Cycles

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: Standart Reel Baz, Holomorfik Yön Korunumu ve Determinant Yasası ===

/-- Canonical bijection `Fin (2 * N) ≃ Fin N × Fin 2` pairing real and imaginary coordinates
`2 * j ↦ (j, 0)` and `2 * j + 1 ↦ (j, 1)`. -/
def finTwoMulEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by
    ext
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨j, b⟩
    ext <;> dsimp <;> omega

/-- Canonical `ℝ`-linear homeomorphism `(Fin (2 * N) → ℝ) ≃L[ℝ] (Fin N → ℂ)` identifying
`(x_0, y_0, …, x_{N-1}, y_{N-1})` with `(x_0 + i y_0, …, x_{N-1} + i y_{N-1})`. -/
def realCoordEquiv (N : ℕ) : (Fin (2 * N) → ℝ) ≃L[ℝ] (Fin N → ℂ) :=
  let toLin : (Fin (2 * N) → ℝ) →ₗ[ℝ] (Fin N → ℂ) :=
    { toFun := fun x j ↦
        (x ⟨2 * j.val, by omega⟩ : ℂ) + (x ⟨2 * j.val + 1, by omega⟩ : ℂ) * Complex.I
      map_add' := fun x y ↦ by
        funext j
        simp only [Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun r x ↦ by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
          Complex.ofReal_mul]
        ring }
  let invLin : (Fin N → ℂ) →ₗ[ℝ] (Fin (2 * N) → ℝ) :=
    { toFun := fun z i ↦
        if i.val % 2 = 0 then (z ⟨i.val / 2, by omega⟩).re else (z ⟨i.val / 2, by omega⟩).im
      map_add' := fun z w ↦ by
        funext i
        dsimp
        split_ifs <;> simp
      map_smul' := fun r z ↦ by
        funext i
        dsimp
        split_ifs <;> simp }
  let e : (Fin (2 * N) → ℝ) ≃ₗ[ℝ] (Fin N → ℂ) :=
    { toFun := toLin
      invFun := invLin
      map_add' := toLin.map_add
      map_smul' := toLin.map_smul
      left_inv := fun x ↦ by
        funext i
        dsimp [toLin, invLin]
        by_cases hpar : i.val % 2 = 0
        · simp only [hpar, ↓reduceIte, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          congr 1; ext; dsimp; omega
        · simp only [hpar, ↓reduceIte, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          congr 1; ext; dsimp; omega
      right_inv := fun z ↦ by
        funext j
        dsimp [toLin, invLin]
        have h0 : (2 * j.val) % 2 = 0 := by omega
        have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hd0 : (2 * j.val) / 2 = j.val := by omega
        have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
        simp only [h0, h1, ↓reduceIte, hd0, hd1, Fin.eta]
        exact Complex.re_add_im (z j) }
  e.toContinuousLinearEquiv

/-- Standard complex-oriented real basis of `Fin N → ℂ`:
`e_{2j} = Pi.single j 1`, `e_{2j+1} = Pi.single j Complex.I`. -/
def stdRealBasis (N : ℕ) : Module.Basis (Fin (2 * N)) ℝ (Fin N → ℂ) :=
  Module.Basis.ofEquivFun (realCoordEquiv N).symm.toLinearEquiv

lemma stdRealBasis_eq_realCoordEquiv_single (N : ℕ) (i : Fin (2 * N)) :
    stdRealBasis N i = realCoordEquiv N (Pi.single i (1 : ℝ)) := by
  simp [stdRealBasis, Module.Basis.ofEquivFun]

lemma stdRealBasis_even (N : ℕ) (j : Fin N) :
    stdRealBasis N ⟨2 * j.val, by omega⟩ = Pi.single j (1 : ℂ) := by
  rw [stdRealBasis_eq_realCoordEquiv_single]
  funext k
  change ((Pi.single (M := fun _ : Fin (2 * N) ↦ ℝ)
      (⟨2 * j.val, by omega⟩ : Fin (2 * N)) (1 : ℝ) ⟨2 * k.val, by omega⟩ : ℝ) : ℂ) +
    ((Pi.single (M := fun _ : Fin (2 * N) ↦ ℝ)
      (⟨2 * j.val, by omega⟩ : Fin (2 * N)) (1 : ℝ) ⟨2 * k.val + 1, by omega⟩ : ℝ) : ℂ) *
      Complex.I = (Pi.single j (1 : ℂ) : Fin N → ℂ) k
  by_cases h : k = j
  · subst h
    have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * k.val, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [Pi.single_eq_same]
  · have hne1 : (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.val, by omega⟩ := by
      intro heq; apply h; ext; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hne2 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.val, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

lemma stdRealBasis_odd (N : ℕ) (j : Fin N) :
    stdRealBasis N ⟨2 * j.val + 1, by omega⟩ = Pi.single j Complex.I := by
  rw [stdRealBasis_eq_realCoordEquiv_single]
  funext k
  change ((Pi.single (M := fun _ : Fin (2 * N) ↦ ℝ)
      (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) (1 : ℝ) ⟨2 * k.val, by omega⟩ : ℝ) : ℂ) +
    ((Pi.single (M := fun _ : Fin (2 * N) ↦ ℝ)
      (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) (1 : ℝ) ⟨2 * k.val + 1, by omega⟩ : ℝ) : ℂ) *
      Complex.I = (Pi.single j Complex.I : Fin N → ℂ) k
  by_cases h : k = j
  · subst h
    have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * k.val + 1, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [Pi.single_eq_same]
  · have hne1 : (⟨2 * k.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hne2 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
      intro heq; apply h; ext; have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- Currying equivalence `(Fin N × Fin 2 → ℝ) ≃ᵐ (Fin N → Fin 2 → ℝ)` preserves product
Lebesgue measure `volume`. -/
lemma volume_preserving_curry_finTwo (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ) volume volume := by
  refine ⟨(MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).measurable, ?_⟩
  have hsymm :
      (volume : Measure (Fin N → Fin 2 → ℝ)).map
        (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).symm = volume := by
    symm
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).symm.measurable
      (MeasurableSet.univ_pi ht)]
    have hpre :
        (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).symm ⁻¹' Set.univ.pi t =
          Set.univ.pi (fun j : Fin N ↦ Set.univ.pi (fun b : Fin 2 ↦ t (j, b))) := by
      ext f
      simp [Set.mem_pi, MeasurableEquiv.curry]
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin N × Fin 2 ↦ volume (t p)).symm
  have hmap := congrArg (Measure.map (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ)) hsymm
  rw [Measure.map_map (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).measurable
    (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).symm.measurable] at hmap
  have hid : (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ) ∘
      (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).symm = id :=
    (MeasurableEquiv.curry (Fin N) (Fin 2) ℝ).self_comp_symm
  rw [hid, Measure.map_id] at hmap
  exact hmap.symm

/-- **`realCoordEquiv N : (Fin (2 * N) → ℝ) ≃L[ℝ] (Fin N → ℂ)` Preserves Lebesgue Volume**
with exact constant `1`! -/
theorem measurePreserving_realCoordEquiv (N : ℕ) :
    MeasurePreserving (realCoordEquiv N) volume volume := by
  let e1 : (Fin (2 * N) → ℝ) ≃ᵐ (Fin N × Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin 2 ↦ ℝ) (finTwoMulEquiv N)
  let e2 : (Fin N × Fin 2 → ℝ) ≃ᵐ (Fin N → Fin 2 → ℝ) :=
    MeasurableEquiv.curry (Fin N) (Fin 2) ℝ
  let e3 : (Fin N → Fin 2 → ℝ) → (Fin N → ℂ) :=
    fun f j ↦ Complex.measurableEquivPi.symm (f j)
  have h1 : MeasurePreserving e1 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin N × Fin 2 ↦ ℝ) (finTwoMulEquiv N)
  have h2 : MeasurePreserving e2 volume volume := volume_preserving_curry_finTwo N
  have h3 : MeasurePreserving e3 volume volume :=
    volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_pi.symm
  have hcomp : (realCoordEquiv N : (Fin (2 * N) → ℝ) → (Fin N → ℂ)) = e3 ∘ e2 ∘ e1 := by
    funext x j
    change (x ⟨2 * j.val, by omega⟩ : ℂ) + (x ⟨2 * j.val + 1, by omega⟩ : ℂ) * Complex.I =
      (e1 x (j, 0) : ℂ) + (e1 x (j, 1) : ℂ) * Complex.I
    have h0 : e1 x (j, 0) = x ⟨2 * j.val, by omega⟩ := by
      change Equiv.piCongrLeft (fun _ : Fin N × Fin 2 ↦ ℝ) (finTwoMulEquiv N) x (j, 0) = _
      rw [Equiv.piCongrLeft_apply_eq_cast]
      rfl
    have h1' : e1 x (j, 1) = x ⟨2 * j.val + 1, by omega⟩ := by
      change Equiv.piCongrLeft (fun _ : Fin N × Fin 2 ↦ ℝ) (finTwoMulEquiv N) x (j, 1) = _
      rw [Equiv.piCongrLeft_apply_eq_cast]
      rfl
    rw [h0, h1']
  rw [hcomp]
  exact h3.comp (h2.comp h1)

/-- **Holomorphic Orientation-Preservation Identity (`det_ℝ A = |det_ℂ A|² ≥ 0`)**:
For EVERY `ℂ`-linear endomorphism `A : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)`, the determinant of its
underlying `ℝ`-linear map equals `Complex.normSq (LinearMap.det A)`! -/
theorem det_restrictScalars_complex {N : ℕ} (A : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) :
    LinearMap.det (A.restrictScalars ℝ) = Complex.normSq (LinearMap.det A) := by
  -- Split real basis `b : Fin N ⊕ Fin N → (Fin N → ℂ)` (`inl j ↦ e_j`, `inr j ↦ i • e_j`):
  let splitEquiv : Fin (2 * N) ≃ Fin N ⊕ Fin N :=
    (finTwoMulEquiv N).trans
      { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        invFun := fun s ↦ match s with | Sum.inl j => (j, 0) | Sum.inr j => (j, 1)
        left_inv := fun ⟨j, b⟩ ↦ by fin_cases b <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl }
  let b : Module.Basis (Fin N ⊕ Fin N) ℝ (Fin N → ℂ) := (stdRealBasis N).reindex splitEquiv
  have hb_inl : ∀ j : Fin N, b (Sum.inl j) = Pi.single j (1 : ℂ) := fun j ↦ by
    rw [Module.Basis.reindex_apply]
    have hs : splitEquiv.symm (Sum.inl j) = ⟨2 * j.val, by omega⟩ := by
      ext; simp [splitEquiv, finTwoMulEquiv]
    rw [hs, stdRealBasis_even]
  have hb_inr : ∀ j : Fin N, b (Sum.inr j) = Pi.single j Complex.I := fun j ↦ by
    rw [Module.Basis.reindex_apply]
    have hs : splitEquiv.symm (Sum.inr j) = ⟨2 * j.val + 1, by omega⟩ := by
      ext; simp [splitEquiv, finTwoMulEquiv]
    rw [hs, stdRealBasis_odd]
  have hrepr_inl : ∀ (z : Fin N → ℂ) (i : Fin N), b.repr z (Sum.inl i) = (z i).re := by
    intro z i
    change (stdRealBasis N).repr z (splitEquiv.symm (Sum.inl i)) = (z i).re
    have hs : splitEquiv.symm (Sum.inl i) = ⟨2 * i.val, by omega⟩ := by
      ext; simp [splitEquiv, finTwoMulEquiv]
    rw [hs]
    change (if (2 * i.val) % 2 = 0 then (z ⟨(2 * i.val) / 2, _⟩).re
      else (z ⟨(2 * i.val) / 2, _⟩).im) = (z i).re
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have hd : (2 * i.val) / 2 = i.val := by omega
    simp [h0, hd]
  have hrepr_inr : ∀ (z : Fin N → ℂ) (i : Fin N), b.repr z (Sum.inr i) = (z i).im := by
    intro z i
    change (stdRealBasis N).repr z (splitEquiv.symm (Sum.inr i)) = (z i).im
    have hs : splitEquiv.symm (Sum.inr i) = ⟨2 * i.val + 1, by omega⟩ := by
      ext; simp [splitEquiv, finTwoMulEquiv]
    rw [hs]
    change (if (2 * i.val + 1) % 2 = 0 then (z ⟨(2 * i.val + 1) / 2, _⟩).re
      else (z ⟨(2 * i.val + 1) / 2, _⟩).im) = (z i).im
    have hd : (2 * i.val + 1) / 2 = i.val := by omega
    simp [hd]
  let bC := Pi.basisFun ℂ (Fin N)
  let M : Matrix (Fin N) (Fin N) ℂ := LinearMap.toMatrix bC bC A
  let R : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ (M i j).re
  let Im : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ (M i j).im
  have hM_col : ∀ i j : Fin N, A (Pi.single j (1 : ℂ)) i = M i j := fun i j ↦ rfl
  have hsingleI : ∀ j : Fin N,
      (Pi.single j Complex.I : Fin N → ℂ) = Complex.I • (Pi.single j (1 : ℂ) : Fin N → ℂ) := by
    intro j; funext k; by_cases hk : k = j <;> simp [hk]
  have htoMat : LinearMap.toMatrix b b (A.restrictScalars ℝ) = Matrix.fromBlocks R (-Im) Im R := by
    ext p q
    rcases p with i | i <;> rcases q with j | j
    · rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hb_inl, hrepr_inl,
        Matrix.fromBlocks_apply₁₁]
      exact congrArg Complex.re (hM_col i j)
    · rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hb_inr, hrepr_inl,
        Matrix.fromBlocks_apply₁₂]
      have hAI : A (Pi.single j Complex.I) = Complex.I • A (Pi.single j 1) := by
        rw [hsingleI j, map_smul]
      rw [hAI, Pi.smul_apply, smul_eq_mul, hM_col]
      simp [Im]
      rfl
    · rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hb_inl, hrepr_inr,
        Matrix.fromBlocks_apply₂₁]
      exact congrArg Complex.im (hM_col i j)
    · rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hb_inr, hrepr_inr,
        Matrix.fromBlocks_apply₂₂]
      have hAI : A (Pi.single j Complex.I) = Complex.I • A (Pi.single j 1) := by
        rw [hsingleI j, map_smul]
      rw [hAI, Pi.smul_apply, smul_eq_mul, hM_col]
      simp [R]
  rw [← LinearMap.det_toMatrix b, htoMat, ← LinearMap.det_toMatrix bC]
  apply Complex.ofReal_injective
  have hmap_det : ((Matrix.fromBlocks R (-Im) Im R).det : ℂ) =
      (Complex.ofRealHom.mapMatrix (Matrix.fromBlocks R (-Im) Im R)).det :=
    RingHom.map_det Complex.ofRealHom (Matrix.fromBlocks R (-Im) Im R)
  rw [hmap_det]
  let Rℂ : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofRealHom
  let Imℂ : Matrix (Fin N) (Fin N) ℂ := Im.map Complex.ofRealHom
  have hB : Complex.ofRealHom.mapMatrix (Matrix.fromBlocks R (-Im) Im R) =
      Matrix.fromBlocks Rℂ (-Imℂ) Imℂ Rℂ := by
    ext p q; rcases p with i | i <;> rcases q with j | j <;> simp [Rℂ, Imℂ]
  rw [hB]
  let U : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ))
      0 (1 : Matrix (Fin N) (Fin N) ℂ)
  let Uinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ))
      0 (1 : Matrix (Fin N) (Fin N) ℂ)
  have hUU : Uinv * U = 1 := by
    simp [U, Uinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hUU' : U * Uinv = 1 := by
    simp [U, Uinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hconj : Uinv * Matrix.fromBlocks Rℂ (-Imℂ) Imℂ Rℂ * U =
      Matrix.fromBlocks ((starRingEnd ℂ).mapMatrix M) 0 Imℂ M := by
    have hM_eq : Rℂ + Complex.I • Imℂ = M := by
      ext i j
      change ((M i j).re : ℂ) + Complex.I * ((M i j).im : ℂ) = M i j
      rw [mul_comm Complex.I]
      exact Complex.re_add_im (M i j)
    have hMbar_eq : Rℂ - Complex.I • Imℂ = (starRingEnd ℂ).mapMatrix M := by
      ext i j
      change ((M i j).re : ℂ) - Complex.I * ((M i j).im : ℂ) = (starRingEnd ℂ) (M i j)
      apply Complex.ext <;> simp
    have h11 : Rℂ + (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * Imℂ =
        (starRingEnd ℂ).mapMatrix M := by
      rw [← hMbar_eq, Matrix.smul_mul, Matrix.one_mul, neg_smul, sub_eq_add_neg]
    have h12 : (Rℂ + (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * Imℂ) *
          (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        (-Imℂ + (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * Rℂ) = 0 := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
      abel
    have h22 : Imℂ * (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) + Rℂ = M := by
      rw [← hM_eq, Matrix.mul_smul, Matrix.mul_one, add_comm]
    simp only [U, Uinv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [h12, h11, h22]
  have hdet_eq :
      (Matrix.fromBlocks Rℂ (-Imℂ) Imℂ Rℂ).det =
        (Uinv * Matrix.fromBlocks Rℂ (-Imℂ) Imℂ Rℂ * U).det :=
    (Matrix.det_conj_of_mul_eq_one hUU hUU').symm
  rw [hdet_eq, hconj, Matrix.det_fromBlocks_zero₁₂, ← RingHom.map_det (starRingEnd ℂ) M,
    Complex.conj_mul']
  exact_mod_cast (Complex.normSq_eq_norm_sq M.det).symm

lemma det_restrictScalars_complex_nonneg {N : ℕ} (A : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) :
    0 ≤ LinearMap.det (A.restrictScalars ℝ) := by
  rw [det_restrictScalars_complex]
  exact Complex.normSq_nonneg _

/-- Every holomorphic chart transition has non-negative (in fact strictly positive) real Jacobian
determinant! -/
theorem det_chartTransition_pos {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M (Fin N → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin N → ℂ) M) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M)
    {w : Fin N → ℂ} (hw : w ∈ (e₁.symm.trans e₂).source) :
    0 < LinearMap.det (fderiv ℝ (e₁.symm.trans e₂) w).toLinearMap := by
  have htr_C : ∀ {c₁ c₂ : OpenPartialHomeomorph M (Fin N → ℂ)},
      c₁ ∈ atlas (Fin N → ℂ) M → c₂ ∈ atlas (Fin N → ℂ) M →
      ContDiffOn ℂ ω (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    intro c₁ c₂ hc₁ hc₂ z hz
    have hmem := ((contDiffGroupoid ω (𝓘(ℂ, Fin N → ℂ))).compatible hc₁ hc₂).1 z
      ⟨by simpa using hz, ⟨z, rfl⟩⟩
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.preimage_id, Set.inter_univ] using hmem
  have hdiffC : DifferentiableAt ℂ (e₁.symm.trans e₂) w :=
    ((htr_C he₁ he₂).contDiffAt
      ((e₁.symm.trans e₂).open_source.mem_nhds hw)).differentiableAt (by simp)
  have hEq : (fderiv ℝ (e₁.symm.trans e₂) w).toLinearMap =
      (fderiv ℂ (e₁.symm.trans e₂) w).toLinearMap.restrictScalars ℝ :=
    LinearMap.ext fun v ↦ congrArg (fun L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) ↦ L v)
      (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hEq, det_restrictScalars_complex]
  have htr2 : (e₁.symm.trans e₂) w ∈ (e₂.symm.trans e₁).source := by
    refine ⟨e₂.map_source hw.2, ?_⟩
    have hw2 : e₁.symm w ∈ e₂.source := hw.2
    change e₂.symm (e₂ (e₁.symm w)) ∈ e₁.source
    rw [e₂.left_inv hw2]
    exact e₁.map_target hw.1
  have hdiffC2 : DifferentiableAt ℂ (e₂.symm.trans e₁) ((e₁.symm.trans e₂) w) :=
    ((htr_C he₂ he₁).contDiffAt
      ((e₂.symm.trans e₁).open_source.mem_nhds htr2)).differentiableAt (by simp)
  have hev : (e₂.symm.trans e₁) ∘ (e₁.symm.trans e₂) =ᶠ[𝓝 w] id := by
    filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hw] with x hx
    have hx1 : x ∈ e₁.target := hx.1
    have hx2 : e₁.symm x ∈ e₂.source := hx.2
    change e₁ (e₂.symm (e₂ (e₁.symm x))) = x
    rw [e₂.left_inv hx2, e₁.right_inv hx1]
  have hcomp :
      (fderiv ℂ (e₂.symm.trans e₁) ((e₁.symm.trans e₂) w)).toLinearMap.comp
          (fderiv ℂ (e₁.symm.trans e₂) w).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have hc := congrArg (fun L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ L v)
        ((fderiv_comp w hdiffC2 hdiffC).symm.trans (hev.fderiv_eq.trans fderiv_id))
      simpa [ContinuousLinearMap.comp_apply] using hc
  have hdet_ne : LinearMap.det (fderiv ℂ (e₁.symm.trans e₂) w).toLinearMap ≠ 0 := by
    intro h0
    have hmul := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id, h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact Complex.normSq_pos.mpr hdet_ne

/-- **Top-Form Pullback Determinant Law**: for any alternating `(2N)`-form `η` on `Fin N → ℂ` and
any `ℝ`-linear map `L`, `η (L ∘ stdRealBasis N) = (det_ℝ L) • η (stdRealBasis N)`! -/
theorem topAlt_compCLM_stdRealBasis {N : ℕ}
    (η : (Fin N → ℂ) [⋀^Fin (2 * N)]→L[ℝ] ℂ) (L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) :
    η (L ∘ stdRealBasis N) = ((LinearMap.det L.toLinearMap : ℝ) : ℂ) * η (stdRealBasis N) := by
  let b := stdRealBasis N
  -- Real alternating map helper: every top-degree `ℝ`-valued alternating map is a scalar multiple
  -- of `b.det`, hence transforms by `LinearMap.det L.toLinearMap`!
  have hreal : ∀ (μ : (Fin N → ℂ) [⋀^Fin (2 * N)]→ₗ[ℝ] ℝ),
      μ (L ∘ b) = LinearMap.det L.toLinearMap * μ b := by
    intro μ
    have hbasis_eq : ∀ u : Fin (2 * N) → Fin N → ℂ,
        μ u = μ b * b.det u := by
      intro u
      have hu : u = fun j ↦ ∑ i : Fin (2 * N), b.repr (u j) i • b i :=
        funext fun j ↦ (b.sum_repr (u j)).symm
      conv_lhs => rw [hu]
      change μ.toMultilinearMap (fun j ↦ ∑ i : Fin (2 * N), b.repr (u j) i • b i) = _
      rw [μ.toMultilinearMap.map_sum_finset]
      have hterm : ∀ t : Fin (2 * N) → Fin (2 * N),
          μ (fun j ↦ b.repr (u j) (t j) • b (t j)) =
            if ht : Function.Bijective t then
              (Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤ) •
                ((∏ j : Fin (2 * N), b.repr (u j) (t j)) * μ b)
            else 0 := by
        intro t
        rw [μ.map_smul_univ]
        by_cases ht : Function.Bijective t
        · simp only [ht, ↓reduceDIte]
          let σ : Equiv.Perm (Fin (2 * N)) := Equiv.ofBijective t ht
          have hcomp : (fun j ↦ b (t j)) = b ∘ σ := rfl
          rw [hcomp, μ.map_perm b σ]
          simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
          ring
        · simp only [ht, ↓reduceDIte]
          have hnotinj : ¬ Function.Injective t := fun hinj ↦
            ht ((Finite.injective_iff_bijective).mp hinj)
          rw [Function.not_injective_iff] at hnotinj
          obtain ⟨i, j, hij, hne⟩ := hnotinj
          rw [μ.map_eq_zero_of_eq _ (by simp [hij]) hne, smul_zero]
      change ∑ t : Fin (2 * N) → Fin (2 * N), μ (fun j ↦ b.repr (u j) (t j) • b (t j)) = _
      simp_rw [hterm]
      have hfilt :
          (∑ t : Fin (2 * N) → Fin (2 * N),
              if ht : Function.Bijective t then
                (Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤ) •
                  ((∏ j : Fin (2 * N), b.repr (u j) (t j)) * μ b)
              else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * N) → Fin (2 * N) ↦ Function.Bijective t),
              (if ht : Function.Bijective t then
                (Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤ) •
                  ((∏ j : Fin (2 * N), b.repr (u j) (t j)) * μ b)
              else 0) := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun t : Fin (2 * N) → Fin (2 * N) ↦ Function.Bijective t)
            Finset.univ)]
        intro t _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp only [hnot, ↓reduceDIte]
      rw [hfilt]
      have hsum_perm :
          ∑ σ : Equiv.Perm (Fin (2 * N)),
              (Equiv.Perm.sign σ : ℤ) • ((∏ j : Fin (2 * N), b.repr (u j) (σ j)) * μ b) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * N) → Fin (2 * N) ↦ Function.Bijective t),
              (if ht : Function.Bijective t then
                (Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤ) •
                  ((∏ j : Fin (2 * N), b.repr (u j) (t j)) * μ b)
              else 0) :=
        Finset.sum_bij (fun (σ : Equiv.Perm (Fin (2 * N))) _ ↦ (σ : Fin (2 * N) → Fin (2 * N)))
          (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
          (fun σ₁ _ σ₂ _ h ↦ Equiv.coe_fn_injective h)
          (fun t ht ↦ ⟨Equiv.ofBijective t (Finset.mem_filter.mp ht).2, Finset.mem_univ _, rfl⟩)
          (fun σ _ ↦ by
            simp only [σ.bijective, ↓reduceDIte]
            have hof : Equiv.ofBijective (σ : Fin (2 * N) → Fin (2 * N)) σ.bijective = σ := by
              ext i; rfl
            rw [hof])
      rw [← hsum_perm]
      have hdet_u : b.det u = ∑ σ : Equiv.Perm (Fin (2 * N)),
          (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (2 * N), b.repr (u j) (σ j) := by
        rw [b.det_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1
      rw [hdet_u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [zsmul_eq_mul]
      ring
    rw [hbasis_eq (L ∘ b)]
    change μ b * b.det (L.toLinearMap ∘ b) = LinearMap.det L.toLinearMap * μ b
    rw [b.det_comp L.toLinearMap b, b.det_self, mul_one, mul_comm]
  let μRe : (Fin N → ℂ) [⋀^Fin (2 * N)]→ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.compAlternatingMap η.toAlternatingMap
  let μIm : (Fin N → ℂ) [⋀^Fin (2 * N)]→ₗ[ℝ] ℝ :=
    Complex.imCLM.toLinearMap.compAlternatingMap η.toAlternatingMap
  apply Complex.ext
  · simpa [μRe] using hreal μRe
  · simpa [μIm] using hreal μIm

-- === BÖLÜM 2: C^∞ Diferansiyel Formlar ve Kompakt Birlik Bölünmeleri ===

/-- A `C^∞` complex-valued differential `k`-form on a complex `N`-manifold `M`
(identical to `SmoothDifferentialForm` except `ContDiffOn ℝ ∞` so smooth partitions of unity
act on it directly). -/
structure CInfDifferentialForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) where
  /-- Chart representative `ω_e : ℂ^N → Λ^k_ℝ(ℂ^N, ℂ)`. -/
  inChart : (e : OpenPartialHomeomorph M (Fin N → ℂ)) → e ∈ atlas (Fin N → ℂ) M →
    (Fin N → ℂ) → ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
  /-- Zero outside `e.target`. -/
  zero_outside : ∀ (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    (w : Fin N → ℂ), w ∉ e.target → inChart e he w = 0
  /-- `C^∞` smoothness on `e.target`. -/
  contDiffOn : ∀ (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M),
    ContDiffOn ℝ ∞ (inChart e he) e.target
  /-- Pullback compatibility across overlapping holomorphic charts. -/
  pullback_compat :
    ∀ (e₁ : OpenPartialHomeomorph M (Fin N → ℂ)) (he₁ : e₁ ∈ atlas (Fin N → ℂ) M)
      (e₂ : OpenPartialHomeomorph M (Fin N → ℂ)) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M)
      (w : Fin N → ℂ), w ∈ (e₁.symm.trans e₂).source →
      (inChart e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
        (fderiv ℝ (e₁.symm.trans e₂) w) = inChart e₁ he₁ w

namespace CInfDifferentialForm

variable {N : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
  {k : ℕ}

@[ext]
theorem ext {α β : CInfDifferentialForm N M k}
    (h : ∀ e he w, α.inChart e he w = β.inChart e he w) : α = β := by
  cases α; cases β; congr; funext e he w; exact h e he w

instance : Zero (CInfDifferentialForm N M k) where
  zero :=
    { inChart := fun _ _ _ ↦ 0
      zero_outside := fun _ _ _ _ ↦ rfl
      contDiffOn := fun _ _ ↦ contDiffOn_const
      pullback_compat := fun _ _ _ _ _ _ ↦ by ext v; rfl }

instance : Add (CInfDifferentialForm N M k) where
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

instance : Neg (CInfDifferentialForm N M k) where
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

instance : SMul ℂ (CInfDifferentialForm N M k) where
  smul c α :=
    { inChart := fun e he w ↦ c • α.inChart e he w
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, smul_zero]
      contDiffOn := fun e he ↦
        (c • ContinuousLinearMap.id ℝ ((Fin N → ℂ) [⋀^Fin k]→L[ℝ] ℂ)).contDiff.comp_contDiffOn
          (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        ext v
        change c * (α.inChart e₂ he₂ ((e₁.symm.trans e₂) w)
            (fderiv ℝ (e₁.symm.trans e₂) w ∘ v)) = c * (α.inChart e₁ he₁ w v)
        rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
          α.pullback_compat e₁ he₁ e₂ he₂ w hw] }

instance : AddCommGroup (CInfDifferentialForm N M k) where
  add_assoc a b c := CInfDifferentialForm.ext fun e he w ↦ add_assoc (a.inChart e he w) _ _
  zero_add a := CInfDifferentialForm.ext fun e he w ↦ zero_add (a.inChart e he w)
  add_zero a := CInfDifferentialForm.ext fun e he w ↦ add_zero (a.inChart e he w)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := CInfDifferentialForm.ext fun e he w ↦ neg_add_cancel (a.inChart e he w)
  add_comm a b := CInfDifferentialForm.ext fun e he w ↦ add_comm (a.inChart e he w) _

instance : Module ℂ (CInfDifferentialForm N M k) where
  one_smul a := CInfDifferentialForm.ext fun e he w ↦ one_smul ℂ (a.inChart e he w)
  mul_smul c d a := CInfDifferentialForm.ext fun e he w ↦ mul_smul c d (a.inChart e he w)
  smul_zero c := CInfDifferentialForm.ext fun _ _ _ ↦ smul_zero c
  smul_add c a _b := CInfDifferentialForm.ext fun e he w ↦ smul_add c (a.inChart e he w) _
  add_smul c d a := CInfDifferentialForm.ext fun e he w ↦ add_smul c d (a.inChart e he w)
  zero_smul a := CInfDifferentialForm.ext fun e he w ↦ zero_smul ℂ (a.inChart e he w)

@[simp]
lemma inChart_zero (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    (w : Fin N → ℂ) : (0 : CInfDifferentialForm N M k).inChart e he w = 0 := rfl

@[simp]
lemma inChart_add (α β : CInfDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (α + β).inChart e he w = α.inChart e he w + β.inChart e he w := rfl

@[simp]
lemma inChart_smul (c : ℂ) (α : CInfDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (c • α).inChart e he w = c • α.inChart e he w := rfl

lemma inChart_sum {ι : Type*} (s : Finset ι) (f : ι → CInfDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (∑ i ∈ s, f i).inChart e he w = ∑ i ∈ s, (f i).inChart e he w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Degree-cast `ℂ`-linear equivalence
`CInfDifferentialForm N M m ≃ₗ[ℂ] CInfDifferentialForm N M n`. -/
def castDeg {m n : ℕ} (h : m = n) :
    CInfDifferentialForm N M m ≃ₗ[ℂ] CInfDifferentialForm N M n where
  toFun α :=
    { inChart := fun e he w ↦ altDomCast h (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, map_zero]
      contDiffOn := fun e he ↦ (altDomCast h).contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [altDomCast_compCLM, α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  invFun β :=
    { inChart := fun e he w ↦ altDomCast h.symm (β.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [β.zero_outside e he w hw, map_zero]
      contDiffOn := fun e he ↦ (altDomCast h.symm).contDiff.comp_contDiffOn (β.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [altDomCast_compCLM, β.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  left_inv α := by
    ext e he w v
    change α.inChart e he w ((v ∘ finCongr h.symm) ∘ finCongr h) = α.inChart e he w v
    congr 1
  right_inv β := by
    ext e he w v
    change β.inChart e he w ((v ∘ finCongr h) ∘ finCongr h.symm) = β.inChart e he w v
    congr 1
  map_add' _ _ := by ext e he w v; rfl
  map_smul' _ _ := by ext e he w v; rfl

end CInfDifferentialForm

/-- Canonical inclusion of `C^ω` `SmoothDifferentialForm` into `C^∞` `CInfDifferentialForm`. -/
def SmoothDifferentialForm.toCInf {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm N M k →ₗ[ℂ] CInfDifferentialForm N M k where
  toFun α :=
    { inChart := α.inChart
      zero_outside := α.zero_outside
      contDiffOn := fun e he ↦ (α.contDiffOn e he).of_le (by simp)
      pullback_compat := α.pullback_compat }
  map_add' _ _ := by ext e he w; rfl
  map_smul' _ _ := by ext e he w; rfl

@[simp]
lemma SmoothDifferentialForm.inChart_toCInf {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M) (w : Fin N → ℂ) :
    (SmoothDifferentialForm.toCInf k α).inChart e he w = α.inChart e he w :=
  rfl

/-- `C^∞` conjugation `α ↦ conj α` on `CInfDifferentialForm`. -/
def cinfConjForm (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    CInfDifferentialForm N M k →ₗ[ℝ] CInfDifferentialForm N M k where
  toFun α :=
    { inChart := fun e he w ↦ conjAltForm (α.inChart e he w)
      zero_outside := fun e he w hw ↦ by rw [α.zero_outside e he w hw, map_zero]
      contDiffOn := fun e he ↦ conjAltForm.contDiff.comp_contDiffOn (α.contDiffOn e he)
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        rw [conjAltForm_compCLM, α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  map_add' _ _ := by ext e he w v; simp
  map_smul' r α := by
    ext e he w v
    change star ((r : ℂ) * α.inChart e he w v) = (r : ℂ) * star (α.inChart e he w v)
    simp

open Classical in
/-- Global exterior derivative on `CInfDifferentialForm N M k`. -/
def cinfExtDeriv (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) :
    CInfDifferentialForm N M k →ₗ[ℂ] CInfDifferentialForm N M (k + 1) where
  toFun α :=
    { inChart := fun e he w ↦ if w ∈ e.target then extDeriv (α.inChart e he) w else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he ↦ by
        have hcd : ContDiffOn ℝ ∞ (extDeriv (α.inChart e he)) e.target := by
          have hfderiv : ContDiffOn ℝ ∞ (fderivWithin ℝ (α.inChart e he) e.target) e.target :=
            (α.contDiffOn e he).fderivWithin e.open_target.uniqueDiffOn (by simp)
          have hclm : ContDiffOn ℝ ∞
              (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin N → ℂ) ℂ
                (fderivWithin ℝ (α.inChart e he) e.target x)) e.target :=
            (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
              (Fin N → ℂ) ℂ).contDiff.comp_contDiffOn hfderiv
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
          (((chartTransition_contDiffOn_real he₁ he₂).of_le (by simp)).contDiffAt
            (htr_open.mem_nhds hw))
        rw [hev.extDeriv_eq, extDeriv_pullback hα_diff htr_cd (by simp)] }
  map_add' α β := CInfDifferentialForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target
    · simp only [CInfDifferentialForm.inChart_add, hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hβ : DifferentiableAt ℝ (β.inChart e he) w :=
        ((β.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      exact extDeriv_add hα hβ
    · simp [hw]
  map_smul' c α := CInfDifferentialForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target
    · simp only [CInfDifferentialForm.inChart_smul, RingHom.id_apply, hw, ↓reduceIte]
      have hα : DifferentiableAt ℝ (α.inChart e he) w :=
        ((α.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      exact extDeriv_smul_complex c hα
    · simp [hw]

lemma cinfExtDeriv_inChart_of_mem {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : CInfDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    {w : Fin N → ℂ} (hw : w ∈ e.target) :
    (cinfExtDeriv N M k α).inChart e he w = extDeriv (α.inChart e he) w := by
  classical
  change (if w ∈ e.target then extDeriv (α.inChart e he) w else 0) = _
  simp [hw]

lemma toCInf_globalExtDeriv {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) :
    SmoothDifferentialForm.toCInf (k + 1) (globalExtDeriv N M k α) =
      cinfExtDeriv N M k (SmoothDifferentialForm.toCInf k α) := by
  ext e he w
  by_cases hw : w ∈ e.target
  · rw [SmoothDifferentialForm.inChart_toCInf, globalExtDeriv_inChart_of_mem α e he hw,
      cinfExtDeriv_inChart_of_mem _ e he hw]
    rfl
  · rw [(SmoothDifferentialForm.toCInf (k + 1) (globalExtDeriv N M k α)).zero_outside e he w hw,
      (cinfExtDeriv N M k (SmoothDifferentialForm.toCInf k α)).zero_outside e he w hw]

open Classical in
/-- Multiplication of a `C^∞` differential `k`-form by a smooth real function `ρ : M → ℝ`. -/
def cinfSmulFun {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (ρ : M → ℝ)
    (hρ : ∀ e, e ∈ atlas (Fin N → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target) :
    CInfDifferentialForm N M k →ₗ[ℂ] CInfDifferentialForm N M k where
  toFun α :=
    { inChart := fun e he w ↦
        if w ∈ e.target then (ρ (e.symm w) : ℂ) • α.inChart e he w else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e he ↦ by
        have h1 : ContDiffOn ℝ ∞ (fun w ↦ (ρ (e.symm w) : ℂ)) e.target :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ e he)
        have h2 : ContDiffOn ℝ ∞ (fun w ↦ (ρ (e.symm w) : ℂ) • α.inChart e he w) e.target :=
          ContDiffOn.smul (𝕜 := ℝ) h1 (α.contDiffOn e he)
        exact h2.congr fun _ hw ↦ by simp [hw]
      pullback_compat := fun e₁ he₁ e₂ he₂ w hw ↦ by
        have h1 : w ∈ e₁.target := hw.1
        have h2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        simp only [h1, h2, ↓reduceIte]
        have hw2 : e₁.symm w ∈ e₂.source := hw.2
        have hpt : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw2
        rw [hpt]
        ext v
        change (ρ (e₁.symm w) : ℂ) *
            ((α.inChart e₂ he₂ ((e₁.symm.trans e₂) w)).compContinuousLinearMap
              (fderiv ℝ (e₁.symm.trans e₂) w) v) =
          (ρ (e₁.symm w) : ℂ) * (α.inChart e₁ he₁ w v)
        rw [α.pullback_compat e₁ he₁ e₂ he₂ w hw] }
  map_add' α β := CInfDifferentialForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target <;> simp [hw, smul_add]
  map_smul' c α := CInfDifferentialForm.ext fun e he w ↦ by
    by_cases hw : w ∈ e.target
    · simp only [CInfDifferentialForm.inChart_smul, RingHom.id_apply, hw, ↓reduceIte]
      exact smul_comm (ρ (e.symm w) : ℂ) c (α.inChart e he w)
    · simp [hw]

lemma cinfSmulFun_inChart_of_mem {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {ρ : M → ℝ}
    (hρ : ∀ e, e ∈ atlas (Fin N → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target)
    (α : CInfDifferentialForm N M k)
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    {w : Fin N → ℂ} (hw : w ∈ e.target) :
    (cinfSmulFun ρ hρ α).inChart e he w = (ρ (e.symm w) : ℂ) • α.inChart e he w := by
  classical
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

/-- Every complex analytic `C^ω` manifold is automatically a real `C^∞` manifold! -/
lemma isManifold_real_infty (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    IsManifold (𝓘(ℝ, Fin N → ℂ)) ∞ M :=
  isManifold_of_contDiffOn (𝓘(ℝ, Fin N → ℂ)) ∞ M fun e₁ e₂ he₁ he₂ ↦ by
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using
      (chartTransition_contDiffOn_real he₁ he₂).of_le (by simp)

/-- A finite smooth partition of unity on a complex manifold `M` subordinate to charts in the
atlas of `M` (cleanly packaged with `Fin count` index for universe-independent integration!). -/
structure FiniteChartPartitionOfUnity (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] where
  /-- Number of partition pieces. -/
  count : ℕ
  /-- Chart containing the support of each piece. -/
  chart : Fin count → OpenPartialHomeomorph M (Fin N → ℂ)
  /-- Every chart lies in the complex atlas of `M`. -/
  chart_mem : ∀ i, chart i ∈ atlas (Fin N → ℂ) M
  /-- Smooth partition functions `ρ_i : M → ℝ`. -/
  func : Fin count → M → ℝ
  /-- Each `ρ_i` is `C^∞` in every chart of `M`. -/
  contDiffOn_chart : ∀ i e (_he : e ∈ atlas (Fin N → ℂ) M),
    ContDiffOn ℝ ∞ (func i ∘ e.symm) e.target
  /-- Non-negativity `0 ≤ ρ_i x`. -/
  nonneg : ∀ i x, 0 ≤ func i x
  /-- Topological support of `ρ_i` lies inside `(chart i).source`. -/
  tsupport_subset : ∀ i, tsupport (func i) ⊆ (chart i).source
  /-- Partition of unity identity `∑_i ρ_i(x) = 1`. -/
  sum_eq_one : ∀ x : M, ∑ i, func i x = 1

/-- **Existence of a Finite Smooth Chart Partition of Unity** on EVERY compact Hausdorff complex
manifold `M`, constructed directly from Mathlib's `SmoothPartitionOfUnity`! -/
theorem exists_finiteChartPartitionOfUnity (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    Nonempty (FiniteChartPartitionOfUnity N M) := by
  classical
  have : IsManifold (𝓘(ℝ, Fin N → ℂ)) ∞ M := isManifold_real_infty N M
  obtain ⟨f, hsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (I := 𝓘(ℝ, Fin N → ℂ)) M
  -- Because `f.locallyFinite'` is locally finite and `M` is compact, only finitely many `x : M`
  -- have nonempty `Function.support (f x)`!
  let active : Set M := {x : M | (Function.support (f x)).Nonempty}
  have hfin : active.Finite := by
    have hcov : ∀ y : M, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
        {x : M | (Function.support (f x) ∩ U).Nonempty}.Finite := by
      intro y
      obtain ⟨U, hU_nhds, hU_fin⟩ := f.locallyFinite' y
      obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU_nhds
      refine ⟨V, hV_open, hyV, hU_fin.subset fun x hx ↦ ?_⟩
      exact hx.mono (Set.inter_subset_inter_right _ hVU)
    choose U hU_open hyU hU_fin using hcov
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyU y⟩)
    have hsub_union : active ⊆ ⋃ y ∈ t, {x : M | (Function.support (f x) ∩ U y).Nonempty} := by
      intro x ⟨z, hz⟩
      have hz_cov : z ∈ ⋃ y ∈ t, U y := ht (Set.mem_univ z)
      rw [Set.mem_iUnion₂] at hz_cov
      obtain ⟨y, hy, hzy⟩ := hz_cov
      exact Set.mem_iUnion₂.mpr ⟨y, hy, ⟨z, hz, hzy⟩⟩
    exact (t.finite_toSet.biUnion fun y _ ↦ hU_fin y).subset hsub_union
  let F : Finset M := hfin.toFinset
  let eIdx : Fin F.card ≃ {x : M // x ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  have hcontDiff : ∀ (x : M) (e : OpenPartialHomeomorph M (Fin N → ℂ)),
      e ∈ atlas (Fin N → ℂ) M → ContDiffOn ℝ ∞ ((f x) ∘ e.symm) e.target := by
    intro x e he w hw
    let y : M := e.symm w
    let c := chartAt (Fin N → ℂ) y
    have hc : c ∈ atlas (Fin N → ℂ) M := chart_mem_atlas _ _
    have hfx : ContDiffOn ℝ ∞ ((f x) ∘ c.symm) c.target := by
      have h0 := (contMDiff_iff.mp (f x).contMDiff).2 y (f x y)
      simpa [c, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        PartialEquiv.trans_source, PartialEquiv.trans_target, Set.preimage_id,
        Set.inter_univ, Set.univ_inter] using h0
    have htr : ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source :=
      (chartTransition_contDiffOn_real he hc).of_le (by simp)
    have hmem_tr : w ∈ (e.symm.trans c).source := ⟨hw, mem_chart_source _ _⟩
    have htr_at : ContDiffAt ℝ ∞ (e.symm.trans c) w :=
      htr.contDiffAt ((e.symm.trans c).open_source.mem_nhds hmem_tr)
    have hfx_at : ContDiffAt ℝ ∞ ((f x) ∘ c.symm) ((e.symm.trans c) w) :=
      hfx.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
    have hev : ((f x) ∘ e.symm) =ᶠ[𝓝 w] ((f x) ∘ c.symm) ∘ (e.symm.trans c) := by
      filter_upwards [(e.symm.trans c).open_source.mem_nhds hmem_tr] with z hz
      have hzc : e.symm z ∈ c.source := hz.2
      change f x (e.symm z) = f x (c.symm (c (e.symm z)))
      rw [c.left_inv hzc]
    exact ((hfx_at.comp w htr_at).congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨{
    count := F.card
    chart := fun i ↦ chartAt (Fin N → ℂ) (eIdx i).val
    chart_mem := fun i ↦ chart_mem_atlas _ _
    func := fun i ↦ f (eIdx i).val
    contDiffOn_chart := fun i e he ↦ hcontDiff (eIdx i).val e he
    nonneg := fun i y ↦ f.nonneg (eIdx i).val y
    tsupport_subset := fun i ↦ hsub (eIdx i).val
    sum_eq_one := fun y ↦ by
      have hsum_F : ∑ i : Fin F.card, f (eIdx i).val y = ∑ x ∈ F, f x y := by
        rw [← Finset.sum_coe_sort F (fun x ↦ f x y)]
        exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
      rw [hsum_F]
      have hfin_eq : ∑ x ∈ F, f x y = ∑ᶠ x : M, f x y := by
        symm
        apply finsum_eq_sum_of_support_subset
        intro x hx
        exact hfin.mem_toFinset.mpr ⟨y, hx⟩
      rw [hfin_eq]
      exact f.sum_eq_one (Set.mem_univ y) }⟩

-- === BÖLÜM 3: Yönlü Manifold İntegrali, Atlas Bağımsızlığı ve Sıkı Pozitiflik ===

/-- Helper: finite sums of integrable functions on a set are integrable. -/
private lemma integrableOn_finset_sum_helper {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {s : Set E}
    (t : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: Bochner set integral distributes over finite sums of integrable functions. -/
private lemma setIntegral_finset_sum_helper {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {s : Set E}
    (t : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_helper t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Single-chart Lebesgue integral of a `C^∞` top `(2N)`-form on `M`:
`∫_{w ∈ e.target} α_e(w)(stdRealBasis N)`. -/
def chartIntegral {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
    (α : CInfDifferentialForm N M (2 * N)) : ℂ :=
  ∫ w in e.target, α.inChart e he w (stdRealBasis N)

/-- **Change-of-Variables Invariance for Chart Integrals
(`chartIntegral_eq_of_support_subset`)**:
If a top `(2N)`-form `α` vanishes in `e₁` outside `e₁.symm ⁻¹' e₂.source` and in `e₂` outside
`e₂.symm ⁻¹' e₁.source`, then `chartIntegral e₁ he₁ α = chartIntegral e₂ he₂ α`!
Uses Mathlib's `MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul` together with
holomorphic orientation-preservation (`det_chartTransition_pos`) and
`topAlt_compCLM_stdRealBasis`. -/
theorem chartIntegral_eq_of_support_subset {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    {e₁ e₂ : OpenPartialHomeomorph M (Fin N → ℂ)}
    (he₁ : e₁ ∈ atlas (Fin N → ℂ) M) (he₂ : e₂ ∈ atlas (Fin N → ℂ) M)
    (α : CInfDifferentialForm N M (2 * N))
    (h1 : ∀ w ∈ e₁.target, e₁.symm w ∉ e₂.source → α.inChart e₁ he₁ w = 0)
    (h2 : ∀ y ∈ e₂.target, e₂.symm y ∉ e₁.source → α.inChart e₂ he₂ y = 0) :
    chartIntegral e₁ he₁ α = chartIntegral e₂ he₂ α := by
  let φ : OpenPartialHomeomorph (Fin N → ℂ) (Fin N → ℂ) := e₁.symm.trans e₂
  have hsub1 : φ.source ⊆ e₁.target := fun _ hw ↦ hw.1
  have hsub2 : φ.target ⊆ e₂.target := fun _ hy ↦ hy.1
  have hzero1 : ∀ w ∈ e₁.target \ φ.source, α.inChart e₁ he₁ w (stdRealBasis N) = 0 := by
    intro w ⟨hw1, hw_not⟩
    have hnot2 : e₁.symm w ∉ e₂.source := fun hw2 ↦ hw_not ⟨hw1, hw2⟩
    rw [h1 w hw1 hnot2]; rfl
  have hzero2 : ∀ y ∈ e₂.target \ φ.target, α.inChart e₂ he₂ y (stdRealBasis N) = 0 := by
    intro y ⟨hy2, hy_not⟩
    have hnot1 : e₂.symm y ∉ e₁.source := fun hy1 ↦ hy_not ⟨hy2, hy1⟩
    rw [h2 y hy2 hnot1]; rfl
  have hint1 : chartIntegral e₁ he₁ α =
      ∫ w in φ.source, α.inChart e₁ he₁ w (stdRealBasis N) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero e₁.open_target.nullMeasurableSet hsub1
      (Filter.Eventually.of_forall hzero1)
  have hint2 : chartIntegral e₂ he₂ α =
      ∫ y in φ.target, α.inChart e₂ he₂ y (stdRealBasis N) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero e₂.open_target.nullMeasurableSet hsub2
      (Filter.Eventually.of_forall hzero2)
  rw [hint1, hint2]
  have hf' : ∀ w ∈ φ.source, HasFDerivAt φ (fderiv ℝ φ w) w := fun w hw ↦
    (((chartTransition_contDiffOn_real he₁ he₂).contDiffAt
      (φ.open_source.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  rw [MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul volume hf']
  refine setIntegral_congr_fun φ.open_source.measurableSet fun w hw ↦ ?_
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ φ w).toLinearMap :=
    det_chartTransition_pos he₁ he₂ hw
  have habs : |(fderiv ℝ φ w).det| = LinearMap.det (fderiv ℝ φ w).toLinearMap :=
    abs_of_pos hdet_pos
  rw [habs, Complex.real_smul,
    ← topAlt_compCLM_stdRealBasis (α.inChart e₂ he₂ (φ w)) (fderiv ℝ φ w)]
  change _ = (α.inChart e₂ he₂ (φ w)).compContinuousLinearMap (fderiv ℝ φ w) (stdRealBasis N)
  rw [α.pullback_compat e₁ he₁ e₂ he₂ w hw]

/-- Continuity and compact-support integrability of `(cinfSmulFun ρ hρ α).inChart e he · b` when
`tsupport ρ ⊆ e.source` on a compact space `M`. -/
lemma integrableOn_chart_cinfSmulFun {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M]
    {e : OpenPartialHomeomorph M (Fin N → ℂ)} (he : e ∈ atlas (Fin N → ℂ) M)
    {ρ : M → ℝ}
    (hρ : ∀ e', e' ∈ atlas (Fin N → ℂ) M → ContDiffOn ℝ ∞ (ρ ∘ e'.symm) e'.target)
    (hsupp : tsupport ρ ⊆ e.source)
    (α : CInfDifferentialForm N M (2 * N)) :
    IntegrableOn (fun w ↦ (cinfSmulFun ρ hρ α).inChart e he w (stdRealBasis N))
      e.target volume := by
  let g : (Fin N → ℂ) → ℂ := fun w ↦ (cinfSmulFun ρ hρ α).inChart e he w (stdRealBasis N)
  have hK_comp : IsCompact (e '' tsupport ρ) :=
    (isClosed_tsupport ρ).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp)
  have hsupp_g : Function.support g ⊆ e '' tsupport ρ := by
    intro w hw
    by_cases hwt : w ∈ e.target
    · rw [Function.mem_support] at hw
      have hρ_ne : ρ (e.symm w) ≠ 0 := by
        intro h0
        apply hw
        dsimp [g]
        rw [cinfSmulFun_inChart_of_mem hρ α e he hwt, h0, Complex.ofReal_zero, zero_smul]
        rfl
      refine ⟨e.symm w, subset_tsupport ρ hρ_ne, e.right_inv hwt⟩
    · exfalso
      apply hw
      dsimp [g]
      rw [(cinfSmulFun ρ hρ α).zero_outside e he w hwt]
      rfl
  have hcont_g : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hwt : w ∈ e.target
    · have hcd : ContDiffAt ℝ ∞ g w :=
        (((ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (stdRealBasis N)).contDiff.comp_contDiffOn
          ((cinfSmulFun ρ hρ α).contDiffOn e he)).contDiffAt (e.open_target.mem_nhds hwt))
      exact hcd.continuousAt
    · have hnotK : w ∉ e '' tsupport ρ := by
        rintro ⟨x, hx, rfl⟩
        exact hwt (e.map_source (hsupp hx))
      have hev : g =ᶠ[𝓝 w] 0 := by
        filter_upwards [(hK_comp.isClosed.isOpen_compl).mem_nhds hnotK] with z hz
        by_contra hne
        exact hz (hsupp_g hne)
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_g
  exact (hcont_g.integrable_of_hasCompactSupport hcs).integrableOn

/-- Partition-of-unity sum for a top form `α` relative to a chosen `FiniteChartPartitionOfUnity`. -/
def partitionIntegral {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (P : FiniteChartPartitionOfUnity N M) (α : CInfDifferentialForm N M (2 * N)) : ℂ :=
  ∑ i : Fin P.count,
    chartIntegral (P.chart i) (P.chart_mem i) (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α)

/-- **Complete Partition & Atlas Independence (`partitionIntegral_eq`)**:
Any two finite smooth chart partitions of unity `P₁, P₂` yield the EXACT same integral! -/
theorem partitionIntegral_eq {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M]
    (P₁ P₂ : FiniteChartPartitionOfUnity N M) (α : CInfDifferentialForm N M (2 * N)) :
    partitionIntegral P₁ α = partitionIntegral P₂ α := by
  have hprod_cd : ∀ (i : Fin P₁.count) (j : Fin P₂.count) e (_he : e ∈ atlas (Fin N → ℂ) M),
      ContDiffOn ℝ ∞ ((fun x ↦ P₁.func i x * P₂.func j x) ∘ e.symm) e.target := fun i j e he ↦
    (P₁.contDiffOn_chart i e he).mul (P₂.contDiffOn_chart j e he)
  have hprod_supp1 : ∀ i j, tsupport (fun x ↦ P₁.func i x * P₂.func j x) ⊆ (P₁.chart i).source :=
    fun i j ↦ (tsupport_mul_subset_left (f := P₁.func i) (g := P₂.func j)).trans
      (P₁.tsupport_subset i)
  have hprod_supp2 : ∀ i j, tsupport (fun x ↦ P₁.func i x * P₂.func j x) ⊆ (P₂.chart j).source :=
    fun i j ↦ (tsupport_mul_subset_right (f := P₁.func i) (g := P₂.func j)).trans
      (P₂.tsupport_subset j)
  have hLHS : partitionIntegral P₁ α =
      ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
        chartIntegral (P₁.chart i) (P₁.chart_mem i)
          (cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_form :
        cinfSmulFun (P₁.func i) (P₁.contDiffOn_chart i) α =
          ∑ j : Fin P₂.count,
            cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α :=
      CInfDifferentialForm.ext fun e he w ↦ by
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_sum, cinfSmulFun_inChart_of_mem _ _ _ _ hw]
          simp_rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
          rw [← Finset.sum_smul]
          have h1 : (P₁.func i (e.symm w) : ℂ) =
              ∑ j : Fin P₂.count, ((P₁.func i (e.symm w) * P₂.func j (e.symm w) : ℝ) : ℂ) := by
            have := congrArg (fun r : ℝ ↦ ((P₁.func i (e.symm w) * r : ℝ) : ℂ))
              (P₂.sum_eq_one (e.symm w))
            simpa [Finset.mul_sum, Complex.ofReal_sum] using this.symm
          rw [h1]
        · rw [CInfDifferentialForm.inChart_sum,
            (cinfSmulFun (P₁.func i) (P₁.contDiffOn_chart i) α).zero_outside e he w hw]
          symm
          exact Finset.sum_eq_zero fun j _ ↦
            (cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α).zero_outside
              e he w hw
    rw [hsum_form]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
    exact setIntegral_finset_sum_helper _ fun j _ ↦
      integrableOn_chart_cinfSmulFun (P₁.chart_mem i) (hprod_cd i j) (hprod_supp1 i j) α
  have hRHS : partitionIntegral P₂ α =
      ∑ j : Fin P₂.count, ∑ i : Fin P₁.count,
        chartIntegral (P₂.chart j) (P₂.chart_mem j)
          (cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_form :
        cinfSmulFun (P₂.func j) (P₂.contDiffOn_chart j) α =
          ∑ i : Fin P₁.count,
            cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α :=
      CInfDifferentialForm.ext fun e he w ↦ by
        by_cases hw : w ∈ e.target
        · rw [CInfDifferentialForm.inChart_sum, cinfSmulFun_inChart_of_mem _ _ _ _ hw]
          simp_rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
          rw [← Finset.sum_smul]
          have h1 : (P₂.func j (e.symm w) : ℂ) =
              ∑ i : Fin P₁.count, ((P₁.func i (e.symm w) * P₂.func j (e.symm w) : ℝ) : ℂ) := by
            have := congrArg (fun r : ℝ ↦ ((r * P₂.func j (e.symm w) : ℝ) : ℂ))
              (P₁.sum_eq_one (e.symm w))
            simpa [Finset.sum_mul, Complex.ofReal_sum] using this.symm
          rw [h1]
        · rw [CInfDifferentialForm.inChart_sum,
            (cinfSmulFun (P₂.func j) (P₂.contDiffOn_chart j) α).zero_outside e he w hw]
          symm
          exact Finset.sum_eq_zero fun i _ ↦
            (cinfSmulFun (fun x ↦ P₁.func i x * P₂.func j x) (hprod_cd i j) α).zero_outside
              e he w hw
    rw [hsum_form]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_sum, ContinuousAlternatingMap.sum_apply]
    exact setIntegral_finset_sum_helper _ fun i _ ↦
      integrableOn_chart_cinfSmulFun (P₂.chart_mem j) (hprod_cd i j) (hprod_supp2 i j) α
  rw [hLHS, hRHS]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine chartIntegral_eq_of_support_subset (P₁.chart_mem i) (P₂.chart_mem j) _ ?_ ?_
  · intro w hw hnot
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
    have h0 : P₁.func i ((P₁.chart i).symm w) * P₂.func j ((P₁.chart i).symm w) = 0 := by
      by_contra hne
      exact hnot (hprod_supp2 i j (subset_tsupport _ hne))
    rw [h0, Complex.ofReal_zero, zero_smul]
  · intro y hy hnot
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hy]
    have h0 : P₁.func i ((P₂.chart j).symm y) * P₂.func j ((P₂.chart j).symm y) = 0 := by
      by_contra hne
      exact hnot (hprod_supp1 i j (subset_tsupport _ hne))
    rw [h0, Complex.ofReal_zero, zero_smul]

/-- **Canonical Oriented Manifold Integral `∫_M : CInfDifferentialForm N M (2 * N) →ₗ[ℂ] ℂ`**
on ANY compact Hausdorff complex `N`-manifold `M`, proved 100% independent of the choice of atlas
charts and partition of unity (`manifoldIntegral_eq_sum_of_partition`)! -/
def manifoldIntegral (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    CInfDifferentialForm N M (2 * N) →ₗ[ℂ] ℂ where
  toFun α := partitionIntegral (exists_finiteChartPartitionOfUnity N M).some α
  map_add' α β := by
    let P := (exists_finiteChartPartitionOfUnity N M).some
    change ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) (α + β)) =
      (∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α)) +
      (∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) β))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_add, ContinuousAlternatingMap.add_apply]
    exact MeasureTheory.integral_add
      (integrableOn_chart_cinfSmulFun (P.chart_mem i) (P.contDiffOn_chart i)
        (P.tsupport_subset i) α)
      (integrableOn_chart_cinfSmulFun (P.chart_mem i) (P.contDiffOn_chart i)
        (P.tsupport_subset i) β)
  map_smul' c α := by
    let P := (exists_finiteChartPartitionOfUnity N M).some
    change ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) (c • α)) =
      c * ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    dsimp only [chartIntegral]
    simp_rw [CInfDifferentialForm.inChart_smul, ContinuousAlternatingMap.smul_apply]
    exact MeasureTheory.integral_smul c _

/-- **Atlas & Partition Independence Theorem**: `manifoldIntegral N M α` equals the sum over ANY
`FiniteChartPartitionOfUnity N M`. -/
theorem manifoldIntegral_eq_sum_of_partition {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (P : FiniteChartPartitionOfUnity N M) (α : CInfDifferentialForm N M (2 * N)) :
    manifoldIntegral N M α = partitionIntegral P α :=
  partitionIntegral_eq (exists_finiteChartPartitionOfUnity N M).some P α

/-- If a top `(2N)`-form `α` is supported inside a single chart `e` (vanishing outside a compact
set `K ⊆ e.source`), then `manifoldIntegral N M α = chartIntegral e he α`! -/
theorem manifoldIntegral_eq_chartIntegral_of_support_subset {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M (Fin N → ℂ)} (he : e ∈ atlas (Fin N → ℂ) M)
    (α : CInfDifferentialForm N M (2 * N))
    (K : Set M) (hK_comp : IsCompact K) (hK_sub : K ⊆ e.source)
    (hsupp : ∀ (e' : OpenPartialHomeomorph M (Fin N → ℂ)) (he' : e' ∈ atlas (Fin N → ℂ) M)
      (w : Fin N → ℂ), w ∈ e'.target → e'.symm w ∉ K → α.inChart e' he' w = 0) :
    manifoldIntegral N M α = chartIntegral e he α := by
  obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity N M
  rw [manifoldIntegral_eq_sum_of_partition P α]
  have heq : ∀ i : Fin P.count,
      chartIntegral (P.chart i) (P.chart_mem i)
          (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α) =
        chartIntegral e he (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α) := by
    intro i
    refine chartIntegral_eq_of_support_subset (P.chart_mem i) he _ ?_ ?_
    · intro w hw hnot
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      have hnotK : (P.chart i).symm w ∉ K := fun hK ↦ hnot (hK_sub hK)
      rw [hsupp (P.chart i) (P.chart_mem i) w hw hnotK, smul_zero]
    · intro y hy hnot
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hy]
      have h0 : P.func i (e.symm y) = 0 := by
        by_contra hne
        exact hnot (P.tsupport_subset i (subset_tsupport _ hne))
      rw [h0, Complex.ofReal_zero, zero_smul]
  dsimp only [partitionIntegral]
  simp_rw [heq]
  have hint_piece : ∀ i : Fin P.count,
      IntegrableOn
        (fun w ↦ (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).inChart e he w (stdRealBasis N))
        e.target volume := by
    intro i
    let g : (Fin N → ℂ) → ℂ :=
      fun w ↦ (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).inChart e he w (stdRealBasis N)
    have hKe : IsCompact (e '' K) := hK_comp.image_of_continuousOn (e.continuousOn.mono hK_sub)
    have hsupp_g : Function.support g ⊆ e '' K := by
      intro w hw
      by_cases hwt : w ∈ e.target
      · rw [Function.mem_support] at hw
        by_contra hnot
        have hnotK : e.symm w ∉ K := fun hx ↦ hnot ⟨e.symm w, hx, e.right_inv hwt⟩
        apply hw
        dsimp [g]
        rw [cinfSmulFun_inChart_of_mem _ _ _ _ hwt, hsupp e he w hwt hnotK, smul_zero]
        rfl
      · exfalso
        apply hw
        dsimp [g]
        rw [(cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).zero_outside e he w hwt]
        rfl
    have hcont_g : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hwt : w ∈ e.target
      · exact (((ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
            (stdRealBasis N)).contDiff.comp_contDiffOn
          ((cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).contDiffOn e he)).contDiffAt
          (e.open_target.mem_nhds hwt)).continuousAt
      · have hnotK : w ∉ e '' K := by
          rintro ⟨x, hx, rfl⟩
          exact hwt (e.map_source (hK_sub hx))
        have hev : g =ᶠ[𝓝 w] 0 := by
          filter_upwards [(hKe.isClosed.isOpen_compl).mem_nhds hnotK] with z hz
          by_contra hne
          exact hz (hsupp_g hne)
        exact continuousAt_const.congr hev.symm
    exact (hcont_g.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKe hsupp_g)).integrableOn
  dsimp only [chartIntegral]
  rw [← setIntegral_finset_sum_helper _ fun i _ ↦ hint_piece i]
  refine setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
  simp_rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← Finset.sum_mul, ← Complex.ofReal_sum, P.sum_eq_one (e.symm w), Complex.ofReal_one, one_mul]

/-- **Conjugation Compatibility of `manifoldIntegral`**: `∫_M conj α = star (∫_M α)`! -/
theorem manifoldIntegral_conj {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : CInfDifferentialForm N M (2 * N)) :
    manifoldIntegral N M (cinfConjForm N M (2 * N) α) = star (manifoldIntegral N M α) := by
  obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity N M
  rw [manifoldIntegral_eq_sum_of_partition P, manifoldIntegral_eq_sum_of_partition P]
  dsimp only [partitionIntegral]
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [chartIntegral]
  have hfn :
      (fun w ↦ (cinfSmulFun (P.func i) (P.contDiffOn_chart i)
          (cinfConjForm N M (2 * N) α)).inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)) =
      fun w ↦ Complex.conjCLE.toContinuousLinearMap
        ((cinfSmulFun (P.func i) (P.contDiffOn_chart i) α).inChart (P.chart i) (P.chart_mem i) w
          (stdRealBasis N)) := by
    funext w
    by_cases hw : w ∈ (P.chart i).target
    · rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw, cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      change (P.func i ((P.chart i).symm w) : ℂ) *
          star (α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)) =
        starRingEnd ℂ ((P.func i ((P.chart i).symm w) : ℂ) *
          α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N))
      simp
    · rw [(cinfSmulFun _ _ _).zero_outside _ _ _ hw, (cinfSmulFun _ _ _).zero_outside _ _ _ hw]
      simp
  rw [hfn, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrableOn_chart_cinfSmulFun (P.chart_mem i) (P.contDiffOn_chart i)
      (P.tsupport_subset i) α)]
  rfl

/-- **Strict Positivity of Oriented Manifold Integration (`manifoldIntegral_pos_of_pos`)**:
If a `C^∞` top `(2N)`-form `α` on a compact Hausdorff complex `N`-manifold `M` satisfies
`0 ≤ (α_e(w)(stdRealBasis N)).re` everywhere and is strictly positive at a single point
`(e₀, w₀)`, then **`0 < (manifoldIntegral N M α).re`**! -/
theorem manifoldIntegral_pos_of_pos {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : CInfDifferentialForm N M (2 * N))
    (hnonneg : ∀ (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
      (w : Fin N → ℂ), w ∈ e.target → 0 ≤ (α.inChart e he w (stdRealBasis N)).re)
    {e₀ : OpenPartialHomeomorph M (Fin N → ℂ)} (he₀ : e₀ ∈ atlas (Fin N → ℂ) M)
    {w₀ : Fin N → ℂ} (hw₀ : w₀ ∈ e₀.target)
    (hpos : 0 < (α.inChart e₀ he₀ w₀ (stdRealBasis N)).re) :
    0 < (manifoldIntegral N M α).re := by
  obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity N M
  rw [manifoldIntegral_eq_sum_of_partition P α]
  dsimp only [partitionIntegral]
  rw [Complex.re_sum]
  -- Extract the real part of each chart integral using `Complex.reCLM.integral_comp_comm`:
  have hre_piece : ∀ i : Fin P.count,
      (chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) α)).re =
      ∫ w in (P.chart i).target,
        P.func i ((P.chart i).symm w) *
          (α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)).re := by
    intro i
    dsimp only [chartIntegral]
    have hcomm := Complex.reCLM.integral_comp_comm
      (integrableOn_chart_cinfSmulFun (P.chart_mem i) (P.contDiffOn_chart i)
        (P.tsupport_subset i) α)
    change Complex.reCLM (∫ w in (P.chart i).target, _) = _
    rw [← hcomm]
    refine setIntegral_congr_fun (P.chart i).open_target.measurableSet fun w hw ↦ ?_
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
    change ((P.func i ((P.chart i).symm w) : ℂ) *
      α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)).re = _
    simp
  simp_rw [hre_piece]
  have hpiece_nonneg : ∀ i : Fin P.count,
      0 ≤ ∫ w in (P.chart i).target,
        P.func i ((P.chart i).symm w) *
          (α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)).re := by
    intro i
    refine setIntegral_nonneg (P.chart i).open_target.measurableSet fun w hw ↦ ?_
    exact mul_nonneg (P.nonneg i _) (hnonneg (P.chart i) (P.chart_mem i) w hw)
  -- Find an index `i₀` with `P.func i₀ (e₀.symm w₀) > 0`:
  let x₀ : M := e₀.symm w₀
  have hex : ∃ i₀ : Fin P.count, 0 < P.func i₀ x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin P.count, P.func i x₀ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (P.nonneg i x₀)
    have h1 := P.sum_eq_one x₀
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex
  have hx₀_src : x₀ ∈ (P.chart i₀).source :=
    P.tsupport_subset i₀ (subset_tsupport _ (ne_of_gt hi₀_pos))
  let e₁ := P.chart i₀
  have he₁ : e₁ ∈ atlas (Fin N → ℂ) M := P.chart_mem i₀
  let w₁ : Fin N → ℂ := e₁ x₀
  have hw₁ : w₁ ∈ e₁.target := e₁.map_source hx₀_src
  -- Transport strict positivity of `α` from `(e₀, w₀)` to `(e₁, w₁)` via `det_chartTransition_pos`:
  have hα_w₁_pos : 0 < (α.inChart e₁ he₁ w₁ (stdRealBasis N)).re := by
    have htr_mem : w₀ ∈ (e₀.symm.trans e₁).source := ⟨hw₀, hx₀_src⟩
    have hcompat := congrArg (fun η : (Fin N → ℂ) [⋀^Fin (2 * N)]→L[ℝ] ℂ ↦ η (stdRealBasis N))
      (α.pullback_compat e₀ he₀ e₁ he₁ w₀ htr_mem)
    change (α.inChart e₁ he₁ w₁) (fderiv ℝ (e₀.symm.trans e₁) w₀ ∘ stdRealBasis N) =
      α.inChart e₀ he₀ w₀ (stdRealBasis N) at hcompat
    rw [topAlt_compCLM_stdRealBasis] at hcompat
    have hre := congrArg Complex.re hcompat
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ (e₀.symm.trans e₁) w₀).toLinearMap :=
      det_chartTransition_pos he₀ he₁ htr_mem
    nlinarith
  let g : (Fin N → ℂ) → ℝ := fun w ↦
    P.func i₀ (e₁.symm w) * (α.inChart e₁ he₁ w (stdRealBasis N)).re
  have hg_w₁ : 0 < g w₁ := by
    have hsymm : e₁.symm w₁ = x₀ := e₁.left_inv hx₀_src
    dsimp only [g]
    rw [hsymm]
    exact mul_pos hi₀_pos hα_w₁_pos
  have hg_cont : ContinuousAt g w₁ := by
    have h1 : ContinuousAt (fun w ↦ P.func i₀ (e₁.symm w)) w₁ :=
      ((P.contDiffOn_chart i₀ e₁ he₁).contDiffAt (e₁.open_target.mem_nhds hw₁)).continuousAt
    have h2 : ContinuousAt (fun w ↦ (α.inChart e₁ he₁ w (stdRealBasis N)).re) w₁ :=
      (Complex.reCLM.contDiff.comp_contDiffOn
        ((ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (stdRealBasis N)).contDiff.comp_contDiffOn
          (α.contDiffOn e₁ he₁))).contDiffAt (e₁.open_target.mem_nhds hw₁) |>.continuousAt
    exact h1.mul h2
  have hg_int : IntegrableOn g e₁.target volume := by
    have h1 : IntegrableOn
        (fun w ↦ Complex.reCLM ((cinfSmulFun (P.func i₀) (P.contDiffOn_chart i₀) α).inChart e₁ he₁ w
          (stdRealBasis N))) e₁.target volume :=
      Complex.reCLM.integrable_comp
        (integrableOn_chart_cinfSmulFun he₁ (P.contDiffOn_chart i₀) (P.tsupport_subset i₀) α)
    refine h1.congr_fun (fun w hw ↦ ?_) e₁.open_target.measurableSet
    change ((cinfSmulFun (P.func i₀) (P.contDiffOn_chart i₀) α).inChart e₁ he₁ w
      (stdRealBasis N)).re = g w
    rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
    simp [g]
  -- Find an open neighborhood `U ⊆ e₁.target` of `w₁` where `g ≥ g w₁ / 2 > 0`, and intersect with
  -- a ball so `volume U < ⊤`:
  have hnhds : {w | g w₁ / 2 < g w} ∩ e₁.target ∈ 𝓝 w₁ :=
    Filter.inter_mem (hg_cont.eventually (lt_mem_nhds (half_lt_self hg_w₁)))
      (e₁.open_target.mem_nhds hw₁)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let B : Set (Fin N → ℂ) := Metric.ball w₁ (min r 1)
  have hB_sub_ball : B ⊆ Metric.ball w₁ r := Metric.ball_subset_ball (min_le_left r 1)
  have hB_sub_e₁ : B ⊆ e₁.target := fun w hw ↦ (hr_sub (hB_sub_ball hw)).2
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_ne : B.Nonempty := ⟨w₁, Metric.mem_ball_self (lt_min hr_pos zero_lt_one)⟩
  have hB_pos : 0 < (volume B).toReal := by
    have hne0 : volume B ≠ 0 := (hB_open.measure_pos volume hB_ne).ne'
    have hlt_top : volume B < ⊤ :=
      lt_of_le_of_lt (measure_mono (Metric.ball_subset_ball (min_le_right r 1)))
        (MeasureTheory.measure_ball_lt_top)
    exact ENNReal.toReal_pos hne0 hlt_top.ne
  have hi₀_int_pos : 0 < ∫ w in e₁.target, g w := by
    have hle1 : ∫ w in B, (g w₁ / 2 : ℝ) ≤ ∫ w in B, g w := by
      refine setIntegral_mono_on (integrableOn_const (by
          exact (lt_of_le_of_lt (measure_mono (Metric.ball_subset_ball (min_le_right r 1)))
            MeasureTheory.measure_ball_lt_top).ne))
        (hg_int.mono_set hB_sub_e₁) hB_open.measurableSet fun w hw ↦
        le_of_lt (hr_sub (hB_sub_ball hw)).1
    have hle2 : ∫ w in B, g w ≤ ∫ w in e₁.target, g w :=
      setIntegral_mono_set hg_int
        (ae_restrict_of_forall_mem e₁.open_target.measurableSet fun w hw ↦
          mul_nonneg (P.nonneg i₀ _) (hnonneg e₁ he₁ w hw))
        (Filter.Eventually.of_forall hB_sub_e₁)
    have hconst : ∫ w in B, (g w₁ / 2 : ℝ) = (volume B).toReal * (g w₁ / 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    have hprod_pos : 0 < (volume B).toReal * (g w₁ / 2) :=
      mul_pos hB_pos (half_pos hg_w₁)
    linarith
  have hsum_ge : ∫ w in e₁.target, g w ≤
      ∑ i : Fin P.count, ∫ w in (P.chart i).target,
        P.func i ((P.chart i).symm w) *
          (α.inChart (P.chart i) (P.chart_mem i) w (stdRealBasis N)).re :=
    Finset.single_le_sum (fun i _ ↦ hpiece_nonneg i) (Finset.mem_univ i₀)
  linarith

/-- Canonical oriented manifold integral directly on `C^ω` `SmoothDifferentialForm N M (2 * N)`. -/
def smoothManifoldIntegral (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    SmoothDifferentialForm N M (2 * N) →ₗ[ℂ] ℂ :=
  (manifoldIntegral N M).comp (SmoothDifferentialForm.toCInf (2 * N))

lemma smoothManifoldIntegral_conj {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : SmoothDifferentialForm N M (2 * N)) :
    smoothManifoldIntegral N M (conjForm N M (2 * N) α) =
      star (smoothManifoldIntegral N M α) := by
  exact manifoldIntegral_conj (SmoothDifferentialForm.toCInf (2 * N) α)

lemma smoothManifoldIntegral_pos_of_pos {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : SmoothDifferentialForm N M (2 * N))
    (hnonneg : ∀ (e : OpenPartialHomeomorph M (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) M)
      (w : Fin N → ℂ), w ∈ e.target → 0 ≤ (α.inChart e he w (stdRealBasis N)).re)
    {e₀ : OpenPartialHomeomorph M (Fin N → ℂ)} (he₀ : e₀ ∈ atlas (Fin N → ℂ) M)
    {w₀ : Fin N → ℂ} (hw₀ : w₀ ∈ e₀.target)
    (hpos : 0 < (α.inChart e₀ he₀ w₀ (stdRealBasis N)).re) :
    0 < (smoothManifoldIntegral N M α).re :=
  manifoldIntegral_pos_of_pos (SmoothDifferentialForm.toCInf (2 * N) α) hnonneg he₀ hw₀ hpos

-- === BÖLÜM 4: Öklid ve Global Manifold Stokes Teoremi (∫_M dη = 0) ===

/-- Helper: exterior derivative of the constant zero form vanishes everywhere. -/
private lemma extDeriv_zero_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (x : E) :
    extDeriv (0 : E → (E [⋀^Fin k]→L[ℝ] F)) x = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun _ : E ↦ (0 : E [⋀^Fin k]→L[ℝ] F)) x) = 0
  rw [fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F)

/-- Helper: finite sums of continuous functions into a normed group are continuous. -/
private lemma continuous_finset_sum_helper {X F ι : Type*} [TopologicalSpace X]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F]
    (s : Finset ι) {f : ι → X → F} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Euclidean Stokes' Theorem (`∫_{ℂ^N} dζ = 0`)**:
For `N ≥ 1`, the integral of the exterior derivative of ANY compactly supported `C^∞`
`(2N - 1)`-form `ζ` on `ℂ^N` vanishes identically, proved directly via Mathlib's divergence
theorem `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`! -/
theorem euclidean_stokes_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (ζ : (Fin N → ℂ) → ((Fin N → ℂ) [⋀^Fin (2 * N - 1)]→L[ℝ] ℂ))
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    ∫ w : Fin N → ℂ,
      altDomCast (by omega : 2 * N - 1 + 1 = 2 * N) (extDeriv ζ w) (stdRealBasis N) = 0 := by
  let m : ℕ := 2 * N - 1
  have hm1 : m + 1 = 2 * N := by omega
  let eFin : Fin (m + 1) ≃ Fin (2 * N) := finCongr hm1
  -- Transport `∫_{ℂ^N}` to `∫_{ℝ^{m+1}}` via `realCoordEquiv N` and `eFin`:
  let coord : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin N → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * N) ↦ ℝ) eFin).trans (realCoordEquiv N)
  have hmp_coord : MeasurePreserving coord volume volume :=
    (measurePreserving_realCoordEquiv N).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * N) ↦ ℝ) eFin)
  have hcoord_single : ∀ i : Fin (m + 1),
      coord (Pi.single i (1 : ℝ)) = stdRealBasis N (eFin i) := by
    intro i
    have hpi : ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * N) ↦ ℝ) eFin
        (Pi.single i (1 : ℝ)) = Pi.single (eFin i) (1 : ℝ) := by
      funext j
      change Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) i (1 : ℝ) (eFin.symm j) =
        Pi.single (M := fun _ : Fin (2 * N) ↦ ℝ) (eFin i) (1 : ℝ) j
      by_cases h : eFin.symm j = i
      · subst h; simp
      · have hne : j ≠ eFin i := fun hj ↦ h (by simp [hj])
        simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
    change realCoordEquiv N (ContinuousLinearEquiv.piCongrLeft ℝ
      (fun _ : Fin (2 * N) ↦ ℝ) eFin (Pi.single i 1)) = _
    rw [hpi, ← stdRealBasis_eq_realCoordEquiv_single]
  -- Define vector field `F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℂ)` whose divergence IS `dζ(b)`!
  let F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℂ) := fun x i ↦
    (-1 : ℤ) ^ i.val • ζ (coord x) (i.removeNth (stdRealBasis N ∘ eFin))
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_pi]
    intro i
    have hcomp : ContDiff ℝ ∞ (fun x ↦ ζ (coord x) (i.removeNth (stdRealBasis N ∘ eFin))) :=
      (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
        (i.removeNth (stdRealBasis N ∘ eFin))).contDiff.comp (hζ_cd.comp coord.contDiff)
    have hsmul : (fun x ↦ F x i) =
        fun x ↦ ((-1 : ℂ) ^ i.val) * ζ (coord x) (i.removeNth (stdRealBasis N ∘ eFin)) := by
      funext x; dsimp [F]; simp [zsmul_eq_mul]
    rw [hsmul]
    exact contDiff_const.mul hcomp
  have hdiv_eq : ∀ x : Fin (m + 1) → ℝ,
      (∑ i : Fin (m + 1), fderiv ℝ F x (Pi.single i (1 : ℝ)) i) =
        altDomCast hm1 (extDeriv ζ (coord x)) (stdRealBasis N) := by
    intro x
    have hζ_diff : DifferentiableAt ℝ ζ (coord x) := (hζ_cd.differentiable (by simp)) (coord x)
    rw [altDomCast_apply]
    change _ = extDeriv ζ (coord x) (stdRealBasis N ∘ eFin)
    rw [extDeriv_apply hζ_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hF_diff : DifferentiableAt ℝ F x := (hF_cd.differentiable (by simp)) x
    have hproj : HasFDerivAt (fun y ↦ F y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℂ) i).comp
          (fderiv ℝ F x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℂ) i).hasFDerivAt.comp x
        hF_diff.hasFDerivAt
    have hF_i_eq : (fun y ↦ F y i) =
        fun y ↦ ((-1 : ℂ) ^ i.val) * ζ (coord y) (i.removeNth (stdRealBasis N ∘ eFin)) := by
      funext y; dsimp [F]; simp [zsmul_eq_mul]
    have hζ_i_diff : DifferentiableAt ℝ
        (fun w ↦ ζ w (i.removeNth (stdRealBasis N ∘ eFin))) (coord x) :=
      (ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ
        (i.removeNth (stdRealBasis N ∘ eFin))).differentiableAt.comp (coord x) hζ_diff
    have hcomp_deriv : HasFDerivAt (fun y ↦ F y i)
        (((-1 : ℂ) ^ i.val) •
          ((fderiv ℝ (fun w ↦ ζ w (i.removeNth (stdRealBasis N ∘ eFin))) (coord x)).comp
            coord.toContinuousLinearMap)) x := by
      rw [hF_i_eq]
      have hc := (hζ_i_diff.hasFDerivAt.comp x coord.hasFDerivAt).const_mul ((-1 : ℂ) ^ i.val)
      convert hc using 1
      ext v
      simp
    have huniq := hproj.unique hcomp_deriv
    have heval := congrArg (fun L : (Fin (m + 1) → ℝ) →L[ℝ] ℂ ↦ L (Pi.single i (1 : ℝ))) huniq
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      hcoord_single i, zsmul_eq_mul] using heval
  -- Choose a closed box `Icc a b` strictly containing `coord ⁻¹' tsupport ζ`:
  have hK_comp : IsCompact (coord ⁻¹' tsupport ζ) :=
    (coord.toHomeomorph.isClosedEmbedding.isCompact_preimage hζ_cs)
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let a : Fin (m + 1) → ℝ := fun _ ↦ -R
  let b : Fin (m + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun _ ↦ by dsimp [a, b]; linarith
  have hbox_out : ∀ x : Fin (m + 1) → ℝ,
      (∃ i : Fin (m + 1), |x i| ≥ R) → x ∉ coord ⁻¹' tsupport ζ := by
    intro x ⟨i, hi⟩ hx
    have hnorm : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    have hcoord_le : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hR0_lt : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
    linarith
  have hF_face_zero : ∀ (i : Fin (m + 1)) (s : ℝ), |s| ≥ R →
      ∀ y : Fin m → ℝ, F (i.insertNth s y) i = 0 := by
    intro i s hs y
    have hnot : i.insertNth s y ∉ coord ⁻¹' tsupport ζ :=
      hbox_out (i.insertNth s y) ⟨i, by simpa [Fin.insertNth_apply_same] using hs⟩
    have hζ0 : ζ (coord (i.insertNth s y)) = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp [F]
    rw [hζ0]
    simp
  have hdiv_out_zero : ∀ x ∉ Set.Icc a b,
      altDomCast hm1 (extDeriv ζ (coord x)) (stdRealBasis N) = 0 := by
    intro x hx
    have hex_out : ∃ i : Fin (m + 1), |x i| > R := by
      by_contra hall
      push Not at hall
      apply hx
      exact ⟨fun i ↦ by dsimp [a]; linarith [(abs_le.mp (hall i)).1],
             fun i ↦ by dsimp [b]; linarith [(abs_le.mp (hall i)).2]⟩
    obtain ⟨i, hi⟩ := hex_out
    have hnot : coord x ∉ tsupport ζ := hbox_out x ⟨i, le_of_lt hi⟩
    have hev0 : ζ =ᶠ[𝓝 (coord x)] 0 := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    rw [hev0.extDeriv_eq, extDeriv_zero_at]
    simp
  -- Apply Mathlib's divergence theorem on `Icc a b`!
  have hdiv_int_box :
      (∫ x in Set.Icc a b, ∑ i : Fin (m + 1), fderiv ℝ F x (Pi.single i (1 : ℝ)) i) = 0 := by
    have hcont_div : Continuous
        (fun x ↦ ∑ i : Fin (m + 1), fderiv ℝ F x (Pi.single i (1 : ℝ)) i) := by
      refine continuous_finset_sum_helper Finset.univ fun i _ ↦ ?_
      have hfd : Continuous (fderiv ℝ F) := hF_cd.continuous_fderiv (by simp)
      have h1 : Continuous (fun x ↦ fderiv ℝ F x (Pi.single i (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ (Fin (m + 1) → ℂ)
          (Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) i (1 : ℝ))).continuous.comp hfd
      exact (continuous_apply i).comp h1
    have hthm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab F
      (fderiv ℝ F) (∅ : Set (Fin (m + 1) → ℝ)) Set.countable_empty hF_cd.continuous.continuousOn
      (fun x _ ↦ (hF_cd.differentiable (by simp) x).hasFDerivAt)
      hcont_div.integrableOn_Icc
    rw [hthm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfront : (fun y : Fin m → ℝ ↦ F (i.insertNth (b i) y) i) = 0 :=
      funext fun y ↦ hF_face_zero i (b i) (by simp [b, abs_of_pos hR_pos]) y
    have hback : (fun y : Fin m → ℝ ↦ F (i.insertNth (a i) y) i) = 0 :=
      funext fun y ↦ hF_face_zero i (a i) (by simp [a, abs_of_pos hR_pos]) y
    simp [hfront, hback]
  -- Pull back to `∫ w : Fin N → ℂ`:
  have hmp_me : MeasurePreserving coord.toHomeomorph.toMeasurableEquiv volume volume := hmp_coord
  rw [← hmp_me.integral_comp' (g := fun w ↦ altDomCast hm1 (extDeriv ζ w) (stdRealBasis N))]
  have hfull :
      (∫ x : Fin (m + 1) → ℝ, altDomCast hm1 (extDeriv ζ (coord x)) (stdRealBasis N)) =
      ∫ x in Set.Icc a b, altDomCast hm1 (extDeriv ζ (coord x)) (stdRealBasis N) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_out_zero).symm
  change (∫ x : Fin (m + 1) → ℝ, altDomCast hm1 (extDeriv ζ (coord x)) (stdRealBasis N)) = 0
  rw [hfull]
  simpa [hdiv_eq] using hdiv_int_box

/-- **Global Manifold Stokes' Theorem (`∫_M dη = 0`) on `CInfDifferentialForm`**:
For `N ≥ 1`, ANY compact Hausdorff complex `N`-manifold `M`, and ANY `C^∞` `(2N - 1)`-form `η`,
the oriented manifold integral of `dη` is identically `0`! -/
theorem manifoldIntegral_cinfExtDeriv_eq_zero {N : ℕ} (hN : 1 ≤ N) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (η : CInfDifferentialForm N M (2 * N - 1)) :
    manifoldIntegral N M
      (CInfDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
        (cinfExtDeriv N M (2 * N - 1) η)) = 0 := by
  obtain ⟨P⟩ := exists_finiteChartPartitionOfUnity N M
  -- Split `η = ∑ i, ρ_i η` using linearity of `cinfExtDeriv` and `manifoldIntegral`:
  have hη_sum : η = ∑ i : Fin P.count, cinfSmulFun (P.func i) (P.contDiffOn_chart i) η := by
    apply CInfDifferentialForm.ext
    intro e he w
    by_cases hw : w ∈ e.target
    · rw [CInfDifferentialForm.inChart_sum]
      simp_rw [cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, P.sum_eq_one (e.symm w),
        Complex.ofReal_one, one_smul]
    · rw [CInfDifferentialForm.inChart_sum, η.zero_outside e he w hw]
      symm
      exact Finset.sum_eq_zero fun i _ ↦
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) η).zero_outside e he w hw
  conv_lhs => rw [hη_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let ηᵢ := cinfSmulFun (P.func i) (P.contDiffOn_chart i) η
  let e := P.chart i
  have he : e ∈ atlas (Fin N → ℂ) M := P.chart_mem i
  let K : Set M := tsupport (P.func i)
  have hK_comp : IsCompact K := (isClosed_tsupport _).isCompact
  have hK_sub : K ⊆ e.source := P.tsupport_subset i
  -- `d(ηᵢ)` is supported inside compact `K ⊆ e.source`:
  have hd_supp : ∀ (e' : OpenPartialHomeomorph M (Fin N → ℂ)) (he' : e' ∈ atlas (Fin N → ℂ) M)
      (w : Fin N → ℂ), w ∈ e'.target → e'.symm w ∉ K →
      (CInfDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
        (cinfExtDeriv N M (2 * N - 1) ηᵢ)).inChart e' he' w = 0 := by
    intro e' he' w hw hnotK
    change altDomCast (by omega : 2 * N - 1 + 1 = 2 * N)
      ((cinfExtDeriv N M (2 * N - 1) ηᵢ).inChart e' he' w) = 0
    rw [cinfExtDeriv_inChart_of_mem ηᵢ e' he' hw]
    have hopen_compl : IsOpen (e'.target ∩ e'.symm ⁻¹' Kᶜ) :=
      e'.isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl
    have hev0 : ηᵢ.inChart e' he' =ᶠ[𝓝 w] 0 := by
      filter_upwards [hopen_compl.mem_nhds ⟨hw, hnotK⟩] with z hz
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hz.1]
      have h0 : P.func i (e'.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
      rw [h0, Complex.ofReal_zero, zero_smul]
      rfl
    rw [hev0.extDeriv_eq, extDeriv_zero_at, map_zero]
  rw [manifoldIntegral_eq_chartIntegral_of_support_subset he _ K hK_comp hK_sub hd_supp]
  -- In the single chart `e`, `ζ := ηᵢ.inChart e he` is `C^∞` with compact support `⊆ e '' K`:
  let ζ : (Fin N → ℂ) → ((Fin N → ℂ) [⋀^Fin (2 * N - 1)]→L[ℝ] ℂ) := ηᵢ.inChart e he
  have hKe_comp : IsCompact (e '' K) := hK_comp.image_of_continuousOn (e.continuousOn.mono hK_sub)
  have hζ_supp : Function.support ζ ⊆ e '' K := by
    intro w hw
    by_cases hwt : w ∈ e.target
    · rw [Function.mem_support] at hw
      by_contra hnot
      have hnotK : e.symm w ∉ K := fun hx ↦ hnot ⟨e.symm w, hx, e.right_inv hwt⟩
      apply hw
      dsimp [ζ]
      rw [cinfSmulFun_inChart_of_mem _ _ _ _ hwt]
      have h0 : P.func i (e.symm w) = 0 := image_eq_zero_of_notMem_tsupport hnotK
      rw [h0, Complex.ofReal_zero, zero_smul]
    · exfalso; exact hw (ηᵢ.zero_outside e he w hwt)
  have hζ_cs : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact hKe_comp hζ_supp
  have hζ_cd : ContDiff ℝ ∞ ζ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hwt : w ∈ e.target
    · exact (ηᵢ.contDiffOn e he).contDiffAt (e.open_target.mem_nhds hwt)
    · have hnotKe : w ∉ e '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hwt (e.map_source (hK_sub hx))
      have hev0 : ζ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(hKe_comp.isClosed.isOpen_compl).mem_nhds hnotKe] with z hz
        by_contra hne
        exact hz (hζ_supp hne)
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  -- Compare `chartIntegral e he (d ηᵢ)` with the Euclidean integral `∫ w, dζ w (stdRealBasis N)`:
  dsimp only [chartIntegral]
  have hcongr :
      (∫ w in e.target,
        (CInfDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
          (cinfExtDeriv N M (2 * N - 1) ηᵢ)).inChart e he w (stdRealBasis N)) =
      ∫ w in e.target,
        altDomCast (by omega : 2 * N - 1 + 1 = 2 * N) (extDeriv ζ w) (stdRealBasis N) := by
    refine setIntegral_congr_fun e.open_target.measurableSet fun w hw ↦ ?_
    change altDomCast (by omega : 2 * N - 1 + 1 = 2 * N)
      ((cinfExtDeriv N M (2 * N - 1) ηᵢ).inChart e he w) (stdRealBasis N) = _
    rw [cinfExtDeriv_inChart_of_mem ηᵢ e he hw]
  rw [hcongr]
  have hout0 : ∀ w ∉ e.target,
      altDomCast (by omega : 2 * N - 1 + 1 = 2 * N) (extDeriv ζ w) (stdRealBasis N) = 0 := by
    intro w hw
    have hnotKe : w ∉ e '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hw (e.map_source (hK_sub hx))
    have hev0 : ζ =ᶠ[𝓝 w] 0 := by
      filter_upwards [(hKe_comp.isClosed.isOpen_compl).mem_nhds hnotKe] with z hz
      by_contra hne
      exact hz (hζ_supp hne)
    rw [hev0.extDeriv_eq, extDeriv_zero_at, map_zero]
    rfl
  have hfull :
      (∫ w in e.target,
        altDomCast (by omega : 2 * N - 1 + 1 = 2 * N) (extDeriv ζ w) (stdRealBasis N)) =
      ∫ w : Fin N → ℂ,
        altDomCast (by omega : 2 * N - 1 + 1 = 2 * N) (extDeriv ζ w) (stdRealBasis N) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout0
  rw [hfull]
  exact euclidean_stokes_eq_zero hN ζ hζ_cd hζ_cs

/-- **Global Manifold Stokes' Theorem on `C^ω` `SmoothDifferentialForm`**:
`∫_M dη = 0` for every compact Hausdorff complex `N`-manifold `M` (`N ≥ 1`)! -/
theorem smoothManifoldIntegral_extDeriv_eq_zero {N : ℕ} (hN : 1 ≤ N) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (η : SmoothDifferentialForm N M (2 * N - 1)) :
    smoothManifoldIntegral N M
      (SmoothDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
        (globalExtDeriv N M (2 * N - 1) η)) = 0 := by
  have hcast :
      SmoothDifferentialForm.toCInf (2 * N)
          (SmoothDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
            (globalExtDeriv N M (2 * N - 1) η)) =
        CInfDifferentialForm.castDeg (by omega : 2 * N - 1 + 1 = 2 * N)
          (cinfExtDeriv N M (2 * N - 1) (SmoothDifferentialForm.toCInf (2 * N - 1) η)) := by
    apply CInfDifferentialForm.ext
    intro e he w
    change altDomCast _ ((globalExtDeriv N M (2 * N - 1) η).inChart e he w) =
      altDomCast _ ((cinfExtDeriv N M (2 * N - 1)
        (SmoothDifferentialForm.toCInf (2 * N - 1) η)).inChart e he w)
    rw [← toCInf_globalExtDeriv η]
    rfl
  change manifoldIntegral N M (SmoothDifferentialForm.toCInf (2 * N) _) = 0
  rw [hcast]
  exact manifoldIntegral_cinfExtDeriv_eq_zero hN (SmoothDifferentialForm.toCInf (2 * N - 1) η)

-- === BÖLÜM 5: Kanonik de Rham Kohomolojisi, deRhamTraceTop & Projektif Hacim Pozitifliği ===

/-- Closed smooth differential `k`-forms `Z^k_{dR}(M) = ker(d_k)` on a complex manifold `M`. -/
def ClosedSmoothForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) : Submodule ℂ (SmoothDifferentialForm N M k) :=
  LinearMap.ker (globalExtDeriv N M k)

/-- Exact smooth differential `k`-forms `B^k_{dR}(M) ⊆ Z^k_{dR}(M)` on a complex manifold `M`. -/
def ExactSmoothForms (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M] :
    (k : ℕ) → Submodule ℂ (ClosedSmoothForms N M k)
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (globalExtDeriv N M k)).comap (ClosedSmoothForms N M (k + 1)).subtype

/-- **Canonical de Rham Cohomology `H^k_{dR}(M, ℂ) = Z^k_{dR}(M) / B^k_{dR}(M)`** of any complex
analytic manifold `M`! -/
abbrev DeRhamCohomology (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (k : ℕ) : Type _ :=
  ClosedSmoothForms N M k ⧸ ExactSmoothForms N M k

/-- The de Rham cohomology class `[α] ∈ H^k_{dR}(M, ℂ)` of a closed smooth `k`-form `α`. -/
def deRhamClass {N k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    (α : SmoothDifferentialForm N M k) (hα : globalExtDeriv N M k α = 0) :
    DeRhamCohomology N M k :=
  Submodule.Quotient.mk ⟨α, hα⟩

/-- **Canonical Top-Degree de Rham Orientation Trace `deRhamTraceTop : H^{2N}_{dR}(M, ℂ) →ₗ[ℂ] ℂ`**:
100% canonical `def` (ZERO axioms, ZERO free fields), descending `smoothManifoldIntegral` along
`ExactSmoothForms` via **Global Manifold Stokes' Theorem**! -/
def deRhamTraceTop (N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M] :
    DeRhamCohomology N M (2 * N) →ₗ[ℂ] ℂ :=
  Submodule.liftQ (ExactSmoothForms N M (2 * N))
    ((smoothManifoldIntegral N M).comp (ClosedSmoothForms N M (2 * N)).subtype)
    (by
      intro α hα
      rcases N with _ | N
      · change α ∈ (⊥ : Submodule ℂ (ClosedSmoothForms 0 M 0)) at hα
        rw [Submodule.mem_bot] at hα
        rw [hα]
        exact Submodule.zero_mem _
      · have hm : 2 * (N + 1) = (2 * (N + 1) - 1) + 1 := by omega
        -- `α.val ∈ range (globalExtDeriv (N + 1) M (2 * N + 1))`
        obtain ⟨η, hη⟩ := hα
        have hcast : α.val =
            SmoothDifferentialForm.castDeg (by omega : 2 * (N + 1) - 1 + 1 = 2 * (N + 1))
              (globalExtDeriv (N + 1) M (2 * (N + 1) - 1) η) := by
          ext e he w v
          rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_apply]
          have h1 : (globalExtDeriv (N + 1) M (2 * N + 1) η).inChart e he w =
              α.val.inChart e he w :=
            congrArg (fun f : SmoothDifferentialForm (N + 1) M (2 * (N + 1)) ↦ f.inChart e he w) hη
          rw [← h1]
          rfl
        change smoothManifoldIntegral (N + 1) M α.val = 0
        rw [hcast]
        exact smoothManifoldIntegral_extDeriv_eq_zero (Nat.succ_pos N) η)

@[simp]
lemma deRhamTraceTop_deRhamClass {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin N → ℂ) M] [IsManifold (𝓘(ℂ, Fin N → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (α : SmoothDifferentialForm N M (2 * N)) (hα : globalExtDeriv N M (2 * N) α = 0) :
    deRhamTraceTop N M (deRhamClass α hα) = smoothManifoldIntegral N M α :=
  rfl

-- Pointwise iterated wedge power of an alternating `2`-form on `Fin n → ℂ`:
/-- Pointwise `m`-th wedge power `η^m : (Fin n → ℂ) [⋀^Fin (2 * m)]→L[ℝ] ℂ`. -/
def altTwoFormPower {n : ℕ} (η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    (m : ℕ) → ((Fin n → ℂ) [⋀^Fin (2 * m)]→L[ℝ] ℂ)
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℂ) (Fin 0) (1 : ℂ)
  | m + 1 => altDomCast (by omega : 2 * m + 2 = 2 * (m + 1)) (altWedge (altTwoFormPower η m) η)

lemma globalTwoFormPower_inChart_of_mem {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (η : SmoothDifferentialForm n M 2) (m : ℕ)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (globalTwoFormPower η m).inChart e he w = altTwoFormPower (η.inChart e he w) m := by
  classical
  induction m with
  | zero =>
    change (if w ∈ e.target then _ else 0) = _
    simp [hw, altTwoFormPower]
  | succ m ih =>
    change altDomCast _ (altWedge ((globalTwoFormPower η m).inChart e he w) (η.inChart e he w)) = _
    rw [ih]
    rfl

lemma altTwoFormPower_compCLM {n₁ n₂ : ℕ}
    (η : (Fin n₂ → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (L : (Fin n₁ → ℂ) →L[ℝ] (Fin n₂ → ℂ)) (m : ℕ) :
    (altTwoFormPower η m).compContinuousLinearMap L =
      altTwoFormPower (η.compContinuousLinearMap L) m := by
  induction m with
  | zero => ext v; rfl
  | succ m ih =>
    ext v
    dsimp only [altTwoFormPower]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCast_apply, altDomCast_apply]
    have hcomp : (L ∘ v) ∘ finCongr (by omega : 2 * m + 2 = 2 * (m + 1)) =
        L ∘ (v ∘ finCongr (by omega : 2 * m + 2 = 2 * (m + 1))) := rfl
    rw [hcomp, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      altWedge_compContinuousLinearMap, ih]

/-- Standard Euclidean Kähler `2`-form on `ℂ^n`:
`ω_std(u, v) = ∑ j, ((u j).re * (v j).im - (u j).im * (v j).re) = (stdHermitianInner u v).im`. -/
def stdKahlerAltForm (n : ℕ) : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  let alt : (Fin n → ℂ) [⋀^Fin 2]→ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ (((stdHermitianInner (v 0) (v 1)).im : ℝ) : ℂ)
      map_update_add' := fun v i x y ↦ by
        fin_cases i
        · simp [stdHermitianInner_add_left]
        · simp [stdHermitianInner_add_right]
      map_update_smul' := fun v i r x ↦ by
        fin_cases i
        · have h : stdHermitianInner (r • x) (v 1) = (r : ℂ) * stdHermitianInner x (v 1) := by
            simpa [Complex.real_smul] using stdHermitianInner_smul_left (r : ℂ) x (v 1)
          simp [h, Complex.real_smul]
        · have h : stdHermitianInner (v 0) (r • x) = (r : ℂ) * stdHermitianInner (v 0) x := by
            simpa [Complex.real_smul] using stdHermitianInner_smul_right (r : ℂ) (v 0) x
          simp [h, Complex.real_smul]
      map_eq_zero_of_eq' := fun v i j hij hne ↦ by
        have hv : v 0 = v 1 := by
          fin_cases i <;> fin_cases j
          · exact (hne rfl).elim
          · exact hij
          · exact hij.symm
          · exact (hne rfl).elim
        rw [hv, stdHermitianInner_self, Complex.im_sum]
        simp }
  alt.mkContinuous ((2 : ℝ) * n) fun v ↦ by
    have h1 : ∀ a b : Fin n → ℂ, ‖(((stdHermitianInner a b).im : ℝ) : ℂ)‖ ≤
        (n : ℝ) * ‖a‖ * ‖b‖ := by
      intro a b
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        |(stdHermitianInner a b).im| ≤ ‖stdHermitianInner a b‖ := Complex.abs_im_le_norm _
        _ = ‖∑ j : Fin n, star (a j) * b j‖ := rfl
        _ ≤ ∑ j : Fin n, ‖star (a j) * b j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ‖a‖ * ‖b‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul (norm_le_pi_norm a j) (norm_le_pi_norm b j)
              (norm_nonneg _) (norm_nonneg _)
        _ = (n : ℝ) * ‖a‖ * ‖b‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hle := h1 (v 0) (v 1)
    have hprod : ∏ i : Fin 2, ‖v i‖ = ‖v 0‖ * ‖v 1‖ := Fin.prod_univ_two _
    rw [hprod]
    have hnn : 0 ≤ (n : ℝ) * (‖v 0‖ * ‖v 1‖) := by positivity
    calc
      ‖alt v‖ = ‖(((stdHermitianInner (v 0) (v 1)).im : ℝ) : ℂ)‖ := rfl
      _ ≤ (n : ℝ) * ‖v 0‖ * ‖v 1‖ := hle
      _ ≤ (2 : ℝ) * (n : ℝ) * (‖v 0‖ * ‖v 1‖) := by linarith

lemma stdKahlerAltForm_apply {n : ℕ} (u v : Fin n → ℂ) :
    stdKahlerAltForm n ![u, v] = (((stdHermitianInner u v).im : ℝ) : ℂ) :=
  rfl

lemma stdKahlerAltForm_stdRealBasis {n : ℕ} (a b : Fin (2 * n)) :
    stdKahlerAltForm n ![stdRealBasis n a, stdRealBasis n b] =
      if a.val / 2 = b.val / 2 then
        if a.val % 2 = 0 ∧ b.val % 2 = 1 then 1
        else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -1
        else 0
      else 0 := by
  rw [stdKahlerAltForm_apply]
  let ja : Fin n := ⟨a.val / 2, by omega⟩
  let jb : Fin n := ⟨b.val / 2, by omega⟩
  have ha_eq : stdRealBasis n a =
      if a.val % 2 = 0 then Pi.single ja (1 : ℂ) else Pi.single ja Complex.I := by
    by_cases h : a.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have ha' : a = ⟨2 * ja.val, by omega⟩ := by ext; dsimp [ja]; omega
      rw [ha', stdRealBasis_even]
    · simp only [h, ↓reduceIte]
      have ha' : a = ⟨2 * ja.val + 1, by omega⟩ := by ext; dsimp [ja]; omega
      rw [ha', stdRealBasis_odd]
  have hb_eq : stdRealBasis n b =
      if b.val % 2 = 0 then Pi.single jb (1 : ℂ) else Pi.single jb Complex.I := by
    by_cases h : b.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have hb' : b = ⟨2 * jb.val, by omega⟩ := by ext; dsimp [jb]; omega
      rw [hb', stdRealBasis_even]
    · simp only [h, ↓reduceIte]
      have hb' : b = ⟨2 * jb.val + 1, by omega⟩ := by ext; dsimp [jb]; omega
      rw [hb', stdRealBasis_odd]
  rw [ha_eq, hb_eq]
  have hsingle : ∀ (c d : ℂ),
      stdHermitianInner (Pi.single ja c) (Pi.single jb d) =
        if ja = jb then star c * d else 0 := by
    intro c d
    dsimp [stdHermitianInner]
    by_cases h : ja = jb
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single jb]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = ja
      · subst hk; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne hk]
  have hj_iff : a.val / 2 = b.val / 2 ↔ ja = jb := by
    constructor
    · intro h; ext; exact h
    · intro h; exact congrArg Fin.val h
  by_cases hab : a.val / 2 = b.val / 2
  · have hj : ja = jb := hj_iff.mp hab
    simp only [hab, ↓reduceIte]
    by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0
    · simp only [ha0, hb0, ↓reduceIte]
      rw [hsingle]
      simp [hj]
    · have hb1 : b.val % 2 = 1 := by omega
      simp only [ha0, hb1, Nat.one_ne_zero, ↓reduceIte, and_self]
      rw [hsingle]
      simp [hj]
    · have ha1 : a.val % 2 = 1 := by omega
      simp only [ha1, hb0, Nat.one_ne_zero, ↓reduceIte, and_self]
      rw [hsingle]
      simp [hj]
    · have ha1 : a.val % 2 = 1 := by omega
      have hb1 : b.val % 2 = 1 := by omega
      simp only [ha1, hb1, Nat.one_ne_zero, ↓reduceIte, and_false]
      rw [hsingle]
      simp [hj]
  · have hj : ja ≠ jb := fun h ↦ hab (hj_iff.mpr h)
    simp only [hab, ↓reduceIte]
    split_ifs <;> simp [hsingle, hj]

/-- **Exact Factorial Formula for `(ω_std)^m` on Basis Pairs**:
For ANY injective `f : Fin m → Fin n`, evaluating `(stdKahlerAltForm n)^m` on the `2m` basis
vectors `(e_{2 f(0)}, e_{2 f(0)+1}, …, e_{2 f(m-1)}, e_{2 f(m-1)+1})` yields **exact `(m! : ℂ)`**!
-/
theorem altTwoFormPower_stdKahler_basis {n m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    altTwoFormPower (stdKahlerAltForm n) m
      (fun i : Fin (2 * m) ↦ stdRealBasis n ⟨2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2,
        by have := (f ⟨i.val / 2, by omega⟩).isLt; omega⟩) = (m.factorial : ℂ) := by
  induction m with
  | zero => simp [altTwoFormPower]
  | succ m ih =>
    let v : Fin (2 * (m + 1)) → Fin n → ℂ := fun i ↦
      stdRealBasis n ⟨2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2,
        by have := (f ⟨i.val / 2, by omega⟩).isLt; omega⟩
    let idx : Fin (2 * (m + 1)) → Fin (2 * n) := fun i ↦
      ⟨2 * (f ⟨i.val / 2, by omega⟩).val + i.val % 2,
        by have := (f ⟨i.val / 2, by omega⟩).isLt; omega⟩
    have hv_eq : ∀ i, v i = stdRealBasis n (idx i) := fun _ ↦ rfl
    change altDomCast (by omega : 2 * m + 2 = 2 * (m + 1))
      (altWedge (altTwoFormPower (stdKahlerAltForm n) m) (stdKahlerAltForm n)) v = _
    rw [altDomCast_apply]
    have hden : (((2 * m).factorial * (2 : ℕ).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero (2 * m)) (Nat.factorial_ne_zero 2)
    apply mul_left_cancel₀ hden
    rw [altWedge_eq_perm_sum]
    -- Evaluate `stdKahlerAltForm n` on `(v (τ (2m)), v (τ (2m+1)))`: it is nonzero iff `τ(2m)` and
    -- `τ(2m+1)` form a matched pair `{2j, 2j+1}` for some `j : Fin (m + 1)`!
    let eCast : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
    -- Reindex permutations to `Equiv.Perm (Fin (2 * (m + 1)))`:
    have hreidx :
        ∑ τ : Equiv.Perm (Fin (2 * m + 2)),
            (Equiv.Perm.sign τ : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ (v ∘ eCast) (τ (Fin.castAdd 2 r))) *
                stdKahlerAltForm n
                  (fun s : Fin 2 ↦ (v ∘ eCast) (τ (Fin.natAdd (2 * m) s)))) =
        ∑ τ : Equiv.Perm (Fin (2 * (m + 1))),
            (Equiv.Perm.sign τ : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ v (τ ⟨r.val, by omega⟩)) *
                stdKahlerAltForm n
                  ![v (τ ⟨2 * m, by omega⟩), v (τ ⟨2 * m + 1, by omega⟩)]) := by
      refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    rw [hreidx]
    -- Partition permutations by `(τ (2m), τ (2m+1))`: only matched pairs `(2j, 2j+1)` or
    -- `(2j+1, 2j)` for `j : Fin (m + 1)` give nonzero `ω_std`!
    -- For each `j : Fin (m + 1)`, define the even permutation `movePair j` sending
    -- `(2m, 2m+1) ↦ (2j, 2j+1)` and `(0, …, 2m-1)` in order to the remaining `m` pairs!
    let movePair (j : Fin (m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) :=
      { toFun := fun i ↦
          if h : i.val < 2 * m then
            ⟨2 * (j.succAbove ⟨i.val / 2, by omega⟩).val + i.val % 2,
              by have := (j.succAbove ⟨i.val / 2, by omega⟩).isLt; omega⟩
          else
            ⟨2 * j.val + i.val % 2, by omega⟩
        invFun := fun k ↦
          if hq : (⟨k.val / 2, by omega⟩ : Fin (m + 1)) = j then
            ⟨2 * m + k.val % 2, by omega⟩
          else
            if hlt : k.val / 2 < j.val then
              ⟨2 * (k.val / 2) + k.val % 2, by omega⟩
            else
              ⟨2 * (k.val / 2 - 1) + k.val % 2, by omega⟩
        left_inv := fun i ↦ by
          dsimp only
          by_cases h : i.val < 2 * m
          · simp only [h, ↓reduceDIte]
            let a : Fin (2 * (m + 1)) :=
              ⟨2 * (j.succAbove ⟨i.val / 2, by omega⟩).val + i.val % 2,
                by have := (j.succAbove ⟨i.val / 2, by omega⟩).isLt; omega⟩
            change (if hq : (⟨a.val / 2, by omega⟩ : Fin (m + 1)) = j then
                ⟨2 * m + a.val % 2, by omega⟩
              else if hlt : a.val / 2 < j.val then
                ⟨2 * (a.val / 2) + a.val % 2, by omega⟩
              else ⟨2 * (a.val / 2 - 1) + a.val % 2, by omega⟩) = i
            have ha_div : a.val / 2 = (j.succAbove ⟨i.val / 2, by omega⟩).val := by
              dsimp [a]; omega
            have ha_mod : a.val % 2 = i.val % 2 := by dsimp [a]; omega
            have hne : (⟨a.val / 2, by omega⟩ : Fin (m + 1)) ≠ j := by
              intro heq
              have hv : a.val / 2 = j.val := congrArg Fin.val heq
              rw [ha_div] at hv
              exact j.succAbove_ne ⟨i.val / 2, by omega⟩ (Fin.ext hv)
            rw [dite_eq_right_iff.mpr fun hq ↦ (hne hq).elim]
            rcases lt_or_ge (i.val / 2) j.val with hltp | hgep
            · have hp : (j.succAbove ⟨i.val / 2, by omega⟩).val = i.val / 2 := by
                have hlt_f : (⟨i.val / 2, by omega⟩ : Fin m).castSucc < j := hltp
                simpa using congrArg Fin.val (Fin.succAbove_of_castSucc_lt j _ hlt_f)
              have hlt_a : a.val / 2 < j.val := by rw [ha_div, hp]; exact hltp
              rw [dite_eq_left_iff.mpr fun hn ↦ (hn hlt_a).elim]
              ext; dsimp; omega
            · have hp : (j.succAbove ⟨i.val / 2, by omega⟩).val = i.val / 2 + 1 := by
                have hge_f : j ≤ (⟨i.val / 2, by omega⟩ : Fin m).castSucc := hgep
                simpa using congrArg Fin.val (Fin.succAbove_of_le_castSucc j _ hge_f)
              have hnotlt_a : ¬ (a.val / 2 < j.val) := by rw [ha_div, hp]; omega
              rw [dite_eq_right_iff.mpr fun hlt_a ↦ (hnotlt_a hlt_a).elim]
              ext; dsimp; omega
          · simp only [h, ↓reduceDIte]
            have hdiv : (2 * j.val + i.val % 2) / 2 = j.val := by omega
            have hmod : (2 * j.val + i.val % 2) % 2 = i.val % 2 := by omega
            have heq : (⟨(2 * j.val + i.val % 2) / 2, by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext hdiv
            simp only [heq, ↓reduceDIte, hmod]
            ext; dsimp; have := i.isLt; omega
        right_inv := fun k ↦ by
          dsimp only
          by_cases hq : (⟨k.val / 2, by omega⟩ : Fin (m + 1)) = j
          · simp only [hq, ↓reduceDIte]
            have hnotlt : ¬ (2 * m + k.val % 2 < 2 * m) := by omega
            simp only [hnotlt, ↓reduceDIte]
            ext; dsimp
            have hqv : k.val / 2 = j.val := congrArg Fin.val hq
            omega
          · simp only [hq, ↓reduceDIte]
            by_cases hlt : k.val / 2 < j.val
            · simp only [hlt, ↓reduceDIte]
              have hlt2 : 2 * (k.val / 2) + k.val % 2 < 2 * m := by
                have := j.isLt; omega
              simp only [hlt2, ↓reduceDIte]
              have hdiv : (2 * (k.val / 2) + k.val % 2) / 2 = k.val / 2 := by omega
              have hmod : (2 * (k.val / 2) + k.val % 2) % 2 = k.val % 2 := by omega
              have hsucc : (j.succAbove ⟨(2 * (k.val / 2) + k.val % 2) / 2, by omega⟩).val =
                  k.val / 2 := by
                have hlt_fin : (⟨(2 * (k.val / 2) + k.val % 2) / 2, by omega⟩ : Fin m).castSucc <
                    j := by
                  change (2 * (k.val / 2) + k.val % 2) / 2 < j.val
                  omega
                have h1 := Fin.succAbove_of_castSucc_lt j
                  ⟨(2 * (k.val / 2) + k.val % 2) / 2, by omega⟩ hlt_fin
                simpa [hdiv] using congrArg Fin.val h1
              ext; dsimp; rw [hsucc, hmod]; omega
            · simp only [hlt, ↓reduceDIte]
              have hqgt : j.val < k.val / 2 := by
                have hne : k.val / 2 ≠ j.val := fun h ↦ hq (Fin.ext h)
                omega
              have hlt2 : 2 * (k.val / 2 - 1) + k.val % 2 < 2 * m := by
                have := k.isLt; omega
              simp only [hlt2, ↓reduceDIte]
              have hdiv : (2 * (k.val / 2 - 1) + k.val % 2) / 2 = k.val / 2 - 1 := by omega
              have hmod : (2 * (k.val / 2 - 1) + k.val % 2) % 2 = k.val % 2 := by omega
              have hsucc : (j.succAbove ⟨(2 * (k.val / 2 - 1) + k.val % 2) / 2, by omega⟩).val =
                  k.val / 2 := by
                have hle_fin : j ≤
                    (⟨(2 * (k.val / 2 - 1) + k.val % 2) / 2, by omega⟩ : Fin m).castSucc := by
                  change j.val ≤ (2 * (k.val / 2 - 1) + k.val % 2) / 2
                  omega
                have h1 := Fin.succAbove_of_le_castSucc j
                  ⟨(2 * (k.val / 2 - 1) + k.val % 2) / 2, by omega⟩ hle_fin
                have hv := congrArg Fin.val h1
                dsimp at hv
                omega
              ext; dsimp; rw [hsucc, hmod]; omega }
    have hsign_movePair : ∀ j : Fin (m + 1), Equiv.Perm.sign (movePair j) = 1 := by
      intro j
      let π : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun q ↦ if h : q.val < m then j.succAbove ⟨q.val, h⟩ else j
          invFun := fun q ↦
            if hq : q = j then ⟨m, Nat.lt_succ_self m⟩
            else if hlt : q.val < j.val then ⟨q.val, by have := j.isLt; omega⟩
            else ⟨q.val - 1, by have := q.isLt; omega⟩
          left_inv := fun q ↦ by
            dsimp only
            by_cases h : q.val < m
            · simp only [h, ↓reduceDIte]
              have hne : j.succAbove ⟨q.val, h⟩ ≠ j := j.succAbove_ne _
              simp only [hne, ↓reduceDIte]
              rcases lt_or_ge q.val j.val with hlt | hge
              · have hp : (j.succAbove ⟨q.val, h⟩).val = q.val := by
                  simpa using congrArg Fin.val (Fin.succAbove_of_castSucc_lt j ⟨q.val, h⟩ hlt)
                simp only [hp, hlt, ↓reduceDIte]
              · have hp : (j.succAbove ⟨q.val, h⟩).val = q.val + 1 := by
                  simpa using congrArg Fin.val (Fin.succAbove_of_le_castSucc j ⟨q.val, h⟩ hge)
                have hnotlt : ¬ (q.val + 1 < j.val) := by omega
                simp only [hp, hnotlt, ↓reduceDIte]
                ext; dsimp
            · simp only [h, ↓reduceDIte]
              ext; dsimp; omega
          right_inv := fun q ↦ by
            dsimp only
            by_cases hq : q = j
            · subst hq; simp
            · simp only [hq, ↓reduceDIte]
              by_cases hlt : q.val < j.val
              · have hm' : q.val < m := by have := j.isLt; omega
                simp only [hlt, ↓reduceDIte, hm']
                ext
                simpa using congrArg Fin.val (Fin.succAbove_of_castSucc_lt j ⟨q.val, hm'⟩ hlt)
              · have hqgt : j.val < q.val := by
                  have hne : q.val ≠ j.val := fun h ↦ hq (Fin.ext h)
                  omega
                have hm' : q.val - 1 < m := by have := q.isLt; omega
                simp only [hlt, ↓reduceDIte, hm']
                ext
                have hle_c : j ≤ (⟨q.val - 1, hm'⟩ : Fin m).castSucc := by
                  change j.val ≤ q.val - 1
                  omega
                have h1 := Fin.succAbove_of_le_castSucc j ⟨q.val - 1, hm'⟩ hle_c
                have hv := congrArg Fin.val h1
                dsimp at hv ⊢; omega }
      let doublePerm : Equiv.Perm (Fin (m + 1) × Fin 2) :=
        Equiv.prodCongr π (Equiv.refl (Fin 2))
      have hconj : movePair j =
          Equiv.permCongr (finTwoMulEquiv (m + 1)).symm doublePerm := by
        ext i
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, doublePerm, Equiv.prodCongr_apply,
          finTwoMulEquiv]
        dsimp [movePair, π]
        by_cases h : i.val < 2 * m
        · have h' : i.val / 2 < m := by omega
          simp [h, h']
        · have h' : ¬ (i.val / 2 < m) := by omega
          simp [h, h']
      rw [hconj, Equiv.Perm.sign_permCongr]
      let eSum : Fin (m + 1) × Fin 2 ≃ Fin (m + 1) ⊕ Fin (m + 1) :=
        { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
          invFun := fun s ↦ match s with | Sum.inl a => (a, 0) | Sum.inr a => (a, 1)
          left_inv := fun ⟨a, b⟩ ↦ by fin_cases b <;> rfl
          right_inv := fun s ↦ by cases s <;> rfl }
      have hsum : Equiv.permCongr eSum doublePerm = Equiv.Perm.sumCongr π π := by
        ext s
        cases s <;> simp [Equiv.permCongr_apply, eSum, doublePerm]
      rw [← Equiv.Perm.sign_permCongr eSum doublePerm, hsum, Equiv.Perm.sign_sumCongr]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hval_pair : ∀ (a b : Fin (2 * (m + 1))),
        stdKahlerAltForm n ![v a, v b] =
          if a.val / 2 = b.val / 2 then
            if a.val % 2 = 0 ∧ b.val % 2 = 1 then 1
            else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -1
            else 0
          else 0 := by
      intro a b
      rw [hv_eq a, hv_eq b, stdKahlerAltForm_stdRealBasis]
      have hda : (idx a).val / 2 = (f ⟨a.val / 2, by omega⟩).val := by dsimp [idx]; omega
      have hdb : (idx b).val / 2 = (f ⟨b.val / 2, by omega⟩).val := by dsimp [idx]; omega
      have hma : (idx a).val % 2 = a.val % 2 := by dsimp [idx]; omega
      have hmb : (idx b).val % 2 = b.val % 2 := by dsimp [idx]; omega
      rw [hda, hdb, hma, hmb]
      have hiff : (f ⟨a.val / 2, by omega⟩).val = (f ⟨b.val / 2, by omega⟩).val ↔
          a.val / 2 = b.val / 2 := by
        constructor
        · intro h; exact congrArg Fin.val (hf (Fin.ext h))
        · intro h; exact congrArg (fun q : Fin (m + 1) ↦ (f q).val) (Fin.ext h)
      simp only [hiff]
    let swapLast : Equiv.Perm (Fin (2 * (m + 1))) :=
      Equiv.swap ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩
    have hsign_swapLast : Equiv.Perm.sign swapLast = -1 :=
      Equiv.Perm.sign_swap (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
    let mkPerm (j : Fin (m + 1)) (flip : Bool) (σ : Equiv.Perm (Fin (2 * m))) :
        Equiv.Perm (Fin (2 * (m + 1))) :=
      movePair j * (if flip then swapLast else 1) *
        (Equiv.permCongr eCast (embedLeftPerm σ 2))
    let goodPerms : Finset (Equiv.Perm (Fin (2 * (m + 1)))) :=
      Finset.univ.filter fun τ ↦
        (τ ⟨2 * m, by omega⟩).val / 2 = (τ ⟨2 * m + 1, by omega⟩).val / 2
    have hfilter :
        (∑ τ : Equiv.Perm (Fin (2 * (m + 1))),
            (Equiv.Perm.sign τ : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ v (τ ⟨r.val, by omega⟩)) *
                stdKahlerAltForm n
                  ![v (τ ⟨2 * m, by omega⟩), v (τ ⟨2 * m + 1, by omega⟩)])) =
        ∑ τ ∈ goodPerms,
            (Equiv.Perm.sign τ : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ v (τ ⟨r.val, by omega⟩)) *
                stdKahlerAltForm n
                  ![v (τ ⟨2 * m, by omega⟩), v (τ ⟨2 * m + 1, by omega⟩)]) := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun τ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          (τ ⟨2 * m, by omega⟩).val / 2 = (τ ⟨2 * m + 1, by omega⟩).val / 2) Finset.univ)]
      intro τ _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [hval_pair]
      simp only [hnot, ↓reduceIte, mul_zero, smul_zero]
    rw [hfilter]
    have hlast0_gen : ∀ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.permCongr eCast (embedLeftPerm σ 2)) ⟨2 * m, by omega⟩ = ⟨2 * m, by omega⟩ := by
      intro σ
      rw [Equiv.permCongr_apply]
      have hc : eCast.symm ⟨2 * m, by omega⟩ = Fin.natAdd (2 * m) 0 := by
        ext; dsimp [eCast]
      rw [hc, embedLeftPerm_natAdd]
      ext; dsimp [eCast]
    have hlast1_gen : ∀ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.permCongr eCast (embedLeftPerm σ 2)) ⟨2 * m + 1, by omega⟩ =
          ⟨2 * m + 1, by omega⟩ := by
      intro σ
      rw [Equiv.permCongr_apply]
      have hc : eCast.symm ⟨2 * m + 1, by omega⟩ = Fin.natAdd (2 * m) 1 := by
        ext; dsimp [eCast]
      rw [hc, embedLeftPerm_natAdd]
      ext; dsimp [eCast]
    have hfirst_gen : ∀ (σ : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)),
        (Equiv.permCongr eCast (embedLeftPerm σ 2)) ⟨r.val, by omega⟩ =
          ⟨(σ r).val, by omega⟩ := by
      intro σ r
      rw [Equiv.permCongr_apply]
      have hc : eCast.symm ⟨r.val, by omega⟩ = Fin.castAdd 2 r := by
        ext; dsimp [eCast]
      rw [hc, embedLeftPerm_castAdd]
      ext; dsimp [eCast]
    have hmk_mem : ∀ p : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)),
        mkPerm p.1 p.2.1 p.2.2 ∈ goodPerms := by
      rintro ⟨j, flip, σ⟩
      simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and]
      cases flip
      · simp only [mkPerm, Bool.false_eq_true, ↓reduceIte, mul_one, Equiv.Perm.coe_mul,
          Function.comp_apply, hlast0_gen σ, hlast1_gen σ]
        dsimp [movePair]
        have hn0 : ¬ (2 * m < 2 * m) := by omega
        have hn1 : ¬ (2 * m + 1 < 2 * m) := by omega
        simp only [hn0, hn1, ↓reduceDIte]
        omega
      · simp only [mkPerm, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
          hlast0_gen σ, hlast1_gen σ, swapLast, Equiv.swap_apply_left, Equiv.swap_apply_right]
        dsimp [movePair]
        have hn0 : ¬ (2 * m < 2 * m) := by omega
        have hn1 : ¬ (2 * m + 1 < 2 * m) := by omega
        simp only [hn0, hn1, ↓reduceDIte]
        omega
    have hmk_inj : ∀ p₁ p₂ : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)),
        mkPerm p₁.1 p₁.2.1 p₁.2.2 = mkPerm p₂.1 p₂.2.1 p₂.2.2 → p₁ = p₂ := by
      rintro ⟨j₁, f₁, σ₁⟩ ⟨j₂, f₂, σ₂⟩ hEq
      have h0 := congrArg (fun τ : Equiv.Perm (Fin (2 * (m + 1))) ↦ τ ⟨2 * m, by omega⟩) hEq
      dsimp only [mkPerm] at h0
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hlast0_gen] at h0
      have hj : j₁ = j₂ := by
        have hv := congrArg (fun k : Fin (2 * (m + 1)) ↦ k.val / 2) h0
        have hn0 : ¬ (2 * m < 2 * m) := by omega
        have hn1 : ¬ (2 * m + 1 < 2 * m) := by omega
        cases f₁ <;> cases f₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply, movePair,
            Equiv.coe_fn_mk, hn0, ↓reduceDIte] at hv
          ext; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply, swapLast,
            Equiv.swap_apply_left, movePair, Equiv.coe_fn_mk, hn0, hn1, ↓reduceDIte] at hv
          ext; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply, swapLast,
            Equiv.swap_apply_left, movePair, Equiv.coe_fn_mk, hn0, hn1, ↓reduceDIte] at hv
          ext; omega
        · simp only [↓reduceIte, swapLast, Equiv.swap_apply_left, movePair, Equiv.coe_fn_mk,
            hn1, ↓reduceDIte] at hv
          ext; omega
      subst hj
      have hf' : f₁ = f₂ := by
        have hv := congrArg (fun k : Fin (2 * (m + 1)) ↦ k.val % 2) h0
        have hn0 : ¬ (2 * m < 2 * m) := by omega
        have hn1 : ¬ (2 * m + 1 < 2 * m) := by omega
        cases f₁ <;> cases f₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply, swapLast,
            Equiv.swap_apply_left, movePair, Equiv.coe_fn_mk, hn0, hn1, ↓reduceDIte] at hv; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply, swapLast,
            Equiv.swap_apply_left, movePair, Equiv.coe_fn_mk, hn0, hn1, ↓reduceDIte] at hv; omega
        · rfl
      subst hf'
      dsimp [mkPerm] at hEq
      have hσ_emb : Equiv.permCongr eCast (embedLeftPerm σ₁ 2) =
          Equiv.permCongr eCast (embedLeftPerm σ₂ 2) :=
        mul_left_cancel hEq
      have hσ : σ₁ = σ₂ := by
        ext r
        have h1 := congrArg (fun τ : Equiv.Perm (Fin (2 * (m + 1))) ↦ τ ⟨r.val, by omega⟩) hσ_emb
        rw [hfirst_gen σ₁ r, hfirst_gen σ₂ r] at h1
        exact congrArg (Fin.val : Fin (2 * (m + 1)) → ℕ) h1
      subst hσ; rfl
    have hmk_surj : ∀ τ ∈ goodPerms,
        ∃ p : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)), mkPerm p.1 p.2.1 p.2.2 = τ := by
      intro τ hτ
      simp only [goodPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      let j : Fin (m + 1) := ⟨(τ ⟨2 * m, by omega⟩).val / 2, by omega⟩
      have hne_last : τ ⟨2 * m, by omega⟩ ≠ τ ⟨2 * m + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val (τ.injective h); dsimp at hv; omega
      let flip : Bool := decide ((τ ⟨2 * m, by omega⟩).val % 2 = 1)
      let ρ : Equiv.Perm (Fin (2 * (m + 1))) :=
        (if flip then swapLast else 1)⁻¹ * (movePair j)⁻¹ * τ
      have hρ_last0 : ρ ⟨2 * m, by omega⟩ = ⟨2 * m, by omega⟩ := by
        have hmp0 : (movePair j)⁻¹ (τ ⟨2 * m, by omega⟩) =
            ⟨2 * m + (τ ⟨2 * m, by omega⟩).val % 2, by omega⟩ := by
          change (movePair j).symm (τ ⟨2 * m, by omega⟩) = _
          have hj0 : (⟨(τ ⟨2 * m, by omega⟩).val / 2, by omega⟩ : Fin (m + 1)) = j := rfl
          dsimp only [movePair, Equiv.symm_mk, Equiv.coe_fn_mk]
          simp only [hj0, ↓reduceDIte]
        change (if flip then swapLast else 1)⁻¹ ((movePair j)⁻¹ (τ ⟨2 * m, by omega⟩)) = _
        rw [hmp0]
        by_cases hpar : (τ ⟨2 * m, by omega⟩).val % 2 = 1
        · simp only [flip, hpar, decide_true, ↓reduceIte]
          have hinv : swapLast⁻¹ = swapLast := Equiv.swap_inv _ _
          rw [hinv]
          exact Equiv.swap_apply_right _ _
        · simp only [flip, hpar, decide_false, Bool.false_eq_true, ↓reduceIte, inv_one,
            Equiv.Perm.one_apply]
          ext; dsimp; omega
      have hρ_last1 : ρ ⟨2 * m + 1, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
        have hj1 : (⟨(τ ⟨2 * m + 1, by omega⟩).val / 2, by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext hτ.symm
        have hmp1 : (movePair j)⁻¹ (τ ⟨2 * m + 1, by omega⟩) =
            ⟨2 * m + (τ ⟨2 * m + 1, by omega⟩).val % 2, by omega⟩ := by
          change (movePair j).symm (τ ⟨2 * m + 1, by omega⟩) = _
          dsimp only [movePair, Equiv.symm_mk, Equiv.coe_fn_mk]
          simp only [hj1, ↓reduceDIte]
        change (if flip then swapLast else 1)⁻¹ ((movePair j)⁻¹ (τ ⟨2 * m + 1, by omega⟩)) = _
        rw [hmp1]
        have hmod_ne : (τ ⟨2 * m, by omega⟩).val % 2 ≠ (τ ⟨2 * m + 1, by omega⟩).val % 2 := by
          intro hmeq
          apply hne_last; ext; omega
        by_cases hpar : (τ ⟨2 * m, by omega⟩).val % 2 = 1
        · simp only [flip, hpar, decide_true, ↓reduceIte]
          have hinv : swapLast⁻¹ = swapLast := Equiv.swap_inv _ _
          rw [hinv]
          have : (⟨2 * m + (τ ⟨2 * m + 1, by omega⟩).val % 2, by omega⟩ : Fin (2 * (m + 1))) =
              ⟨2 * m, by omega⟩ := by ext; dsimp; omega
          rw [this]; exact Equiv.swap_apply_left _ _
        · simp only [flip, hpar, decide_false, Bool.false_eq_true, ↓reduceIte, inv_one,
            Equiv.Perm.one_apply]
          ext; dsimp; omega
      have hρ_lt : ∀ r : Fin (2 * m), (ρ ⟨r.val, by omega⟩).val < 2 * m := by
        intro r
        by_contra hge
        have hcases : ρ ⟨r.val, by omega⟩ = ⟨2 * m, by omega⟩ ∨
            ρ ⟨r.val, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
          have := (ρ ⟨r.val, by omega⟩).isLt
          rcases (show (ρ ⟨r.val, by omega⟩).val = 2 * m ∨
              (ρ ⟨r.val, by omega⟩).val = 2 * m + 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hcases with h0 | h1
        · have hv := congrArg Fin.val (ρ.injective (h0.trans hρ_last0.symm))
          dsimp at hv; have := r.isLt; omega
        · have hv := congrArg Fin.val (ρ.injective (h1.trans hρ_last1.symm))
          dsimp at hv; have := r.isLt; omega
      have hρinv_lt : ∀ r : Fin (2 * m), (ρ⁻¹ ⟨r.val, by omega⟩).val < 2 * m := by
        intro r
        by_contra hge
        have hcases : ρ⁻¹ ⟨r.val, by omega⟩ = ⟨2 * m, by omega⟩ ∨
            ρ⁻¹ ⟨r.val, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
          have := (ρ⁻¹ ⟨r.val, by omega⟩).isLt
          rcases (show (ρ⁻¹ ⟨r.val, by omega⟩).val = 2 * m ∨
              (ρ⁻¹ ⟨r.val, by omega⟩).val = 2 * m + 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hcases with h0 | h1
        · have hv : (ρ (ρ.symm ⟨r.val, by omega⟩)).val = (ρ ⟨2 * m, by omega⟩).val :=
            congrArg (fun k ↦ (ρ k).val) h0
          rw [Equiv.apply_symm_apply, hρ_last0] at hv
          dsimp at hv; have := r.isLt; omega
        · have hv : (ρ (ρ.symm ⟨r.val, by omega⟩)).val = (ρ ⟨2 * m + 1, by omega⟩).val :=
            congrArg (fun k ↦ (ρ k).val) h1
          rw [Equiv.apply_symm_apply, hρ_last1] at hv
          dsimp at hv; have := r.isLt; omega
      let σ : Equiv.Perm (Fin (2 * m)) :=
        { toFun := fun r ↦ ⟨(ρ ⟨r.val, by omega⟩).val, hρ_lt r⟩
          invFun := fun r ↦ ⟨(ρ⁻¹ ⟨r.val, by omega⟩).val, hρinv_lt r⟩
          left_inv := fun r ↦ by
            ext; dsimp
            change (ρ.symm ⟨(ρ ⟨r.val, by omega⟩).val, _⟩).val = r.val
            have heq : (⟨(ρ ⟨r.val, by omega⟩).val, by omega⟩ : Fin (2 * (m + 1))) =
                ρ ⟨r.val, by omega⟩ := Fin.ext rfl
            rw [heq, Equiv.symm_apply_apply]
          right_inv := fun r ↦ by
            ext; dsimp
            change (ρ ⟨(ρ.symm ⟨r.val, by omega⟩).val, _⟩).val = r.val
            have heq : (⟨(ρ.symm ⟨r.val, by omega⟩).val, by omega⟩ : Fin (2 * (m + 1))) =
                ρ.symm ⟨r.val, by omega⟩ := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply] }
      refine ⟨(j, flip, σ), ?_⟩
      have hρ_eq : Equiv.permCongr eCast (embedLeftPerm σ 2) = ρ := by
        ext k
        by_cases hk : k.val < 2 * m
        · have hk' : k = ⟨(⟨k.val, hk⟩ : Fin (2 * m)).val, by omega⟩ := Fin.ext rfl
          rw [hk', hfirst_gen σ ⟨k.val, hk⟩]
          rfl
        · have hcases : k = ⟨2 * m, by omega⟩ ∨ k = ⟨2 * m + 1, by omega⟩ := by
            have := k.isLt
            rcases (show k.val = 2 * m ∨ k.val = 2 * m + 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hcases with hk0 | hk1
          · rw [hk0, hlast0_gen σ, hρ_last0]
          · rw [hk1, hlast1_gen σ, hρ_last1]
      dsimp only [mkPerm]
      rw [hρ_eq]
      dsimp only [ρ]
      group
    -- Rewrite the sum over `goodPerms` as a sum over `Fin (m + 1) × Bool × Perm (Fin (2m))`:
    have hbij_sum :
        (∑ p : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)),
            (Equiv.Perm.sign (mkPerm p.1 p.2.1 p.2.2) : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ v (mkPerm p.1 p.2.1 p.2.2 ⟨r.val, by omega⟩)) *
                stdKahlerAltForm n
                  ![v (mkPerm p.1 p.2.1 p.2.2 ⟨2 * m, by omega⟩),
                    v (mkPerm p.1 p.2.1 p.2.2 ⟨2 * m + 1, by omega⟩)])) =
        ∑ τ ∈ goodPerms,
            (Equiv.Perm.sign τ : ℤ) •
              (altTwoFormPower (stdKahlerAltForm n) m
                  (fun r : Fin (2 * m) ↦ v (τ ⟨r.val, by omega⟩)) *
                stdKahlerAltForm n
                  ![v (τ ⟨2 * m, by omega⟩), v (τ ⟨2 * m + 1, by omega⟩)]) :=
      Finset.sum_bij (fun p _ ↦ mkPerm p.1 p.2.1 p.2.2) (fun p _ ↦ hmk_mem p)
        (fun p₁ _ p₂ _ h ↦ hmk_inj p₁ p₂ h)
        (fun τ hτ ↦ by obtain ⟨p, hp⟩ := hmk_surj τ hτ; exact ⟨p, Finset.mem_univ p, hp⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij_sum]
    -- Every triple `(j, flip, σ)` contributes EXACTLY `(m! : ℂ)`!
    have hterm_val : ∀ p : Fin (m + 1) × Bool × Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign (mkPerm p.1 p.2.1 p.2.2) : ℤ) •
          (altTwoFormPower (stdKahlerAltForm n) m
              (fun r : Fin (2 * m) ↦ v (mkPerm p.1 p.2.1 p.2.2 ⟨r.val, by omega⟩)) *
            stdKahlerAltForm n
              ![v (mkPerm p.1 p.2.1 p.2.2 ⟨2 * m, by omega⟩),
                v (mkPerm p.1 p.2.1 p.2.2 ⟨2 * m + 1, by omega⟩)]) =
        (m.factorial : ℂ) := by
      rintro ⟨j, flip, σ⟩
      have hsign_mk : Equiv.Perm.sign (mkPerm j flip σ) =
          (if flip then (-1 : ℤˣ) else 1) * Equiv.Perm.sign σ := by
        change Equiv.Perm.sign (movePair j * (if flip then swapLast else 1) *
            Equiv.permCongr eCast (embedLeftPerm σ 2)) = _
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, hsign_movePair j, one_mul,
          Equiv.Perm.sign_permCongr, sign_embedLeftPerm]
        cases flip <;> simp [hsign_swapLast]
      have hfirst : (fun r : Fin (2 * m) ↦ v (mkPerm j flip σ ⟨r.val, by omega⟩)) =
          (fun r : Fin (2 * m) ↦ stdRealBasis n
            ⟨2 * ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).val + r.val % 2,
              by have := ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).isLt; omega⟩) ∘ σ := by
        funext r
        have h2 : (if flip then swapLast else 1) ⟨(σ r).val, by omega⟩ =
            ⟨(σ r).val, by omega⟩ := by
          cases flip
          · simp
          · simp only [↓reduceIte, swapLast]
            apply Equiv.swap_apply_of_ne_of_ne <;>
              (intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (σ r).isLt; omega)
        change v (movePair j ((if flip then swapLast else 1)
          ((Equiv.permCongr eCast (embedLeftPerm σ 2)) ⟨r.val, by omega⟩))) = _
        rw [hfirst_gen σ r, h2]
        dsimp [movePair, v]
        have hlt : (σ r).val < 2 * m := (σ r).isLt
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp
        have hd : (2 * (j.succAbove ⟨(σ r).val / 2, by omega⟩).val + (σ r).val % 2) / 2 =
            (j.succAbove ⟨(σ r).val / 2, by omega⟩).val := by omega
        have hm' : (2 * (j.succAbove ⟨(σ r).val / 2, by omega⟩).val + (σ r).val % 2) % 2 =
            (σ r).val % 2 := by omega
        simp only [hd, hm', Fin.eta]
      have hω_val :
          stdKahlerAltForm n
              ![v (mkPerm j flip σ ⟨2 * m, by omega⟩),
                v (mkPerm j flip σ ⟨2 * m + 1, by omega⟩)] =
            if flip then -1 else 1 := by
        have hn0 : ¬ (2 * m < 2 * m) := by omega
        have hn1 : ¬ (2 * m + 1 < 2 * m) := by omega
        have hdiv01 : (2 * j.val + 2 * m % 2) / 2 = (2 * j.val + (2 * m + 1) % 2) / 2 := by omega
        have hdiv10 : (2 * j.val + (2 * m + 1) % 2) / 2 = (2 * j.val + 2 * m % 2) / 2 := by omega
        have hm0 : (2 * j.val + 2 * m % 2) % 2 = 0 := by omega
        have hm1 : (2 * j.val + (2 * m + 1) % 2) % 2 = 1 := by omega
        rw [hval_pair]
        cases flip
        · simp only [mkPerm, Bool.false_eq_true, ↓reduceIte, mul_one, Equiv.Perm.coe_mul,
            Function.comp_apply, hlast0_gen σ, hlast1_gen σ, movePair, Equiv.coe_fn_mk,
            hn0, hn1, ↓reduceDIte, hdiv01, hm0, hm1, and_self]
        · simp only [mkPerm, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
            hlast0_gen σ, hlast1_gen σ, swapLast, Equiv.swap_apply_left, Equiv.swap_apply_right,
            movePair, Equiv.coe_fn_mk, hn0, hn1, ↓reduceDIte, hdiv10, hm0, hm1,
            Nat.one_ne_zero, zero_ne_one, and_self]
      rw [hsign_mk, hfirst, hω_val]
      have hperm :
          altTwoFormPower (stdKahlerAltForm n) m
              ((fun r : Fin (2 * m) ↦ stdRealBasis n
                ⟨2 * ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).val + r.val % 2,
                  by have := ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).isLt; omega⟩) ∘ σ) =
            Equiv.Perm.sign σ • altTwoFormPower (stdKahlerAltForm n) m
              (fun r : Fin (2 * m) ↦ stdRealBasis n
                ⟨2 * ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).val + r.val % 2,
                  by have := ((f ∘ j.succAbove) ⟨r.val / 2, by omega⟩).isLt; omega⟩) :=
        (altTwoFormPower (stdKahlerAltForm n) m).toAlternatingMap.map_perm _ σ
      rw [hperm, ih (f ∘ j.succAbove) (hf.comp (Fin.succAbove_right_injective))]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Units.smul_def, zsmul_eq_mul]
        calc
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (m.factorial : ℂ))
            = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
                (m.factorial : ℂ) := by
                ring
          _ = (m.factorial : ℂ) := by rw [hsq, one_mul]
      · simp only [↓reduceIte, Units.smul_def, Units.val_mul, Units.val_neg, Units.val_one,
          zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_one]
        calc
          (-1 * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) * (m.factorial : ℂ) * -1)
            = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
                (m.factorial : ℂ) := by
                ring
          _ = (m.factorial : ℂ) := by rw [hsq, one_mul]
    simp_rw [hterm_val]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      Nat.factorial_succ m, Nat.factorial_two]
    push_cast
    ring

/-- **Pointwise Strict Positivity of `(ω₀^n / n!)(stdRealBasis n)` for ANY Real Kähler-Positive
`(1, 1)`-Form `ω₀` on `ℂ^n`**:
Uses Gram–Schmidt unitary diagonalization of the induced positive-definite Hermitian metric
`h(u, v) = (ω₀ ![u, i • v]).re + i * (ω₀ ![u, v]).re`, `altTwoFormPower_stdKahler_basis`,
`topAlt_compCLM_stdRealBasis`, and `det_restrictScalars_complex`! -/
theorem kahlerTwoForm_volume_pos {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    ((n.factorial : ℂ)⁻¹ * altTwoFormPower ω₀ n (stdRealBasis n)).im = 0 ∧
      0 < ((n.factorial : ℂ)⁻¹ * altTwoFormPower ω₀ n (stdRealBasis n)).re := by
  -- Define the positive-definite Hermitian inner product
  -- `H(u, v) = (ω₀ ![u, i v]).re + i (ω₀ ![u, v]).re` on `Fin n → ℂ`:
  let H : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun u v ↦
    ((ω₀ ![u, Complex.I • v]).re : ℂ) + ((ω₀ ![u, v]).re : ℂ) * Complex.I
  have hH_add_right : ∀ u v₁ v₂, H u (v₁ + v₂) = H u v₁ + H u v₂ := by
    intro u v₁ v₂
    have h1 : ω₀ ![u, v₁ + v₂] = ω₀ ![u, v₁] + ω₀ ![u, v₂] := by
      have hu : ![u, v₁ + v₂] = Function.update ![u, v₁] 1 (v₁ + v₂) := by
        funext k; fin_cases k <;> rfl
      have h1' : Function.update ![u, v₁] 1 v₁ = ![u, v₁] := by
        funext k; fin_cases k <;> rfl
      have h2 : Function.update ![u, v₁] 1 v₂ = ![u, v₂] := by
        funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add, h1', h2]
    have h2 : ω₀ ![u, Complex.I • (v₁ + v₂)] =
        ω₀ ![u, Complex.I • v₁] + ω₀ ![u, Complex.I • v₂] := by
      rw [smul_add]
      have hu : ![u, Complex.I • v₁ + Complex.I • v₂] =
          Function.update ![u, Complex.I • v₁] 1 (Complex.I • v₁ + Complex.I • v₂) := by
        funext k; fin_cases k <;> rfl
      have h1' : Function.update ![u, Complex.I • v₁] 1 (Complex.I • v₁) =
          ![u, Complex.I • v₁] := by funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, Complex.I • v₁] 1 (Complex.I • v₂) =
          ![u, Complex.I • v₂] := by funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add, h1', h2']
    dsimp [H]; rw [h1, h2]; simp; ring
  have hH_smul_right : ∀ (c : ℂ) (u v : Fin n → ℂ), H u (c • v) = c * H u v := by
    intro c u v
    have hsmul_r : ∀ (r : ℝ) (a b : Fin n → ℂ), ω₀ ![a, r • b] = (r : ℂ) * ω₀ ![a, b] := by
      intro r a b
      have hu : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by
        funext k; fin_cases k <;> rfl
      have h1' : Function.update ![a, b] 1 b = ![a, b] := by
        funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_smul, h1']; simp [Complex.real_smul]
    have hc_split : c • v = c.re • v + c.im • (Complex.I • v) := by
      funext k
      change c * v k = (c.re : ℂ) * v k + (c.im : ℂ) * (Complex.I * v k)
      conv_lhs => rw [(Complex.re_add_im c).symm]
      ring
    have hI_split : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      funext k
      change Complex.I * (c * v k) = ((-c.im : ℝ) : ℂ) * v k + (c.re : ℂ) * (Complex.I * v k)
      conv_lhs => rw [(Complex.re_add_im c).symm]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination (c.im : ℂ) * v k * hI2
    have h1 : ω₀ ![u, c • v] = (c.re : ℂ) * ω₀ ![u, v] + (c.im : ℂ) * ω₀ ![u, Complex.I • v] := by
      rw [hc_split]
      have hu : ![u, c.re • v + c.im • (Complex.I • v)] =
          Function.update ![u, v] 1 (c.re • v + c.im • (Complex.I • v)) := by
        funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add]
      have h1' : Function.update ![u, v] 1 (c.re • v) = ![u, c.re • v] := by
        funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, v] 1 (c.im • (Complex.I • v)) =
          ![u, c.im • (Complex.I • v)] := by funext k; fin_cases k <;> rfl
      rw [h1', h2', hsmul_r, hsmul_r]
    have h2 : ω₀ ![u, Complex.I • (c • v)] =
        (-c.im : ℂ) * ω₀ ![u, v] + (c.re : ℂ) * ω₀ ![u, Complex.I • v] := by
      rw [hI_split]
      have hu : ![u, (-c.im) • v + c.re • (Complex.I • v)] =
          Function.update ![u, v] 1 ((-c.im) • v + c.re • (Complex.I • v)) := by
        funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add]
      have h1' : Function.update ![u, v] 1 ((-c.im) • v) = ![u, (-c.im) • v] := by
        funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, v] 1 (c.re • (Complex.I • v)) =
          ![u, c.re • (Complex.I • v)] := by funext k; fin_cases k <;> rfl
      rw [h1', h2', hsmul_r, hsmul_r]; push_cast; rfl
    dsimp [H]
    rw [h1, h2]
    apply Complex.ext
    · simp [hreal]; ring
    · simp [hreal]
  have hH_conj : ∀ u v, star (H v u) = H u v := by
    intro u v
    have hskew : ∀ a b, ω₀ ![a, b] = -ω₀ ![b, a] := fun a b ↦ by
      have hsw := ω₀.map_swap ![b, a] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      have h1 : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
        funext k; fin_cases k <;> rfl
      rw [h1] at hsw
      exact hsw
    have hsym : ω₀ ![v, Complex.I • u] = ω₀ ![u, Complex.I • v] := by
      calc
        ω₀ ![v, Complex.I • u] = ω₀ ![Complex.I • v, Complex.I • (Complex.I • u)] := (hJ v _).symm
        _ = ω₀ ![Complex.I • v, (-1 : ℝ) • u] := by
            congr 1; funext k; fin_cases k
            · rfl
            · funext j; change Complex.I * (Complex.I * u j) = (-1 : ℝ) • u j
              rw [← mul_assoc, Complex.I_mul_I]; simp
        _ = -ω₀ ![Complex.I • v, u] := by
            have hu : ![Complex.I • v, (-1 : ℝ) • u] =
                Function.update ![Complex.I • v, u] 1 ((-1 : ℝ) • u) := by
              funext k; fin_cases k <;> rfl
            have h1' : Function.update ![Complex.I • v, u] 1 u = ![Complex.I • v, u] := by
              funext k; fin_cases k <;> rfl
            rw [hu, ω₀.map_update_smul, h1']; simp
        _ = ω₀ ![u, Complex.I • v] := by rw [hskew (Complex.I • v) u, neg_neg]
    dsimp [H]
    rw [hsym, hskew v u]
    apply Complex.ext <;> simp
  have hex_orth : ∃ (b : Fin n → (Fin n → ℂ)),
      ∀ j k : Fin n, H (b j) (b k) = if j = k then 1 else 0 := by
    have hH_zero_left : ∀ v, H 0 v = 0 := by
      intro v
      have hv0 : H v 0 = 0 := by
        have h0 := hH_smul_right 0 v 0
        simpa using h0
      rw [← hH_conj 0 v, hv0, star_zero]
    have hH_add_left : ∀ u₁ u₂ v, H (u₁ + u₂) v = H u₁ v + H u₂ v := by
      intro u₁ u₂ v
      rw [← hH_conj (u₁ + u₂) v, hH_add_right, star_add, hH_conj, hH_conj]
    have hH_smul_left : ∀ (c : ℂ) (u v : Fin n → ℂ), H (c • u) v = star c * H u v := by
      intro c u v
      rw [← hH_conj (c • u) v, hH_smul_right, star_mul', hH_conj]
    have hH_self : ∀ u, H u u = ((ω₀ ![u, Complex.I • u]).re : ℂ) := by
      intro u
      have h0 : ω₀ ![u, u] = 0 :=
        ω₀.map_eq_zero_of_eq ![u, u] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
      dsimp [H]; rw [h0]; simp
    have hstep : ∀ (m : ℕ), m ≤ n →
        ∃ b : Fin m → (Fin n → ℂ), ∀ j k : Fin m, H (b j) (b k) = if j = k then 1 else 0 := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Fin.elim0, fun j ↦ j.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le hm)
        have hnot_top : Submodule.span ℂ (Set.range b) ≠ ⊤ := by
          intro htop
          let L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
            { toFun := fun c ↦ ∑ i : Fin m, c i • b i
              map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
          have hsub : Submodule.span ℂ (Set.range b) ≤ LinearMap.range L := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            refine ⟨Pi.single i (1 : ℂ), ?_⟩
            dsimp [L]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact (hnot (Finset.mem_univ i)).elim
          have htop_range : LinearMap.range L = ⊤ := eq_top_iff.mpr (htop ▸ hsub)
          have hle := LinearMap.finrank_range_le L
          rw [htop_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
          omega
        obtain ⟨w, hw_not⟩ : ∃ w : Fin n → ℂ, w ∉ Submodule.span ℂ (Set.range b) := by
          by_contra hall
          push Not at hall
          exact hnot_top (Submodule.eq_top_iff'.mpr hall)
        let u : Fin n → ℂ := w - ∑ i : Fin m, H (b i) w • b i
        have hu_ne : u ≠ 0 := by
          intro h0
          apply hw_not
          have hw_eq : w = ∑ i : Fin m, H (b i) w • b i := sub_eq_zero.mp h0
          rw [hw_eq]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hu_orth : ∀ i : Fin m, H (b i) u = 0 := by
          intro i
          dsimp [u]
          rw [sub_eq_add_neg, hH_add_right, ← neg_one_smul ℂ, hH_smul_right]
          have hsum_r : ∀ (s : Finset (Fin m)) (g : Fin m → Fin n → ℂ),
              H (b i) (∑ j ∈ s, g j) = ∑ j ∈ s, H (b i) (g j) := by
            intro s g
            classical
            induction s using Finset.induction_on with
            | empty =>
              have := hH_smul_right 0 (b i) 0; simpa using this
            | insert a s ha ih' =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_add_right, ih']
          rw [hsum_r]
          simp only [hH_smul_right, hb i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
        have hpos_u : 0 < (ω₀ ![u, Complex.I • u]).re := hpos u hu_ne
        let r : ℝ := Real.sqrt (ω₀ ![u, Complex.I • u]).re
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_u
        let u_norm : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • u
        have hu_norm_self : H u_norm u_norm = 1 := by
          change H (((r⁻¹ : ℝ) : ℂ) • u) (((r⁻¹ : ℝ) : ℂ) • u) = 1
          rw [hH_smul_left, hH_smul_right, hH_self]
          simp only [Complex.star_def, Complex.conj_ofReal]
          have hr2 : r * r = (ω₀ ![u, Complex.I • u]).re := Real.mul_self_sqrt (le_of_lt hpos_u)
          have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hprod :
              ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((ω₀ ![u, Complex.I • u]).re : ℂ) = 1 := by
            rw [← hr2]
            push_cast
            field_simp [hne]
          simpa [mul_assoc] using hprod
        refine ⟨Fin.snoc b u_norm, fun j k ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp [Fin.snoc_last, hu_norm_self]
        · have hne_lk : Fin.last m ≠ k'.castSucc := (Fin.castSucc_ne_last k').symm
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hne_lk, ↓reduceIte]
          change H (((r⁻¹ : ℝ) : ℂ) • u) (b k') = 0
          rw [← hH_conj, hH_smul_right, hu_orth k', mul_zero, star_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
          change H (b j') (((r⁻¹ : ℝ) : ℂ) • u) = 0
          rw [hH_smul_right, hu_orth j', mul_zero]
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hb j' k'
    exact hstep n le_rfl
  obtain ⟨b, hb⟩ := hex_orth
  -- Define `ℂ`-linear map `T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)` sending `e_j ↦ b j`:
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun u ↦ ∑ j : Fin n, u j • b j
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, smul_smul] }
  have hH_T : ∀ u v : Fin n → ℂ, H (T u) (T v) = stdHermitianInner u v := by
    have hH_zero_left : ∀ v, H 0 v = 0 := by
      intro v; rw [← hH_conj, ← zero_smul ℂ (0 : Fin n → ℂ), hH_smul_right]; simp
    have hH_add_left : ∀ u₁ u₂ v, H (u₁ + u₂) v = H u₁ v + H u₂ v := by
      intro u₁ u₂ v
      rw [← hH_conj (u₁ + u₂) v, hH_add_right, star_add, hH_conj, hH_conj]
    have hH_smul_left : ∀ (c : ℂ) (u v : Fin n → ℂ), H (c • u) v = star c * H u v := by
      intro c u v
      rw [← hH_conj (c • u) v, hH_smul_right, star_mul', hH_conj]
    have hsum_l : ∀ (s : Finset (Fin n)) (g : Fin n → Fin n → ℂ) (v : Fin n → ℂ),
        H (∑ j ∈ s, g j) v = ∑ j ∈ s, H (g j) v := by
      intro s g v
      classical
      induction s using Finset.induction_on with
      | empty => simp [hH_zero_left]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_add_left, ih]
    have hsum_r : ∀ (u : Fin n → ℂ) (s : Finset (Fin n)) (g : Fin n → Fin n → ℂ),
        H u (∑ k ∈ s, g k) = ∑ k ∈ s, H u (g k) := by
      intro u s g
      classical
      induction s using Finset.induction_on with
      | empty =>
        have := hH_smul_right 0 u 0; simpa using this
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_add_right, ih]
    intro u v
    dsimp [T, stdHermitianInner]
    rw [hsum_l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum_r]
    simp only [hH_smul_left, hH_smul_right, hb j, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.star_def]
  -- `T` is injective (since `H (T u) (T u) = ∑ |u j|²`), hence invertible (`det T ≠ 0`)!
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : stdHermitianInner u u = 0 := by
      rw [← hH_T u u, hu]
      have h0' : ω₀ ![0, Complex.I • (0 : Fin n → ℂ)] = 0 := by
        rw [smul_zero]
        exact ω₀.map_eq_zero_of_eq ![0, 0] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
      have h0'' : ω₀ ![0, (0 : Fin n → ℂ)] = 0 :=
        ω₀.map_eq_zero_of_eq ![0, 0] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
      dsimp [H]; rw [h0', h0'']; simp
    rw [stdHermitianInner_self] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    funext j
    have hsq0 : Complex.normSq (u j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (u k)).mp hre j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hsq0
  have hdetT_ne : LinearMap.det T ≠ 0 := by
    intro h0
    have hbot := LinearMap.bot_lt_ker_of_det_eq_zero h0
    exact (LinearMap.ker_eq_bot.mpr hT_inj ▸ hbot).false
  -- Pull back `ω₀` along `T_ℝ` — it equals `stdKahlerAltForm n`!
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.restrictScalars ℝ).toContinuousLinearMap
  have hpull : ω₀.compContinuousLinearMap TR = stdKahlerAltForm n := by
    ext v
    have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
    rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply, stdKahlerAltForm_apply]
    have hcomp : TR ∘ ![v 0, v 1] = ![T (v 0), T (v 1)] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp]
    have him := congrArg Complex.im (hH_T (v 0) (v 1))
    dsimp [H] at him
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    apply Complex.ext
    · simp [him]
    · simp [hreal]
  -- Apply `altTwoFormPower_compCLM`, `topAlt_compCLM_stdRealBasis`, `det_restrictScalars_complex`:
  have hvol_T :
      ((LinearMap.det TR.toLinearMap : ℝ) : ℂ) * altTwoFormPower ω₀ n (stdRealBasis n) =
        (n.factorial : ℂ) := by
    rw [← topAlt_compCLM_stdRealBasis (altTwoFormPower ω₀ n) TR]
    change ((altTwoFormPower ω₀ n).compContinuousLinearMap TR) (stdRealBasis n) = _
    rw [altTwoFormPower_compCLM, hpull]
    have hb : (fun i : Fin (2 * n) ↦ stdRealBasis n ⟨2 * (i.val / 2) + i.val % 2, by omega⟩) =
        stdRealBasis n :=
      funext fun i ↦ congrArg (stdRealBasis n) (Fin.ext (by dsimp; omega))
    rw [← hb]
    exact altTwoFormPower_stdKahler_basis (n := n) (m := n) id Function.injective_id
  have hdetTR : LinearMap.det TR.toLinearMap = Complex.normSq (LinearMap.det T) :=
    det_restrictScalars_complex T
  have hdetTR_pos : 0 < Complex.normSq (LinearMap.det T) := Complex.normSq_pos.mpr hdetT_ne
  rw [hdetTR] at hvol_T
  have hfact_ne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hdetC_ne : (Complex.normSq (LinearMap.det T) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdetTR_pos.ne'
  have hEq : (n.factorial : ℂ)⁻¹ * altTwoFormPower ω₀ n (stdRealBasis n) =
      (((Complex.normSq (LinearMap.det T))⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hdetC_ne
    calc
      (Complex.normSq (LinearMap.det T) : ℂ) *
          ((n.factorial : ℂ)⁻¹ * altTwoFormPower ω₀ n (stdRealBasis n))
        = (n.factorial : ℂ)⁻¹ *
            ((Complex.normSq (LinearMap.det T) : ℂ) * altTwoFormPower ω₀ n (stdRealBasis n)) := by
            ring
      _ = (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ) := by rw [hvol_T]
      _ = 1 := inv_mul_cancel₀ hfact_ne
      _ = (Complex.normSq (LinearMap.det T) : ℂ) *
            (((Complex.normSq (LinearMap.det T))⁻¹ : ℝ) : ℂ) := by
            rw [Complex.ofReal_inv, mul_inv_cancel₀ hdetC_ne]
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, inv_pos.mpr hdetTR_pos⟩

lemma fubiniStudyKahlerForm_im_eq_zero {N : ℕ} (z u v : Fin N → ℂ) :
    (fubiniStudyKahlerForm z u v).im = 0 := by
  dsimp [fubiniStudyKahlerForm]
  have hsym : fubiniStudyForm z v u = star (fubiniStudyForm z u v) :=
    (fubiniStudyForm_conj_symm z u v).symm
  rw [hsym]
  simp

/-- **Strict Positivity of the Induced Volume Integral `∫_M (ι^* ω_FS)^n / n!`** on EVERY compact
nonempty Hausdorff complex manifold `M` holomorphically immersed into `ℙ^N_ℂ(ℂ)`! -/
theorem inducedVolumeForm_integral_pos {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    0 < (smoothManifoldIntegral n M ι.inducedVolumeForm).re := by
  have hpt_pos : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      (w : Fin n → ℂ), w ∈ e.target →
      0 < (ι.inducedVolumeForm.inChart e he w (stdRealBasis n)).re := by
    intro e he w hw
    dsimp [HolomorphicImmersion.inducedVolumeForm]
    rw [globalTwoFormPower_inChart_of_mem ι.inducedKahlerForm n e he hw]
    refine (kahlerTwoForm_volume_pos (ι.inducedKahlerForm.inChart e he w) ?_ ?_ ?_).2
    · intro u v
      let e₂ := chartAt (Fin N → ℂ) (ι.toFun (e.symm w))
      have he₂ := chart_mem_atlas (Fin N → ℂ) (ι.toFun (e.symm w))
      have hf2 := mem_chart_source (Fin N → ℂ) (ι.toFun (e.symm w))
      dsimp [HolomorphicImmersion.inducedKahlerForm]
      rw [pullbackForm_inChart_of_mem ι.toHolomorphicMap _ he he₂ hw hf2,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hcomp : fderiv ℝ (e₂ ∘ ι.toFun ∘ e.symm) w ∘ ![u, v] =
          ![fderiv ℝ (e₂ ∘ ι.toFun ∘ e.symm) w u, fderiv ℝ (e₂ ∘ ι.toFun ∘ e.symm) w v] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]
      change (fubiniStudyAltForm _ ![_, _]).im = 0
      rw [fubiniStudyAltForm_apply]
      exact fubiniStudyKahlerForm_im_eq_zero _ _ _
    · intro u v
      exact ι.inducedKahlerForm_mem_oneOneForms e he w u v
    · intro u hu
      exact ι.inducedKahlerForm_kahlerPos e he hw hu
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let e₀ := chartAt (Fin n → ℂ) x₀
  have he₀ : e₀ ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hw₀ : e₀ x₀ ∈ e₀.target := e₀.map_source (mem_chart_source _ _)
  exact smoothManifoldIntegral_pos_of_pos ι.inducedVolumeForm
    (fun e he w hw ↦ le_of_lt (hpt_pos e he w hw)) he₀ hw₀ (hpt_pos e₀ he₀ (e₀ x₀) hw₀)

/-- Compactness of `ComplexPoints (projSpaceToSpecC.{u} N)` (transported from `ℂℙ^N`). -/
instance instCompactSpaceProjSpaceComplexPoints (N : ℕ) :
    CompactSpace (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  (projSpaceCanonicalHomeomorph.{u} N).symm.compactSpace

/-- Hausdorff (`T2Space`) property of `ComplexPoints (projSpaceToSpecC.{u} N)`. -/
instance instT2SpaceProjSpaceComplexPoints (N : ℕ) :
    T2Space (ComplexPoints (projSpaceToSpecC.{u} N)) :=
  (projSpaceCanonicalHomeomorph.{u} N).symm.t2Space

/-- Closedness of the global Fubini–Study volume form `ω_FS^N / N!` on `ℙ^N_ℂ(ℂ)`. -/
theorem globalExtDeriv_fubiniStudyVolumeForm (N : ℕ) :
    globalExtDeriv N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * N)
        (fubiniStudyVolumeForm.{u} N) = 0 := by
  dsimp [fubiniStudyVolumeForm]
  rw [map_smul, globalExtDeriv_fubiniStudyPower, smul_zero]

/-- **Strict Positivity of the Projective Fubini–Study Volume `∫_{ℙ^N(ℂ)} ω_FS^N / N! > 0`**! -/
theorem fubiniStudyVolumeForm_integral_pos (N : ℕ) :
    0 < (smoothManifoldIntegral N (ComplexPoints (projSpaceToSpecC.{u} N))
      (fubiniStudyVolumeForm.{u} N)).re := by
  have hEq : (projSpaceIdImmersion.{u} N).inducedVolumeForm = fubiniStudyVolumeForm.{u} N := by
    have hK : (projSpaceIdImmersion.{u} N).inducedKahlerForm = fubiniStudyGlobalForm.{u} N := by
      ext e he w v
      have hw : w ∈ e.target := by rcases he with ⟨i, rfl⟩; exact Set.mem_univ w
      dsimp [HolomorphicImmersion.inducedKahlerForm]
      rw [pullbackForm_inChart_of_mem (projSpaceIdImmersion.{u} N).toHolomorphicMap _ he he hw
        (e.map_target hw)]
      have hev : (e ∘ (projSpaceIdImmersion.{u} N).toFun ∘ e.symm) =ᶠ[𝓝 w] id := by
        filter_upwards [e.open_target.mem_nhds hw] with x hx
        exact e.right_inv hx
      rw [hev.fderiv_eq, fderiv_id]
      change (fubiniStudyGlobalForm.{u} N).inChart e he (e (e.symm w)) v = _
      rw [e.right_inv hw]
    dsimp [HolomorphicImmersion.inducedVolumeForm, fubiniStudyVolumeForm, fubiniStudyPower]
    rw [hK]
  rw [← hEq]
  exact inducedVolumeForm_integral_pos (projSpaceIdImmersion.{u} N)

/-- **Non-Exactness of the Fubini–Study Volume Form**
(`[ω_FS^N / N!] ≠ 0 ∈ H^{2N}_{dR}(ℙ^N, ℂ)`)! -/
theorem fubiniStudyVolumeClass_ne_zero (N : ℕ) :
    deRhamClass (fubiniStudyVolumeForm.{u} N) (globalExtDeriv_fubiniStudyVolumeForm.{u} N) ≠ 0 := by
  intro h0
  have htr := congrArg (deRhamTraceTop N (ComplexPoints (projSpaceToSpecC.{u} N))) h0
  rw [deRhamTraceTop_deRhamClass, map_zero] at htr
  have hpos := fubiniStudyVolumeForm_integral_pos.{u} N
  rw [htr, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Non-Vanishing of the Canonical `deRhamTraceTop` on `ℙ^N_ℂ(ℂ)`**! -/
theorem deRhamTraceTop_projSpace_ne_zero (N : ℕ) :
    deRhamTraceTop N (ComplexPoints (projSpaceToSpecC.{u} N)) ≠ 0 := by
  intro h0
  have htr := LinearMap.congr_fun h0
    (deRhamClass (fubiniStudyVolumeForm.{u} N) (globalExtDeriv_fubiniStudyVolumeForm.{u} N))
  rw [deRhamTraceTop_deRhamClass, LinearMap.zero_apply] at htr
  have hpos := fubiniStudyVolumeForm_integral_pos.{u} N
  rw [htr, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Nontriviality of Top-Degree de Rham Cohomology `H^{2N}_{dR}(ℙ^N_ℂ(ℂ), ℂ)`** for ALL `N`! -/
theorem nontrivial_deRhamCohomology_top_projSpace (N : ℕ) :
    Nontrivial (DeRhamCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * N)) :=
  ⟨⟨deRhamClass (fubiniStudyVolumeForm.{u} N) (globalExtDeriv_fubiniStudyVolumeForm.{u} N), 0,
    fubiniStudyVolumeClass_ne_zero.{u} N⟩⟩

/-- **Sub-phase 4A Bridge to `SmoothProjectiveHodgePackage.traceTop`**:
Given a smooth complex manifold realization of `X(ℂ)` and a top-degree complexified de Rham–Singular
comparison map `comparison : ℂ ⊗_ℚ H^{2n}_sing(X(ℂ), ℚ) →ₗ[ℂ] H^{2n}_{dR}(M, ℂ)`, the canonical
`deRhamTraceTop` uniquely determines `X.traceTop` (closing the interface between analytical
integration and singular orientation trace once Sub-phase 3D constructs `comparison`). -/
structure DeRhamSingularTopBridge (X : SmoothProjectiveHodgePackage.{u})
    (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin X.dim → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin X.dim → ℂ)) ω M] [CompactSpace M] [T2Space M] where
  /-- Top-degree de Rham–Singular comparison map
  `ℂ ⊗_ℚ H^{2n}_sing(X(ℂ), ℚ) →ₗ[ℂ] H^{2n}_{dR}(M, ℂ)`. -/
  comparison :
    haveI : IsProjectiveOverSpecC X.toSpecC := ⟨⟨X.projEmbedding⟩⟩
    Complexification (RationalSingularCohomology (complexPointsTop X.toSpecC) (2 * X.dim)) →ₗ[ℂ]
      DeRhamCohomology X.dim M (2 * X.dim)
  /-- Exact compatibility between `X.traceTop` and canonical `deRhamTraceTop`. -/
  traceTop_eq :
    haveI : IsProjectiveOverSpecC X.toSpecC := ⟨⟨X.projEmbedding⟩⟩
    ∀ α : RationalSingularCohomology (complexPointsTop X.toSpecC) (2 * X.dim),
      ((X.traceTop α : ℚ) : ℂ) = deRhamTraceTop X.dim M (comparison (complexificationMap _ α))

/-- Uniqueness of `X.traceTop` from `DeRhamSingularTopBridge`: any rational top-degree class `α`
has its `X.traceTop α` uniquely pinned down by the canonical manifold integral `deRhamTraceTop`! -/
theorem DeRhamSingularTopBridge.traceTop_unique {X : SmoothProjectiveHodgePackage.{u}}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin X.dim → ℂ) M]
    [IsManifold (𝓘(ℂ, Fin X.dim → ℂ)) ω M] [CompactSpace M] [T2Space M]
    (B : DeRhamSingularTopBridge X M)
    (T : letI : IsProjectiveOverSpecC X.toSpecC := ⟨⟨X.projEmbedding⟩⟩
      RationalSingularCohomology (complexPointsTop X.toSpecC) (2 * X.dim) →ₗ[ℚ] ℚ)
    (hT : ∀ α, ((T α : ℚ) : ℂ) = deRhamTraceTop X.dim M (B.comparison (complexificationMap _ α))) :
    T = X.traceTop := by
  let _ : IsProjectiveOverSpecC X.toSpecC := ⟨⟨X.projEmbedding⟩⟩
  ext α
  exact Rat.cast_injective (α := ℂ) ((hT α).trans (B.traceTop_eq α).symm)

end HodgeConjecture.Cohomology
