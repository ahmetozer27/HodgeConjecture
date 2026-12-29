/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.OrientedIntegration
public import HodgeConjecture.Foundations.ComplexGeometry
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Sub-phase 3C-2: Pointwise & Global Hodge Star `⋆`, Hermitian `L²` Inner Product,
# Formal Adjoints `d*, ∂*, ∂̄*`, Hodge/Dolbeault Laplacians & Harmonic Representatives

This module completes **Sub-phase 3C** of the Zero-Interface-Trap Roadmap (Item 3 — Canonical
Hodge Decomposition) by combining `ExteriorBidegreeDolbeault.lean` (Sub-phase 3C-1) and
`OrientedIntegration.lean` (Sub-phase 4A — Global Manifold Stokes' Theorem):

1. **Pointwise Kähler Metric & Gram–Schmidt Unitary Diagonalization (`gramMatrix`, `volForm`,
   `exists_kahler_unitary_diag`, `det_gramMatrix_pos`)**:
   - Every real Kähler-positive `(1, 1)`-form `ω₀` on `ℂ^n` induces a real symmetric positive
     definite `2n × 2n` Gram matrix `G = gramMatrix ω₀` with `0 < det G` and
     `(volForm ω₀ (stdRealBasis n)).re ^ 2 = det G`, and pulls back along a `ℂ`-linear isomorphism
     `T` to `stdKahlerAltForm n` (`G = 1`).
2. **Coordinate-Free Pointwise Inner Product (`altInner`) & Hodge Star (`altHodgeStar`)**:
   - Defined directly from `(gramMatrix ω₀)⁻¹` and `volForm ω₀ = ω₀^n / n!`, making `C^ω`
     smoothness and holomorphic pullback invariance (`altInner_compCLM`, `altHodgeStar_compCLM`)
     manifest.
   - Proves all fundamental pointwise identities: **`altWedge_hodgeStar`** (`α ∧ ⋆β = ⟨α, β⟩ vol`),
     **`altHodgeStar_conj`** (`⋆(conj β) = conj(⋆β)`), **`altHodgeStar_hodgeStar`**
     (`⋆(⋆β) = (-1)^k β`), **`altInner_hodgeStar`** (isometry), **`altInner_self_pos`** (strict
     Hermitian positive-definiteness), **`altHodgeStar_bidegree_z_smul`**
     (`⋆ : Ω^{p,q} → Ω^{n-q,n-p}`), and **`altHodgeStar_kahlerPower`**
     (`⋆(ω^m / m!) = ω^{n-m} / (n-m)!`).
3. **Exact Bridge to Mathlib's `exteriorPower.hodgeStar`**:
   - Proves **`altHodgeStar_eq_mathlib_exteriorPower_hodgeStar`**, verifying exact agreement (sign
     `+1`, every dimension `n`, every degree `k ≤ 2n`) with Mathlib4's `exteriorPower.hodgeStar`!
4. **Global Kähler Metric (`KahlerManifoldMetric`), Global `⋆` & Hermitian `L²` Inner Product**:
   - Canonical zero-free-field instances `fubiniStudyKahlerMetric N` on `ℙ^N_ℂ(ℂ)` and
     `HolomorphicImmersion.inducedKahlerMetric ι` on EVERY compact projective submanifold
     `M ↪ ℙ^N_ℂ(ℂ)`.
   - Global `globalHodgeStar` and global `L²` inner product
     `formL2Inner g k α β := ∫_M α ∧ ⋆(conj β)` with Hermitian symmetry (`formL2Inner_conj_symm`),
     strict positive-definiteness (**`formL2Inner_self_pos`**, `formL2Inner_self_eq_zero_iff`), and
     bidegree orthogonality (`formL2Inner_bidegree_eq_zero`).
5. **Global Formal Adjoints `d*, ∂*, ∂̄*` & Exact Integration-by-Parts via Stokes' Theorem**:
   - Defines `globalDStar := -⋆ d ⋆`, `globalDelStar := -⋆ ∂̄ ⋆`, `globalDbarStar := -⋆ ∂ ⋆`,
     proves `d* = ∂* + ∂̄*`, `d*² = ∂*² = ∂̄*² = 0`, and proves the **Global Adjoint Theorems**
     **`formL2Inner_extDeriv_left`**, **`formL2Inner_del_left`**, and **`formL2Inner_dbar_left`**
     directly from `smoothManifoldIntegral_extDeriv_eq_zero`!
6. **Hodge & Dolbeault Laplacians, Harmonic Uniqueness & Even-Degree Cohomology Nontriviality**:
   - Defines `globalLaplacianDeRham`, `globalLaplacianDel`, `globalLaplacianDbar`, proves
     **`harmonicDeRham_iff`** (`Δ_d α = 0 ↔ d α = 0 ∧ d* α = 0`), `harmonicDel_iff`,
     `harmonicDbar_iff`, `L²`-orthogonality to exact/coexact forms,
     **`harmonicToDeRham_injective`** (`HarmonicDeRhamForms ↪ DeRhamCohomology`), and
     **`kahlerPower_harmonic`** / **`kahlerPower_deRhamClass_ne_zero`** /
     **`nontrivial_deRhamCohomology_even_projSpace`** (`[ω_FS^m] ≠ 0 ∈ H^{2m}_{dR}(ℙ^N_ℂ(ℂ), ℂ)`
     for ALL `0 ≤ m ≤ N`)!
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix
open MeasureTheory Set HodgeConjecture.Cycles

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Pointwise Kähler Metric, Gram Matrix, and Unitary Diagonalization ===

/-- Pointwise real symmetric Gram matrix `G_{ij} = (ω₀(e_i, i • e_j)).re` of a `2`-form `ω₀`
on `Fin n → ℂ` in the standard complex-oriented real basis `stdRealBasis n`. -/
def gramMatrix {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ (ω₀ ![stdRealBasis n i, Complex.I • stdRealBasis n j]).re

/-- Pointwise volume `(2n)`-form `volForm ω₀ := (n!)⁻¹ • ω₀^n` on `Fin n → ℂ`. -/
def volForm {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ :=
  ((n.factorial : ℂ)⁻¹) • altTwoFormPower ω₀ n

/-- Pointwise volume density `volVal ω₀ := (volForm ω₀ (stdRealBasis n)).re`. -/
def volVal {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) : ℝ :=
  (volForm ω₀ (stdRealBasis n)).re

lemma volForm_compCLM {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    volForm (ω₀.compContinuousLinearMap L) = (volForm ω₀).compContinuousLinearMap L := by
  ext v
  dsimp only [volForm]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
    altTwoFormPower_compCLM]

lemma altTwoFormPower_conj {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (m : ℕ) :
    conjAltForm (altTwoFormPower ω₀ m) = altTwoFormPower (conjAltForm ω₀) m := by
  induction m with
  | zero =>
    ext v
    simp [altTwoFormPower]
  | succ m ih =>
    ext v
    dsimp only [altTwoFormPower]
    rw [conjAltForm_apply, altDomCast_apply, altDomCast_apply, ← conjAltForm_apply,
      conjAltForm_altWedge, ih]

lemma conjAltForm_eq_self_of_real {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0) :
    conjAltForm ω₀ = ω₀ := by
  ext v
  have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  rw [hv, conjAltForm_apply]
  apply Complex.ext
  · simp
  · simp [hreal]

lemma volForm_conj {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0) :
    conjAltForm (volForm ω₀) = volForm ω₀ := by
  dsimp only [volForm]
  rw [conjAltForm_smul_complex, altTwoFormPower_conj, conjAltForm_eq_self_of_real ω₀ hreal]
  have hfact : star ((n.factorial : ℂ)⁻¹) = (n.factorial : ℂ)⁻¹ := by simp
  rw [hfact]

lemma gramMatrix_stdKahler (n : ℕ) :
    gramMatrix (stdKahlerAltForm n) = 1 := by
  ext i j
  dsimp [gramMatrix, stdKahlerAltForm]
  let ji : Fin n := ⟨i.val / 2, by omega⟩
  let jj : Fin n := ⟨j.val / 2, by omega⟩
  have hi_eq : stdRealBasis n i =
      if i.val % 2 = 0 then Pi.single ji (1 : ℂ) else Pi.single ji Complex.I := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have h' : i = ⟨2 * ji.val, by omega⟩ := by ext; dsimp [ji]; omega
      rw [h', stdRealBasis_even]
    · simp only [h, ↓reduceIte]
      have h' : i = ⟨2 * ji.val + 1, by omega⟩ := by ext; dsimp [ji]; omega
      rw [h', stdRealBasis_odd]
  have hj_eq : Complex.I • stdRealBasis n j =
      if j.val % 2 = 0 then Pi.single jj Complex.I else Pi.single jj (-1 : ℂ) := by
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have h' : j = ⟨2 * jj.val, by omega⟩ := by ext; dsimp [jj]; omega
      rw [h', stdRealBasis_even]
      funext k
      by_cases hk : k = jj
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    · simp only [h, ↓reduceIte]
      have h' : j = ⟨2 * jj.val + 1, by omega⟩ := by ext; dsimp [jj]; omega
      rw [h', stdRealBasis_odd]
      funext k
      by_cases hk : k = jj
      · subst hk; simp [Complex.I_mul_I]
      · simp [Pi.single_eq_of_ne hk]
  have hsingle : ∀ (c d : ℂ),
      stdHermitianInner (Pi.single ji c) (Pi.single jj d) =
        if ji = jj then star c * d else 0 := by
    intro c d
    dsimp [stdHermitianInner]
    by_cases h : ji = jj
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single jj]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = ji
      · subst hk; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne hk]
  change (stdHermitianInner (stdRealBasis n i) (Complex.I • stdRealBasis n j)).im =
    (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i j
  rw [hi_eq, hj_eq, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases h0 : i.val % 2 = 0
    · simp only [h0, ↓reduceIte]
      rw [hsingle]
      simp [ji, jj]
    · simp only [h0, ↓reduceIte]
      rw [hsingle]
      simp [ji, jj]
  · simp only [hij, ↓reduceIte]
    by_cases hdiv : ji = jj
    · have hmod : i.val % 2 ≠ j.val % 2 := by
        intro hm
        apply hij
        have hd : i.val / 2 = j.val / 2 := congrArg Fin.val hdiv
        ext; omega
      by_cases h0 : i.val % 2 = 0
      · have h1 : j.val % 2 ≠ 0 := fun hj0 ↦ hmod (h0.trans hj0.symm)
        simp only [h0, h1, ↓reduceIte]
        rw [hsingle]
        simp [hdiv]
      · have h1 : j.val % 2 = 0 := by omega
        simp only [h0, h1, ↓reduceIte]
        rw [hsingle]
        simp [hdiv]
    · split_ifs <;> simp [hsingle, hdiv]

lemma volForm_stdKahler_basis (n : ℕ) :
    volForm (stdKahlerAltForm n) (stdRealBasis n) = 1 := by
  dsimp only [volForm]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hb : (fun i : Fin (2 * n) ↦
        stdRealBasis n ⟨2 * (id (⟨i.val / 2, by omega⟩ : Fin n)).val + i.val % 2, by omega⟩) =
      stdRealBasis n :=
    funext fun i ↦ congrArg (stdRealBasis n) (Fin.ext (by dsimp; omega))
  rw [← hb, altTwoFormPower_stdKahler_basis (n := n) (m := n) id Function.injective_id]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact inv_mul_cancel₀ hfact

/-- Matrix congruence formula for `gramMatrix` under any `ℂ`-linear pullback `L`:
`gramMatrix (ω₀.compCLM L) = Mᵀ * gramMatrix ω₀ * M` where `M = toMatrix L`. -/
lemma gramMatrix_compCLM {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
    gramMatrix (ω₀.compContinuousLinearMap L) = Mᵀ * gramMatrix ω₀ * M := by
  intro M
  have hL_basis :
      ∀ a : Fin (2 * n), L (stdRealBasis n a) = ∑ b : Fin (2 * n), M b a • stdRealBasis n b := by
    intro a
    have hrepr := (stdRealBasis n).sum_repr (L (stdRealBasis n a))
    rw [← hrepr]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [M]
    rw [LinearMap.toMatrix_apply]
    rfl
  ext i j
  change ((ω₀.compContinuousLinearMap L) ![stdRealBasis n i, Complex.I • stdRealBasis n j]).re =
    (Mᵀ * gramMatrix ω₀ * M) i j
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hLcomp : L ∘ ![stdRealBasis n i, Complex.I • stdRealBasis n j] =
      ![L (stdRealBasis n i), L (Complex.I • stdRealBasis n j)] := by
    funext k; fin_cases k <;> rfl
  rw [hLcomp, hL_I, hL_basis i, hL_basis j]
  have h1 : ω₀ ![∑ a : Fin (2 * n), M a i • stdRealBasis n a,
      Complex.I • ∑ b : Fin (2 * n), M b j • stdRealBasis n b] =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ((M a i * M b j : ℝ) : ℂ) * ω₀ ![stdRealBasis n a, Complex.I • stdRealBasis n b] := by
    have hsmul_I : Complex.I • ∑ b : Fin (2 * n), M b j • stdRealBasis n b =
        ∑ b : Fin (2 * n), M b j • (Complex.I • stdRealBasis n b) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      funext k
      change Complex.I * ((M b j : ℂ) * stdRealBasis n b k) =
        (M b j : ℂ) * (Complex.I * stdRealBasis n b k)
      ring
    rw [hsmul_I]
    have hsum0 : ∀ (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin n → ℂ) (w : Fin n → ℂ),
        ω₀ ![∑ a ∈ s, f a, w] = ∑ a ∈ s, ω₀ ![f a, w] := by
      intro s f w
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ![(0 : Fin n → ℂ), w] =
            Function.update ![0, w] 0 ((0 : ℝ) • (0 : Fin n → ℂ)) := by
          funext k; fin_cases k <;> simp
        rw [Finset.sum_empty, h0, ω₀.map_update_smul, zero_smul, Finset.sum_empty]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hu : ![f a + ∑ x ∈ s, f x, w] = Function.update ![f a, w] 0 (f a + ∑ x ∈ s, f x) := by
          funext k; fin_cases k <;> rfl
        have h1' : Function.update ![f a, w] 0 (f a) = ![f a, w] := by
          funext k; fin_cases k <;> rfl
        have h2' : Function.update ![f a, w] 0 (∑ x ∈ s, f x) = ![∑ x ∈ s, f x, w] := by
          funext k; fin_cases k <;> rfl
        rw [hu, ω₀.map_update_add, h1', h2', ih]
    have hsum1 : ∀ (u : Fin n → ℂ) (s : Finset (Fin (2 * n))) (g : Fin (2 * n) → Fin n → ℂ),
        ω₀ ![u, ∑ b ∈ s, g b] = ∑ b ∈ s, ω₀ ![u, g b] := by
      intro u s g
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : ![u, (0 : Fin n → ℂ)] =
            Function.update ![u, 0] 1 ((0 : ℝ) • (0 : Fin n → ℂ)) := by
          funext k; fin_cases k <;> simp
        rw [Finset.sum_empty, h0, ω₀.map_update_smul, zero_smul, Finset.sum_empty]
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb]
        have hu : ![u, g b + ∑ x ∈ s, g x] = Function.update ![u, g b] 1 (g b + ∑ x ∈ s, g x) := by
          funext k; fin_cases k <;> rfl
        have h1' : Function.update ![u, g b] 1 (g b) = ![u, g b] := by
          funext k; fin_cases k <;> rfl
        have h2' : Function.update ![u, g b] 1 (∑ x ∈ s, g x) = ![u, ∑ x ∈ s, g x] := by
          funext k; fin_cases k <;> rfl
        rw [hu, ω₀.map_update_add, h1', h2', ih]
    rw [hsum0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsum1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hs0 : ![M a i • stdRealBasis n a, M b j • (Complex.I • stdRealBasis n b)] =
        Function.update ![stdRealBasis n a, M b j • (Complex.I • stdRealBasis n b)] 0
          (M a i • stdRealBasis n a) := by funext k; fin_cases k <;> rfl
    have hs0' : Function.update ![stdRealBasis n a, M b j • (Complex.I • stdRealBasis n b)] 0
        (stdRealBasis n a) = ![stdRealBasis n a, M b j • (Complex.I • stdRealBasis n b)] := by
      funext k; fin_cases k <;> rfl
    have hs1 : ![stdRealBasis n a, M b j • (Complex.I • stdRealBasis n b)] =
        Function.update ![stdRealBasis n a, Complex.I • stdRealBasis n b] 1
          (M b j • (Complex.I • stdRealBasis n b)) := by funext k; fin_cases k <;> rfl
    have hs1' : Function.update ![stdRealBasis n a, Complex.I • stdRealBasis n b] 1
        (Complex.I • stdRealBasis n b) = ![stdRealBasis n a, Complex.I • stdRealBasis n b] := by
      funext k; fin_cases k <;> rfl
    rw [hs0, ω₀.map_update_smul, hs0', hs1, ω₀.map_update_smul, hs1']
    simp [Complex.real_smul, mul_assoc]
  rw [h1, Complex.re_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gramMatrix, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Gram–Schmidt Unitary Diagonalization of Any Real Kähler-Positive `(1, 1)`-Form `ω₀`**:
there exists an invertible `ℂ`-linear equivalence `T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)` whose real
restriction `TR` pulls `ω₀` back to the standard Euclidean Kähler form `stdKahlerAltForm n`! -/
theorem exists_kahler_unitary_diag {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    ∃ T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      ω₀.compContinuousLinearMap (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap =
        stdKahlerAltForm n := by
  let H : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun u v ↦
    ((ω₀ ![u, Complex.I • v]).re : ℂ) + ((ω₀ ![u, v]).re : ℂ) * Complex.I
  have hH_add_right : ∀ u v₁ v₂, H u (v₁ + v₂) = H u v₁ + H u v₂ := by
    intro u v₁ v₂
    have h1 : ω₀ ![u, v₁ + v₂] = ω₀ ![u, v₁] + ω₀ ![u, v₂] := by
      have hu : ![u, v₁ + v₂] = Function.update ![u, v₁] 1 (v₁ + v₂) := by
        funext k; fin_cases k <;> rfl
      have h1' : Function.update ![u, v₁] 1 v₁ = ![u, v₁] := by funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, v₁] 1 v₂ = ![u, v₂] := by funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add, h1', h2']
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
      have hu : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by funext k; fin_cases k <;> rfl
      have h1' : Function.update ![a, b] 1 b = ![a, b] := by funext k; fin_cases k <;> rfl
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
      have h1' : Function.update ![u, v] 1 (c.re • v) = ![u, c.re • v] := by
        funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, v] 1 (c.im • (Complex.I • v)) =
          ![u, c.im • (Complex.I • v)] := by funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add, h1', h2', hsmul_r, hsmul_r]
    have h2 : ω₀ ![u, Complex.I • (c • v)] =
        (-c.im : ℂ) * ω₀ ![u, v] + (c.re : ℂ) * ω₀ ![u, Complex.I • v] := by
      rw [hI_split]
      have hu : ![u, (-c.im) • v + c.re • (Complex.I • v)] =
          Function.update ![u, v] 1 ((-c.im) • v + c.re • (Complex.I • v)) := by
        funext k; fin_cases k <;> rfl
      have h1' : Function.update ![u, v] 1 ((-c.im) • v) = ![u, (-c.im) • v] := by
        funext k; fin_cases k <;> rfl
      have h2' : Function.update ![u, v] 1 (c.re • (Complex.I • v)) =
          ![u, c.re • (Complex.I • v)] := by funext k; fin_cases k <;> rfl
      rw [hu, ω₀.map_update_add, h1', h2', hsmul_r, hsmul_r]; push_cast; rfl
    dsimp [H]; rw [h1, h2]
    apply Complex.ext
    · simp [hreal]; ring
    · simp [hreal]
  have hH_conj : ∀ u v, star (H v u) = H u v := by
    intro u v
    have hskew : ∀ a b, ω₀ ![a, b] = -ω₀ ![b, a] := fun a b ↦ by
      have hsw := ω₀.map_swap ![b, a] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      have h1 : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by funext k; fin_cases k <;> rfl
      rw [h1] at hsw; exact hsw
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
    dsimp [H]; rw [hsym, hskew v u]; apply Complex.ext <;> simp
  have hH_zero_left : ∀ v, H 0 v = 0 := by
    intro v; rw [← hH_conj, ← zero_smul ℂ (0 : Fin n → ℂ), hH_smul_right]; simp
  have hH_add_left : ∀ u₁ u₂ v, H (u₁ + u₂) v = H u₁ v + H u₂ v := by
    intro u₁ u₂ v; rw [← hH_conj (u₁ + u₂) v, hH_add_right, star_add, hH_conj, hH_conj]
  have hH_smul_left : ∀ (c : ℂ) (u v : Fin n → ℂ), H (c • u) v = star c * H u v := by
    intro c u v; rw [← hH_conj (c • u) v, hH_smul_right, star_mul', hH_conj]
  have hH_self : ∀ u, H u u = ((ω₀ ![u, Complex.I • u]).re : ℂ) := by
    intro u
    have h0 : ω₀ ![u, u] = 0 :=
      ω₀.map_eq_zero_of_eq ![u, u] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    dsimp [H]; rw [h0]; simp
  have hex_orth : ∃ b : Fin n → (Fin n → ℂ),
      ∀ j k : Fin n, H (b j) (b k) = if j = k then 1 else 0 := by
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
              map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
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
          by_contra hall; push Not at hall
          exact hnot_top (Submodule.eq_top_iff'.mpr hall)
        let u : Fin n → ℂ := w - ∑ i : Fin m, H (b i) w • b i
        have hu_ne : u ≠ 0 := by
          intro h0; apply hw_not
          rw [sub_eq_zero.mp h0]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hu_orth : ∀ i : Fin m, H (b i) u = 0 := by
          intro i
          dsimp [u]
          rw [sub_eq_add_neg, hH_add_right, ← neg_one_smul ℂ, hH_smul_right]
          have hsum_r : ∀ (s : Finset (Fin m)) (f : Fin m → Fin n → ℂ),
              H (b i) (∑ j ∈ s, f j) = ∑ j ∈ s, H (b i) (f j) := by
            intro s f; classical
            induction s using Finset.induction_on with
            | empty => have := hH_smul_right 0 (b i) 0; simpa using this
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
            rw [← hr2]; push_cast; field_simp [hne]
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
  let Tlin : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun u ↦ ∑ j : Fin n, u j • b j
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hH_T : ∀ u v : Fin n → ℂ, H (Tlin u) (Tlin v) = stdHermitianInner u v := by
    have hsum_l : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℂ) (v : Fin n → ℂ),
        H (∑ j ∈ s, f j) v = ∑ j ∈ s, H (f j) v := by
      intro s f v; classical
      induction s using Finset.induction_on with
      | empty => simp [hH_zero_left]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_add_left, ih]
    have hsum_r : ∀ (u : Fin n → ℂ) (s : Finset (Fin n)) (f : Fin n → Fin n → ℂ),
        H u (∑ k ∈ s, f k) = ∑ k ∈ s, H u (f k) := by
      intro u s f; classical
      induction s using Finset.induction_on with
      | empty => have := hH_smul_right 0 u 0; simpa using this
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_add_right, ih]
    intro u v
    dsimp [Tlin, stdHermitianInner]
    rw [hsum_l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum_r]
    simp only [hH_smul_left, hH_smul_right, hb j, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.star_def]
  have hT_inj : Function.Injective Tlin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : stdHermitianInner u u = 0 := by
      rw [← hH_T u u, hu, hH_zero_left]
    rw [stdHermitianInner_self] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    funext j
    have hsq0 : Complex.normSq (u j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (u k)).mp hre j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hsq0
  have hT_bij : Function.Bijective Tlin :=
    ⟨hT_inj, LinearMap.surjective_of_injective hT_inj⟩
  refine ⟨LinearEquiv.ofBijective Tlin hT_bij, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply, stdKahlerAltForm_apply]
  have hcomp :
      (LinearEquiv.ofBijective Tlin hT_bij).toLinearMap.restrictScalars ℝ ∘ ![v 0, v 1] =
        ![Tlin (v 0), Tlin (v 1)] := by funext k; fin_cases k <;> rfl
  change ω₀ ((LinearEquiv.ofBijective Tlin hT_bij).toLinearMap.restrictScalars ℝ ∘ ![v 0, v 1]) = _
  rw [hcomp]
  have him := congrArg Complex.im (hH_T (v 0) (v 1))
  dsimp [H] at him
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.I_re, mul_zero, add_zero, zero_add] at him
  apply Complex.ext
  · simp [him]
  · simp [hreal]

/-- **Exact Determinant & Volume Identity**: `(volVal ω₀) ^ 2 = (gramMatrix ω₀).det` and
`0 < (gramMatrix ω₀).det` for every real Kähler-positive `(1, 1)`-form `ω₀`! -/
theorem det_gramMatrix_eq_volVal_sq_and_pos {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    (gramMatrix ω₀).det = (volVal ω₀) ^ 2 ∧ 0 < (gramMatrix ω₀).det := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) TR.toLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hG : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) = Mᵀ * gramMatrix ω₀ * M := by
    rw [← gramMatrix_stdKahler n, ← hT]
    exact gramMatrix_compCLM ω₀ TR hI
  have hdetM : M.det = LinearMap.det TR.toLinearMap :=
    LinearMap.det_toMatrix (stdRealBasis n) TR.toLinearMap
  have hdet_mul : (M.det) ^ 2 * (gramMatrix ω₀).det = 1 := by
    have hd := congrArg Matrix.det hG
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    nlinarith
  have hvol : ((LinearMap.det TR.toLinearMap : ℝ) : ℂ) * volForm ω₀ (stdRealBasis n) = 1 := by
    rw [← topAlt_compCLM_stdRealBasis (volForm ω₀) TR]
    change ((volForm ω₀).compContinuousLinearMap TR) (stdRealBasis n) = 1
    rw [← volForm_compCLM, hT, volForm_stdKahler_basis]
  have hvol_re : M.det * volVal ω₀ = 1 := by
    have hre := congrArg Complex.re hvol
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.one_re] at hre
    rw [hdetM]
    exact hre
  have hdetM_ne : M.det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hvol_re; norm_num at hvol_re
  have hdetG_eq : (gramMatrix ω₀).det = (volVal ω₀) ^ 2 := by
    have h1 : (M.det) ^ 2 * (gramMatrix ω₀).det = (M.det) ^ 2 * (volVal ω₀) ^ 2 := by
      calc
        (M.det) ^ 2 * (gramMatrix ω₀).det = 1 := hdet_mul
        _ = (M.det * volVal ω₀) ^ 2 := by rw [hvol_re]; ring
        _ = (M.det) ^ 2 * (volVal ω₀) ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hdetM_ne) h1
  have hvol_pos : 0 < volVal ω₀ := (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2
  exact ⟨hdetG_eq, by rw [hdetG_eq]; exact sq_pos_of_pos hvol_pos⟩

lemma det_gramMatrix_pos {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    0 < (gramMatrix ω₀).det :=
  (det_gramMatrix_eq_volVal_sq_and_pos ω₀ hreal hJ hpos).2

-- === SECTION 2: Pointwise Inner Product (altInner) and Pointwise Hodge Star (altHodgeStar) ===

private lemma fin_add_split {a b : ℕ} (x : Fin (a + b)) :
    (∃ r : Fin a, x = Fin.castAdd b r) ∨ (∃ s : Fin b, x = Fin.natAdd a s) :=
  if h : x.val < a then Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨x.val - a, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma det_toCLM_restrictScalars_ne_zero {n : ℕ}
    (T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.det ((T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap.toLinearMap) ≠ 0 := by
  change LinearMap.det (T.toLinearMap.restrictScalars ℝ) ≠ 0
  rw [det_restrictScalars_complex T.toLinearMap]
  have hdetC : LinearMap.det T.toLinearMap ≠ 0 := by
    intro h0
    have hbot := LinearMap.bot_lt_ker_of_det_eq_zero h0
    exact (LinearMap.ker_eq_bot.mpr T.injective ▸ hbot).false
  exact (Complex.normSq_pos.mpr hdetC).ne'

/-- **Coordinate-Free Pointwise Bilinear Inner Product `altInner ω₀ k α β`** on alternating
`k`-forms on `Fin n → ℂ` induced by a Kähler `2`-form `ω₀` via `(gramMatrix ω₀)⁻¹`. -/
def altInner {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ)
    (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) *
    ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
      (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        α (stdRealBasis n ∘ I) * β (stdRealBasis n ∘ J)

/-- Fix the first `k` slots of a `(2 * n)`-form `Ω` to a fixed `k`-tuple `u : Fin k → Fin n → ℂ`,
producing a continuous alternating `(2 * n - k)`-form (for `k ≤ 2 * n`). -/
def altFixFirst {n k : ℕ} (hk : k ≤ 2 * n)
    (Ω : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) (u : Fin k → Fin n → ℂ) :
    (Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ :=
  let e : Fin (k + (2 * n - k)) ≃ Fin (2 * n) := finCongr (by omega)
  let mkArg (v : Fin (2 * n - k) → Fin n → ℂ) : Fin (2 * n) → Fin n → ℂ :=
    Fin.append u v ∘ e.symm
  let alt : (Fin n → ℂ) [⋀^Fin (2 * n - k)]→ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ Ω (mkArg v)
      map_update_add' := fun v i x y ↦ by
        let idx : Fin (2 * n) := e (Fin.natAdd k i)
        have hupd : ∀ z : Fin n → ℂ,
            mkArg (Function.update v i z) = Function.update (mkArg v) idx z := by
          intro z
          funext m
          dsimp [mkArg, idx]
          by_cases hm : m = e (Fin.natAdd k i)
          · subst hm
            simp only [Equiv.symm_apply_apply, Function.update_self, Fin.append_right]
          · have hne : e.symm m ≠ Fin.natAdd k i :=
              fun h ↦ hm (by rw [← h, Equiv.apply_symm_apply])
            rw [Function.update_of_ne hm]
            dsimp only [mkArg, Function.comp_apply]
            rcases fin_add_split (e.symm m) with ⟨r, hr⟩ | ⟨s, hs⟩
            · rw [hr]; simp [Fin.append_left]
            · rw [hs]
              have hsi : s ≠ i := by intro h; subst h; exact hne hs
              simp [Fin.append_right, Function.update_of_ne hsi]
        rw [hupd (x + y), hupd x, hupd y, Ω.map_update_add]
      map_update_smul' := fun v i r x ↦ by
        let idx : Fin (2 * n) := e (Fin.natAdd k i)
        have hupd : ∀ z : Fin n → ℂ,
            mkArg (Function.update v i z) = Function.update (mkArg v) idx z := by
          intro z
          funext m
          dsimp [mkArg, idx]
          by_cases hm : m = e (Fin.natAdd k i)
          · subst hm
            simp only [Equiv.symm_apply_apply, Function.update_self, Fin.append_right]
          · have hne : e.symm m ≠ Fin.natAdd k i :=
              fun h ↦ hm (by rw [← h, Equiv.apply_symm_apply])
            rw [Function.update_of_ne hm]
            dsimp only [mkArg, Function.comp_apply]
            rcases fin_add_split (e.symm m) with ⟨r', hr'⟩ | ⟨s, hs⟩
            · rw [hr']; simp [Fin.append_left]
            · rw [hs]
              have hsi : s ≠ i := by intro h; subst h; exact hne hs
              simp [Fin.append_right, Function.update_of_ne hsi]
        simp [hupd (r • x), hupd x, Ω.map_update_smul]
      map_eq_zero_of_eq' := fun v i j hij hne ↦ by
        refine Ω.map_eq_zero_of_eq (mkArg v)
          (i := e (Fin.natAdd k i)) (j := e (Fin.natAdd k j)) ?_ ?_
        · simpa [mkArg, Fin.append_right] using hij
        · intro heq
          apply hne
          have h1 := e.injective heq
          have hv := congrArg Fin.val h1
          simp only [Fin.val_natAdd] at hv
          exact Fin.ext (by omega) }
  alt.mkContinuous (‖Ω‖ * ∏ r : Fin k, ‖u r‖) fun v ↦ by
    have hprod :
        ∏ m : Fin (2 * n), ‖mkArg v m‖ =
          (∏ r : Fin k, ‖u r‖) * ∏ s : Fin (2 * n - k), ‖v s‖ := by
      rw [← Fintype.prod_equiv e (fun x ↦ ‖mkArg v (e x)‖) (fun m ↦ ‖mkArg v m‖) (fun _ ↦ rfl),
        Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ by simp [mkArg, Fin.append_left]
      · refine Finset.prod_congr rfl fun s _ ↦ by simp [mkArg, Fin.append_right]
    calc
      ‖Ω (mkArg v)‖ ≤ ‖Ω‖ * ∏ m : Fin (2 * n), ‖mkArg v m‖ := Ω.le_opNorm (mkArg v)
      _ = ‖Ω‖ * ((∏ r : Fin k, ‖u r‖) * ∏ s : Fin (2 * n - k), ‖v s‖) := by rw [hprod]
      _ = ‖Ω‖ * (∏ r : Fin k, ‖u r‖) * ∏ s : Fin (2 * n - k), ‖v s‖ := by ring

@[simp]
lemma altFixFirst_apply {n k : ℕ} (hk : k ≤ 2 * n)
    (Ω : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) (u : Fin k → Fin n → ℂ)
    (v : Fin (2 * n - k) → Fin n → ℂ) :
    altFixFirst hk Ω u v =
      Ω (Fin.append u v ∘ (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) :=
  rfl

/-- **Coordinate-Free Pointwise Hodge Star `altHodgeStar ω₀ k`** on alternating `k`-forms on
`Fin n → ℂ` (`k ≤ 2 * n`): contracts `β` with `volForm ω₀` via `(gramMatrix ω₀)⁻¹`! -/
def altHodgeStar {n k : ℕ} (hk : k ≤ 2 * n) (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) where
  toFun β :=
    ((k.factorial : ℂ)⁻¹) •
      ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        ((((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
          β (stdRealBasis n ∘ I)) •
        altFixFirst hk (volForm ω₀) (stdRealBasis n ∘ J)
  map_add' β₁ β₂ := by
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' c β := by
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by ring

lemma altHodgeStar_apply {n k : ℕ} (hk : k ≤ 2 * n) (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 * n - k) → Fin n → ℂ) :
    altHodgeStar hk ω₀ β v =
      ((k.factorial : ℂ)⁻¹) *
        ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
            β (stdRealBasis n ∘ I) *
            volForm ω₀ (Fin.append (stdRealBasis n ∘ J) v ∘
              (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
  change (((k.factorial : ℂ)⁻¹) •
      ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        ((((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
          β (stdRealBasis n ∘ I)) •
        altFixFirst hk (volForm ω₀) (stdRealBasis n ∘ J)) v = _
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    altFixFirst_apply, smul_eq_mul]

/-- Multilinear basis-expansion helper for any alternating `k`-form on `Fin n → ℂ`. -/
lemma alt_apply_comp_basis {n k : ℕ} (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (I : Fin k → Fin (2 * n)) :
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
    η (L ∘ stdRealBasis n ∘ I) =
      ∑ A : Fin k → Fin (2 * n),
        (((∏ r : Fin k, M (A r) (I r) : ℝ) : ℂ)) * η (stdRealBasis n ∘ A) := by
  intro M
  have hfun : (L ∘ stdRealBasis n ∘ I) =
      fun r : Fin k ↦ ∑ a : Fin (2 * n), M a (I r) • stdRealBasis n a := by
    funext r
    dsimp only [Function.comp_apply]
    have hrepr := (stdRealBasis n).sum_repr (L (stdRealBasis n (I r)))
    rw [← hrepr]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [M]
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hfun]
  change η.toAlternatingMap.toMultilinearMap
      (fun r ↦ ∑ a ∈ (Finset.univ : Finset (Fin (2 * n))), M a (I r) • stdRealBasis n a) = _
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  change η (fun r ↦ M (A r) (I r) • stdRealBasis n (A r)) = _
  rw [η.map_smul_univ, Complex.real_smul]
  rfl

/-- Multilinear basis-expansion helper for `altFixFirst` on the first `k` slots. -/
lemma altFixFirst_apply_comp_basis {n k : ℕ} (hk : k ≤ 2 * n)
    (Ω : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (J : Fin k → Fin (2 * n)) (v : Fin (2 * n - k) → Fin n → ℂ) :
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
      LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
    Ω (Fin.append (L ∘ stdRealBasis n ∘ J) (L ∘ v) ∘
        (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) =
      ∑ B : Fin k → Fin (2 * n),
        (((∏ r : Fin k, M (B r) (J r) : ℝ) : ℂ)) *
          Ω (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
            (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
  intro M
  let e : Fin (k + (2 * n - k)) ≃ Fin (2 * n) := finCongr (by omega)
  let mkA (u : Fin k → Fin n → ℂ) : Fin (2 * n) → Fin n → ℂ := Fin.append u (L ∘ v) ∘ e.symm
  let F : (Fin n → ℂ) [⋀^Fin k]→ₗ[ℝ] ℂ :=
    { toFun := fun u ↦ Ω (mkA u)
      map_update_add' := fun u r x y ↦ by
        let idx : Fin (2 * n) := e (Fin.castAdd (2 * n - k) r)
        have hupd : ∀ z : Fin n → ℂ,
            mkA (Function.update u r z) = Function.update (mkA u) idx z := by
          intro z; funext m; dsimp [mkA, idx]
          by_cases hm : m = e (Fin.castAdd (2 * n - k) r)
          · subst hm; simp [Fin.append_left]
          · have hne : e.symm m ≠ Fin.castAdd (2 * n - k) r :=
              fun h ↦ hm (by rw [← h, Equiv.apply_symm_apply])
            rw [Function.update_of_ne hm]
            dsimp only [mkA, Function.comp_apply]
            rcases fin_add_split (e.symm m) with ⟨a, ha⟩ | ⟨b, hb⟩
            · rw [ha]
              have har : a ≠ r := fun h ↦ hne (by subst h; exact ha)
              simp [Fin.append_left, Function.update_of_ne har]
            · rw [hb]; simp [Fin.append_right]
        rw [hupd (x + y), hupd x, hupd y, Ω.map_update_add]
      map_update_smul' := fun u r c x ↦ by
        let idx : Fin (2 * n) := e (Fin.castAdd (2 * n - k) r)
        have hupd : ∀ z : Fin n → ℂ,
            mkA (Function.update u r z) = Function.update (mkA u) idx z := by
          intro z; funext m; dsimp [mkA, idx]
          by_cases hm : m = e (Fin.castAdd (2 * n - k) r)
          · subst hm; simp [Fin.append_left]
          · have hne : e.symm m ≠ Fin.castAdd (2 * n - k) r :=
              fun h ↦ hm (by rw [← h, Equiv.apply_symm_apply])
            rw [Function.update_of_ne hm]
            dsimp only [mkA, Function.comp_apply]
            rcases fin_add_split (e.symm m) with ⟨a, ha⟩ | ⟨b, hb⟩
            · rw [ha]
              have har : a ≠ r := fun h ↦ hne (by subst h; exact ha)
              simp [Fin.append_left, Function.update_of_ne har]
            · rw [hb]; simp [Fin.append_right]
        simp [hupd (c • x), hupd x, Ω.map_update_smul]
      map_eq_zero_of_eq' := fun u i j hij hne ↦ by
        refine Ω.map_eq_zero_of_eq (mkA u)
          (i := e (Fin.castAdd (2 * n - k) i)) (j := e (Fin.castAdd (2 * n - k) j)) ?_ ?_
        · simpa [mkA, Fin.append_left] using hij
        · intro heq
          apply hne
          exact Fin.ext (by simpa using congrArg Fin.val (e.injective heq)) }
  have hfun : (L ∘ stdRealBasis n ∘ J) =
      fun r : Fin k ↦ ∑ b : Fin (2 * n), M b (J r) • stdRealBasis n b := by
    funext r
    dsimp only [Function.comp_apply]
    have hrepr := (stdRealBasis n).sum_repr (L (stdRealBasis n (J r)))
    rw [← hrepr]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [M]
    rw [LinearMap.toMatrix_apply]
    rfl
  change F.toMultilinearMap (L ∘ stdRealBasis n ∘ J) = _
  rw [hfun, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  change F (fun r ↦ M (B r) (J r) • stdRealBasis n (B r)) = _
  rw [F.map_smul_univ, Complex.real_smul]
  rfl

/-- Key inverse-Gram congruence lemma: if `M` is invertible and `G₀` is invertible, then
`M * (Mᵀ * G₀ * M)⁻¹ * Mᵀ = G₀⁻¹`. -/
lemma matrix_congr_inv {m : ℕ} (M G₀ : Matrix (Fin m) (Fin m) ℝ)
    (hM : IsUnit M.det) (hG₀ : IsUnit G₀.det) :
    M * (Mᵀ * G₀ * M)⁻¹ * Mᵀ = G₀⁻¹ := by
  have hMT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hM
  have hG1 : IsUnit (Mᵀ * G₀ * M).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hMT.mul hG₀).mul hM
  have hinv_eq : (Mᵀ * G₀ * M)⁻¹ = M⁻¹ * G₀⁻¹ * Mᵀ⁻¹ := by
    have hmul : (Mᵀ * G₀ * M) * (M⁻¹ * G₀⁻¹ * Mᵀ⁻¹) = 1 := by
      calc
        (Mᵀ * G₀ * M) * (M⁻¹ * G₀⁻¹ * Mᵀ⁻¹)
          = Mᵀ * (G₀ * ((M * M⁻¹) * G₀⁻¹)) * Mᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Mᵀ * (G₀ * G₀⁻¹) * Mᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
        _ = Mᵀ * Mᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv G₀ hG₀, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv Mᵀ hMT
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv_eq]
  calc
    M * (M⁻¹ * G₀⁻¹ * Mᵀ⁻¹) * Mᵀ
      = (M * M⁻¹) * G₀⁻¹ * (Mᵀ⁻¹ * Mᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 * G₀⁻¹ * 1 := by
        rw [Matrix.mul_nonsing_inv M hM, Matrix.nonsing_inv_mul Mᵀ hMT]
    _ = G₀⁻¹ := by rw [Matrix.one_mul, Matrix.mul_one]

/-- Product-of-double-sum contraction helper used for both `altInner_compCLM` and
`altHodgeStar_compCLM`. -/
lemma sum_prod_matrix_congr {m k : ℕ} (M K : Matrix (Fin m) (Fin m) ℝ)
    (A B : Fin k → Fin m) :
    ∑ I : Fin k → Fin m, ∑ J : Fin k → Fin m,
        (∏ r : Fin k, K (I r) (J r)) * (∏ r : Fin k, M (A r) (I r)) *
          (∏ r : Fin k, M (B r) (J r)) =
      ∏ r : Fin k, (M * K * Mᵀ) (A r) (B r) := by
  have hcomb : ∀ I J : Fin k → Fin m,
      (∏ r : Fin k, K (I r) (J r)) * (∏ r : Fin k, M (A r) (I r)) *
        (∏ r : Fin k, M (B r) (J r)) =
      ∏ r : Fin k, M (A r) (I r) * K (I r) (J r) * M (B r) (J r) := by
    intro I J
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ by ring
  simp_rw [hcomb]
  have hsumJ : ∀ I : Fin k → Fin m,
      (∑ J : Fin k → Fin m, ∏ r : Fin k, M (A r) (I r) * K (I r) (J r) * M (B r) (J r)) =
      ∏ r : Fin k, ∑ j : Fin m, M (A r) (I r) * K (I r) j * M (B r) j := by
    intro I
    exact (Fintype.prod_sum fun r j ↦ M (A r) (I r) * K (I r) j * M (B r) j).symm
  simp_rw [hsumJ]
  rw [← Fintype.prod_sum fun r i ↦ ∑ j : Fin m, M (A r) i * K i j * M (B r) j]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Holomorphic Pullback Invariance of `altInner`**:
for ANY invertible `ℂ`-linear map `L`, `altInner (L^* ω₀) (L^* α) (L^* β) = altInner ω₀ α β`! -/
theorem altInner_compCLM {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hG₀ : (gramMatrix ω₀).det ≠ 0)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (hL_det : LinearMap.det L.toLinearMap ≠ 0)
    (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altInner (ω₀.compContinuousLinearMap L) k
        (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) =
      altInner ω₀ k α β := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
  have hM_unit : IsUnit M.det := by
    rw [LinearMap.det_toMatrix]
    exact Ne.isUnit hL_det
  have hG_eq : gramMatrix (ω₀.compContinuousLinearMap L) = Mᵀ * gramMatrix ω₀ * M :=
    gramMatrix_compCLM ω₀ L hL_I
  have hcongr : M * (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ * Mᵀ = (gramMatrix ω₀)⁻¹ := by
    rw [hG_eq]
    exact matrix_congr_inv M (gramMatrix ω₀) hM_unit (Ne.isUnit hG₀)
  dsimp only [altInner]
  congr 1
  have hexp : ∀ I J : Fin k → Fin (2 * n),
      (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        (α.compContinuousLinearMap L) (stdRealBasis n ∘ I) *
        (β.compContinuousLinearMap L) (stdRealBasis n ∘ J) =
      ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
        (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
            (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) *
          α (stdRealBasis n ∘ A) * β (stdRealBasis n ∘ B) := by
    intro I J
    change _ * α (L ∘ stdRealBasis n ∘ I) * β (L ∘ stdRealBasis n ∘ J) = _
    rw [alt_apply_comp_basis α L I, alt_apply_comp_basis β L J]
    change (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        (∑ A : Fin k → Fin (2 * n),
          (((∏ r : Fin k, M (A r) (I r) : ℝ) : ℂ)) * α (stdRealBasis n ∘ A)) *
        (∑ B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, M (B r) (J r) : ℝ) : ℂ)) * β (stdRealBasis n ∘ B)) = _
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [Complex.ofReal_mul]; ring
  simp_rw [hexp]
  -- Swap `(I, J)` sums inside `(A, B)` sums:
  calc
    ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
              (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) *
            α (stdRealBasis n ∘ A) * β (stdRealBasis n ∘ B)
      = ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
            (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ)) *
            α (stdRealBasis n ∘ A) * β (stdRealBasis n ∘ B) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext J
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          conv_lhs =>
            arg 2; ext J
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
    _ = ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
            α (stdRealBasis n ∘ A) * β (stdRealBasis n ∘ B) := by
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
          have hcast :
              (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                    (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ)) =
              ((∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                  (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) := by
            push_cast; rfl
          have hsum_real :
              ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                  (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) =
              ∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) := by
            rw [sum_prod_matrix_congr M (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ A B, hcongr]
          rw [hcast, hsum_real]

/-- **Holomorphic Pullback Invariance of `altHodgeStar`**:
for ANY invertible `ℂ`-linear map `L`, `⋆_{L^* ω₀}(L^* β) = L^*(⋆_{ω₀} β)`! -/
theorem altHodgeStar_compCLM {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (hG₀ : (gramMatrix ω₀).det ≠ 0)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (hL_det : LinearMap.det L.toLinearMap ≠ 0)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altHodgeStar hk (ω₀.compContinuousLinearMap L) (β.compContinuousLinearMap L) =
      (altHodgeStar hk ω₀ β).compContinuousLinearMap L := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
  have hM_unit : IsUnit M.det := by
    rw [LinearMap.det_toMatrix]
    exact Ne.isUnit hL_det
  have hG_eq : gramMatrix (ω₀.compContinuousLinearMap L) = Mᵀ * gramMatrix ω₀ * M :=
    gramMatrix_compCLM ω₀ L hL_I
  have hcongr : M * (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ * Mᵀ = (gramMatrix ω₀)⁻¹ := by
    rw [hG_eq]
    exact matrix_congr_inv M (gramMatrix ω₀) hM_unit (Ne.isUnit hG₀)
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, altHodgeStar_apply,
    altHodgeStar_apply]
  congr 1
  have hexp : ∀ I J : Fin k → Fin (2 * n),
      (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        (β.compContinuousLinearMap L) (stdRealBasis n ∘ I) *
        volForm (ω₀.compContinuousLinearMap L)
          (Fin.append (stdRealBasis n ∘ J) v ∘
            (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) =
      ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
        (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
            (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) *
          β (stdRealBasis n ∘ A) *
          volForm ω₀ (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
            (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
    intro I J
    rw [volForm_compCLM, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hcomp_app :
        L ∘ (Fin.append (stdRealBasis n ∘ J) v ∘
          (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) =
        Fin.append (L ∘ stdRealBasis n ∘ J) (L ∘ v) ∘
          (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm := by
      funext m
      change L (Fin.append (stdRealBasis n ∘ J) v
        ((finCongr (by omega : k + (2 * n - k) = 2 * n)).symm m)) =
        Fin.append (L ∘ stdRealBasis n ∘ J) (L ∘ v)
          ((finCongr (by omega : k + (2 * n - k) = 2 * n)).symm m)
      rcases fin_add_split ((finCongr (by omega : k + (2 * n - k) = 2 * n)).symm m) with
        ⟨r, hr⟩ | ⟨s, hs⟩
      · rw [hr]; simp [Fin.append_left]
      · rw [hs]; simp [Fin.append_right]
    change (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        β (L ∘ stdRealBasis n ∘ I) *
        volForm ω₀ (L ∘ (Fin.append (stdRealBasis n ∘ J) v ∘
          (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)) = _
    rw [hcomp_app, alt_apply_comp_basis β L I, altFixFirst_apply_comp_basis hk (volForm ω₀) L J v]
    change (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        (∑ A : Fin k → Fin (2 * n),
          (((∏ r : Fin k, M (A r) (I r) : ℝ) : ℂ)) * β (stdRealBasis n ∘ A)) *
        (∑ B : Fin k → Fin (2 * n), (((∏ r : Fin k, M (B r) (J r) : ℝ) : ℂ)) *
          volForm ω₀ (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
            (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)) = _
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [Complex.ofReal_mul]; ring
  simp_rw [hexp]
  calc
    ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
              (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) *
            β (stdRealBasis n ∘ A) *
            volForm ω₀ (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
              (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)
      = ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
            (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ)) *
            β (stdRealBasis n ∘ A) *
            volForm ω₀ (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
              (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext J
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          conv_lhs =>
            arg 2; ext J
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
    _ = ∑ A : Fin k → Fin (2 * n), ∑ B : Fin k → Fin (2 * n),
          (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) : ℝ) : ℂ)) *
            β (stdRealBasis n ∘ A) *
            volForm ω₀ (Fin.append (stdRealBasis n ∘ B) (L ∘ v) ∘
              (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
          have hcast :
              (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (((∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                    (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ)) =
              ((∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                  (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) : ℝ) : ℂ) := by
            push_cast; rfl
          have hsum_real :
              ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (∏ r : Fin k, (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ (I r) (J r)) *
                  (∏ r : Fin k, M (A r) (I r)) * (∏ r : Fin k, M (B r) (J r)) =
              ∏ r : Fin k, (gramMatrix ω₀)⁻¹ (A r) (B r) := by
            rw [sum_prod_matrix_congr M (gramMatrix (ω₀.compContinuousLinearMap L))⁻¹ A B, hcongr]
          rw [hcast, hsum_real]

-- Standard-metric simplifications (`ω₀ = stdKahlerAltForm n`, so `G = 1` and `G⁻¹ = 1`):

lemma altInner_stdKahler {n k : ℕ} (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altInner (stdKahlerAltForm n) k α β =
      ((k.factorial : ℂ)⁻¹) *
        ∑ I : Fin k → Fin (2 * n), α (stdRealBasis n ∘ I) * β (stdRealBasis n ∘ I) := by
  dsimp only [altInner]
  have hinv1 : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [gramMatrix_stdKahler, hinv1]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJI
    have hex : ∃ r : Fin k, I r ≠ J r := by
      by_contra hall; push Not at hall; exact hJI (funext fun r ↦ (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hprod0 : (∏ s : Fin k, (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (I s) (J s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hprod0]; simp
  · intro hnot; exact (hnot (Finset.mem_univ I)).elim

lemma altHodgeStar_stdKahler_apply {n k : ℕ} (hk : k ≤ 2 * n)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 * n - k) → Fin n → ℂ) :
    altHodgeStar hk (stdKahlerAltForm n) β v =
      ((k.factorial : ℂ)⁻¹) *
        ∑ I : Fin k → Fin (2 * n),
          β (stdRealBasis n ∘ I) *
            volForm (stdKahlerAltForm n)
              (Fin.append (stdRealBasis n ∘ I) v ∘
                (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
  have hinv1 : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [altHodgeStar_apply, gramMatrix_stdKahler, hinv1]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJI
    have hex : ∃ r : Fin k, I r ≠ J r := by
      by_contra hall; push Not at hall; exact hJI (funext fun r ↦ (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hprod0 : (∏ s : Fin k, (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (I s) (J s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hprod0]; simp
  · intro hnot; exact (hnot (Finset.mem_univ I)).elim

/-- Helper: two alternating `k`-forms on `Fin n → ℂ` are equal iff they agree on all basis tuples
`stdRealBasis n ∘ I`. -/
lemma alt_ext_on_stdRealBasis {n k : ℕ} {α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : ∀ I : Fin k → Fin (2 * n), α (stdRealBasis n ∘ I) = β (stdRealBasis n ∘ I)) :
    α = β := by
  ext v
  have hexp : ∀ η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      η v = ∑ I : Fin k → Fin (2 * n),
        (((∏ r : Fin k, (stdRealBasis n).repr (v r) (I r) : ℝ) : ℂ)) *
          η (stdRealBasis n ∘ I) := by
    intro η
    have hv : v = fun r ↦ ∑ a : Fin (2 * n), (stdRealBasis n).repr (v r) a • stdRealBasis n a :=
      funext fun r ↦ ((stdRealBasis n).sum_repr (v r)).symm
    conv_lhs => rw [hv]
    change η.toAlternatingMap.toMultilinearMap
        (fun r ↦ ∑ a ∈ (Finset.univ : Finset (Fin (2 * n))),
          (stdRealBasis n).repr (v r) a • stdRealBasis n a) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change η (fun r ↦ (stdRealBasis n).repr (v r) (I r) • stdRealBasis n (I r)) = _
    rw [η.map_smul_univ, Complex.real_smul]
    rfl
  rw [hexp α, hexp β]
  refine Finset.sum_congr rfl fun I _ ↦ by rw [h I]

/-- Helper: two top-degree `(2 * n)`-forms on `Fin n → ℂ` are equal iff they agree on
`stdRealBasis n`! -/
lemma topAlt_ext_stdRealBasis {n : ℕ} {α β : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ}
    (h : α (stdRealBasis n) = β (stdRealBasis n)) :
    α = β := by
  apply alt_ext_on_stdRealBasis
  intro I
  by_cases hinj : Function.Injective I
  · let σ : Equiv.Perm (Fin (2 * n)) := Equiv.ofBijective I (Finite.injective_iff_bijective.mp hinj)
    change α.toAlternatingMap (stdRealBasis n ∘ σ) = β.toAlternatingMap (stdRealBasis n ∘ σ)
    rw [α.toAlternatingMap.map_perm (stdRealBasis n) σ,
      β.toAlternatingMap.map_perm (stdRealBasis n) σ]
    exact congrArg (Equiv.Perm.sign σ • ·) h
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin (2 * n), I i = I j ∧ i ≠ j := by
      by_contra hall; push Not at hall; exact hinj hall
    rw [α.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne,
      β.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne]

/-- Every alternating `k`-form on `Fin n → ℂ` with `2 * n < k` vanishes identically! -/
lemma alt_eq_zero_of_gt_two_mul {n k : ℕ} (hk : 2 * n < k)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : α = 0 := by
  apply alt_ext_on_stdRealBasis
  intro I
  have hnotinj : ¬ Function.Injective I := by
    intro hinj
    have hle := Fintype.card_le_of_injective I hinj
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin k, I i = I j ∧ i ≠ j := by
    by_contra hall; push Not at hall; exact hnotinj hall
  exact α.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne

/-- Helper: if `σ : Perm (Fin (2 * n))`, then `volForm std (e ∘ I, e ∘ σ₂)` vanishes unless
`I = σ₁ ∘ π` for a unique `π : Perm (Fin k)`, and equals `sign(σ) * sign(π)` then! -/
lemma altHodgeStar_stdKahler_on_perm_right {n k : ℕ} (hk : k ≤ 2 * n)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (σ : Equiv.Perm (Fin (2 * n))) :
    let e : Fin (k + (2 * n - k)) ≃ Fin (2 * n) := finCongr (by omega)
    altHodgeStar hk (stdKahlerAltForm n) β (fun s ↦ stdRealBasis n (σ (e (Fin.natAdd k s)))) =
      (Equiv.Perm.sign σ : ℤ) • β (fun r ↦ stdRealBasis n (σ (e (Fin.castAdd (2 * n - k) r)))) := by
  intro e
  rw [altHodgeStar_stdKahler_apply]
  let I₀ : Fin k → Fin (2 * n) := fun r ↦ σ (e (Fin.castAdd (2 * n - k) r))
  let K₀ : Fin (2 * n - k) → Fin (2 * n) := fun s ↦ σ (e (Fin.natAdd k s))
  have hgood : ∀ I : Fin k → Fin (2 * n),
      volForm (stdKahlerAltForm n)
        (Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm) ≠ 0 →
      ∃ π : Equiv.Perm (Fin k), I = I₀ ∘ π := by
    intro I hne
    let f : Fin (2 * n) → Fin (2 * n) := Fin.append I K₀ ∘ e.symm
    have hcomp : Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm =
        stdRealBasis n ∘ f := by
      funext m; dsimp [f]
      rcases fin_add_split (e.symm m) with ⟨r, hr⟩ | ⟨s, hs⟩
      · rw [hr]; simp [Fin.append_left]
      · rw [hs]; simp [Fin.append_right]
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hneab
      apply hne
      rw [hcomp]
      exact (volForm (stdKahlerAltForm n)).map_eq_zero_of_eq (stdRealBasis n ∘ f)
        (congrArg (stdRealBasis n) hab) hneab
    have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
    -- Every `r : Fin k` satisfies `(e.symm (σ.symm (I r))).val < k` by injectivity of `f`:
    have hlt : ∀ r : Fin k, (e.symm (σ.symm (I r))).val < k := by
      intro r
      by_contra hge
      let s : Fin (2 * n - k) := ⟨(e.symm (σ.symm (I r))).val - k, by omega⟩
      have heq_idx : e.symm (σ.symm (I r)) = Fin.natAdd k s := by
        ext; dsimp [s]; omega
      have hIs : I r = K₀ s := by
        dsimp [K₀]
        rw [← heq_idx, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hf_eq : f (e (Fin.castAdd (2 * n - k) r)) = f (e (Fin.natAdd k s)) := by
        simpa [f, Fin.append_left, Fin.append_right] using hIs
      have hcast_eq := e.injective (hfinj hf_eq)
      have hv := congrArg Fin.val hcast_eq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    let g : Fin k → Fin k := fun r ↦ ⟨(e.symm (σ.symm (I r))).val, hlt r⟩
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hEq
      have h1 : e.symm (σ.symm (I r₁)) = e.symm (σ.symm (I r₂)) :=
        Fin.ext (by simpa [g] using congrArg Fin.val hEq)
      have hIeq : I r₁ = I r₂ := σ.symm.injective (e.symm.injective h1)
      have hfeq : f (e (Fin.castAdd (2 * n - k) r₁)) = f (e (Fin.castAdd (2 * n - k) r₂)) := by
        simpa [f, Fin.append_left] using hIeq
      have hce := e.injective (hfinj hfeq)
      exact Fin.ext (by simpa using congrArg Fin.val hce)
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
    funext r
    change I r = σ (e (Fin.castAdd (2 * n - k) (g r)))
    have hcast : Fin.castAdd (2 * n - k) (g r) = e.symm (σ.symm (I r)) := Fin.ext rfl
    rw [hcast, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let S : Finset (Fin k → Fin (2 * n)) :=
    Finset.univ.image (fun π : Equiv.Perm (Fin k) ↦ I₀ ∘ π)
  have hsub :
      (∑ I : Fin k → Fin (2 * n),
        β (stdRealBasis n ∘ I) *
          volForm (stdKahlerAltForm n)
            (Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm)) =
      ∑ I ∈ S,
        β (stdRealBasis n ∘ I) *
          volForm (stdKahlerAltForm n)
            (Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro I _ hnot
    by_cases h0 : volForm (stdKahlerAltForm n)
        (Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm) = 0
    · rw [h0, mul_zero]
    · exfalso
      obtain ⟨π, rfl⟩ := hgood I h0
      exact hnot (Finset.mem_image.mpr ⟨π, Finset.mem_univ π, rfl⟩)
  change ((k.factorial : ℂ)⁻¹) *
      (∑ I : Fin k → Fin (2 * n),
        β (stdRealBasis n ∘ I) *
          volForm (stdKahlerAltForm n)
            (Fin.append (stdRealBasis n ∘ I) (stdRealBasis n ∘ K₀) ∘ e.symm)) = _
  rw [hsub]
  have hinj_emb : ∀ π₁ π₂ : Equiv.Perm (Fin k), I₀ ∘ π₁ = I₀ ∘ π₂ → π₁ = π₂ := by
    intro π₁ π₂ hEq
    ext r
    have h1 := congrFun hEq r
    have h2 := e.injective (σ.injective h1)
    exact by simpa using congrArg Fin.val h2
  rw [Finset.sum_image (fun π₁ _ π₂ _ h ↦ hinj_emb π₁ π₂ h)]
  have hterm : ∀ π : Equiv.Perm (Fin k),
      β (stdRealBasis n ∘ (I₀ ∘ π)) *
        volForm (stdKahlerAltForm n)
          (Fin.append (stdRealBasis n ∘ (I₀ ∘ π)) (stdRealBasis n ∘ K₀) ∘ e.symm) =
      (Equiv.Perm.sign σ : ℤ) • β (stdRealBasis n ∘ I₀) := by
    intro π
    have hβ : β (stdRealBasis n ∘ (I₀ ∘ π)) = (Equiv.Perm.sign π : ℤ) • β (stdRealBasis n ∘ I₀) :=
      β.toAlternatingMap.map_perm (stdRealBasis n ∘ I₀) π
    let τ : Equiv.Perm (Fin (2 * n)) := σ * Equiv.permCongr e (embedLeftPerm π (2 * n - k))
    have hvol_arg : Fin.append (stdRealBasis n ∘ (I₀ ∘ π)) (stdRealBasis n ∘ K₀) ∘ e.symm =
        stdRealBasis n ∘ τ := by
      funext m
      change Fin.append (stdRealBasis n ∘ (I₀ ∘ π)) (stdRealBasis n ∘ K₀) (e.symm m) =
        stdRealBasis n (σ (e (embedLeftPerm π (2 * n - k) (e.symm m))))
      rcases fin_add_split (e.symm m) with ⟨r, hr⟩ | ⟨s, hs⟩
      · rw [hr]; simp [Fin.append_left, embedLeftPerm_castAdd, I₀]
      · rw [hs]; simp [Fin.append_right, embedLeftPerm_natAdd, K₀]
    have hvol : volForm (stdKahlerAltForm n) (stdRealBasis n ∘ τ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      change (volForm (stdKahlerAltForm n)).toAlternatingMap (stdRealBasis n ∘ τ) = _
      rw [(volForm (stdKahlerAltForm n)).toAlternatingMap.map_perm (stdRealBasis n) τ]
      change Equiv.Perm.sign τ • volForm (stdKahlerAltForm n) (stdRealBasis n) = _
      rw [volForm_stdKahler_basis]
      dsimp [τ]
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, sign_embedLeftPerm]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hβ, hvol_arg, hvol]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    simp only [zsmul_eq_mul]
    calc
      ((Equiv.Perm.sign π : ℤ) : ℂ) * β (stdRealBasis n ∘ I₀) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ))
        = (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * β (stdRealBasis n ∘ I₀)) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * β (stdRealBasis n ∘ I₀) := by rw [hsq, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfact : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← mul_assoc, inv_mul_cancel₀ hfact, one_mul]
  rfl

/-- **Defining Wedge-Star Identity (`α ∧ ⋆ β = ⟨α, β⟩ • vol`)** for EVERY real Kähler-positive
`(1, 1)`-form `ω₀` and EVERY degree `k ≤ 2 * n`! -/
theorem altWedge_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : k + (2 * n - k) = 2 * n) (altWedge α (altHodgeStar hk ω₀ β)) =
      (altInner ω₀ k α β) • volForm ω₀ := by
  -- First prove in the standard Euclidean case `ω₀ = stdKahlerAltForm n`:
  have hstd : ∀ (α' β' : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
      altDomCast (by omega : k + (2 * n - k) = 2 * n)
          (altWedge α' (altHodgeStar hk (stdKahlerAltForm n) β')) =
        (altInner (stdKahlerAltForm n) k α' β') • volForm (stdKahlerAltForm n) := by
    intro α' β'
    apply topAlt_ext_stdRealBasis
    rw [ContinuousAlternatingMap.smul_apply, volForm_stdKahler_basis, smul_eq_mul, mul_one,
      altDomCast_apply]
    let l : ℕ := 2 * n - k
    let e : Fin (k + l) ≃ Fin (2 * n) := finCongr (by omega)
    have hden : ((k.factorial * l.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero l)
    apply mul_left_cancel₀ hden
    rw [altWedge_eq_perm_sum]
    -- Reindex `τ : Perm (Fin (k + l))` to `σ : Perm (Fin (2 * n))` via `e`:
    have hreidx :
        (∑ τ : Equiv.Perm (Fin (k + l)),
          (Equiv.Perm.sign τ : ℤ) •
            (α' (fun r : Fin k ↦ (stdRealBasis n ∘ e) (τ (Fin.castAdd l r))) *
              altHodgeStar hk (stdKahlerAltForm n) β'
                (fun s : Fin l ↦ (stdRealBasis n ∘ e) (τ (Fin.natAdd k s))))) =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          α' (fun r : Fin k ↦ stdRealBasis n (σ (e (Fin.castAdd l r)))) *
            β' (fun r : Fin k ↦ stdRealBasis n (σ (e (Fin.castAdd l r)))) := by
      refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun τ ↦ ?_
      rw [← Equiv.Perm.sign_permCongr e τ]
      have harg1 : (fun r : Fin k ↦ (stdRealBasis n ∘ e) (τ (Fin.castAdd l r))) =
          fun r : Fin k ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r))) := by
        funext r; simp [Equiv.permCongr_apply]
      have harg2 : (fun s : Fin l ↦ (stdRealBasis n ∘ e) (τ (Fin.natAdd k s))) =
          fun s : Fin l ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.natAdd k s))) := by
        funext s; simp [Equiv.permCongr_apply]
      rw [harg1, harg2, altHodgeStar_stdKahler_on_perm_right hk β' (Equiv.permCongr e τ)]
      simp only [zsmul_eq_mul, Equiv.Perm.sign_permCongr]
      have hsq' : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (α' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r)))) *
              (((Equiv.Perm.sign τ : ℤ) : ℂ) *
                β' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r))))))
          = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              (α' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r)))) *
                β' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r))))) := by
              ring
        _ = α' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r)))) *
              β' (fun r ↦ stdRealBasis n ((Equiv.permCongr e τ) (e (Fin.castAdd l r)))) := by
              rw [hsq', one_mul]
    rw [hreidx, altInner_stdKahler]
    have hfact_cancel :
        ((k.factorial * l.factorial : ℕ) : ℂ) *
          (((k.factorial : ℂ)⁻¹) *
            ∑ I : Fin k → Fin (2 * n), α' (stdRealBasis n ∘ I) * β' (stdRealBasis n ∘ I)) =
        (l.factorial : ℂ) *
          ∑ I : Fin k → Fin (2 * n), α' (stdRealBasis n ∘ I) * β' (stdRealBasis n ∘ I) := by
      have hk_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      push_cast
      field_simp [hk_ne]
    rw [hfact_cancel]
    -- Group `σ : Perm (Fin (2 * n))` by its restriction `I = fun r ↦ σ (e (Fin.castAdd l r))`:
    let proj : Equiv.Perm (Fin (2 * n)) → (Fin k → Fin (2 * n)) :=
      fun σ r ↦ σ (e (Fin.castAdd l r))
    have hfiber : ∀ I : Fin k → Fin (2 * n),
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ proj σ = I),
            α' (stdRealBasis n ∘ proj σ) * β' (stdRealBasis n ∘ proj σ)) =
        (l.factorial : ℂ) * (α' (stdRealBasis n ∘ I) * β' (stdRealBasis n ∘ I)) := by
      intro I
      by_cases hinj : Function.Injective I
      · -- Count the fiber `{σ | proj σ = I}`: it has cardinality `l!`!
        have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ proj σ = I),
            α' (stdRealBasis n ∘ proj σ) * β' (stdRealBasis n ∘ proj σ) =
            α' (stdRealBasis n ∘ I) * β' (stdRealBasis n ∘ I) := by
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          rw [hσ]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        -- Construct an explicit `σ₀` in the fiber, then biject the fiber with `Equiv.Perm (Fin l)`:
        have hcard_compl : (Finset.univ \ Finset.univ.image I).card = l := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        let eCompl : Fin l ≃ {x : Fin (2 * n) // x ∉ Finset.univ.image I} :=
          (Fintype.equivFinOfCardEq (by
            simpa [Finset.mem_sdiff, Finset.mem_univ, true_and] using
              (Fintype.card_coe (Finset.univ \ Finset.univ.image I)).trans hcard_compl)).symm
        let f₀ : Fin (2 * n) → Fin (2 * n) :=
          Fin.append I (fun s ↦ (eCompl s).val) ∘ e.symm
        have hf₀_inj : Function.Injective f₀ := by
          intro a b hab
          apply e.symm.injective
          rcases fin_add_split (e.symm a) with ⟨r₁, hr₁⟩ | ⟨s₁, hs₁⟩ <;>
            rcases fin_add_split (e.symm b) with ⟨r₂, hr₂⟩ | ⟨s₂, hs₂⟩
          · rw [hr₁, hr₂]
            simp only [f₀, Function.comp_apply, hr₁, hr₂, Fin.append_left] at hab
            rw [hinj hab]
          · exfalso
            simp only [f₀, Function.comp_apply, hr₁, hs₂, Fin.append_left, Fin.append_right] at hab
            exact (eCompl s₂).prop (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, hab⟩)
          · exfalso
            simp only [f₀, Function.comp_apply, hs₁, hr₂, Fin.append_left, Fin.append_right] at hab
            exact (eCompl s₁).prop (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, hab.symm⟩)
          · rw [hs₁, hs₂]
            simp only [f₀, Function.comp_apply, hs₁, hs₂, Fin.append_right] at hab
            rw [eCompl.injective (Subtype.ext hab)]
        let σ₀ : Equiv.Perm (Fin (2 * n)) :=
          Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
        have hσ₀_proj : proj σ₀ = I := by
          funext r; simp [proj, σ₀, f₀, Fin.append_left]
        let embedRight : Equiv.Perm (Fin l) → Equiv.Perm (Fin (k + l)) := fun ρ ↦
          { toFun := Fin.addCases (Fin.castAdd l) (fun s ↦ Fin.natAdd k (ρ s))
            invFun := Fin.addCases (Fin.castAdd l) (fun s ↦ Fin.natAdd k (ρ.symm s))
            left_inv := fun x ↦ by
              refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) x <;> simp
            right_inv := fun x ↦ by
              refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) x <;> simp }
        have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ proj σ = I)).card =
            l.factorial := by
          have hbij :
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ proj σ = I)).card =
                Fintype.card (Equiv.Perm (Fin l)) := by
            symm
            refine Finset.card_bij (fun ρ _ ↦ σ₀ * Equiv.permCongr e (embedRight ρ)) ?_ ?_ ?_
            · intro ρ _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              funext r
              change σ₀ (e (embedRight ρ (Fin.castAdd l r))) = I r
              simpa [embedRight] using congrFun hσ₀_proj r
            · intro ρ₁ _ ρ₂ _ hEq
              have h1 := mul_left_cancel hEq
              ext s
              have h2 := congrArg
                (fun τ : Equiv.Perm (Fin (2 * n)) ↦ e.symm (τ (e (Fin.natAdd k s)))) h1
              simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, embedRight,
                Equiv.coe_fn_mk, Fin.addCases_right] at h2
              have hv := congrArg Fin.val h2
              simp only [Fin.val_natAdd] at hv
              omega
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
              let τ : Equiv.Perm (Fin (k + l)) := Equiv.permCongr e.symm (σ₀⁻¹ * σ)
              have hτ_left : ∀ r : Fin k, τ (Fin.castAdd l r) = Fin.castAdd l r := by
                intro r
                change e.symm (σ₀.symm (σ (e (Fin.castAdd l r)))) = Fin.castAdd l r
                have hproj_r : σ (e (Fin.castAdd l r)) = σ₀ (e (Fin.castAdd l r)) := by
                  change proj σ r = proj σ₀ r
                  rw [hσ, hσ₀_proj]
                rw [hproj_r, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              have hτ_right_ge : ∀ s : Fin l, k ≤ (τ (Fin.natAdd k s)).val := by
                intro s
                by_contra hlt
                let r : Fin k := ⟨(τ (Fin.natAdd k s)).val, by omega⟩
                have heq : τ (Fin.natAdd k s) = Fin.castAdd l r := by ext; rfl
                have hinj := τ.injective (heq.trans (hτ_left r).symm)
                have hv := congrArg Fin.val hinj
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
                omega
              have hτinv_right_ge : ∀ s : Fin l, k ≤ (τ.symm (Fin.natAdd k s)).val := by
                intro s
                by_contra hlt
                let r : Fin k := ⟨(τ.symm (Fin.natAdd k s)).val, by omega⟩
                have heq : τ.symm (Fin.natAdd k s) = Fin.castAdd l r := by ext; rfl
                have h1 := congrArg τ heq
                rw [Equiv.apply_symm_apply, hτ_left r] at h1
                have hv := congrArg Fin.val h1
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
                omega
              let ρ : Equiv.Perm (Fin l) :=
                { toFun := fun s ↦ ⟨(τ (Fin.natAdd k s)).val - k,
                    by have := (τ (Fin.natAdd k s)).isLt; have := hτ_right_ge s; omega⟩
                  invFun := fun s ↦ ⟨(τ.symm (Fin.natAdd k s)).val - k,
                    by have := (τ.symm (Fin.natAdd k s)).isLt; have := hτinv_right_ge s; omega⟩
                  left_inv := fun s ↦ by
                    ext
                    change (τ.symm (Fin.natAdd k ⟨(τ (Fin.natAdd k s)).val - k,
                        by have := (τ (Fin.natAdd k s)).isLt; have := hτ_right_ge s; omega⟩)).val -
                      k = s.val
                    have heq : Fin.natAdd k ⟨(τ (Fin.natAdd k s)).val - k,
                        by have := (τ (Fin.natAdd k s)).isLt; have := hτ_right_ge s; omega⟩ =
                        τ (Fin.natAdd k s) :=
                      Fin.ext (Nat.add_sub_of_le (hτ_right_ge s))
                    rw [heq, Equiv.symm_apply_apply]; simp
                  right_inv := fun s ↦ by
                    ext
                    change (τ (Fin.natAdd k ⟨(τ.symm (Fin.natAdd k s)).val - k,
                        by have := (τ.symm (Fin.natAdd k s)).isLt
                           have := hτinv_right_ge s; omega⟩)).val - k = s.val
                    have heq : Fin.natAdd k ⟨(τ.symm (Fin.natAdd k s)).val - k,
                        by have := (τ.symm (Fin.natAdd k s)).isLt
                           have := hτinv_right_ge s; omega⟩ =
                        τ.symm (Fin.natAdd k s) :=
                      Fin.ext (Nat.add_sub_of_le (hτinv_right_ge s))
                    rw [heq, Equiv.apply_symm_apply]; simp }
              refine ⟨ρ, Finset.mem_univ ρ, ?_⟩
              ext m
              have hm : embedRight ρ (e.symm m) = τ (e.symm m) := by
                rcases fin_add_split (e.symm m) with ⟨r, hr⟩ | ⟨s, hs⟩
                · rw [hr]; simp [embedRight, hτ_left r]
                · rw [hs]
                  simp only [embedRight, Equiv.coe_fn_mk, Fin.addCases_right]
                  ext; simp [ρ, Nat.add_sub_of_le (hτ_right_ge s)]
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hm]
              simp [τ]
          rw [hbij, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast hcard_eq
      · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin k, I i = I j ∧ i ≠ j := by
          by_contra hall; push Not at hall
          exact hinj hall
        have hα0 : α' (stdRealBasis n ∘ I) = 0 :=
          α'.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne
        have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) ↦ proj σ = I) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          have hi := congrFun hσ i
          have hj := congrFun hσ j
          have heq := e.injective (σ.injective (hi.trans (hij.trans hj.symm)))
          exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
        rw [hempty, Finset.sum_empty, hα0, zero_mul, mul_zero]
    rw [Finset.mul_sum]
    simp_rw [← hfiber]
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  -- Transport from `stdKahlerAltForm n` to arbitrary `ω₀` via unitary diagonalization `T`!
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := det_toCLM_restrictScalars_ne_zero T
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  have hpull := hstd (α.compContinuousLinearMap TR) (β.compContinuousLinearMap TR)
  rw [← hT, altHodgeStar_compCLM hk ω₀ hG₀ TR hI hTR_det β,
    altInner_compCLM ω₀ hG₀ TR hI hTR_det α β,
    ← altWedge_compContinuousLinearMap, ← altDomCast_compCLM, volForm_compCLM] at hpull
  -- Cancel pullback along invertible `TR`!
  let TRinv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  ext v
  have hcancel := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ f (TRinv ∘ v)) hpull
  have hcomp_id : TR ∘ (TRinv ∘ v) = v := by
    funext i; exact T.apply_symm_apply (v i)
  have hcomp_id2 : (T : (Fin n → ℂ) → (Fin n → ℂ)) ∘ (TRinv ∘ v) = v := hcomp_id
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_id, hcomp_id2] using hcancel

/-- **Reality of Pointwise Hodge Star**: `⋆(conj β) = conj(⋆ β)`. -/
theorem altHodgeStar_conj {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altHodgeStar hk ω₀ (conjAltForm β) = conjAltForm (altHodgeStar hk ω₀ β) := by
  ext v
  rw [altHodgeStar_apply, conjAltForm_apply, altHodgeStar_apply, star_mul', star_sum]
  have hfact : star ((k.factorial : ℂ)⁻¹) = (k.factorial : ℂ)⁻¹ := by simp
  rw [hfact]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hvol_conj := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦
      f (Fin.append (stdRealBasis n ∘ J) v ∘
        (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)) (volForm_conj ω₀ hreal)
  rw [conjAltForm_apply] at hvol_conj
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, conjAltForm_apply,
    show (starRingEnd ℂ) (volForm ω₀ _) = volForm ω₀ _ from hvol_conj]

/-- **Pointwise Hodge Star Involution Law**: `⋆(⋆ β) = (-1)^k • β` in real dimension `2 * n`! -/
theorem altHodgeStar_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altDomCast (by omega : 2 * n - (2 * n - k) = k)
        (altHodgeStar (Nat.sub_le (2 * n) k) ω₀ (altHodgeStar hk ω₀ β)) =
      ((-1 : ℂ) ^ k) • β := by
  have hstd : ∀ β' : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      altDomCast (by omega : 2 * n - (2 * n - k) = k)
          (altHodgeStar (Nat.sub_le (2 * n) k) (stdKahlerAltForm n)
            (altHodgeStar hk (stdKahlerAltForm n) β')) =
        ((-1 : ℂ) ^ k) • β' := by
    intro β'
    apply alt_ext_on_stdRealBasis
    intro I
    let l : ℕ := 2 * n - k
    by_cases hinj : Function.Injective I
    · -- Complete injective `I : Fin k → Fin (2 * n)` to a permutation `σ : Perm (Fin (2 * n))`:
      have hcard_compl : (Finset.univ \ Finset.univ.image I).card = l := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let eCompl : Fin l ≃ {x : Fin (2 * n) // x ∉ Finset.univ.image I} :=
        (Fintype.equivFinOfCardEq (by
          simpa [Finset.mem_sdiff, Finset.mem_univ, true_and] using
            (Fintype.card_coe (Finset.univ \ Finset.univ.image I)).trans hcard_compl)).symm
      let e₁ : Fin (k + l) ≃ Fin (2 * n) := finCongr (by omega)
      let e₂ : Fin (l + (2 * n - l)) ≃ Fin (2 * n) := finCongr (by omega)
      let f₀ : Fin (2 * n) → Fin (2 * n) := Fin.append I (fun s ↦ (eCompl s).val) ∘ e₁.symm
      have hf₀_inj : Function.Injective f₀ := by
        intro a b hab
        apply e₁.symm.injective
        rcases fin_add_split (e₁.symm a) with ⟨r₁, hr₁⟩ | ⟨s₁, hs₁⟩ <;>
          rcases fin_add_split (e₁.symm b) with ⟨r₂, hr₂⟩ | ⟨s₂, hs₂⟩
        · rw [hr₁, hr₂]
          simp only [f₀, Function.comp_apply, hr₁, hr₂, Fin.append_left] at hab
          rw [hinj hab]
        · exfalso
          simp only [f₀, Function.comp_apply, hr₁, hs₂, Fin.append_left, Fin.append_right] at hab
          exact (eCompl s₂).prop (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, hab⟩)
        · exfalso
          simp only [f₀, Function.comp_apply, hs₁, hr₂, Fin.append_left, Fin.append_right] at hab
          exact (eCompl s₁).prop (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, hab.symm⟩)
        · rw [hs₁, hs₂]
          simp only [f₀, Function.comp_apply, hs₁, hs₂, Fin.append_right] at hab
          rw [eCompl.injective (Subtype.ext hab)]
      let σ : Equiv.Perm (Fin (2 * n)) :=
        Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
      -- Define `τ := σ * blockSwap` sending `e₂ (castAdd _ s) ↦ K s` and `e₂ (natAdd l r) ↦ I r`:
      let swapKL : Fin (l + (2 * n - l)) ≃ Fin (k + l) :=
        { toFun := Fin.addCases (Fin.natAdd k) (fun r ↦ Fin.castAdd l (finCongr (by omega) r))
          invFun := Fin.addCases (fun r ↦ Fin.natAdd l (finCongr (by omega) r)) (Fin.castAdd _)
          left_inv := fun x ↦ by
            refine Fin.addCases (fun s ↦ ?_) (fun r ↦ ?_) x <;> simp
          right_inv := fun x ↦ by
            refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) x <;> simp }
      let permSwap : Equiv.Perm (Fin (2 * n)) := (e₂.symm.trans swapKL).trans e₁
      let τ : Equiv.Perm (Fin (2 * n)) := σ * permSwap
      have hτ_right : (fun r : Fin (2 * n - l) ↦ stdRealBasis n (τ (e₂ (Fin.natAdd l r)))) =
          (stdRealBasis n ∘ I) ∘ finCongr (by omega : 2 * n - l = k) := by
        funext r
        change stdRealBasis n (σ (e₁ (swapKL (Fin.natAdd l r)))) = _
        simp [swapKL, σ, f₀, Fin.append_left]
      have hτ_left : (fun s : Fin l ↦ stdRealBasis n (τ (e₂ (Fin.castAdd (2 * n - l) s)))) =
          fun s : Fin l ↦ stdRealBasis n (σ (e₁ (Fin.natAdd k s))) := by
        funext s
        change stdRealBasis n (σ (e₁ (swapKL (Fin.castAdd (2 * n - l) s)))) = _
        simp [swapKL]
      have hσ_left : (fun r : Fin k ↦ stdRealBasis n (σ (e₁ (Fin.castAdd l r)))) =
          stdRealBasis n ∘ I := by
        funext r; simp [σ, f₀, Fin.append_left]
      -- Compute `Equiv.Perm.sign permSwap = (-1)^(k * l) = (-1)^k` via `sign_blockSwapPerm`!
      have hsign_swap : ((Equiv.Perm.sign permSwap : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
        have hperm_eq : permSwap = (Equiv.permCongr e₁ (blockSwapPerm k l))⁻¹ := by
          apply Equiv.ext; intro m
          apply (Equiv.permCongr e₁ (blockSwapPerm k l)).injective
          change e₁ (blockSwapPerm k l (swapKL (e₂.symm m))) =
            (Equiv.permCongr e₁ (blockSwapPerm k l))
              ((Equiv.permCongr e₁ (blockSwapPerm k l)).symm m)
          rw [Equiv.apply_symm_apply]
          rcases fin_add_split (e₂.symm m) with ⟨s, hs⟩ | ⟨r, hr⟩
          · rw [hs]
            simp only [swapKL, Equiv.coe_fn_mk, Fin.addCases_left, blockSwapPerm_natAdd]
            have hval := congrArg Fin.val hs
            ext; dsimp [e₁, e₂] at hval ⊢; simp [hval]
          · rw [hr]
            simp only [swapKL, Equiv.coe_fn_mk, Fin.addCases_right, blockSwapPerm_castAdd]
            have hval := congrArg Fin.val hr
            ext; dsimp [e₁, e₂] at hval ⊢; simp [hval]
        rw [hperm_eq, Equiv.Perm.sign_inv, Equiv.Perm.sign_permCongr, sign_blockSwapPerm]
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
        have heven : Even (k * l + k) := by
          have hl : k + l = 2 * n := by omega
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨t * l + t, ?_⟩; subst ht; ring
          · refine ⟨k * (n - t), ?_⟩
            have hl' : l = 2 * (n - t) - 1 := by omega
            have hnt : 1 ≤ 2 * (n - t) := by omega
            have hmul : k * l + k = k * (l + 1) := by ring
            rw [hmul, hl', Nat.sub_add_cancel hnt]; ring
        have hpow_add : (-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add]
          exact heven.neg_one_pow
        have hsqk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℂ) ^ (k * l) = (-1 : ℂ) ^ (k * l) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
            rw [hsqk, mul_one]
          _ = ((-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
          _ = (-1 : ℂ) ^ k := by rw [hpow_add, one_mul]
      rw [altDomCast_apply, ← hτ_right,
        altHodgeStar_stdKahler_on_perm_right (Nat.sub_le (2 * n) k) _ τ,
        hτ_left, altHodgeStar_stdKahler_on_perm_right hk β' σ, hσ_left]
      simp only [zsmul_eq_mul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hsign_τ : Equiv.Perm.sign τ = Equiv.Perm.sign σ * Equiv.Perm.sign permSwap :=
        Equiv.Perm.sign_mul σ permSwap
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign_τ, Units.val_mul, Int.cast_mul, hsign_swap]
      calc
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ k *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * β' (stdRealBasis n ∘ I))
          = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
              ((-1 : ℂ) ^ k * β' (stdRealBasis n ∘ I)) := by ring
        _ = (-1 : ℂ) ^ k * β' (stdRealBasis n ∘ I) := by rw [hsq, one_mul]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin k, I i = I j ∧ i ≠ j := by
        by_contra hall; push Not at hall
        exact hinj hall
      rw [(altDomCast _ _).map_eq_zero_of_eq (stdRealBasis n ∘ I)
          (congrArg (stdRealBasis n) hij) hne,
        ContinuousAlternatingMap.smul_apply,
        β'.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne, smul_zero]
  -- Transport from `stdKahlerAltForm n` to arbitrary `ω₀` via unitary diagonalization `T`!
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := det_toCLM_restrictScalars_ne_zero T
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  have hpull := hstd (β.compContinuousLinearMap TR)
  rw [← hT, altHodgeStar_compCLM hk ω₀ hG₀ TR hI hTR_det β,
    altHodgeStar_compCLM (Nat.sub_le (2 * n) k) ω₀ hG₀ TR hI hTR_det (altHodgeStar hk ω₀ β),
    ← altDomCast_compCLM] at hpull
  let TRinv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  ext v
  have hcancel := congrArg (fun f : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ f (TRinv ∘ v)) hpull
  have hcomp_id : TR ∘ (TRinv ∘ v) = v := by
    funext i; exact T.apply_symm_apply (v i)
  have hcomp_id2 : (T : (Fin n → ℂ) → (Fin n → ℂ)) ∘ (TRinv ∘ v) = v := hcomp_id
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_id, hcomp_id2] using hcancel

/-- **Pointwise Symmetry of `altInner`**: `⟨α, β⟩_g = ⟨β, α⟩_g`. -/
lemma altInner_symm {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altInner ω₀ k α β = altInner ω₀ k β α := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := det_toCLM_restrictScalars_ne_zero T
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  rw [← altInner_compCLM ω₀ hG₀ TR hI hTR_det α β,
    ← altInner_compCLM ω₀ hG₀ TR hI hTR_det β α, hT, altInner_stdKahler, altInner_stdKahler]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ mul_comm _ _

/-- **Pointwise Isometry of the Hodge Star**: `⟨⋆ α, ⋆ β⟩_g = ⟨α, β⟩_g`. -/
theorem altInner_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altInner ω₀ (2 * n - k) (altHodgeStar hk ω₀ α) (altHodgeStar hk ω₀ β) =
      altInner ω₀ k α β := by
  let l : ℕ := 2 * n - k
  have h1 := altWedge_hodgeStar (Nat.sub_le (2 * n) k) ω₀ hreal hJ hpos
    (altHodgeStar hk ω₀ α) (altHodgeStar hk ω₀ β)
  have h2 := altHodgeStar_hodgeStar hk ω₀ hreal hJ hpos β
  have hcast_eq : altHodgeStar (Nat.sub_le (2 * n) k) ω₀ (altHodgeStar hk ω₀ β) =
      altDomCast (by omega : k = 2 * n - l) (((-1 : ℂ) ^ k) • β) := by
    rw [← h2]
    ext v; rfl
  have hLHS :
      altDomCast (by omega : l + (2 * n - l) = 2 * n)
          (altWedge (altHodgeStar hk ω₀ α)
            (altHodgeStar (Nat.sub_le (2 * n) k) ω₀ (altHodgeStar hk ω₀ β))) =
        (altInner ω₀ k α β) • volForm ω₀ := by
    have hcomm := altWedge_comm β (altHodgeStar hk ω₀ α)
    have hsw : altDomCast (by omega : l + (2 * n - l) = 2 * n)
          (altWedge (altHodgeStar hk ω₀ α)
            (altHodgeStar (Nat.sub_le (2 * n) k) ω₀ (altHodgeStar hk ω₀ β))) =
        ((-1 : ℂ) ^ k) •
          altDomCast (by omega : k + l = 2 * n)
            (altDomCast (Nat.add_comm l k) (altWedge (altHodgeStar hk ω₀ α) β)) := by
      rw [hcast_eq, altDomCast_smul_complex, altWedge_smul_right, altDomCast_smul_complex]
      congr 1
      ext v
      have hden_lk : ((l.factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero l) (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hden_lk
      have hfac : ((l.factorial * (2 * n - l).factorial : ℕ) : ℂ) =
          ((l.factorial * k.factorial : ℕ) : ℂ) := by
        have hk' : 2 * n - l = k := by omega
        rw [hk']
      simp only [altDomCast_apply]
      rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr (finCongr (by omega : l + (2 * n - l) = l + k))) _ _
        fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    rw [hsw, hcomm, altDomCast_smul_complex, smul_smul,
      altWedge_hodgeStar hk ω₀ hreal hJ hpos β α,
      altInner_symm ω₀ hreal hJ hpos β α, smul_smul]
    congr 1
    have heven : Even (k + k * l) := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨t + t * l, ?_⟩; subst ht; ring
      · have hl : l = 2 * n - (2 * t + 1) := by omega
        refine ⟨k * (n - t), ?_⟩
        have hnt : 1 ≤ 2 * (n - t) := by omega
        have h1' : k + k * l = k * (l + 1) := by ring
        rw [h1', show l + 1 = 2 * (n - t) by omega]; ring
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k * l) = 1 := by
      rw [← pow_add]; exact heven.neg_one_pow
    rw [hpow, one_mul]
  have heq_vol :
      (altInner ω₀ l (altHodgeStar hk ω₀ α) (altHodgeStar hk ω₀ β)) • volForm ω₀ =
        (altInner ω₀ k α β) • volForm ω₀ := h1.symm.trans hLHS
  have heval := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ f (stdRealBasis n)) heq_vol
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at heval
  have hvol_ne : volForm ω₀ (stdRealBasis n) ≠ 0 := by
    intro h0
    have hpos_v := (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2
    change 0 < (volForm ω₀ (stdRealBasis n)).re at hpos_v
    rw [h0, Complex.zero_re] at hpos_v
    exact lt_irrefl 0 hpos_v
  exact mul_right_cancel₀ hvol_ne heval

/-- **Pointwise Strict Hermitian Positive-Definiteness of `altInner`**:
for every `α ≠ 0`, `⟨α, conj α⟩_g` is strictly positive real (`im = 0`, `0 < re`)! -/
theorem altInner_self_nonneg_and_pos {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (altInner ω₀ k α (conjAltForm α)).im = 0 ∧
      0 ≤ (altInner ω₀ k α (conjAltForm α)).re ∧
      (α ≠ 0 → 0 < (altInner ω₀ k α (conjAltForm α)).re) := by
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := det_toCLM_restrictScalars_ne_zero T
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  let α' := α.compContinuousLinearMap TR
  have hEq : altInner ω₀ k α (conjAltForm α) =
      (((k.factorial : ℝ)⁻¹ * ∑ I : Fin k → Fin (2 * n), Complex.normSq (α' (stdRealBasis n ∘ I)) :
        ℝ) : ℂ) := by
    rw [← altInner_compCLM ω₀ hG₀ TR hI hTR_det α (conjAltForm α), hT, conjAltForm_compCLM,
      altInner_stdKahler]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [conjAltForm_apply, Complex.star_def, Complex.mul_conj]
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun I _ ↦ Complex.normSq_nonneg _)
  · intro hα
    have hα' : α' ≠ 0 := by
      intro h0
      apply hα
      let TRinv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
        (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
      ext v
      have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ f (TRinv ∘ v)) h0
      have hcomp : TR ∘ (TRinv ∘ v) = v := by funext i; exact T.apply_symm_apply (v i)
      have hcomp2 : (T : (Fin n → ℂ) → (Fin n → ℂ)) ∘ (TRinv ∘ v) = v := hcomp
      simpa [α', ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp, hcomp2] using h1
    have hex : ∃ I : Fin k → Fin (2 * n), α' (stdRealBasis n ∘ I) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα' (alt_ext_on_stdRealBasis fun I ↦ by simpa using hall I)
    obtain ⟨I₀, hI₀⟩ := hex
    have hsum_pos : 0 < ∑ I : Fin k → Fin (2 * n), Complex.normSq (α' (stdRealBasis n ∘ I)) :=
      lt_of_lt_of_le (Complex.normSq_pos.mpr hI₀)
        (Finset.single_le_sum (f := fun I ↦ Complex.normSq (α' (stdRealBasis n ∘ I)))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ I₀))
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact mul_pos (inv_pos.mpr hfact_pos) hsum_pos

/-- **Pointwise Bidegree Weight of `altHodgeStar`**:
if `β` has `(p, k - p)`-bidegree (`p ≤ k`, `k ≤ 2 * n`, `p ≤ n`, `k - p ≤ n`), then `⋆ β` has
`(n - (k - p), n - p)`-bidegree! -/
theorem altHodgeStar_bidegree_z_smul {n k p : ℕ} (hk : k ≤ 2 * n) (hp : p ≤ k)
    (hpn : p ≤ n) (hqn : k - p ≤ n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (hβ : ∀ (z : ℂ) (v : Fin k → Fin n → ℂ),
      β (fun j ↦ z • v j) = z ^ p * (star z) ^ (k - p) * β v)
    (z : ℂ) (v : Fin (2 * n - k) → Fin n → ℂ) :
    altHodgeStar hk ω₀ β (fun j ↦ z • v j) =
      z ^ (n - (k - p)) * (star z) ^ (n - p) * altHodgeStar hk ω₀ β v := by
  by_cases hz : z = 0
  · subst hz
    by_cases hkl : 2 * n - k = 0
    · have hkn : k = 2 * n := by omega
      have hp_eq : p = n := by omega
      have hq_eq : k - p = n := by omega
      have harg : (fun j : Fin (2 * n - k) ↦ (0 : ℂ) • v j) = v := by
        funext j; exact (by have := j.isLt; omega : False).elim
      rw [harg, hq_eq, hp_eq, Nat.sub_self, pow_zero, pow_zero, mul_one, one_mul]
    · have hne_pos : 0 < 2 * n - k := Nat.pos_of_ne_zero hkl
      let j₀ : Fin (2 * n - k) := ⟨0, hne_pos⟩
      have harg0 : (fun j : Fin (2 * n - k) ↦ (0 : ℂ) • v j) =
          Function.update (fun j ↦ (0 : ℂ) • v j) j₀ ((0 : ℝ) • v j₀) := by
        funext j; by_cases hj : j = j₀ <;> simp [hj]
      have hlhs : altHodgeStar hk ω₀ β (fun j ↦ (0 : ℂ) • v j) = 0 := by
        rw [harg0, (altHodgeStar hk ω₀ β).map_update_smul, zero_smul]
      have hpos_exp : 0 < n - (k - p) ∨ 0 < n - p := by omega
      rcases hpos_exp with h1 | h2
      · rw [hlhs, zero_pow h1.ne', zero_mul, zero_mul]
      · rw [hlhs, star_zero, zero_pow h2.ne', mul_zero, zero_mul]
  · -- For `z ≠ 0`, pull back along the invertible `ℂ`-linear dilation `L_z(u) = z • u`!
    let Lz : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      ((z • LinearMap.id (R := ℂ) (M := Fin n → ℂ)).restrictScalars ℝ).toContinuousLinearMap
    have hLz_I : ∀ u, Lz (Complex.I • u) = Complex.I • Lz u := fun u ↦ by
      change z • (Complex.I • u) = Complex.I • (z • u)
      rw [smul_smul, smul_smul, mul_comm]
    have hLz_det : LinearMap.det Lz.toLinearMap ≠ 0 := by
      change LinearMap.det ((z • LinearMap.id (R := ℂ) (M := Fin n → ℂ)).restrictScalars ℝ) ≠ 0
      rw [det_restrictScalars_complex (z • LinearMap.id (R := ℂ) (M := Fin n → ℂ))]
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
      exact (Complex.normSq_pos.mpr (pow_ne_zero n hz)).ne'
    have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
    have hω_Lz : ω₀.compContinuousLinearMap Lz = ((Complex.normSq z : ℝ) : ℂ) • ω₀ := by
      ext u
      have hu : u = ![u 0, u 1] := by funext j; fin_cases j <;> rfl
      rw [hu, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hcomp : Lz ∘ ![u 0, u 1] = ![z • u 0, z • u 1] := by funext j; fin_cases j <;> rfl
      rw [hcomp]
      -- Use `hJ`: `ω₀ ![z • a, z • b] = (z.re² + z.im²) * ω₀ ![a, b]`!
      have hsplit : ∀ w : Fin n → ℂ, z • w = z.re • w + z.im • (Complex.I • w) := by
        intro w; funext j
        change z * w j = (z.re : ℂ) * w j + (z.im : ℂ) * (Complex.I * w j)
        conv_lhs => rw [(Complex.re_add_im z).symm]
        ring
      have hskew : ∀ a b, ω₀ ![a, b] = -ω₀ ![b, a] := fun a b ↦ by
        have hsw := ω₀.map_swap ![b, a] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
        have h1 : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by funext j; fin_cases j <;> rfl
        rw [h1] at hsw; exact hsw
      have hcross : ω₀ ![u 0, Complex.I • u 1] + ω₀ ![Complex.I • u 0, u 1] = 0 := by
        have h1 : ω₀ ![Complex.I • u 0, u 1] = -ω₀ ![u 0, Complex.I • u 1] := by
          calc
            ω₀ ![Complex.I • u 0, u 1] =
                ω₀ ![Complex.I • (Complex.I • u 0), Complex.I • u 1] := (hJ _ _).symm
            _ = ω₀ ![(-1 : ℝ) • u 0, Complex.I • u 1] := by
                congr 1; funext j; fin_cases j
                · funext m; change Complex.I * (Complex.I * u 0 m) = (-1 : ℝ) • u 0 m
                  rw [← mul_assoc, Complex.I_mul_I]; simp
                · rfl
            _ = -ω₀ ![u 0, Complex.I • u 1] := by
                have hupd : ![(-1 : ℝ) • u 0, Complex.I • u 1] =
                    Function.update ![u 0, Complex.I • u 1] 0 ((-1 : ℝ) • u 0) := by
                  funext j; fin_cases j <;> rfl
                have hupd1 : Function.update ![u 0, Complex.I • u 1] 0 (u 0) =
                    ![u 0, Complex.I • u 1] := by funext j; fin_cases j <;> rfl
                rw [hupd, ω₀.map_update_smul, hupd1]; simp
        rw [h1, add_neg_cancel]
      have hbilin0 : ∀ (a₁ a₂ b : Fin n → ℂ), ω₀ ![a₁ + a₂, b] = ω₀ ![a₁, b] + ω₀ ![a₂, b] := by
        intro a₁ a₂ b
        have hu' : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by
          funext j; fin_cases j <;> rfl
        have h1' : Function.update ![a₁, b] 0 a₁ = ![a₁, b] := by funext j; fin_cases j <;> rfl
        have h2' : Function.update ![a₁, b] 0 a₂ = ![a₂, b] := by funext j; fin_cases j <;> rfl
        rw [hu', ω₀.map_update_add, h1', h2']
      have hbilin1 : ∀ (a b₁ b₂ : Fin n → ℂ), ω₀ ![a, b₁ + b₂] = ω₀ ![a, b₁] + ω₀ ![a, b₂] := by
        intro a b₁ b₂
        have hu' : ![a, b₁ + b₂] = Function.update ![a, b₁] 1 (b₁ + b₂) := by
          funext j; fin_cases j <;> rfl
        have h1' : Function.update ![a, b₁] 1 b₁ = ![a, b₁] := by funext j; fin_cases j <;> rfl
        have h2' : Function.update ![a, b₁] 1 b₂ = ![a, b₂] := by funext j; fin_cases j <;> rfl
        rw [hu', ω₀.map_update_add, h1', h2']
      have hsmul0 : ∀ (r : ℝ) (a b : Fin n → ℂ), ω₀ ![r • a, b] = (r : ℂ) * ω₀ ![a, b] := by
        intro r a b
        have hu' : ![r • a, b] = Function.update ![a, b] 0 (r • a) := by
          funext j; fin_cases j <;> rfl
        have h1' : Function.update ![a, b] 0 a = ![a, b] := by funext j; fin_cases j <;> rfl
        rw [hu', ω₀.map_update_smul, h1']; simp [Complex.real_smul]
      have hsmul1 : ∀ (r : ℝ) (a b : Fin n → ℂ), ω₀ ![a, r • b] = (r : ℂ) * ω₀ ![a, b] := by
        intro r a b
        have hu' : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by
          funext j; fin_cases j <;> rfl
        have h1' : Function.update ![a, b] 1 b = ![a, b] := by funext j; fin_cases j <;> rfl
        rw [hu', ω₀.map_update_smul, h1']; simp [Complex.real_smul]
      rw [hsplit (u 0), hsplit (u 1), hbilin0, hbilin1, hbilin1, hsmul0, hsmul0, hsmul1, hsmul1,
        hsmul1, hsmul1, hsmul0, hsmul0, hJ]
      simp only [Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination (z.re : ℂ) * (z.im : ℂ) * hcross
    have hβ_Lz : β.compContinuousLinearMap Lz = (z ^ p * (star z) ^ (k - p)) • β := by
      ext u; exact hβ z u
    have hG_scale : gramMatrix (((Complex.normSq z : ℝ) : ℂ) • ω₀) =
        (Complex.normSq z) • gramMatrix ω₀ := by
      ext i j
      dsimp [gramMatrix]
      simp [Complex.mul_re]
    have hG_inv_scale : (gramMatrix (((Complex.normSq z : ℝ) : ℂ) • ω₀))⁻¹ =
        ((Complex.normSq z)⁻¹) • (gramMatrix ω₀)⁻¹ := by
      rw [hG_scale]
      have hns : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
      have hmul : (Complex.normSq z • gramMatrix ω₀) *
          ((Complex.normSq z)⁻¹ • (gramMatrix ω₀)⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hns, one_smul,
          Matrix.mul_nonsing_inv (gramMatrix ω₀) (Ne.isUnit hG₀)]
      exact Matrix.inv_eq_right_inv hmul
    have hvol_scale : volForm (((Complex.normSq z : ℝ) : ℂ) • ω₀) =
        (((Complex.normSq z : ℝ) : ℂ) ^ n) • volForm ω₀ := by
      have hpow : ∀ m : ℕ, altTwoFormPower (((Complex.normSq z : ℝ) : ℂ) • ω₀) m =
          (((Complex.normSq z : ℝ) : ℂ) ^ m) • altTwoFormPower ω₀ m := by
        intro m; induction m with
        | zero => ext u; simp [altTwoFormPower]
        | succ m ih =>
          dsimp only [altTwoFormPower]
          rw [ih, altWedge_smul_left, altWedge_smul_right, smul_smul, altDomCast_smul_complex,
            pow_succ]
      dsimp only [volForm]
      rw [hpow n, smul_comm]
    -- Apply `altHodgeStar_compCLM` to `Lz` and simplify the scalar factor!
    have hpull := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ ↦ f v)
      (altHodgeStar_compCLM hk ω₀ hG₀ Lz hLz_I hLz_det β)
    change altHodgeStar hk (ω₀.compContinuousLinearMap Lz) (β.compContinuousLinearMap Lz) v =
      altHodgeStar hk ω₀ β (fun j ↦ z • v j) at hpull
    rw [← hpull, hω_Lz, hβ_Lz, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      altHodgeStar_apply, altHodgeStar_apply, hG_inv_scale, hvol_scale]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ContinuousAlternatingMap.smul_apply,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hfact_out :
        ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
          (((Complex.normSq z : ℂ)⁻¹) ^ k *
            ((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
          β (stdRealBasis n ∘ I) *
          ((Complex.normSq z : ℂ) ^ n *
            volForm ω₀ (Fin.append (stdRealBasis n ∘ J) v ∘
              (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)) =
        (((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n) *
          ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
            (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
              β (stdRealBasis n ∘ I) *
              volForm ω₀ (Fin.append (stdRealBasis n ∘ J) v ∘
                (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ by ring
    rw [hfact_out]
    have hns_eq : (Complex.normSq z : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj]
    have hns_ne : (Complex.normSq z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hz).ne'
    have hz_ne : z ≠ 0 := hz
    have hst_ne : star z ≠ 0 := star_ne_zero.mpr hz
    have hcoeff :
        z ^ p * (star z) ^ (k - p) * (((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n) =
          z ^ (n - (k - p)) * (star z) ^ (n - p) := by
      have hmul_eq :
          z ^ p * (star z) ^ (k - p) * (Complex.normSq z : ℂ) ^ n =
            z ^ (n - (k - p)) * (star z) ^ (n - p) * (Complex.normSq z : ℂ) ^ k := by
        rw [hns_eq, mul_pow, mul_pow]
        have he1 : p + n = n - (k - p) + k := by omega
        have he2 : k - p + n = n - p + k := by omega
        calc
          z ^ p * (star z) ^ (k - p) * (z ^ n * (star z) ^ n)
            = z ^ (p + n) * (star z) ^ (k - p + n) := by rw [pow_add, pow_add]; ring
          _ = z ^ (n - (k - p) + k) * (star z) ^ (n - p + k) := by rw [he1, he2]
          _ = z ^ (n - (k - p)) * (star z) ^ (n - p) * (z ^ k * (star z) ^ k) := by
              rw [pow_add, pow_add]; ring
      have hpow_ne : (Complex.normSq z : ℂ) ^ k ≠ 0 := pow_ne_zero k hns_ne
      apply mul_right_cancel₀ hpow_ne
      calc
        z ^ p * (star z) ^ (k - p) *
            (((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n) *
            (Complex.normSq z : ℂ) ^ k
          = z ^ p * (star z) ^ (k - p) * (Complex.normSq z : ℂ) ^ n *
              (((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ k) := by ring
        _ = z ^ p * (star z) ^ (k - p) * (Complex.normSq z : ℂ) ^ n := by
            rw [← mul_pow, inv_mul_cancel₀ hns_ne, one_pow, mul_one]
        _ = z ^ (n - (k - p)) * (star z) ^ (n - p) * (Complex.normSq z : ℂ) ^ k := hmul_eq
    let S : ℂ :=
      ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        (((∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r) : ℝ) : ℂ)) *
          β (stdRealBasis n ∘ I) *
          volForm ω₀ (Fin.append (stdRealBasis n ∘ J) v ∘
            (finCongr (by omega : k + (2 * n - k) = 2 * n)).symm)
    change z ^ p * (star z) ^ (k - p) *
        (((k.factorial : ℂ)⁻¹) *
          ((((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n) * S)) =
      z ^ (n - (k - p)) * (star z) ^ (n - p) * (((k.factorial : ℂ)⁻¹) * S)
    calc
      z ^ p * (star z) ^ (k - p) *
          (((k.factorial : ℂ)⁻¹) *
            ((((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n) * S))
        = (z ^ p * (star z) ^ (k - p) *
            (((Complex.normSq z : ℂ)⁻¹) ^ k * (Complex.normSq z : ℂ) ^ n)) *
            (((k.factorial : ℂ)⁻¹) * S) := by ring
      _ = z ^ (n - (k - p)) * (star z) ^ (n - p) * (((k.factorial : ℂ)⁻¹) * S) := by
          rw [hcoeff]

-- === Pointwise Hodge Star on Kähler Powers `ω^m / m!` ===

/-- Pair-mate involution `2j ↔ 2j + 1` on `Fin (2 * n)`. -/
def pairMate {n : ℕ} (a : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩

lemma pairMate_involutive {n : ℕ} (a : Fin (2 * n)) : pairMate (pairMate a) = a := by
  ext; dsimp [pairMate]; omega

lemma pairMate_div_two {n : ℕ} (a : Fin (2 * n)) : (pairMate a).val / 2 = a.val / 2 := by
  dsimp [pairMate]; omega

lemma pairMate_ne {n : ℕ} (a : Fin (2 * n)) : pairMate a ≠ a := by
  intro h; have hv := congrArg Fin.val h; dsimp [pairMate] at hv; omega

lemma altTwoFormPower_stdKahler_eq_zero_of_unpaired {n r : ℕ} (v : Fin (2 * r) → Fin (2 * n))
    (a : Fin (2 * r)) (ha : pairMate (v a) ∉ Set.range v) :
    altTwoFormPower (stdKahlerAltForm n) r (stdRealBasis n ∘ v) = 0 := by
  induction r with
  | zero => exact a.elim0
  | succ r ih =>
    change altDomCast (by omega : 2 * r + 2 = 2 * (r + 1))
      (altWedge (altTwoFormPower (stdKahlerAltForm n) r) (stdKahlerAltForm n))
        (stdRealBasis n ∘ v) = 0
    rw [altDomCast_apply]
    have hden : (((2 * r).factorial * (2 : ℕ).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero (2 * r)) (Nat.factorial_ne_zero 2)
    apply mul_left_cancel₀ hden
    rw [mul_zero, altWedge_eq_perm_sum]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    let eCast : Fin (2 * r + 2) ≃ Fin (2 * (r + 1)) := finCongr (by omega)
    let x0 : Fin (2 * (r + 1)) := eCast (τ (Fin.natAdd (2 * r) 0))
    let x1 : Fin (2 * (r + 1)) := eCast (τ (Fin.natAdd (2 * r) 1))
    by_cases hpair : v x1 = pairMate (v x0)
    · -- Neither `x0` nor `x1` can equal `a` (since `pairMate (v a) ∉ range v`):
      have ha0 : a ≠ x0 := by
        intro h; subst h; exact ha ⟨x1, hpair⟩
      have ha1 : a ≠ x1 := by
        intro h; subst h; apply ha; refine ⟨x0, ?_⟩
        rw [hpair, pairMate_involutive]
      -- Hence `τ.symm (eCast.symm a)` lies in the first `2 * r` indices!
      have hlt : (τ.symm (eCast.symm a)).val < 2 * r := by
        by_contra hge
        have hlt2 := (τ.symm (eCast.symm a)).isLt
        rcases (show (τ.symm (eCast.symm a)).val = 2 * r ∨
            (τ.symm (eCast.symm a)).val = 2 * r + 1 by omega) with h | h
        · have heq : τ.symm (eCast.symm a) = Fin.natAdd (2 * r) 0 := Fin.ext (by simpa using h)
          apply ha0
          dsimp [x0]; rw [← heq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · have heq : τ.symm (eCast.symm a) = Fin.natAdd (2 * r) 1 := Fin.ext (by simpa using h)
          apply ha1
          dsimp [x1]; rw [← heq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let a' : Fin (2 * r) := ⟨(τ.symm (eCast.symm a)).val, hlt⟩
      let v' : Fin (2 * r) → Fin (2 * n) := fun i ↦ v (eCast (τ (Fin.castAdd 2 i)))
      have hv'a : v' a' = v a := by
        dsimp [v', a']
        simp
      have ha'_out : pairMate (v' a') ∉ Set.range v' := by
        rintro ⟨i, hi⟩
        rw [hv'a] at hi
        exact ha ⟨eCast (τ (Fin.castAdd 2 i)), hi⟩
      have hzero := ih v' a' ha'_out
      have hfun_eq : (fun i : Fin (2 * r) ↦ ((stdRealBasis n ∘ v) ∘ eCast) (τ (Fin.castAdd 2 i))) =
          stdRealBasis n ∘ v' := rfl
      rw [hfun_eq, hzero, zero_mul, smul_zero]
    · -- `v x0` and `v x1` are NOT pair-mates, so `stdKahlerAltForm n ![e_{v x0}, e_{v x1}] = 0`!
      have harg : (fun j : Fin 2 ↦ ((stdRealBasis n ∘ v) ∘ eCast) (τ (Fin.natAdd (2 * r) j))) =
          ![stdRealBasis n (v x0), stdRealBasis n (v x1)] := by
        funext j; fin_cases j <;> rfl
      rw [harg, stdKahlerAltForm_stdRealBasis]
      have h0 : (if (v x0).val / 2 = (v x1).val / 2 then
          if (v x0).val % 2 = 0 ∧ (v x1).val % 2 = 1 then (1 : ℂ)
          else if (v x0).val % 2 = 1 ∧ (v x1).val % 2 = 0 then -1
          else 0 else 0) = 0 := by
        by_cases hd : (v x0).val / 2 = (v x1).val / 2
        · simp only [hd, ↓reduceIte]
          have hmod_eq : (v x0).val % 2 = (v x1).val % 2 := by
            by_contra hne
            apply hpair
            ext; dsimp [pairMate]; omega
          have hn1 : ¬ ((v x0).val % 2 = 0 ∧ (v x1).val % 2 = 1) := by omega
          have hn2 : ¬ ((v x0).val % 2 = 1 ∧ (v x1).val % 2 = 0) := by omega
          simp [hn1, hn2]
        · simp [hd]
      rw [h0, mul_zero, smul_zero]

/-- Doubling a permutation `ρ : Perm (Fin n)` to act on matched pairs `(2j, 2j+1)` in `Fin (2 * n)`
is ALWAYS an even permutation (`sign = +1`)! -/
def doublePerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun a := ⟨2 * (ρ ⟨a.val / 2, by omega⟩).val + a.val % 2,
    by have := (ρ ⟨a.val / 2, by omega⟩).isLt; omega⟩
  invFun a := ⟨2 * (ρ.symm ⟨a.val / 2, by omega⟩).val + a.val % 2,
    by have := (ρ.symm ⟨a.val / 2, by omega⟩).isLt; omega⟩
  left_inv a := by
    ext; dsimp
    have hd : (2 * (ρ ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2 =
        (ρ ⟨a.val / 2, by omega⟩).val := by omega
    have hm : (2 * (ρ ⟨a.val / 2, by omega⟩).val + a.val % 2) % 2 = a.val % 2 := by omega
    have hf : (⟨(2 * (ρ ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2, by omega⟩ : Fin n) =
        ρ ⟨a.val / 2, by omega⟩ := Fin.ext hd
    rw [hf, Equiv.symm_apply_apply, hm]; dsimp; omega
  right_inv a := by
    ext; dsimp
    have hd : (2 * (ρ.symm ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2 =
        (ρ.symm ⟨a.val / 2, by omega⟩).val := by omega
    have hm : (2 * (ρ.symm ⟨a.val / 2, by omega⟩).val + a.val % 2) % 2 = a.val % 2 := by omega
    have hf : (⟨(2 * (ρ.symm ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2, by omega⟩ : Fin n) =
        ρ.symm ⟨a.val / 2, by omega⟩ := Fin.ext hd
    rw [hf, Equiv.apply_symm_apply, hm]; dsimp; omega

lemma sign_doublePerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (doublePerm ρ) = 1 := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), doublePerm (σ * τ) = doublePerm σ * doublePerm τ := by
    intro σ τ; ext a; dsimp [doublePerm]
    have hd : (2 * (τ ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2 =
        (τ ⟨a.val / 2, by omega⟩).val := by omega
    have hm : (2 * (τ ⟨a.val / 2, by omega⟩).val + a.val % 2) % 2 = a.val % 2 := by omega
    have hf : (⟨(2 * (τ ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2, by omega⟩ : Fin n) =
        τ ⟨a.val / 2, by omega⟩ := Fin.ext hd
    rw [hf, hm]; rfl
  have h1 : doublePerm (1 : Equiv.Perm (Fin n)) = 1 := by
    ext a; change 2 * (a.val / 2) + a.val % 2 = a.val; omega
  have hswap : ∀ x y : Fin n, x ≠ y → Equiv.Perm.sign (doublePerm (Equiv.swap x y)) = 1 := by
    intro x y hxy
    let a0 : Fin (2 * n) := ⟨2 * x.val, by omega⟩
    let b0 : Fin (2 * n) := ⟨2 * y.val, by omega⟩
    let a1 : Fin (2 * n) := ⟨2 * x.val + 1, by omega⟩
    let b1 : Fin (2 * n) := ⟨2 * y.val + 1, by omega⟩
    have hprod : doublePerm (Equiv.swap x y) = Equiv.swap a0 b0 * Equiv.swap a1 b1 := by
      ext k
      have hk_val : k.val = 2 * (k.val / 2) + k.val % 2 := (Nat.div_add_mod k.val 2).symm
      by_cases hkx : (⟨k.val / 2, by omega⟩ : Fin n) = x
      · have hkx_v : k.val / 2 = x.val := congrArg Fin.val hkx
        by_cases hp : k.val % 2 = 0
        · have hk0 : k = a0 := Fin.ext (by dsimp [a0]; omega)
          have hne1 : a0 ≠ a1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
          have hne2 : a0 ≠ b1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a0, b1] at this; omega
          subst hk0
          change (2 * (Equiv.swap x y ⟨(2 * x.val) / 2, by omega⟩).val + (2 * x.val) % 2) =
            (Equiv.swap a0 b0 (Equiv.swap a1 b1 a0)).val
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
          have hfx : (⟨(2 * x.val) / 2, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
          rw [hfx, Equiv.swap_apply_left]; dsimp [b0]; omega
        · have hk1 : k = a1 := Fin.ext (by dsimp [a1]; omega)
          have hne1 : b1 ≠ a0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a0, b1] at this; omega
          have hne2 : b1 ≠ b0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
          subst hk1
          change (2 * (Equiv.swap x y ⟨(2 * x.val + 1) / 2, by omega⟩).val +
              (2 * x.val + 1) % 2) =
            (Equiv.swap a0 b0 (Equiv.swap a1 b1 a1)).val
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have hfx : (⟨(2 * x.val + 1) / 2, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
          rw [hfx, Equiv.swap_apply_left]; dsimp [b1]; omega
      · by_cases hky : (⟨k.val / 2, by omega⟩ : Fin n) = y
        · have hky_v : k.val / 2 = y.val := congrArg Fin.val hky
          by_cases hp : k.val % 2 = 0
          · have hk0 : k = b0 := Fin.ext (by dsimp [b0]; omega)
            have hne1 : b0 ≠ a1 := fun h ↦ by
              have := congrArg Fin.val h; dsimp [b0, a1] at this; omega
            have hne2 : b0 ≠ b1 := fun h ↦ by
              have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
            subst hk0
            change (2 * (Equiv.swap x y ⟨(2 * y.val) / 2, by omega⟩).val + (2 * y.val) % 2) =
              (Equiv.swap a0 b0 (Equiv.swap a1 b1 b0)).val
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
            have hfy : (⟨(2 * y.val) / 2, by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
            rw [hfy, Equiv.swap_apply_right]; dsimp [a0]; omega
          · have hk1 : k = b1 := Fin.ext (by dsimp [b1]; omega)
            have hne1 : a1 ≠ a0 := fun h ↦ by
              have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
            have hne2 : a1 ≠ b0 := fun h ↦ by
              have := congrArg Fin.val h; dsimp [b0, a1] at this; omega
            subst hk1
            change (2 * (Equiv.swap x y ⟨(2 * y.val + 1) / 2, by omega⟩).val +
                (2 * y.val + 1) % 2) =
              (Equiv.swap a0 b0 (Equiv.swap a1 b1 b1)).val
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            have hfy : (⟨(2 * y.val + 1) / 2, by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
            rw [hfy, Equiv.swap_apply_right]; dsimp [a1]; omega
        · have hne_a0 : k ≠ a0 := fun h ↦ hkx (Fin.ext (by rw [h]; dsimp [a0]; omega))
          have hne_b0 : k ≠ b0 := fun h ↦ hky (Fin.ext (by rw [h]; dsimp [b0]; omega))
          have hne_a1 : k ≠ a1 := fun h ↦ hkx (Fin.ext (by rw [h]; dsimp [a1]; omega))
          have hne_b1 : k ≠ b1 := fun h ↦ hky (Fin.ext (by rw [h]; dsimp [b1]; omega))
          change 2 * (Equiv.swap x y ⟨k.val / 2, by omega⟩).val + k.val % 2 =
            (Equiv.swap a0 b0 (Equiv.swap a1 b1 k)).val
          rw [Equiv.swap_apply_of_ne_of_ne hkx hky, Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1,
            Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
          dsimp; omega
    have hne0 : a0 ≠ b0 := fun h ↦
      hxy (Fin.ext (by have := congrArg Fin.val h; dsimp [a0, b0] at this; omega))
    have hne1 : a1 ≠ b1 := fun h ↦
      hxy (Fin.ext (by have := congrArg Fin.val h; dsimp [a1, b1] at this; omega))
    rw [hprod, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1]
    decide
  induction ρ using Equiv.Perm.swap_induction_on with
  | one => rw [h1, map_one]
  | swap_mul σ x y hxy ih =>
    rw [hmul, Equiv.Perm.sign_mul, hswap x y hxy, ih, one_mul]

/-- **Pointwise Kähler Power Hodge Star Identity (`⋆(ω^m / m!) = ω^{n-m} / (n-m)!`)**:
holds for EVERY real Kähler-positive `(1, 1)`-form `ω₀` on `ℂ^n` and EVERY `m ≤ n`! -/
theorem altHodgeStar_kahlerPower {n m : ℕ} (hm : m ≤ n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    altDomCast (by omega : 2 * n - 2 * m = 2 * (n - m))
        (altHodgeStar (by omega : 2 * m ≤ 2 * n) ω₀
          (((m.factorial : ℂ)⁻¹) • altTwoFormPower ω₀ m)) =
      (((n - m).factorial : ℂ)⁻¹) • altTwoFormPower ω₀ (n - m) := by
  have hstd :
      altDomCast (by omega : 2 * n - 2 * m = 2 * (n - m))
          (altHodgeStar (by omega : 2 * m ≤ 2 * n) (stdKahlerAltForm n)
            (((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm n) m)) =
        (((n - m).factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm n) (n - m) := by
    apply alt_ext_on_stdRealBasis
    intro K
    by_cases hinj : Function.Injective K
    · by_cases hpaired : ∀ s : Fin (2 * (n - m)), pairMate (K s) ∈ Set.range K
      · -- `range K` is a union of `n - m` matched pairs!
        let P : Finset (Fin n) :=
          Finset.univ.filter (fun j : Fin n ↦ (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ Set.range K)
        have hmem_iff :
            ∀ x : Fin (2 * n), x ∈ Set.range K ↔ (⟨x.val / 2, by omega⟩ : Fin n) ∈ P := by
          intro x
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, rfl⟩
            by_cases hpar : (K s).val % 2 = 0
            · refine ⟨s, Fin.ext (by dsimp; omega)⟩
            · obtain ⟨t, ht⟩ := hpaired s
              refine ⟨t, Fin.ext ?_⟩
              have hv := congrArg Fin.val ht
              dsimp [pairMate] at hv; dsimp; omega
          · rintro ⟨s, hs⟩
            by_cases hpar : x.val % 2 = 0
            · refine ⟨s, Fin.ext ?_⟩
              have hv := congrArg Fin.val hs; dsimp at hv; omega
            · obtain ⟨t, ht⟩ := hpaired s
              refine ⟨t, Fin.ext ?_⟩
              have hv1 := congrArg Fin.val hs
              have hv2 := congrArg Fin.val ht
              dsimp [pairMate] at hv2; dsimp at hv1; omega
        have hcard_P : 2 * P.card = 2 * (n - m) := by
          have hcard_K : (Finset.univ.image K).card = 2 * (n - m) := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          rw [← hcard_K]
          have hbij : (Finset.univ.image K).card = (P ×ˢ (Finset.univ : Finset (Fin 2))).card := by
            refine Finset.card_bij
              (fun x _ ↦ (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨s, _, rfl⟩ := hx
              rw [Finset.mem_product]
              exact ⟨(hmem_iff (K s)).mp ⟨s, rfl⟩, Finset.mem_univ _⟩
            · intro x₁ _ x₂ _ hEq
              have h1 := congrArg (fun p : Fin n × Fin 2 ↦ p.1.val) hEq
              have h2 := congrArg (fun p : Fin n × Fin 2 ↦ p.2.val) hEq
              dsimp at h1 h2; ext; omega
            · rintro ⟨j, b⟩ hjb
              rw [Finset.mem_product] at hjb
              let x : Fin (2 * n) := ⟨2 * j.val + b.val, by have := j.isLt; have := b.isLt; omega⟩
              have hx_range : x ∈ Set.range K :=
                (hmem_iff x).mpr (by
                  have hd : (⟨x.val / 2, by omega⟩ : Fin n) = j := by
                    ext; dsimp [x]; have := b.isLt; omega
                  rw [hd]; exact hjb.1)
              obtain ⟨s, hs⟩ := hx_range
              refine ⟨x, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩, ?_⟩
              ext <;> dsimp [x] <;> have := b.isLt <;> omega
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
        have hP_card : P.card = n - m := by omega
        have hPc_card : Pᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin, hP_card]; omega
        let eP : Fin (n - m) ≃ P := (Fintype.equivFinOfCardEq (by simp [hP_card])).symm
        let Pc : Finset (Fin n) := Pᶜ
        let ePc : Fin m ≃ Pc :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hPc_card)).symm
        let f : Fin m → Fin n := fun i ↦ (ePc i).val
        let g : Fin (n - m) → Fin n := fun i ↦ (eP i).val
        have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ ePc.injective (Subtype.ext h)
        have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ eP.injective (Subtype.ext h)
        let e_n : Fin (m + (n - m)) ≃ Fin n := finCongr (by omega)
        let ρ_fun : Fin n → Fin n := Fin.append f g ∘ e_n.symm
        have hρ_inj : Function.Injective ρ_fun := by
          intro a b hab
          apply e_n.symm.injective
          rcases fin_add_split (e_n.symm a) with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;>
            rcases fin_add_split (e_n.symm b) with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
          · rw [hi₁, hi₂]
            simp only [ρ_fun, Function.comp_apply, hi₁, hi₂, Fin.append_left] at hab
            rw [hf_inj hab]
          · exfalso
            simp only [ρ_fun, Function.comp_apply, hi₁, hj₂,
              Fin.append_left, Fin.append_right] at hab
            change (ePc i₁).val = (eP j₂).val at hab
            exact Finset.mem_compl.mp (ePc i₁).prop (hab ▸ (eP j₂).prop)
          · exfalso
            simp only [ρ_fun, Function.comp_apply, hj₁, hi₂,
              Fin.append_left, Fin.append_right] at hab
            change (eP j₁).val = (ePc i₂).val at hab
            exact Finset.mem_compl.mp (ePc i₂).prop (hab.symm ▸ (eP j₁).prop)
          · rw [hj₁, hj₂]
            simp only [ρ_fun, Function.comp_apply, hj₁, hj₂, Fin.append_right] at hab
            rw [hg_inj hab]
        let ρ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective ρ_fun (Finite.injective_iff_bijective.mp hρ_inj)
        let σ₀ : Equiv.Perm (Fin (2 * n)) := doublePerm ρ
        let e2 : Fin (2 * m + (2 * n - 2 * m)) ≃ Fin (2 * n) := finCongr (by omega)
        let K₀ : Fin (2 * (n - m)) → Fin (2 * n) :=
          fun s ↦ σ₀ (e2 (Fin.natAdd (2 * m) (finCongr (by omega) s)))
        have hK₀_eq : ∀ s : Fin (2 * (n - m)),
            K₀ s = ⟨2 * (g ⟨s.val / 2, by omega⟩).val + s.val % 2,
              by have := (g ⟨s.val / 2, by omega⟩).isLt; omega⟩ := by
          intro s
          ext; dsimp [K₀, σ₀, doublePerm, ρ, ρ_fun]
          have hval : (e2 (Fin.natAdd (2 * m) (finCongr (by omega) s))).val = 2 * m + s.val := rfl
          have hm' : (e2 (Fin.natAdd (2 * m) (finCongr (by omega) s))).val % 2 = s.val % 2 := by
            rw [hval]; omega
          have harg :
              e_n.symm ⟨(e2 (Fin.natAdd (2 * m) (finCongr (by omega) s))).val / 2, by omega⟩ =
              Fin.natAdd m ⟨s.val / 2, by omega⟩ := by
            ext; dsimp [e_n]; rw [hval]; omega
          rw [harg, Fin.append_right, hm']
        have hJ₀_eq : ∀ r : Fin (2 * m),
            σ₀ (e2 (Fin.castAdd (2 * n - 2 * m) r)) =
              ⟨2 * (f ⟨r.val / 2, by omega⟩).val + r.val % 2,
                by have := (f ⟨r.val / 2, by omega⟩).isLt; omega⟩ := by
          intro r
          ext; dsimp [σ₀, doublePerm, ρ, ρ_fun]
          have hval : (e2 (Fin.castAdd (2 * n - 2 * m) r)).val = r.val := rfl
          have hm' : (e2 (Fin.castAdd (2 * n - 2 * m) r)).val % 2 = r.val % 2 := by rw [hval]
          have harg : e_n.symm ⟨(e2 (Fin.castAdd (2 * n - 2 * m) r)).val / 2, by omega⟩ =
              Fin.castAdd (n - m) ⟨r.val / 2, by omega⟩ := by
            ext; dsimp [e_n]; rw [hval]
          rw [harg, Fin.append_left, hm']
        -- Since `range K = range K₀`, there is a permutation `π` with `K = K₀ ∘ π`!
        have hK_in_K₀ : ∀ s : Fin (2 * (n - m)), ∃ t : Fin (2 * (n - m)), K₀ t = K s := by
          intro s
          have hPmem : (⟨(K s).val / 2, by omega⟩ : Fin n) ∈ P := (hmem_iff (K s)).mp ⟨s, rfl⟩
          let j : Fin (n - m) := eP.symm ⟨⟨(K s).val / 2, by omega⟩, hPmem⟩
          refine ⟨⟨2 * j.val + (K s).val % 2, by have := j.isLt; omega⟩, ?_⟩
          rw [hK₀_eq]
          ext; dsimp [g, j]
          have hd : (2 * j.val + (K s).val % 2) / 2 = j.val := by omega
          have hm' : (2 * j.val + (K s).val % 2) % 2 = (K s).val % 2 := by omega
          have hfe : (⟨(2 * j.val + (K s).val % 2) / 2, by omega⟩ : Fin (n - m)) = j := Fin.ext hd
          rw [hfe, Equiv.apply_symm_apply, hm']; dsimp; omega
        have hK₀_inj : Function.Injective K₀ := by
          intro t₁ t₂ hEq
          have h1 := e2.injective (σ₀.injective hEq)
          have hv := congrArg Fin.val h1
          simp only [Fin.val_natAdd, finCongr_apply, Fin.val_cast] at hv
          exact Fin.ext (by omega)
        let π_fun : Fin (2 * (n - m)) → Fin (2 * (n - m)) := fun s ↦ (hK_in_K₀ s).choose
        have hπ_eq : ∀ s, K₀ (π_fun s) = K s := fun s ↦ (hK_in_K₀ s).choose_spec
        have hπ_inj : Function.Injective π_fun := by
          intro s₁ s₂ hEq
          exact hinj ((hπ_eq s₁).symm.trans (congrArg K₀ hEq |>.trans (hπ_eq s₂)))
        let π : Equiv.Perm (Fin (2 * (n - m))) :=
          Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
        have hK_eq : stdRealBasis n ∘ K = (stdRealBasis n ∘ K₀) ∘ π := by
          funext s; exact congrArg (stdRealBasis n) (hπ_eq s).symm
        rw [hK_eq]
        change (altDomCast (by omega : 2 * n - 2 * m = 2 * (n - m))
            (altHodgeStar (by omega : 2 * m ≤ 2 * n) (stdKahlerAltForm n)
              (((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm n) m))).toAlternatingMap
            ((stdRealBasis n ∘ K₀) ∘ π) =
          ((((n - m).factorial : ℂ)⁻¹) •
              altTwoFormPower (stdKahlerAltForm n) (n - m)).toAlternatingMap
            ((stdRealBasis n ∘ K₀) ∘ π)
        rw [AlternatingMap.map_perm _ (stdRealBasis n ∘ K₀) π,
          AlternatingMap.map_perm _ (stdRealBasis n ∘ K₀) π]
        congr 1
        change altDomCast (by omega : 2 * n - 2 * m = 2 * (n - m))
            (altHodgeStar (by omega : 2 * m ≤ 2 * n) (stdKahlerAltForm n)
              (((m.factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm n) m))
            (stdRealBasis n ∘ K₀) =
          ((((n - m).factorial : ℂ)⁻¹) • altTwoFormPower (stdKahlerAltForm n) (n - m))
            (stdRealBasis n ∘ K₀)
        -- Now evaluate both sides on the canonical paired tuple `stdRealBasis n ∘ K₀`!
        rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        have hK₀_cast : (stdRealBasis n ∘ K₀) ∘ finCongr (by omega : 2 * n - 2 * m = 2 * (n - m)) =
            fun s : Fin (2 * n - 2 * m) ↦ stdRealBasis n (σ₀ (e2 (Fin.natAdd (2 * m) s))) := by
          funext s; dsimp [K₀]
          congr 3
        rw [hK₀_cast, altHodgeStar_stdKahler_on_perm_right (by omega : 2 * m ≤ 2 * n) _ σ₀,
          sign_doublePerm ρ]
        simp only [Units.val_one, one_zsmul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        have hLHS_arg :
            (fun r : Fin (2 * m) ↦ stdRealBasis n (σ₀ (e2 (Fin.castAdd (2 * n - 2 * m) r)))) =
            fun r : Fin (2 * m) ↦ stdRealBasis n ⟨2 * (f ⟨r.val / 2, by omega⟩).val + r.val % 2,
              by have := (f ⟨r.val / 2, by omega⟩).isLt; omega⟩ := by
          funext r; rw [hJ₀_eq r]
        have hRHS_arg : stdRealBasis n ∘ K₀ =
            fun s : Fin (2 * (n - m)) ↦
              stdRealBasis n ⟨2 * (g ⟨s.val / 2, by omega⟩).val + s.val % 2,
                by have := (g ⟨s.val / 2, by omega⟩).isLt; omega⟩ := by
          funext s; exact congrArg (stdRealBasis n) (hK₀_eq s)
        rw [hLHS_arg, hRHS_arg, altTwoFormPower_stdKahler_basis f hf_inj,
          altTwoFormPower_stdKahler_basis g hg_inj]
        have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have hnm_ne : ((n - m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - m)
        rw [inv_mul_cancel₀ hm_ne, inv_mul_cancel₀ hnm_ne]
      · -- `range K` has an unpaired element! Both sides vanish!
        push Not at hpaired
        obtain ⟨s₀, hs₀⟩ := hpaired
        have hRHS0 : altTwoFormPower (stdKahlerAltForm n) (n - m) (stdRealBasis n ∘ K) = 0 :=
          altTwoFormPower_stdKahler_eq_zero_of_unpaired K s₀ hs₀
        -- Complete `K` to a permutation `σ` and show its left half `J` is unpaired:
        let e2 : Fin (2 * m + (2 * n - 2 * m)) ≃ Fin (2 * n) := finCongr (by omega)
        have hcard_compl : (Finset.univ \ Finset.univ.image K).card = 2 * m := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
        let eCompl : Fin (2 * m) ≃ {x : Fin (2 * n) // x ∉ Finset.univ.image K} :=
          (Fintype.equivFinOfCardEq (by
            simpa [Finset.mem_sdiff, Finset.mem_univ, true_and] using
              (Fintype.card_coe (Finset.univ \ Finset.univ.image K)).trans hcard_compl)).symm
        let J : Fin (2 * m) → Fin (2 * n) := fun r ↦ (eCompl r).val
        let f₀ : Fin (2 * n) → Fin (2 * n) :=
          Fin.append J (K ∘ finCongr (by omega : 2 * n - 2 * m = 2 * (n - m))) ∘ e2.symm
        have hf₀_inj : Function.Injective f₀ := by
          intro a b hab
          apply e2.symm.injective
          rcases fin_add_split (e2.symm a) with ⟨r₁, hr₁⟩ | ⟨s₁, hs₁⟩ <;>
            rcases fin_add_split (e2.symm b) with ⟨r₂, hr₂⟩ | ⟨s₂, hs₂⟩
          · rw [hr₁, hr₂]
            simp only [f₀, Function.comp_apply, hr₁, hr₂, Fin.append_left] at hab
            rw [eCompl.injective (Subtype.ext hab)]
          · exfalso
            simp only [f₀, Function.comp_apply, hr₁, hs₂, Fin.append_left, Fin.append_right] at hab
            exact (eCompl r₁).prop (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)
          · exfalso
            simp only [f₀, Function.comp_apply, hs₁, hr₂, Fin.append_left, Fin.append_right] at hab
            exact (eCompl r₂).prop (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)
          · rw [hs₁, hs₂]
            simp only [f₀, Function.comp_apply, hs₁, hs₂, Fin.append_right] at hab
            rw [(finCongr _).injective (hinj hab)]
        let σ : Equiv.Perm (Fin (2 * n)) :=
          Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
        have hσ_right :
            (fun s : Fin (2 * n - 2 * m) ↦ stdRealBasis n (σ (e2 (Fin.natAdd (2 * m) s)))) =
            (stdRealBasis n ∘ K) ∘ finCongr (by omega : 2 * n - 2 * m = 2 * (n - m)) := by
          funext s; simp [σ, f₀, Fin.append_right]
        have hσ_left :
            (fun r : Fin (2 * m) ↦ stdRealBasis n (σ (e2 (Fin.castAdd (2 * n - 2 * m) r)))) =
            stdRealBasis n ∘ J := by
          funext r; simp [σ, f₀, Fin.append_left]
        have hmate_not : pairMate (K s₀) ∉ Finset.univ.image K := by
          intro hmem; rw [Finset.mem_image] at hmem
          obtain ⟨t, _, ht⟩ := hmem; exact hs₀ ⟨t, ht⟩
        let r₀ : Fin (2 * m) := eCompl.symm ⟨pairMate (K s₀), hmate_not⟩
        have hJr₀ : J r₀ = pairMate (K s₀) := by simp [J, r₀]
        have hJr₀_unp : pairMate (J r₀) ∉ Set.range J := by
          rintro ⟨r, hr⟩
          rw [hJr₀, pairMate_involutive] at hr
          exact (eCompl r).prop (Finset.mem_image.mpr ⟨s₀, Finset.mem_univ _, hr.symm⟩)
        have hLHS0 : altTwoFormPower (stdKahlerAltForm n) m (stdRealBasis n ∘ J) = 0 :=
          altTwoFormPower_stdKahler_eq_zero_of_unpaired J r₀ hJr₀_unp
        rw [altDomCast_apply, ← hσ_right,
          altHodgeStar_stdKahler_on_perm_right (by omega : 2 * m ≤ 2 * n) _ σ, hσ_left,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
          hLHS0, hRHS0, smul_zero, smul_zero, smul_zero]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin (2 * (n - m)), K i = K j ∧ i ≠ j := by
        by_contra hall; push Not at hall
        exact hinj hall
      rw [(altDomCast _ _).map_eq_zero_of_eq (stdRealBasis n ∘ K)
          (congrArg (stdRealBasis n) hij) hne,
        ContinuousAlternatingMap.smul_apply,
        (altTwoFormPower (stdKahlerAltForm n) (n - m)).map_eq_zero_of_eq (stdRealBasis n ∘ K)
          (congrArg (stdRealBasis n) hij) hne, smul_zero]
  -- Transport from `stdKahlerAltForm n` to arbitrary `ω₀` via unitary diagonalization `T`!
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag ω₀ hreal hJ hpos
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hI : ∀ v, TR (Complex.I • v) = Complex.I • TR v := fun v ↦ T.map_smul Complex.I v
  have hTR_det : LinearMap.det TR.toLinearMap ≠ 0 := det_toCLM_restrictScalars_ne_zero T
  have hG₀ : (gramMatrix ω₀).det ≠ 0 := (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  have hpull :
      (altDomCast (by omega : 2 * n - 2 * m = 2 * (n - m))
          (altHodgeStar (by omega : 2 * m ≤ 2 * n) ω₀
            (((m.factorial : ℂ)⁻¹) • altTwoFormPower ω₀ m))).compContinuousLinearMap TR =
        ((((n - m).factorial : ℂ)⁻¹) • altTwoFormPower ω₀ (n - m)).compContinuousLinearMap TR := by
    rw [altDomCast_compCLM, ← altHodgeStar_compCLM (by omega : 2 * m ≤ 2 * n) ω₀ hG₀ TR hI hTR_det]
    have hsmul1 : ((((m.factorial : ℂ)⁻¹) • altTwoFormPower ω₀ m).compContinuousLinearMap TR) =
        ((m.factorial : ℂ)⁻¹) • altTwoFormPower (ω₀.compContinuousLinearMap TR) m := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, ← altTwoFormPower_compCLM]
    have hsmul2 :
        ((((n - m).factorial : ℂ)⁻¹) • altTwoFormPower ω₀ (n - m)).compContinuousLinearMap TR =
        ((n - m).factorial : ℂ)⁻¹ • altTwoFormPower (ω₀.compContinuousLinearMap TR) (n - m) := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, ← altTwoFormPower_compCLM]
    rw [hsmul1, hsmul2, hT]
    exact hstd
  let TRinv : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (T.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  ext v
  have hcancel := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * (n - m))]→L[ℝ] ℂ ↦ f (TRinv ∘ v)) hpull
  have hcomp_id : TR ∘ (TRinv ∘ v) = v := by funext i; exact T.apply_symm_apply (v i)
  have hcomp_id2 : (T : (Fin n → ℂ) → (Fin n → ℂ)) ∘ (TRinv ∘ v) = v := hcomp_id
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_id, hcomp_id2] using hcancel

-- === SECTION 3: Exact Bridge Theorem with Mathlib `exteriorPower.hodgeStar` ===

/-- Dual real bilinear form on `Fin (2 * n) → ℝ` given by `(gramMatrix ω₀)⁻¹`, representing the
inner product on real `1`-forms `⋀¹(ℝ^{2n})*`. -/
def dualMetricBilin {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :
    LinearMap.BilinForm ℝ (Fin (2 * n) → ℝ) :=
  Matrix.toBilin' (gramMatrix ω₀)⁻¹

lemma dualMetricBilin_apply {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (x y : Fin (2 * n) → ℝ) :
    dualMetricBilin ω₀ x y = dotProduct x ((gramMatrix ω₀)⁻¹.mulVec y) :=
  Matrix.toBilin'_apply' (gramMatrix ω₀)⁻¹ x y

lemma dualMetricBilin_bijective {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    Function.Bijective (dualMetricBilin ω₀) := by
  have hG₀ : IsUnit (gramMatrix ω₀).det := Ne.isUnit (det_gramMatrix_pos ω₀ hreal hJ hpos).ne'
  have hinj : Function.Injective (dualMetricBilin ω₀) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    have h1 := LinearMap.congr_fun hx (Matrix.mulVec (gramMatrix ω₀) (Pi.single i 1))
    rw [dualMetricBilin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG₀,
      Matrix.one_mulVec, dotProduct_single, mul_one] at h1
    exact h1
  have hsurj : Function.Surjective (dualMetricBilin ω₀) := by
    intro φ
    let c : Fin (2 * n) → ℝ := fun i ↦ φ (Pi.single i 1)
    refine ⟨Matrix.vecMul c (gramMatrix ω₀), LinearMap.ext fun y ↦ ?_⟩
    rw [dualMetricBilin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hG₀, Matrix.vecMul_one]
    have hy : y = ∑ i : Fin (2 * n), y i • Pi.single i (1 : ℝ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    conv_rhs => rw [hy, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, c]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact ⟨hinj, hsurj⟩

/-- Trivialization `⋀^{2n}(ℝ^{2n}) ≃ₗ[ℝ] ℝ` sending `e^0 ∧ … ∧ e^{2n-1}` to `(volVal ω₀)⁻¹`,
matching the metric volume form `volForm ω₀ = volVal ω₀ • (e^0 ∧ … ∧ e^{2n-1})`. -/
def volTriv {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re) :
    ⋀[ℝ]^(Module.finrank ℝ (Fin (2 * n) → ℝ)) (Fin (2 * n) → ℝ) ≃ₗ[ℝ] ℝ :=
  let b := Pi.basisFun ℝ (Fin (2 * n))
  let hfin : Module.finrank ℝ (Fin (2 * n) → ℝ) = 2 * n := Module.finrank_fin_fun ℝ
  let sTop : Set.powersetCard (Fin (2 * n)) (Module.finrank ℝ (Fin (2 * n) → ℝ)) :=
    ⟨Finset.univ, by simp [hfin]⟩
  have huniq : Unique (Set.powersetCard (Fin (2 * n)) (Module.finrank ℝ (Fin (2 * n) → ℝ))) :=
    { default := sTop
      uniq := fun s ↦ Subtype.ext (Finset.eq_univ_of_card _ (by rw [s.prop, hfin]; simp)) }
  let eCoord : ⋀[ℝ]^(Module.finrank ℝ (Fin (2 * n) → ℝ)) (Fin (2 * n) → ℝ) ≃ₗ[ℝ] ℝ :=
    (b.exteriorPower (Module.finrank ℝ (Fin (2 * n) → ℝ))).equivFun.trans
      (LinearEquiv.funUnique _ ℝ ℝ)
  have hvol_ne : (volVal ω₀)⁻¹ ≠ 0 := inv_ne_zero (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2.ne'
  eCoord.trans (LinearEquiv.smulOfNeZero ℝ _ _ hvol_ne)

/-- Canonical `ℝ`-linear map from Mathlib's `⋀[ℝ]^k (Fin (2 * n) → ℝ)` into continuous alternating
`k`-forms `(Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ`, sending `u_0 ∧ … ∧ u_{k-1}` to the determinant form
`v ↦ det(⟨u_j, realCoordEquiv⁻¹(v_i)⟩)`. -/
def exteriorPowerToAlt (n k : ℕ) :
    ⋀[ℝ]^k (Fin (2 * n) → ℝ) →ₗ[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  let evalForm (u : Fin k → (Fin (2 * n) → ℝ)) : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
    let M (v : Fin k → Fin n → ℂ) : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ dotProduct (u j) ((realCoordEquiv n).symm (v i))
    let alt : (Fin n → ℂ) [⋀^Fin k]→ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ ((M v).det : ℂ)
        map_update_add' := @fun dec v i x y ↦ by
          obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
          let rx : Fin k → ℝ := fun j ↦ dotProduct (u j) ((realCoordEquiv n).symm x)
          let ry : Fin k → ℝ := fun j ↦ dotProduct (u j) ((realCoordEquiv n).symm y)
          have hrow : M (Function.update v i (x + y)) = (M v).updateRow i (rx + ry) := by
            ext a b
            by_cases ha : a = i
            · subst ha
              simp [M, rx, ry, Matrix.updateRow_self, dotProduct_add]
            · simp [M, Matrix.updateRow_ne ha, Function.update_of_ne ha]
          have hrx : (M v).updateRow i rx = M (Function.update v i x) := by
            ext a b
            by_cases ha : a = i
            · subst ha; simp [M, rx, Matrix.updateRow_self]
            · simp [M, Matrix.updateRow_ne ha, Function.update_of_ne ha]
          have hry : (M v).updateRow i ry = M (Function.update v i y) := by
            ext a b
            by_cases ha : a = i
            · subst ha; simp [M, ry, Matrix.updateRow_self]
            · simp [M, Matrix.updateRow_ne ha, Function.update_of_ne ha]
          have hdet : (M (Function.update v i (x + y))).det =
              (M (Function.update v i x)).det + (M (Function.update v i y)).det := by
            rw [hrow, Matrix.det_updateRow_add, hrx, hry]
          rw [hdet, Complex.ofReal_add]
        map_update_smul' := @fun dec v i r x ↦ by
          obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
          let rx : Fin k → ℝ := fun j ↦ dotProduct (u j) ((realCoordEquiv n).symm x)
          have hrow : M (Function.update v i (r • x)) = (M v).updateRow i (r • rx) := by
            ext a b
            by_cases ha : a = i
            · subst ha; simp [M, rx, Matrix.updateRow_self, dotProduct_smul]
            · simp [M, Matrix.updateRow_ne ha, Function.update_of_ne ha]
          have hrx : (M v).updateRow i rx = M (Function.update v i x) := by
            ext a b
            by_cases ha : a = i
            · subst ha; simp [M, rx, Matrix.updateRow_self]
            · simp [M, Matrix.updateRow_ne ha, Function.update_of_ne ha]
          have hdet : (M (Function.update v i (r • x))).det =
              r * (M (Function.update v i x)).det := by
            rw [hrow, Matrix.det_updateRow_smul, hrx]
          rw [hdet, Complex.ofReal_mul]
          simp [Complex.real_smul]
        map_eq_zero_of_eq' := fun v i j hij hne ↦ by
          have hrow_eq : M v i = M v j := by
            funext b; simp [M, hij]
          rw [Matrix.det_zero_of_row_eq hne hrow_eq, Complex.ofReal_zero] }
    let C : ℝ := (k.factorial : ℝ) *
      ∏ j : Fin k, ((2 * n : ℝ) * ‖u j‖ * ‖(realCoordEquiv n).symm.toContinuousLinearMap‖)
    alt.mkContinuous C fun v ↦ by
      change ‖((M v).det : ℂ)‖ ≤ C * ∏ i : Fin k, ‖v i‖
      rw [Complex.norm_real, Real.norm_eq_abs, Matrix.det_apply]
      calc
        |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M v (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M v (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin k),
              (∏ j : Fin k,
                ((2 * n : ℝ) * ‖u j‖ * ‖(realCoordEquiv n).symm.toContinuousLinearMap‖)) *
                ∏ i : Fin k, ‖v i‖ := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            rw [Units.smul_def, zsmul_eq_mul]
            have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [abs_mul, hsign, one_mul, Finset.abs_prod]
            have hprod_v : ∏ i : Fin k, ‖v (σ i)‖ = ∏ i : Fin k, ‖v i‖ :=
              Fintype.prod_equiv σ _ _ fun _ ↦ rfl
            rw [← hprod_v, ← Finset.prod_mul_distrib]
            have hprod_le : ∀ (s : Finset (Fin k)) (f g : Fin k → ℝ),
                (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) →
                ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
              intro s f g hf hfg
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
                  (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
                    (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
                  (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
                  (le_trans (hf a (Finset.mem_insert_self a s))
                    (hfg a (Finset.mem_insert_self a s)))
            refine hprod_le Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
            dsimp [M, dotProduct]
            calc
              |∑ a : Fin (2 * n), u j a * (realCoordEquiv n).symm (v (σ j)) a|
                ≤ ∑ a : Fin (2 * n), |u j a * (realCoordEquiv n).symm (v (σ j)) a| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a : Fin (2 * n),
                    ‖u j‖ * (‖(realCoordEquiv n).symm.toContinuousLinearMap‖ * ‖v (σ j)‖) := by
                  refine Finset.sum_le_sum fun a _ ↦ ?_
                  rw [abs_mul]
                  refine mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u j) a) ?_
                    (abs_nonneg _) (norm_nonneg _)
                  calc
                    |(realCoordEquiv n).symm (v (σ j)) a|
                      ≤ ‖(realCoordEquiv n).symm (v (σ j))‖ := by
                        simpa [Real.norm_eq_abs] using
                          norm_le_pi_norm ((realCoordEquiv n).symm (v (σ j))) a
                    _ ≤ ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ * ‖v (σ j)‖ :=
                        (realCoordEquiv n).symm.toContinuousLinearMap.le_opNorm (v (σ j))
              _ = (2 * n : ℝ) * ‖u j‖ *
                    ‖(realCoordEquiv n).symm.toContinuousLinearMap‖ * ‖v (σ j)‖ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  push_cast; ring
        _ = C * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            dsimp [C]; ring
  have heval : ∀ (w : Fin k → (Fin (2 * n) → ℝ)) (v : Fin k → Fin n → ℂ),
      evalForm w v =
        ((Matrix.of fun i b ↦ dotProduct (w b) ((realCoordEquiv n).symm (v i))).det : ℂ) :=
    fun w v ↦ by
      dsimp only [evalForm]
      rw [AlternatingMap.coe_mkContinuous]
      rfl
  let altMap : (Fin (2 * n) → ℝ) [⋀^Fin k]→ₗ[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    { toFun := evalForm
      map_update_add' := @fun dec u j x y ↦ by
        obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
        ext v
        simp only [ContinuousAlternatingMap.add_apply, heval]
        let cx : Fin k → ℝ := fun i ↦ dotProduct x ((realCoordEquiv n).symm (v i))
        let cy : Fin k → ℝ := fun i ↦ dotProduct y ((realCoordEquiv n).symm (v i))
        have hcol : (Matrix.of fun i b ↦ dotProduct (Function.update u j (x + y) b)
              ((realCoordEquiv n).symm (v i))) =
            (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))).updateCol j
              (cx + cy) := by
          ext i b
          by_cases hb : b = j
          · subst hb; simp [cx, cy, Matrix.updateCol_self, add_dotProduct]
          · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb]
        have hcx :
            (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))).updateCol j cx =
            Matrix.of fun i b ↦
              dotProduct (Function.update u j x b) ((realCoordEquiv n).symm (v i)) := by
          ext i b
          by_cases hb : b = j
          · subst hb; simp [cx, Matrix.updateCol_self]
          · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb]
        have hcy :
            (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))).updateCol j cy =
            Matrix.of fun i b ↦
              dotProduct (Function.update u j y b) ((realCoordEquiv n).symm (v i)) := by
          ext i b
          by_cases hb : b = j
          · subst hb; simp [cy, Matrix.updateCol_self]
          · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb]
        have hdet := Matrix.det_updateCol_add
          (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))) j cx cy
        rw [hcol, hdet, hcx, hcy, Complex.ofReal_add]
      map_update_smul' := @fun dec u j r x ↦ by
        obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
        ext v
        simp only [ContinuousAlternatingMap.smul_apply, RingHom.id_apply, heval]
        let cx : Fin k → ℝ := fun i ↦ dotProduct x ((realCoordEquiv n).symm (v i))
        have hcol : (Matrix.of fun i b ↦ dotProduct (Function.update u j (r • x) b)
              ((realCoordEquiv n).symm (v i))) =
            (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))).updateCol j
              (r • cx) := by
          ext i b
          by_cases hb : b = j
          · subst hb; simp [cx, Matrix.updateCol_self, smul_dotProduct]
          · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb]
        have hcx :
            (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))).updateCol j cx =
            Matrix.of fun i b ↦
              dotProduct (Function.update u j x b) ((realCoordEquiv n).symm (v i)) := by
          ext i b
          by_cases hb : b = j
          · subst hb; simp [cx, Matrix.updateCol_self]
          · simp [Matrix.updateCol_ne hb, Function.update_of_ne hb]
        have hdet := Matrix.det_updateCol_smul
          (Matrix.of fun i b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v i))) j r cx
        rw [hcol, hdet, hcx, Complex.ofReal_mul, Complex.real_smul]
      map_eq_zero_of_eq' := fun u i j hij hne ↦ by
        ext v
        change evalForm u v = 0
        rw [heval]
        have hcol_eq : ∀ a,
            (Matrix.of fun a' b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v a'))) a i =
            (Matrix.of fun a' b ↦ dotProduct (u b) ((realCoordEquiv n).symm (v a'))) a j := by
          intro a; simp [hij]
        rw [Matrix.det_zero_of_column_eq hne hcol_eq, Complex.ofReal_zero] }
  exteriorPower.alternatingMapLinearEquiv altMap

lemma exteriorPowerToAlt_ιMulti {n k : ℕ} (u : Fin k → (Fin (2 * n) → ℝ))
    (v : Fin k → Fin n → ℂ) :
    exteriorPowerToAlt n k (exteriorPower.ιMulti ℝ k u) v =
      ((Matrix.of fun i j : Fin k ↦ dotProduct (u j) ((realCoordEquiv n).symm (v i))).det : ℂ) := by
  dsimp only [exteriorPowerToAlt]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Helper: `exteriorPowerToAlt` is compatible with `altInner` and Mathlib's
`LinearMap.BilinForm.exteriorPower`! -/
lemma altInner_exteriorPowerToAlt {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (x y : ⋀[ℝ]^k (Fin (2 * n) → ℝ)) :
    altInner ω₀ k (exteriorPowerToAlt n k x) (exteriorPowerToAlt n k y) =
      (((dualMetricBilin ω₀).exteriorPower k x y : ℝ) : ℂ) := by
  -- Both sides are `ℝ`-bilinear in `(x, y)` and `ιMulti` spans `⋀^k`:
  let lhs : (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] ℂ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ altInner ω₀ k (exteriorPowerToAlt n k a) (exteriorPowerToAlt n k b)
          map_add' := fun b₁ b₂ ↦ by
            dsimp [altInner]; rw [map_add, ← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun J _ ↦ by simp [mul_add]
          map_smul' := fun r b ↦ by
            dsimp [altInner]; rw [map_smul]
            have h1 : (r : ℂ) * (((k.factorial : ℂ)⁻¹) *
                ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                  (((∏ s : Fin k, (gramMatrix ω₀)⁻¹ (I s) (J s) : ℝ) : ℂ)) *
                    exteriorPowerToAlt n k a (stdRealBasis n ∘ I) *
                    exteriorPowerToAlt n k b (stdRealBasis n ∘ J)) =
                ((k.factorial : ℂ)⁻¹) *
                  ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                    (((∏ s : Fin k, (gramMatrix ω₀)⁻¹ (I s) (J s) : ℝ) : ℂ)) *
                      exteriorPowerToAlt n k a (stdRealBasis n ∘ I) *
                      ((r : ℂ) * exteriorPowerToAlt n k b (stdRealBasis n ∘ J)) := by
              rw [← mul_assoc, mul_comm (r : ℂ), mul_assoc, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
            simpa [ContinuousAlternatingMap.smul_apply, Complex.real_smul] using h1.symm }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        change altInner ω₀ k (exteriorPowerToAlt n k (a₁ + a₂)) (exteriorPowerToAlt n k b) =
          altInner ω₀ k (exteriorPowerToAlt n k a₁) (exteriorPowerToAlt n k b) +
          altInner ω₀ k (exteriorPowerToAlt n k a₂) (exteriorPowerToAlt n k b)
        dsimp [altInner]; rw [map_add, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        change altInner ω₀ k (exteriorPowerToAlt n k (r • a)) (exteriorPowerToAlt n k b) =
          r • altInner ω₀ k (exteriorPowerToAlt n k a) (exteriorPowerToAlt n k b)
        dsimp [altInner]; rw [map_smul]
        have h1 : (r : ℂ) * (((k.factorial : ℂ)⁻¹) *
            ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
              (((∏ s : Fin k, (gramMatrix ω₀)⁻¹ (I s) (J s) : ℝ) : ℂ)) *
                exteriorPowerToAlt n k a (stdRealBasis n ∘ I) *
                exteriorPowerToAlt n k b (stdRealBasis n ∘ J)) =
            ((k.factorial : ℂ)⁻¹) *
              ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
                (((∏ s : Fin k, (gramMatrix ω₀)⁻¹ (I s) (J s) : ℝ) : ℂ)) *
                  ((r : ℂ) * exteriorPowerToAlt n k a (stdRealBasis n ∘ I)) *
                  exteriorPowerToAlt n k b (stdRealBasis n ∘ J) := by
          rw [← mul_assoc, mul_comm (r : ℂ), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
        simpa [ContinuousAlternatingMap.smul_apply, Complex.real_smul] using h1.symm }
  let rhs : (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] ℂ :=
    ((dualMetricBilin ω₀).exteriorPower k).compr₂ Complex.ofRealCLM.toLinearMap
  suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k (Fin (2 * n) → ℝ)) ?_
  rintro _ ⟨u, rfl⟩
  refine LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k (Fin (2 * n) → ℝ)) ?_
  rintro _ ⟨w, rfl⟩
  change altInner ω₀ k (exteriorPowerToAlt n k (exteriorPower.ιMulti ℝ k u))
      (exteriorPowerToAlt n k (exteriorPower.ιMulti ℝ k w)) =
    (((dualMetricBilin ω₀).exteriorPower k (exteriorPower.ιMulti ℝ k u)
      (exteriorPower.ιMulti ℝ k w) : ℝ) : ℂ)
  rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
  dsimp only [altInner]
  have hfact : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply mul_left_cancel₀ hfact
  rw [← mul_assoc, mul_inv_cancel₀ hfact, one_mul]
  have hval : ∀ (f : Fin k → (Fin (2 * n) → ℝ)) (I : Fin k → Fin (2 * n)),
      exteriorPowerToAlt n k (exteriorPower.ιMulti ℝ k f) (stdRealBasis n ∘ I) =
        ((∑ σ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, f r (I (σ r)) : ℝ) : ℂ) := by
    intro f I
    rw [exteriorPowerToAlt_ιMulti, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hsingle : (realCoordEquiv n).symm (stdRealBasis n (I (σ r))) = Pi.single (I (σ r)) 1 := by
      rw [stdRealBasis_eq_realCoordEquiv_single, ContinuousLinearEquiv.symm_apply_apply]
    change dotProduct (f r) ((realCoordEquiv n).symm (stdRealBasis n (I (σ r)))) = f r (I (σ r))
    rw [hsingle, dotProduct_single, mul_one]
  simp_rw [hval]
  -- Move everything into `ℝ` and evaluate the Cauchy–Binet-style sum!
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hsum_real :
      (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        (∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r)) *
          (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, u r (I (σ r))) *
          (∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin k, w r (J (τ r)))) =
      (k.factorial : ℝ) * (Matrix.of fun i j : Fin k ↦ dualMetricBilin ω₀ (u j) (w i)).det := by
    have hexp : ∀ I J : Fin k → Fin (2 * n),
        (∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r)) *
          (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, u r (I (σ r))) *
          (∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin k, w r (J (τ r))) =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ r : Fin k, u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) (J r) * w (τ⁻¹ r) (J r) := by
      intro I J
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hu_perm : (∏ r : Fin k, u r (I (σ r))) = ∏ r : Fin k, u (σ⁻¹ r) (I r) :=
        Fintype.prod_equiv σ _ _ fun r ↦ by simp
      have hw_perm : (∏ r : Fin k, w r (J (τ r))) = ∏ r : Fin k, w (τ⁻¹ r) (J r) :=
        Fintype.prod_equiv τ _ _ fun r ↦ by simp
      rw [hu_perm, hw_perm]
      have hprod3 :
          (∏ r : Fin k, (gramMatrix ω₀)⁻¹ (I r) (J r)) *
            (∏ r : Fin k, u (σ⁻¹ r) (I r)) * (∏ r : Fin k, w (τ⁻¹ r) (J r)) =
          ∏ r : Fin k, u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) (J r) * w (τ⁻¹ r) (J r) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ by ring
      linear_combination ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) * hprod3
    simp_rw [hexp]
    -- Swap `(I, J)` inside `(σ, τ)` and factor via `Fintype.prod_sum`!
    have hswap :
        (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
          ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ r : Fin k, u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) (J r) * w (τ⁻¹ r) (J r)) =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ r : Fin k, dualMetricBilin ω₀ (u (σ⁻¹ r)) (w (τ⁻¹ r)) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      congr 1
      have hJ : ∀ I : Fin k → Fin (2 * n),
          (∑ J : Fin k → Fin (2 * n),
              ∏ r : Fin k, u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) (J r) * w (τ⁻¹ r) (J r)) =
            ∏ r : Fin k, ∑ j : Fin (2 * n),
              u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) j * w (τ⁻¹ r) j :=
        fun I ↦ (Fintype.prod_sum
          fun r j ↦ u (σ⁻¹ r) (I r) * (gramMatrix ω₀)⁻¹ (I r) j * w (τ⁻¹ r) j).symm
      simp_rw [hJ]
      rw [← Fintype.prod_sum
        fun r i ↦ ∑ j : Fin (2 * n), u (σ⁻¹ r) i * (gramMatrix ω₀)⁻¹ i j * w (τ⁻¹ r) j]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [dualMetricBilin_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    -- Reindex `π := τ⁻¹ * σ` so `u (σ⁻¹ r)` matches `u j` and `w (τ⁻¹ r)` matches `w (π j)`:
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ r : Fin k, dualMetricBilin ω₀ (u (σ⁻¹ r)) (w (τ⁻¹ r))) =
        (Matrix.of fun i j : Fin k ↦ dualMetricBilin ω₀ (u j) (w i)).det := by
      intro σ
      rw [Matrix.det_apply]
      let eτ : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
        (Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulRight σ)
      refine Fintype.sum_equiv eτ _ _ fun τ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
          (Equiv.Perm.sign (eτ τ) : ℝ) := by
        change (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
          (Equiv.Perm.sign (τ⁻¹ * σ) : ℝ)
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]
      have hprod : (∏ r : Fin k, dualMetricBilin ω₀ (u (σ⁻¹ r)) (w (τ⁻¹ r))) =
          ∏ j : Fin k, (Matrix.of fun i j' : Fin k ↦ dualMetricBilin ω₀ (u j') (w i))
            ((eτ τ) j) j := by
        refine Fintype.prod_equiv σ.symm _ _ fun r ↦ ?_
        have h1 : (eτ τ) (σ.symm r) = τ⁻¹ r := by
          change (τ⁻¹ * σ) (σ⁻¹ r) = τ⁻¹ r
          simp
        change dualMetricBilin ω₀ (u (σ⁻¹ r)) (w (τ⁻¹ r)) =
          dualMetricBilin ω₀ (u (σ.symm r)) (w ((eτ τ) (σ.symm r)))
        rw [h1]; rfl
      rw [hsign, hprod]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum_real]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

/-- Evaluating `exteriorPowerToAlt` of a basis exterior power `b.exteriorPower k s` on a basis
tuple `stdRealBasis n ∘ I`: equals `sign(σ)` if `I = f ∘ σ` (where `f = ofFinEmbEquiv.symm s`),
and `0` otherwise. -/
lemma exteriorPowerToAlt_basis_apply {n k : ℕ}
    (s : Set.powersetCard (Fin (2 * n)) k) (I : Fin k → Fin (2 * n)) :
    exteriorPowerToAlt n k ((Pi.basisFun ℝ (Fin (2 * n))).exteriorPower k s)
      (stdRealBasis n ∘ I) =
      if h : ∃ σ : Equiv.Perm (Fin k), I = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ then
        ((Equiv.Perm.sign h.choose : ℤ) : ℂ)
      else 0 := by
  let b := Pi.basisFun ℝ (Fin (2 * n))
  let f : Fin k ↪o Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm s
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPowerToAlt_ιMulti]
  have hmat :
      (Matrix.of fun i j : Fin k ↦
          dotProduct ((Pi.basisFun ℝ (Fin (2 * n)) ∘ Set.powersetCard.ofFinEmbEquiv.symm s) j)
            ((realCoordEquiv n).symm ((stdRealBasis n ∘ I) i))) =
      Matrix.of fun i j : Fin k ↦ if I i = f j then (1 : ℝ) else 0 := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply]
    have hsingle : (realCoordEquiv n).symm (stdRealBasis n (I i)) = Pi.single (I i) 1 := by
      rw [stdRealBasis_eq_realCoordEquiv_single, ContinuousLinearEquiv.symm_apply_apply]
    have hb_eq : Pi.basisFun ℝ (Fin (2 * n)) (f j) = Pi.single (f j) (1 : ℝ) := by
      ext a; simp [Pi.basisFun_apply, Pi.single_apply]
    change dotProduct (Pi.basisFun ℝ (Fin (2 * n)) (f j))
        ((realCoordEquiv n).symm (stdRealBasis n (I i))) = _
    rw [hb_eq, hsingle, single_dotProduct, one_mul, Pi.single_apply]
    by_cases h : I i = f j <;> simp [h, eq_comm]
  rw [hmat]
  change ((Matrix.of fun i j : Fin k ↦ if I i = f j then (1 : ℝ) else 0).det : ℂ) =
    if h : ∃ σ : Equiv.Perm (Fin k), I = f ∘ σ then ((Equiv.Perm.sign h.choose : ℤ) : ℂ) else 0
  by_cases hex : ∃ σ : Equiv.Perm (Fin k), I = f ∘ σ
  · simp only [hex, ↓reduceDIte]
    let σ : Equiv.Perm (Fin k) := hex.choose
    have hI : I = f ∘ σ := hex.choose_spec
    rw [Matrix.det_apply]
    have hsum : (∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ •
        ∏ j : Fin k, (Matrix.of fun i b : Fin k ↦ if I i = f b then (1 : ℝ) else 0) (τ j) j) =
        (Equiv.Perm.sign σ : ℝ) := by
      rw [Finset.sum_eq_single σ⁻¹]
      · rw [Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_inv]
        have hprod1 : (∏ j : Fin k, (if I (σ⁻¹ j) = f j then (1 : ℝ) else 0)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [hI]
        simpa using hprod1
      · intro τ _ hne
        rw [Units.smul_def, zsmul_eq_mul]
        have hex_j : ∃ j : Fin k, σ (τ j) ≠ j := by
          by_contra hall; push Not at hall
          apply hne; apply Equiv.ext; intro j
          exact σ.injective (by simpa using hall j)
        obtain ⟨j, hj⟩ := hex_j
        have h0 : (∏ i : Fin k, (if I (τ i) = f i then (1 : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hI, f.injective.eq_iff, hj])
        simpa using mul_eq_zero_of_right (Equiv.Perm.sign τ : ℝ) h0
      · intro hnot; exact (hnot (Finset.mem_univ σ⁻¹)).elim
    rw [hsum]
    norm_cast
  · simp only [hex, ↓reduceDIte]
    have hmiss : ∃ j : Fin k, f j ∉ Set.range I := by
      by_contra hall; push Not at hall
      have hsub : s.val ⊆ Finset.univ.image I := by
        intro a ha
        obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr ha
        obtain ⟨i, hi⟩ := hall j
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      have hle : (Finset.univ.image I).card ≤ s.val.card := by
        rw [s.prop]; exact (Finset.card_image_le).trans (by simp)
      have hEq : Finset.univ.image I = s.val := (Finset.eq_of_subset_of_card_le hsub hle).symm
      have hinjI : Function.Injective I := by
        have hcardI : (Finset.univ.image I).card = (Finset.univ : Finset (Fin k)).card := by
          rw [hEq, s.prop, Finset.card_univ, Fintype.card_fin]
        have hinjOn := Finset.card_image_iff.mp hcardI
        intro a b hab
        exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hmem : ∀ i : Fin k, I i ∈ Set.range f := fun i ↦
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (I i)).mpr (by
          change I i ∈ s.val
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      let g : Fin k → Fin k := fun i ↦ (hmem i).choose
      have hg_spec : ∀ i, f (g i) = I i := fun i ↦ (hmem i).choose_spec
      have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
        hinjI ((hg_spec i₁).symm.trans (congrArg f h |>.trans (hg_spec i₂)))
      refine hex ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
      funext i; exact (hg_spec i).symm
    obtain ⟨j, hj⟩ := hmiss
    have hcol0 : ∀ i : Fin k,
        (Matrix.of fun a b : Fin k ↦ if I a = f b then (1 : ℝ) else 0) i j = 0 := by
      intro i; simp only [Matrix.of_apply, ite_eq_right_iff]
      intro h; exact (hj ⟨i, h⟩).elim
    rw [Matrix.det_eq_zero_of_column_eq_zero j hcol0, Complex.ofReal_zero]

/-- Every real alternating `k`-form on `Fin n → ℂ` (`conjAltForm η = η`) lies in the range of
`exteriorPowerToAlt n k`. -/
lemma exists_exteriorPowerToAlt_of_real {n k : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (hreal : conjAltForm η = η) :
    ∃ x : ⋀[ℝ]^k (Fin (2 * n) → ℝ), exteriorPowerToAlt n k x = η := by
  let b := Pi.basisFun ℝ (Fin (2 * n))
  let x : ⋀[ℝ]^k (Fin (2 * n) → ℝ) :=
    ∑ s : Set.powersetCard (Fin (2 * n)) k,
      (η (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm s)).re • b.exteriorPower k s
  refine ⟨x, ?_⟩
  apply alt_ext_on_stdRealBasis
  intro I
  rw [map_sum, ContinuousAlternatingMap.sum_apply]
  by_cases hinj : Function.Injective I
  · let sI : Set.powersetCard (Fin (2 * n)) k :=
      ⟨Finset.univ.image I, by
        change (Finset.univ.image I).card = k
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    rw [Finset.sum_eq_single sI]
    · rw [map_smul, ContinuousAlternatingMap.smul_apply, exteriorPowerToAlt_basis_apply]
      have hex : ∃ σ : Equiv.Perm (Fin k),
          I = (Set.powersetCard.ofFinEmbEquiv.symm sI) ∘ σ := by
        have hmem : ∀ i : Fin k, I i ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm sI) :=
          fun i ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sI (I i)).mpr
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        let g : Fin k → Fin k := fun i ↦ (hmem i).choose
        have hg_spec : ∀ i, (Set.powersetCard.ofFinEmbEquiv.symm sI) (g i) = I i :=
          fun i ↦ (hmem i).choose_spec
        have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
          hinj ((hg_spec i₁).symm.trans
            (congrArg (Set.powersetCard.ofFinEmbEquiv.symm sI) h |>.trans (hg_spec i₂)))
        exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
          funext fun i ↦ (hg_spec i).symm⟩
      simp only [hex, ↓reduceDIte]
      have him0 : (η (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI)).im = 0 := by
        have hc := congrArg (fun f : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦
            f (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI)) hreal
        rw [conjAltForm_apply] at hc
        have him := congrArg Complex.im hc
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hreC : ((η (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI)).re : ℂ) =
          η (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI) :=
        Complex.ext rfl (by simp [him0])
      rw [Complex.real_smul, hreC]
      have hI_eq : stdRealBasis n ∘ I =
          (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI) ∘ hex.choose := by
        funext i; exact congrArg (stdRealBasis n) (congrFun hex.choose_spec i)
      rw [hI_eq]
      change η (stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI) *
          ((Equiv.Perm.sign hex.choose : ℤ) : ℂ) =
        η.toAlternatingMap ((stdRealBasis n ∘ Set.powersetCard.ofFinEmbEquiv.symm sI) ∘ hex.choose)
      rw [η.toAlternatingMap.map_perm _ hex.choose, Units.smul_def, zsmul_eq_mul, mul_comm]
      rfl
    · intro s _ hne
      rw [map_smul, ContinuousAlternatingMap.smul_apply, exteriorPowerToAlt_basis_apply]
      have hnot : ¬ ∃ σ : Equiv.Perm (Fin k),
          I = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := by
        rintro ⟨σ, hσ⟩
        apply hne
        apply Subtype.ext
        ext a
        simp only [sI, Finset.mem_image, Finset.mem_univ, true_and]
        have hmem_s : a ∈ s.val ↔ a ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).symm
        rw [hmem_s]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by simp [hσ]⟩
        · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp [hσ]⟩
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_univ sI)).elim
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin k, I i = I j ∧ i ≠ j := by
      by_contra hall; push Not at hall
      exact hinj hall
    rw [η.map_eq_zero_of_eq (stdRealBasis n ∘ I) (congrArg (stdRealBasis n) hij) hne]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply, exteriorPowerToAlt_basis_apply]
    have hnot : ¬ ∃ σ : Equiv.Perm (Fin k),
        I = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := by
      rintro ⟨σ, hσ⟩
      exact hinj (hσ ▸ (Set.powersetCard.ofFinEmbEquiv.symm s).injective.comp σ.injective)
    simp [hnot]

lemma conjAltForm_exteriorPowerToAlt {n k : ℕ} (x : ⋀[ℝ]^k (Fin (2 * n) → ℝ)) :
    conjAltForm (exteriorPowerToAlt n k x) = exteriorPowerToAlt n k x := by
  let S : Submodule ℝ (⋀[ℝ]^k (Fin (2 * n) → ℝ)) :=
    { carrier := {x | conjAltForm (exteriorPowerToAlt n k x) = exteriorPowerToAlt n k x}
      add_mem' := fun {a b} ha hb ↦ by
        change conjAltForm (exteriorPowerToAlt n k (a + b)) = exteriorPowerToAlt n k (a + b)
        change conjAltForm (exteriorPowerToAlt n k a) = exteriorPowerToAlt n k a at ha
        change conjAltForm (exteriorPowerToAlt n k b) = exteriorPowerToAlt n k b at hb
        rw [map_add, map_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ by
        change conjAltForm (exteriorPowerToAlt n k (r • a)) = exteriorPowerToAlt n k (r • a)
        change conjAltForm (exteriorPowerToAlt n k a) = exteriorPowerToAlt n k a at ha
        rw [map_smul, map_smul, ha] }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span ℝ k (Fin (2 * n) → ℝ), Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    ext v
    change star (exteriorPowerToAlt n k (exteriorPower.ιMulti ℝ k u) v) = _
    rw [exteriorPowerToAlt_ιMulti]
    simp
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

/-- Exact compatibility of `altWedge` on `exteriorPowerToAlt` with Mathlib's
`exteriorPower.wedgePairing`! -/
lemma altWedge_exteriorPowerToAlt {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (x : ⋀[ℝ]^k (Fin (2 * n) → ℝ)) (z : ⋀[ℝ]^(2 * n - k) (Fin (2 * n) → ℝ)) :
    let hkl : k + (2 * n - k) = Module.finrank ℝ (Fin (2 * n) → ℝ) := by
      rw [Module.finrank_fin_fun]; omega
    altDomCast (by omega : k + (2 * n - k) = 2 * n)
        (altWedge (exteriorPowerToAlt n k x) (exteriorPowerToAlt n (2 * n - k) z)) =
      (((exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl x z : ℝ) : ℂ)) •
        volForm ω₀ := by
  intro hkl
  let l : ℕ := 2 * n - k
  let b := Pi.basisFun ℝ (Fin (2 * n))
  let lhs : (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] (⋀[ℝ]^l (Fin (2 * n) → ℝ)) →ₗ[ℝ]
      ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) :=
    { toFun := fun a ↦
        { toFun := fun c ↦
            altDomCast (by omega : k + l = 2 * n)
              (altWedge (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c))
          map_add' := fun c₁ c₂ ↦ by rw [map_add, altWedge_add_right, map_add]
          map_smul' := fun r c ↦ by
            rw [map_smul]
            have h1 : altWedge (exteriorPowerToAlt n k a) (r • exteriorPowerToAlt n l c) =
                (r : ℂ) • altWedge (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c) := by
              simpa [Complex.real_smul] using altWedge_smul_right (r : ℂ)
                (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c)
            rw [h1, altDomCast_smul_complex]
            ext v; simp [Complex.real_smul] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun c ↦ by
        change altDomCast (by omega : k + l = 2 * n)
            (altWedge (exteriorPowerToAlt n k (a₁ + a₂)) (exteriorPowerToAlt n l c)) =
          altDomCast (by omega : k + l = 2 * n)
            (altWedge (exteriorPowerToAlt n k a₁) (exteriorPowerToAlt n l c)) +
          altDomCast (by omega : k + l = 2 * n)
            (altWedge (exteriorPowerToAlt n k a₂) (exteriorPowerToAlt n l c))
        rw [map_add, altWedge_add_left, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun c ↦ by
        change altDomCast (by omega : k + l = 2 * n)
            (altWedge (exteriorPowerToAlt n k (r • a)) (exteriorPowerToAlt n l c)) =
          r • altDomCast (by omega : k + l = 2 * n)
            (altWedge (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c))
        rw [map_smul]
        have h1 : altWedge (r • exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c) =
            (r : ℂ) • altWedge (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c) := by
          simpa [Complex.real_smul] using altWedge_smul_left (r : ℂ)
            (exteriorPowerToAlt n k a) (exteriorPowerToAlt n l c)
        rw [h1, altDomCast_smul_complex]
        ext v; simp [Complex.real_smul] }
  let rhs : (⋀[ℝ]^k (Fin (2 * n) → ℝ)) →ₗ[ℝ] (⋀[ℝ]^l (Fin (2 * n) → ℝ)) →ₗ[ℝ]
      ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) :=
    ((exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl).compr₂
      (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (volForm ω₀)))
  have hrhs_apply : ∀ a c, rhs a c =
      (((exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl a c : ℝ) : ℂ)) • volForm ω₀ := by
    intro a c; ext v; simp [rhs, Complex.real_smul]
  rw [← hrhs_apply x z]
  suffices hEq : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun hEq x) z
  refine (b.exteriorPower k).ext fun s ↦ (b.exteriorPower l).ext fun t ↦ ?_
  rw [hrhs_apply]
  apply topAlt_ext_stdRealBasis
  have htop_val : (volTriv ω₀ hreal hJ hpos) b.topVector = (volVal ω₀)⁻¹ := by
    dsimp only [volTriv]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    have huniq_eq :
        ∀ a b : Set.powersetCard (Fin (2 * n)) (Module.finrank ℝ (Fin (2 * n) → ℝ)), a = b :=
      fun a b ↦ Subtype.ext (by
        rw [Finset.eq_univ_of_card a.val (by simp), Finset.eq_univ_of_card b.val (by simp)])
    simp only [Module.Basis.equivFun_apply, LinearEquiv.funUnique_apply, Function.eval,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul, huniq_eq _ ⟨Finset.univ, by simp⟩]
    rw [← (Pi.basisFun ℝ (Fin (2 * n))).topVector_eq_exteriorPower ⟨Finset.univ, by simp⟩,
      Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  have hwp : exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl
      (b.exteriorPower k s) (b.exteriorPower l t) =
      if Disjoint s.val t.val then (Set.powersetCard.sign s : ℝ) * (volVal ω₀)⁻¹ else 0 := by
    have hcard_eq : k + (2 * n - k) = Fintype.card (Fin (2 * n)) := by simp; omega
    dsimp only [l]
    rw [exteriorPower.wedgePairing_eq_apply_topVector_smul (volTriv ω₀ hreal hJ hpos) hkl b]
    simp [-Module.Basis.coe_dualBasis, -exteriorPower.coe_basis, Module.Basis.groupSMul_apply,
      Module.Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := s),
      Set.powersetCard.disjoint_iff_eq_compl hcard_eq, htop_val]
    split_ifs <;> simp [Units.smul_def, zsmul_eq_mul, mul_comm]
  have hvol_reC : ((volVal ω₀ : ℝ) : ℂ) = volForm ω₀ (stdRealBasis n) :=
    Complex.ext rfl (by simp [volForm, (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).1])
  have hRHS_val :
      ((((exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl
          (b.exteriorPower k s) (b.exteriorPower l t) : ℝ) : ℂ)) • volForm ω₀) (stdRealBasis n) =
        if Disjoint s.val t.val then ((Set.powersetCard.sign s : ℤ) : ℂ) else 0 := by
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hwp, ← hvol_reC]
    have hvol_ne : (volVal ω₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2.ne'
    split_ifs
    · push_cast; field_simp [hvol_ne]
    · simp
  rw [hRHS_val]
  change altDomCast (by omega : k + l = 2 * n)
      (altWedge (exteriorPowerToAlt n k (b.exteriorPower k s))
        (exteriorPowerToAlt n l (b.exteriorPower l t))) (stdRealBasis n) = _
  rw [altDomCast_apply]
  have hden : ((k.factorial * l.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero l)
  apply mul_left_cancel₀ hden
  rw [altWedge_eq_perm_sum]
  let e : Fin (k + l) ≃ Fin (2 * n) := finCongr (by omega)
  let fs : Fin k ↪o Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm s
  let ft : Fin l ↪o Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm t
  by_cases hdisj : Disjoint s.val t.val
  · simp only [hdisj, ↓reduceIte]
    let hkl' : k + l = Fintype.card (Fin (2 * n)) := by simp [l]; omega
    have hcard_un : (s.val ∪ t.val) = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_union_of_disjoint hdisj, s.prop, t.prop]; simp [l]; omega)
    let τ₀_fun : Fin (k + l) → Fin (2 * n) := Fin.append fs ft
    have hτ₀_inj : Function.Injective τ₀_fun := by
      intro a b hab
      revert hab
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) a <;>
        refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b
      · intro h; simp only [τ₀_fun, Fin.append_left] at h; rw [fs.injective h]
      · intro h; simp only [τ₀_fun, Fin.append_left, Fin.append_right] at h
        exfalso
        have hs1 : fs i₁ ∈ s.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (fs i₁)).mp ⟨i₁, rfl⟩
        have ht2 : ft j₂ ∈ t.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (ft j₂)).mp ⟨j₂, rfl⟩
        exact Finset.disjoint_left.mp hdisj hs1 (h ▸ ht2)
      · intro h; simp only [τ₀_fun, Fin.append_left, Fin.append_right] at h
        exfalso
        have ht1 : ft j₁ ∈ t.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (ft j₁)).mp ⟨j₁, rfl⟩
        have hs2 : fs i₂ ∈ s.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (fs i₂)).mp ⟨i₂, rfl⟩
        exact Finset.disjoint_left.mp hdisj hs2 (h.symm ▸ ht1)
      · intro h; simp only [τ₀_fun, Fin.append_right] at h; rw [ft.injective h]
    let σ₀ : Equiv.Perm (Fin (2 * n)) :=
      Equiv.ofBijective (τ₀_fun ∘ e.symm)
        (Finite.injective_iff_bijective.mp (hτ₀_inj.comp e.symm.injective))
    have hsign_σ₀ : Equiv.Perm.sign σ₀ = Set.powersetCard.sign s := by
      rw [Set.powersetCard.sign_eq_permOfDisjoint_sign hkl' s t hdisj]
      have hdisj_un : (Set.powersetCard.disjUnion hdisj).val = Finset.univ := by
        simpa [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union] using hcard_un
      have hemb_univ : ∀ x : Fin (k + l),
          Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.disjUnion hdisj) x = e x := by
        let fU : Fin (2 * n) ↪o Fin (2 * n) :=
          (Fin.castOrderIso (by omega : 2 * n = k + l)).toOrderEmbedding.trans
            (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.disjUnion hdisj))
        have hfU_id : ∀ y : Fin (2 * n), fU y = y := by
          have hbi : Function.Bijective fU := Finite.injective_iff_bijective.mp fU.injective
          let isoU : Fin (2 * n) ≃o Fin (2 * n) :=
            { toEquiv := Equiv.ofBijective fU hbi
              map_rel_iff' := fU.map_rel_iff' }
          have hiso : isoU = OrderIso.refl (Fin (2 * n)) := Subsingleton.elim _ _
          intro y
          exact congrArg (fun g : Fin (2 * n) ≃o Fin (2 * n) ↦ g y) hiso
        intro x
        have h := hfU_id (e x)
        have hcast : (Fin.castOrderIso (by omega : 2 * n = k + l)) (e x) = x := by
          ext; dsimp [e]; simp
        simpa [fU, hcast] using h
      have hperm_eq : Equiv.permCongr e (Set.powersetCard.permOfDisjoint hdisj) = σ₀ := by
        apply Equiv.ext; intro y
        change e (Set.powersetCard.permOfDisjoint hdisj (e.symm y)) = τ₀_fun (e.symm y)
        rw [← hemb_univ]
        rcases fin_add_split (e.symm y) with ⟨i, hi⟩ | ⟨j, hj⟩
        · rw [hi]
          let eU := (s.val.disjUnion t.val hdisj).orderIsoOfFin
            (Set.powersetCard.disjUnion hdisj).prop
          let x : ↥(s.val.disjUnion t.val hdisj) :=
            ⟨(s.val.orderIsoOfFin s.prop i).val,
              Finset.mem_disjUnion.mpr (Or.inl (s.val.orderIsoOfFin s.prop i).prop)⟩
          have hL : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.disjUnion hdisj)
              (Set.powersetCard.permOfDisjoint hdisj (Fin.castAdd l i)) =
              (eU (eU.symm x)).val := by
            rw [Set.powersetCard.permOfDisjoint]
            simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
            rfl
          have hR : τ₀_fun (Fin.castAdd l i) = x.val := by
            simp [x, τ₀_fun, fs, Set.powersetCard.ofFinEmbEquiv_symm_apply,
              Finset.orderEmbOfFin, Fin.append_left]
          exact hL.trans ((congrArg Subtype.val (eU.apply_symm_apply x)).trans hR.symm)
        · rw [hj]
          let eU := (s.val.disjUnion t.val hdisj).orderIsoOfFin
            (Set.powersetCard.disjUnion hdisj).prop
          let x : ↥(s.val.disjUnion t.val hdisj) :=
            ⟨(t.val.orderIsoOfFin t.prop j).val,
              Finset.mem_disjUnion.mpr (Or.inr (t.val.orderIsoOfFin t.prop j).prop)⟩
          have hL : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.disjUnion hdisj)
              (Set.powersetCard.permOfDisjoint hdisj (Fin.natAdd k j)) =
              (eU (eU.symm x)).val := by
            rw [Set.powersetCard.permOfDisjoint]
            simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
            rfl
          have hR : τ₀_fun (Fin.natAdd k j) = x.val := by
            simp [x, τ₀_fun, ft, Set.powersetCard.ofFinEmbEquiv_symm_apply,
              Finset.orderEmbOfFin, Fin.append_right]
          exact hL.trans ((congrArg Subtype.val (eU.apply_symm_apply x)).trans hR.symm)
      rw [← hperm_eq, Equiv.Perm.sign_permCongr]
    let mkTau : Equiv.Perm (Fin k) × Equiv.Perm (Fin l) → Equiv.Perm (Fin (k + l)) :=
      fun p ↦ Equiv.permCongr e.symm σ₀ *
        { toFun := Fin.addCases (fun i ↦ Fin.castAdd l (p.1 i)) (fun j ↦ Fin.natAdd k (p.2 j))
          invFun := Fin.addCases (fun i ↦ Fin.castAdd l (p.1.symm i))
            (fun j ↦ Fin.natAdd k (p.2.symm j))
          left_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp
          right_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp }
    have hmk_inj : Function.Injective mkTau := by
      intro p₁ p₂ hEq
      have h1 := mul_left_cancel hEq
      ext i
      · have hi := congrArg (fun τ : Equiv.Perm (Fin (k + l)) ↦ τ (Fin.castAdd l i)) h1
        simp only [Equiv.coe_fn_mk, Fin.addCases_left] at hi
        exact by simpa using congrArg Fin.val hi
      · have hj := congrArg (fun τ : Equiv.Perm (Fin (k + l)) ↦ τ (Fin.natAdd k i)) h1
        simp only [Equiv.coe_fn_mk, Fin.addCases_right] at hj
        have hv := congrArg Fin.val hj; simp only [Fin.val_natAdd] at hv; omega
    let good : Finset (Equiv.Perm (Fin (k + l))) := Finset.univ.image mkTau
    have hsub :
        (∑ τ : Equiv.Perm (Fin (k + l)),
          (Equiv.Perm.sign τ : ℤ) •
            (exteriorPowerToAlt n k (b.exteriorPower k s)
                (fun i : Fin k ↦ (stdRealBasis n ∘ e) (τ (Fin.castAdd l i))) *
              exteriorPowerToAlt n l (b.exteriorPower l t)
                (fun j : Fin l ↦ (stdRealBasis n ∘ e) (τ (Fin.natAdd k j))))) =
        ∑ τ ∈ good,
          (Equiv.Perm.sign τ : ℤ) •
            (exteriorPowerToAlt n k (b.exteriorPower k s)
                (fun i : Fin k ↦ (stdRealBasis n ∘ e) (τ (Fin.castAdd l i))) *
              exteriorPowerToAlt n l (b.exteriorPower l t)
                (fun j : Fin l ↦ (stdRealBasis n ∘ e) (τ (Fin.natAdd k j)))) := by
      rw [← Finset.sum_subset (Finset.subset_univ good)]
      intro τ _ hnot
      change (Equiv.Perm.sign τ : ℤ) •
        (exteriorPowerToAlt n k (b.exteriorPower k s)
            (stdRealBasis n ∘ fun i : Fin k ↦ e (τ (Fin.castAdd l i))) *
          exteriorPowerToAlt n l (b.exteriorPower l t)
            (stdRealBasis n ∘ fun j : Fin l ↦ e (τ (Fin.natAdd k j)))) = 0
      rw [exteriorPowerToAlt_basis_apply, exteriorPowerToAlt_basis_apply]
      split_ifs with h1 h2
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨(h1.choose, h2.choose), Finset.mem_univ _, ?_⟩
        apply Equiv.ext; intro x
        apply e.injective
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
        · simp only [mkTau, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
            Equiv.coe_fn_mk, Fin.addCases_left, Equiv.apply_symm_apply]
          simpa [σ₀, τ₀_fun, Fin.append_left] using (congrFun h1.choose_spec i).symm
        · simp only [mkTau, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
            Equiv.coe_fn_mk, Fin.addCases_right, Equiv.apply_symm_apply]
          simpa [σ₀, τ₀_fun, Fin.append_right] using (congrFun h2.choose_spec j).symm
      · simp
      · simp
      · simp
    rw [hsub, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hmk_inj h)]
    have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
        (Equiv.Perm.sign (mkTau p) : ℤ) •
          (exteriorPowerToAlt n k (b.exteriorPower k s)
              (fun i : Fin k ↦ (stdRealBasis n ∘ e) (mkTau p (Fin.castAdd l i))) *
            exteriorPowerToAlt n l (b.exteriorPower l t)
              (fun j : Fin l ↦ (stdRealBasis n ∘ e) (mkTau p (Fin.natAdd k j)))) =
        ((Set.powersetCard.sign s : ℤ) : ℂ) := by
      rintro ⟨π₁, π₂⟩
      have harg1 : (fun i : Fin k ↦ e (mkTau (π₁, π₂) (Fin.castAdd l i))) = fs ∘ π₁ := by
        funext i
        simp only [mkTau, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
          Equiv.coe_fn_mk, Fin.addCases_left, Equiv.apply_symm_apply]
        simp [σ₀, τ₀_fun, Fin.append_left]
      have harg2 : (fun j : Fin l ↦ e (mkTau (π₁, π₂) (Fin.natAdd k j))) = ft ∘ π₂ := by
        funext j
        simp only [mkTau, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
          Equiv.coe_fn_mk, Fin.addCases_right, Equiv.apply_symm_apply]
        simp [σ₀, τ₀_fun, Fin.append_right]
      have h1_val : exteriorPowerToAlt n k (b.exteriorPower k s)
          (fun i : Fin k ↦ (stdRealBasis n ∘ e) (mkTau (π₁, π₂) (Fin.castAdd l i))) =
          ((Equiv.Perm.sign π₁ : ℤ) : ℂ) := by
        change exteriorPowerToAlt n k (b.exteriorPower k s)
          (stdRealBasis n ∘ fun i ↦ e (mkTau (π₁, π₂) (Fin.castAdd l i))) = _
        rw [harg1, exteriorPowerToAlt_basis_apply]
        have hex : ∃ σ : Equiv.Perm (Fin k),
            fs ∘ π₁ = (Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ := ⟨π₁, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hch : hex.choose = π₁ := by
          apply Equiv.ext; intro i
          exact fs.injective (congrFun hex.choose_spec i).symm
        rw [hch]
      have h2_val : exteriorPowerToAlt n l (b.exteriorPower l t)
          (fun j : Fin l ↦ (stdRealBasis n ∘ e) (mkTau (π₁, π₂) (Fin.natAdd k j))) =
          ((Equiv.Perm.sign π₂ : ℤ) : ℂ) := by
        change exteriorPowerToAlt n l (b.exteriorPower l t)
          (stdRealBasis n ∘ fun j ↦ e (mkTau (π₁, π₂) (Fin.natAdd k j))) = _
        rw [harg2, exteriorPowerToAlt_basis_apply]
        have hex : ∃ σ : Equiv.Perm (Fin l),
            ft ∘ π₂ = (Set.powersetCard.ofFinEmbEquiv.symm t) ∘ σ := ⟨π₂, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hch : hex.choose = π₂ := by
          apply Equiv.ext; intro j
          exact ft.injective (congrFun hex.choose_spec j).symm
        rw [hch]
      have hsign_mk : Equiv.Perm.sign (mkTau (π₁, π₂)) =
          Set.powersetCard.sign s * Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ := by
        dsimp [mkTau]
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, hsign_σ₀]
        let pSum : Equiv.Perm (Fin (k + l)) :=
          Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr π₁ π₂)
        have hdiag_eq :
            ({ toFun := Fin.addCases (fun i ↦ Fin.castAdd l (π₁ i)) (fun j ↦ Fin.natAdd k (π₂ j))
               invFun := Fin.addCases (fun i ↦ Fin.castAdd l (π₁.symm i))
                 (fun j ↦ Fin.natAdd k (π₂.symm j))
               left_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp
               right_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp } :
              Equiv.Perm (Fin (k + l))) = pSum := by
          ext x
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
          · simp [pSum, Equiv.permCongr_apply]
          · simp [pSum, Equiv.permCongr_apply]
        rw [hdiag_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, mul_assoc]
      rw [h1_val, h2_val, hsign_mk]
      have hsq1 : ((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₁ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
      have hsq2 : ((Equiv.Perm.sign π₂ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> simp [h]
      simp only [Units.val_mul, zsmul_eq_mul, Int.cast_mul]
      calc
        ((Set.powersetCard.sign s : ℤ) : ℂ) * ((Equiv.Perm.sign π₁ : ℤ) : ℂ) *
            ((Equiv.Perm.sign π₂ : ℤ) : ℂ) *
            (((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ))
          = ((Set.powersetCard.sign s : ℤ) : ℂ) *
              (((Equiv.Perm.sign π₁ : ℤ) : ℂ) * ((Equiv.Perm.sign π₁ : ℤ) : ℂ)) *
              (((Equiv.Perm.sign π₂ : ℤ) : ℂ) * ((Equiv.Perm.sign π₂ : ℤ) : ℂ)) := by ring
        _ = ((Set.powersetCard.sign s : ℤ) : ℂ) := by rw [hsq1, hsq2, mul_one, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  · simp only [hdisj, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    change (Equiv.Perm.sign τ : ℤ) •
      (exteriorPowerToAlt n k (b.exteriorPower k s)
          (stdRealBasis n ∘ fun i : Fin k ↦ e (τ (Fin.castAdd l i))) *
        exteriorPowerToAlt n l (b.exteriorPower l t)
          (stdRealBasis n ∘ fun j : Fin l ↦ e (τ (Fin.natAdd k j)))) = 0
    rw [exteriorPowerToAlt_basis_apply, exteriorPowerToAlt_basis_apply]
    split_ifs with h1 h2
    · exfalso; apply hdisj
      rw [Finset.disjoint_left]
      intro a ha_s ha_t
      obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr ha_s
      obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t a).mpr ha_t
      have he1 : e (τ (Fin.castAdd l (h1.choose.symm i))) = a := by
        simpa [fs, hi] using congrFun h1.choose_spec (h1.choose.symm i)
      have he2 : e (τ (Fin.natAdd k (h2.choose.symm j))) = a := by
        simpa [ft, hj] using congrFun h2.choose_spec (h2.choose.symm j)
      have hEq := τ.injective (e.injective (he1.trans he2.symm))
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · simp
    · simp
    · simp

/-- **EXACT BRIDGE TO MATHLIB4's `exteriorPower.hodgeStar`**:
for EVERY real Kähler-positive `(1, 1)`-form `ω₀` on `ℂ^n`, EVERY degree `k ≤ 2 * n`, and EVERY
`x ∈ ⋀[ℝ]^k (Fin (2 * n) → ℝ)`, our smooth coordinate-free `altHodgeStar` matches Mathlib's
`exteriorPower.hodgeStar` **literally on the nose (factor `+1`)**! -/
theorem altHodgeStar_eq_mathlib_exteriorPower_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (x : ⋀[ℝ]^k (Fin (2 * n) → ℝ)) :
    let hkl : k + (2 * n - k) = Module.finrank ℝ (Fin (2 * n) → ℝ) := by
      rw [Module.finrank_fin_fun]; omega
    altHodgeStar hk ω₀ (exteriorPowerToAlt n k x) =
      exteriorPowerToAlt n (2 * n - k)
        (exteriorPower.hodgeStar (dualMetricBilin ω₀)
          (dualMetricBilin_bijective ω₀ hreal hJ hpos)
          (volTriv ω₀ hreal hJ hpos) hkl x) := by
  intro hkl
  let l : ℕ := 2 * n - k
  let y : ⋀[ℝ]^l (Fin (2 * n) → ℝ) :=
    exteriorPower.hodgeStar (dualMetricBilin ω₀) (dualMetricBilin_bijective ω₀ hreal hJ hpos)
      (volTriv ω₀ hreal hJ hpos) hkl x
  let δ : (Fin n → ℂ) [⋀^Fin l]→L[ℝ] ℂ :=
    altHodgeStar hk ω₀ (exteriorPowerToAlt n k x) - exteriorPowerToAlt n l y
  have hδ_real : conjAltForm δ = δ := by
    dsimp [δ]
    rw [map_sub, ← altHodgeStar_conj hk ω₀ hreal, conjAltForm_exteriorPowerToAlt,
      conjAltForm_exteriorPowerToAlt]
  have horth : ∀ z : ⋀[ℝ]^l (Fin (2 * n) → ℝ),
      altInner ω₀ l (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x)) (exteriorPowerToAlt n l z) =
        altInner ω₀ l (exteriorPowerToAlt n l y) (exteriorPowerToAlt n l z) := by
    intro z
    rw [altInner_exteriorPowerToAlt ω₀ y z]
    have hmathlib : (dualMetricBilin ω₀).exteriorPower l y z =
        exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl x z := by
      let eB : ⋀[ℝ]^l (Fin (2 * n) → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^l (Fin (2 * n) → ℝ)) :=
        LinearEquiv.ofBijective ((dualMetricBilin ω₀).exteriorPower l)
          ((dualMetricBilin ω₀).bijective_exteriorPower l
            (dualMetricBilin_bijective ω₀ hreal hJ hpos))
      have hfn : (dualMetricBilin ω₀).exteriorPower l y =
          exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl x := by
        change eB (eB.symm (exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl x)) = _
        exact eB.apply_symm_apply _
      exact LinearMap.congr_fun hfn z
    rw [hmathlib]
    have hvol_eq :
        altInner ω₀ l (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x)) (exteriorPowerToAlt n l z) •
            volForm ω₀ =
          (((exteriorPower.wedgePairing (volTriv ω₀ hreal hJ hpos) hkl x z : ℝ) : ℂ)) •
            volForm ω₀ := by
      rw [altInner_symm ω₀ hreal hJ hpos,
        ← altWedge_hodgeStar (Nat.sub_le (2 * n) k) ω₀ hreal hJ hpos
            (exteriorPowerToAlt n l z) (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x))]
      have hstar2 := altHodgeStar_hodgeStar hk ω₀ hreal hJ hpos (exteriorPowerToAlt n k x)
      have hcast_eq : altHodgeStar (Nat.sub_le (2 * n) k) ω₀
            (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x)) =
          altDomCast (by omega : k = 2 * n - l) (((-1 : ℂ) ^ k) • exteriorPowerToAlt n k x) := by
        rw [← hstar2]; ext v; rfl
      have hsw :
          altDomCast (by omega : l + (2 * n - l) = 2 * n)
              (altWedge (exteriorPowerToAlt n l z)
                (altHodgeStar (Nat.sub_le (2 * n) k) ω₀
                  (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x)))) =
            ((-1 : ℂ) ^ k) •
              altDomCast (by omega : k + l = 2 * n)
                (altDomCast (Nat.add_comm l k)
                  (altWedge (exteriorPowerToAlt n l z) (exteriorPowerToAlt n k x))) := by
        rw [hcast_eq, altDomCast_smul_complex, altWedge_smul_right, altDomCast_smul_complex]
        congr 1
        ext v
        have hden_lk : ((l.factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero l) (Nat.factorial_ne_zero k)
        apply mul_left_cancel₀ hden_lk
        have hfac : ((l.factorial * (2 * n - l).factorial : ℕ) : ℂ) =
            ((l.factorial * k.factorial : ℕ) : ℂ) := by
          have hk' : 2 * n - l = k := by omega
          rw [hk']
        simp only [altDomCast_apply]
        rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
        refine Fintype.sum_equiv (Equiv.permCongr
            (finCongr (by omega : l + (2 * n - l) = l + k))) _ _ fun τ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]
        congr 1
      rw [hsw, altWedge_comm (exteriorPowerToAlt n k x) (exteriorPowerToAlt n l z),
        altDomCast_smul_complex, smul_smul,
        altWedge_exteriorPowerToAlt hk ω₀ hreal hJ hpos x z, smul_smul]
      congr 1
      have heven : Even (k + k * l) := by
        rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · refine ⟨t + t * l, ?_⟩; subst ht; ring
        · refine ⟨k * (n - t), ?_⟩
          have h1' : k + k * l = k * (l + 1) := by ring
          rw [h1', show l + 1 = 2 * (n - t) by omega]; ring
      have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k * l) = 1 := by
        rw [← pow_add]; exact heven.neg_one_pow
      rw [hpow, one_mul]
    have heval := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ f (stdRealBasis n)) hvol_eq
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at heval
    have hvol_ne : volForm ω₀ (stdRealBasis n) ≠ 0 := by
      intro h0
      have hpos_v := (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2
      change 0 < (volForm ω₀ (stdRealBasis n)).re at hpos_v
      rw [h0, Complex.zero_re] at hpos_v; exact lt_irrefl 0 hpos_v
    exact mul_right_cancel₀ hvol_ne heval
  obtain ⟨zδ, hzδ⟩ := exists_exteriorPowerToAlt_of_real δ hδ_real
  have hinner0 : altInner ω₀ l δ (conjAltForm δ) = 0 := by
    rw [hδ_real]
    have hsub_inner :
        altInner ω₀ l δ (exteriorPowerToAlt n l zδ) =
          altInner ω₀ l (altHodgeStar hk ω₀ (exteriorPowerToAlt n k x))
            (exteriorPowerToAlt n l zδ) -
          altInner ω₀ l (exteriorPowerToAlt n l y) (exteriorPowerToAlt n l zδ) := by
      dsimp only [altInner, δ]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp only [ContinuousAlternatingMap.sub_apply]; ring
    conv_lhs => arg 4; rw [← hzδ]
    rw [hsub_inner, horth zδ, sub_self]
  have hδ0 : δ = 0 := by
    by_contra hne
    have hpos_δ := (altInner_self_nonneg_and_pos ω₀ hreal hJ hpos δ).2.2 hne
    rw [hinner0, Complex.zero_re] at hpos_δ
    exact lt_irrefl 0 hpos_δ
  exact sub_eq_zero.mp hδ0

-- === SECTION 4: Global Kähler Metric, Global ⋆, and Hermitian L² Inner Product ===

/-- **Global Kähler Manifold Metric** on a complex `n`-manifold `M`:
a closed, real, `(1, 1)`-type, strictly Kähler-positive global `2`-form `ω ∈ Ω^{1,1}(M)`. -/
structure KahlerManifoldMetric (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] where
  /-- Global Kähler `(1, 1)`-form `ω`. -/
  kahlerForm : SmoothDifferentialForm n M 2
  /-- Closedness `d ω = 0`. -/
  closed : globalExtDeriv n M 2 kahlerForm = 0
  /-- Reality `(ω(u, v)).im = 0` in every chart. -/
  real : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    (w u v : Fin n → ℂ), (kahlerForm.inChart e he w ![u, v]).im = 0
  /-- `(1, 1)`-bidegree invariance (`ω(i u, i v) = ω(u, v)`). -/
  oneOne : kahlerForm ∈ OneOneForms n M
  /-- Strict pointwise Kähler positivity `0 < (ω(u, i u)).re` for `u ≠ 0` on `e.target`. -/
  pos : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ}, w ∈ e.target → ∀ (u : Fin n → ℂ), u ≠ 0 →
    0 < (kahlerForm.inChart e he w ![u, Complex.I • u]).re

/-- **Canonical Fubini–Study Kähler Metric** on `ℙ^N_ℂ(ℂ)` (ZERO free fields!). -/
def fubiniStudyKahlerMetric (N : ℕ) :
    KahlerManifoldMetric N (ComplexPoints (projSpaceToSpecC.{u} N)) where
  kahlerForm := fubiniStudyGlobalForm.{u} N
  closed := globalExtDeriv_fubiniStudyGlobalForm.{u} N
  real e he w u v := by
    change (fubiniStudyAltForm w ![u, v]).im = 0
    rw [fubiniStudyAltForm_apply]
    exact fubiniStudyKahlerForm_im_eq_zero w u v
  oneOne := fubiniStudyGlobalForm_mem_oneOneForms.{u} N
  pos e he {w} _ u hu := fubiniStudyGlobalForm_kahlerPos.{u} N e he w hu

/-- **Canonical Induced Kähler Metric** on EVERY complex manifold `M` holomorphically immersed into
`ℙ^N_ℂ(ℂ)` (ZERO free fields!). -/
def HolomorphicImmersion.inducedKahlerMetric {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{u} N))) :
    KahlerManifoldMetric n M where
  kahlerForm := ι.inducedKahlerForm
  closed := ι.inducedKahlerForm_closed
  real e he w u v := by
    by_cases hw : w ∈ e.target
    · let e₂ := chartAt (Fin N → ℂ) (ι.toFun (e.symm w))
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
    · rw [ι.inducedKahlerForm.zero_outside e he w hw]; rfl
  oneOne := ι.inducedKahlerForm_mem_oneOneForms
  pos e he {w} hw u hu := ι.inducedKahlerForm_kahlerPos e he hw hu

/-- Smoothness helper: for any `C^ω` `2`-form `ω` with positive Gram determinant on `s`, each entry
`(gramMatrix (ω w))⁻¹ i j` is `ContDiffOn ℝ ω` on `s`! -/
lemma contDiffOn_gramMatrix_inv_entry {n : ℕ} {s : Set (Fin n → ℂ)}
    {ωf : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ}
    (hω : ContDiffOn ℝ ω ωf s)
    (hdet : ∀ w ∈ s, (gramMatrix (ωf w)).det ≠ 0)
    (i j : Fin (2 * n)) :
    ContDiffOn ℝ ω (fun w ↦ (gramMatrix (ωf w))⁻¹ i j) s := by
  have hentry : ∀ a b : Fin (2 * n), ContDiffOn ℝ ω (fun w ↦ gramMatrix (ωf w) a b) s := by
    intro a b
    let ev : ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
        ![stdRealBasis n a, Complex.I • stdRealBasis n b]
    have hfun : (fun w ↦ gramMatrix (ωf w) a b) = (Complex.reCLM.comp ev) ∘ ωf := rfl
    rw [hfun]
    exact (Complex.reCLM.comp ev).contDiff.comp_contDiffOn hω
  have hdet_cd : ∀ (M : (Fin n → ℂ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
      (∀ a b, ContDiffOn ℝ ω (fun w ↦ M w a b) s) →
      ContDiffOn ℝ ω (fun w ↦ (M w).det) s := by
    intro M hM
    have heq : (fun w ↦ (M w).det) =
        fun w ↦ ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin (2 * n), M w (σ a) a := by
      funext w
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ ↦
      contDiffOn_const.mul (contDiffOn_prod (t := Finset.univ) fun a _ ↦ hM (σ a) a)
  have hdetG : ContDiffOn ℝ ω (fun w ↦ (gramMatrix (ωf w)).det) s :=
    hdet_cd (fun w ↦ gramMatrix (ωf w)) hentry
  have hadj : ContDiffOn ℝ ω (fun w ↦ (gramMatrix (ωf w)).adjugate i j) s := by
    have heq : (fun w ↦ (gramMatrix (ωf w)).adjugate i j) =
        fun w ↦ ((gramMatrix (ωf w)).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext w; exact Matrix.adjugate_apply (gramMatrix (ωf w)) i j
    rw [heq]
    refine hdet_cd _ fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha
      have hconst : (fun w ↦ ((gramMatrix (ωf w)).updateRow a (Pi.single i (1 : ℝ))) a b) =
          fun _ : Fin n → ℂ ↦ (Pi.single i (1 : ℝ) : Fin (2 * n) → ℝ) b := by
        funext w; simp [Matrix.updateRow_self]
      rw [hconst]; exact contDiffOn_const
    · have hne : (fun w ↦ ((gramMatrix (ωf w)).updateRow j (Pi.single i (1 : ℝ))) a b) =
          fun w ↦ gramMatrix (ωf w) a b := by funext w; simp [Matrix.updateRow_ne ha]
      rw [hne]; exact hentry a b
  have hinv_eq : ∀ w ∈ s, (gramMatrix (ωf w))⁻¹ i j =
      ((gramMatrix (ωf w)).det)⁻¹ * (gramMatrix (ωf w)).adjugate i j := by
    intro w _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdetG.inv hdet).mul hadj).congr hinv_eq

/-- Continuous linear map wrapper for `altFixFirst` (giving `ContDiff ℝ ω` for free!). -/
def altFixFirstCLM {n k : ℕ} (hk : k ≤ 2 * n) (u : Fin k → Fin n → ℂ) :
    ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun Ω ↦ altFixFirst hk Ω u
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    (∏ r : Fin k, ‖u r‖)
    fun Ω ↦ by
      change ‖altFixFirst hk Ω u‖ ≤ (∏ r : Fin k, ‖u r‖) * ‖Ω‖
      refine ContinuousAlternatingMap.opNorm_le_bound _
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg Ω)) fun v ↦ ?_
      rw [altFixFirst_apply]
      let e : Fin (k + (2 * n - k)) ≃ Fin (2 * n) := finCongr (by omega)
      have hprod :
          ∏ m : Fin (2 * n), ‖(Fin.append u v ∘ e.symm) m‖ =
            (∏ r : Fin k, ‖u r‖) * ∏ s : Fin (2 * n - k), ‖v s‖ := by
        rw [← Fintype.prod_equiv e (fun x ↦ ‖(Fin.append u v ∘ e.symm) (e x)‖)
            (fun m ↦ ‖(Fin.append u v ∘ e.symm) m‖) (fun _ ↦ rfl), Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun r _ ↦ by simp [Fin.append_left]
        · refine Finset.prod_congr rfl fun s _ ↦ by simp [Fin.append_right]
      calc
        ‖Ω (Fin.append u v ∘ e.symm)‖
          ≤ ‖Ω‖ * ∏ m : Fin (2 * n), ‖(Fin.append u v ∘ e.symm) m‖ := Ω.le_opNorm _
        _ = ‖Ω‖ * ((∏ r : Fin k, ‖u r‖) * ∏ s : Fin (2 * n - k), ‖v s‖) := by rw [hprod]
        _ = (∏ r : Fin k, ‖u r‖) * ‖Ω‖ * ∏ s : Fin (2 * n - k), ‖v s‖ := by ring

/-- **Global Smooth Hodge Star `⋆ : Ω^k(M) →ₗ[ℂ] Ω^{2n - k}(M)`** on ANY complex manifold `M`
equipped with a `KahlerManifoldMetric n M`! -/
def globalHodgeStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M k →ₗ[ℂ] SmoothDifferentialForm n M (2 * n - k) := by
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
                ContDiffOn ℝ ω (fun w ↦ volForm (g.kahlerForm.inChart e he w)) e.target := by
              have hfun : ∀ w ∈ e.target, volForm (g.kahlerForm.inChart e he w) =
                  (((n.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm n).inChart e he w := by
                intro w hw
                dsimp [volForm]
                rw [globalTwoFormPower_inChart_of_mem _ n e he hw]
              exact ((((n.factorial : ℂ)⁻¹) •
                  globalTwoFormPower g.kahlerForm n).contDiffOn e he).congr hfun
            have hdet_ne : ∀ w ∈ e.target, (gramMatrix (g.kahlerForm.inChart e he w)).det ≠ 0 :=
              fun w hw ↦
                (det_gramMatrix_pos _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)).ne'
            have hraw : ContDiffOn ℝ ω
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
              have hsc : ContDiffOn ℝ ω
                  (fun w ↦ (((∏ r : Fin k,
                      (gramMatrix (g.kahlerForm.inChart e he w))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
                      (β.inChart e he w (stdRealBasis n ∘ I))) e.target := by
                refine ContDiffOn.mul ?_ ?_
                · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
                    (contDiffOn_prod (t := Finset.univ) fun r _ ↦
                      contDiffOn_gramMatrix_inv_entry hω hdet_ne (I r) (J r))
                · exact (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
                    (stdRealBasis n ∘ I)).contDiff.comp_contDiffOn hβ
              have hff : ContDiffOn ℝ ω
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

lemma globalHodgeStar_inChart_of_mem {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (globalHodgeStar g k β).inChart e he w =
      altHodgeStar hk (g.kahlerForm.inChart e he w) (β.inChart e he w) := by
  classical
  dsimp only [globalHodgeStar]
  simp only [hk, ↓reduceDIte]
  change (if w ∈ e.target then _ else 0) = _
  simp [hw]

/-- Every global smooth `k`-form on a complex `n`-manifold vanishes when `2 * n < k`! -/
lemma smoothDifferentialForm_eq_zero_of_gt {n k : ℕ} (hk : 2 * n < k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) : α = 0 := by
  ext e he w v
  rw [alt_eq_zero_of_gt_two_mul hk (α.inChart e he w)]
  rfl

/-- **Reality of Global Hodge Star**: `⋆(conj β) = conj(⋆ β)`. -/
theorem globalHodgeStar_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M k) :
    globalHodgeStar g k (conjForm n M k β) = conjForm n M (2 * n - k) (globalHodgeStar g k β) := by
  by_cases hk : k ≤ 2 * n
  · ext e he w v
    by_cases hw : w ∈ e.target
    · rw [globalHodgeStar_inChart_of_mem hk g _ e he hw, conjForm_inChart, conjForm_inChart,
        globalHodgeStar_inChart_of_mem hk g β e he hw, altHodgeStar_conj hk _ (g.real e he w)]
    · rw [(globalHodgeStar g k (conjForm n M k β)).zero_outside e he w hw,
        (conjForm n M (2 * n - k) (globalHodgeStar g k β)).zero_outside e he w hw]
  · have hgt : 2 * n < k := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero, map_zero, map_zero]

/-- **Global Hodge Star Involution Law**: `⋆(⋆ β) = (-1)^k • β` for all `k ≤ 2 * n`! -/
theorem globalHodgeStar_hodgeStar {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M k) :
    SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)
        (globalHodgeStar g (2 * n - k) (globalHodgeStar g k β)) =
      ((-1 : ℂ) ^ k) • β := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [SmoothDifferentialForm.inChart_castDeg, SmoothDifferentialForm.inChart_smul,
      globalHodgeStar_inChart_of_mem (Nat.sub_le (2 * n) k) g _ e he hw,
      globalHodgeStar_inChart_of_mem hk g β e he hw,
      altHodgeStar_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
  · rw [(SmoothDifferentialForm.castDeg _ _).zero_outside e he w hw,
      (((-1 : ℂ) ^ k) • β).zero_outside e he w hw]

/-- **Global Hodge Star Bidegree Law**: `⋆` maps `Ω^{p, k - p}(M)` into
`Ω^{n - (k - p), n - p}(M)`! -/
theorem globalHodgeStar_mem_bidegreeForms {n k p : ℕ} (hk : k ≤ 2 * n) (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : SmoothDifferentialForm n M k}
    (hβ : β ∈ BidegreeForms n M k p) :
    globalHodgeStar g k β ∈ BidegreeForms n M (2 * n - k) (n - (k - p)) := by
  by_cases hbound : p ≤ n ∧ k - p ≤ n
  · rw [mem_bidegreeForms_iff_z_smul (by omega : n - (k - p) ≤ 2 * n - k)]
    have hβz := (mem_bidegreeForms_iff_z_smul hp).mp hβ
    intro e he w z v
    by_cases hw : w ∈ e.target
    · rw [globalHodgeStar_inChart_of_mem hk g β e he hw]
      have hexp : 2 * n - k - (n - (k - p)) = n - p := by omega
      rw [hexp]
      exact altHodgeStar_bidegree_z_smul hk hp hbound.1 hbound.2
        (g.kahlerForm.inChart e he w) (g.real e he w) (g.oneOne e he w) (g.pos e he hw)
        (β.inChart e he w) (hβz e he w) z v
    · rw [(globalHodgeStar g k β).zero_outside e he w hw]
      simp
  · have hgt : n < p ∨ n < k - p := by omega
    have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k) (p := p) hgt
    rw [hbot, Submodule.mem_bot] at hβ
    rw [hβ, map_zero]
    exact Submodule.zero_mem _

/-- **Global Kähler Power Hodge Star Law**: `⋆(ω^m / m!) = ω^{n-m} / (n-m)!` on ANY Kähler
manifold `(M, g)` for ALL `m ≤ n`! -/
theorem globalHodgeStar_kahlerPower {n m : ℕ} (hm : m ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    SmoothDifferentialForm.castDeg (by omega : 2 * n - 2 * m = 2 * (n - m))
        (globalHodgeStar g (2 * m) (((m.factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm m)) =
      (((n - m).factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm (n - m) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [SmoothDifferentialForm.inChart_castDeg,
      globalHodgeStar_inChart_of_mem (by omega : 2 * m ≤ 2 * n) g _ e he hw,
      SmoothDifferentialForm.inChart_smul, SmoothDifferentialForm.inChart_smul,
      globalTwoFormPower_inChart_of_mem g.kahlerForm m e he hw,
      globalTwoFormPower_inChart_of_mem g.kahlerForm (n - m) e he hw,
      altHodgeStar_kahlerPower hm _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
  · rw [(SmoothDifferentialForm.castDeg _ _).zero_outside e he w hw,
      ((((n - m).factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm (n - m)).zero_outside
        e he w hw]

/-- **Global Hermitian `L²` Inner Product** `⟨α, β⟩_{L²} := ∫_M α ∧ ⋆(conj β)` on smooth
differential `k`-forms over ANY compact Hausdorff Kähler manifold `(M, g)`! -/
def formL2Inner {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    (α β : SmoothDifferentialForm n M k) : ℂ :=
  if hk : k ≤ 2 * n then
    smoothManifoldIntegral n M
      (SmoothDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
        (globalWedge n M k (2 * n - k) α (globalHodgeStar g k (conjForm n M k β))))
  else 0

lemma formL2Inner_of_le {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β : SmoothDifferentialForm n M k) :
    formL2Inner g k α β =
      smoothManifoldIntegral n M
        (SmoothDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
          (globalWedge n M k (2 * n - k) α (globalHodgeStar g k (conjForm n M k β)))) := by
  simp only [formL2Inner, hk, ↓reduceDIte]

lemma formL2Inner_add_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α₁ α₂ β : SmoothDifferentialForm n M k) :
    formL2Inner g k (α₁ + α₂) β = formL2Inner g k α₁ β + formL2Inner g k α₂ β := by
  dsimp only [formL2Inner]
  split_ifs <;> simp

lemma formL2Inner_smul_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (c : ℂ) (α β : SmoothDifferentialForm n M k) :
    formL2Inner g k (c • α) β = c * formL2Inner g k α β := by
  dsimp only [formL2Inner]
  split_ifs <;> simp

lemma formL2Inner_add_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β₁ β₂ : SmoothDifferentialForm n M k) :
    formL2Inner g k α (β₁ + β₂) = formL2Inner g k α β₁ + formL2Inner g k α β₂ := by
  dsimp only [formL2Inner]
  split_ifs <;> simp

lemma formL2Inner_smul_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (c : ℂ) (α β : SmoothDifferentialForm n M k) :
    formL2Inner g k α (c • β) = star c * formL2Inner g k α β := by
  dsimp only [formL2Inner]
  split_ifs
  · rw [conjForm_smul_complex, map_smul, map_smul, map_smul, map_smul, smul_eq_mul]
  · simp

@[simp]
lemma formL2Inner_zero_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M k) :
    formL2Inner g k 0 β = 0 := by
  simpa using formL2Inner_smul_left g 0 0 β

@[simp]
lemma formL2Inner_zero_right {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    formL2Inner g k α 0 = 0 := by
  simpa using formL2Inner_smul_right g 0 α 0

lemma formL2Inner_sum_left {n k : ℕ} {ι : Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (s : Finset ι) (f : ι → SmoothDifferentialForm n M k)
    (β : SmoothDifferentialForm n M k) :
    formL2Inner g k (∑ i ∈ s, f i) β = ∑ i ∈ s, formL2Inner g k (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formL2Inner_add_left, ih]

lemma formL2Inner_sum_right {n k : ℕ} {ι : Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k)
    (s : Finset ι) (f : ι → SmoothDifferentialForm n M k) :
    formL2Inner g k α (∑ i ∈ s, f i) = ∑ i ∈ s, formL2Inner g k α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formL2Inner_add_right, ih]

/-- **Hermitian Symmetry of the Global `L²` Inner Product**: `star ⟨β, α⟩_{L²} = ⟨α, β⟩_{L²}`! -/
theorem formL2Inner_conj_symm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α β : SmoothDifferentialForm n M k) :
    star (formL2Inner g k β α) = formL2Inner g k α β := by
  by_cases hk : k ≤ 2 * n
  · rw [formL2Inner_of_le hk, formL2Inner_of_le hk, ← smoothManifoldIntegral_conj]
    congr 1
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [conjForm_inChart, SmoothDifferentialForm.inChart_castDeg,
        SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart, globalWedge_inChart,
        globalHodgeStar_inChart_of_mem hk g _ e he hw,
        globalHodgeStar_inChart_of_mem hk g _ e he hw, conjForm_inChart, conjForm_inChart]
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
    · rw [(conjForm n M (2 * n) _).zero_outside e he w hw,
        (SmoothDifferentialForm.castDeg _ _).zero_outside e he w hw]
  · simp [formL2Inner, hk]

/-- **Strict Positive-Definiteness of the Global `L²` Inner Product (`⟨α, α⟩_{L²} > 0` for
`α ≠ 0`)**: proved directly from pointwise positivity `altInner_self_nonneg_and_pos` and
`smoothManifoldIntegral_pos_of_pos`! -/
theorem formL2Inner_self_pos {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k} (hα : α ≠ 0) :
    0 < (formL2Inner g k α α).re := by
  have hk : k ≤ 2 * n := by
    by_contra hlt
    exact hα (smoothDifferentialForm_eq_zero_of_gt (by omega) α)
  rw [formL2Inner_of_le hk]
  let Ω : SmoothDifferentialForm n M (2 * n) :=
    SmoothDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
      (globalWedge n M k (2 * n - k) α (globalHodgeStar g k (conjForm n M k α)))
  have hΩ_eval : ∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
      {w : Fin n → ℂ} (hw : w ∈ e.target),
      (Ω.inChart e he w (stdRealBasis n)).re =
        (altInner (g.kahlerForm.inChart e he w) k (α.inChart e he w)
          (conjAltForm (α.inChart e he w))).re *
        volVal (g.kahlerForm.inChart e he w) := by
    intro e he w hw
    dsimp only [Ω]
    rw [SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart,
      globalHodgeStar_inChart_of_mem hk g _ e he hw, conjForm_inChart,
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
  exact smoothManifoldIntegral_pos_of_pos Ω hnonneg he₀ hw₀ hpos₀

lemma formL2Inner_self_nonneg {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    0 ≤ (formL2Inner g k α α).re := by
  by_cases hα : α = 0
  · subst hα; simp
  · exact le_of_lt (formL2Inner_self_pos g hα)

theorem formL2Inner_self_eq_zero_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    formL2Inner g k α α = 0 ↔ α = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos := formL2Inner_self_pos g hne
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl; exact formL2Inner_zero_left g 0

/-- **Global `L²`-Orthogonality of Distinct `(p, q)`-Bidegrees**:
if `α ∈ Ω^{p₁, k - p₁}(M)` and `β ∈ Ω^{p₂, k - p₂}(M)` with `p₁ ≠ p₂`, then `⟨α, β⟩_{L²} = 0`! -/
theorem formL2Inner_bidegree_eq_zero {n k p₁ p₂ : ℕ} (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k)
    (hne : p₁ ≠ p₂) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α β : SmoothDifferentialForm n M k}
    (hα : α ∈ BidegreeForms n M k p₁) (hβ : β ∈ BidegreeForms n M k p₂) :
    formL2Inner g k α β = 0 := by
  by_cases hk : k ≤ 2 * n
  · by_cases hbound : p₁ ≤ n ∧ k - p₁ ≤ n ∧ p₂ ≤ n ∧ k - p₂ ≤ n
    · rw [formL2Inner_of_le hk]
      have hconjβ : conjForm n M k β ∈ BidegreeForms n M k (k - p₂) :=
        conjForm_mem_bidegreeForms hp₂ hβ
      have hstarβ : globalHodgeStar g k (conjForm n M k β) ∈
          BidegreeForms n M (2 * n - k) (n - p₂) := by
        have hsub : k - (k - p₂) = p₂ := Nat.sub_sub_self hp₂
        simpa [hsub] using globalHodgeStar_mem_bidegreeForms hk (Nat.sub_le k p₂) g hconjβ
      have hwedge :
          globalWedge n M k (2 * n - k) α (globalHodgeStar g k (conjForm n M k β)) ∈
            BidegreeForms n M (k + (2 * n - k)) (p₁ + (n - p₂)) :=
        globalWedge_mem_bidegreeForms hp₁ (by omega : n - p₂ ≤ 2 * n - k) hα hstarβ
      have hgt : n < p₁ + (n - p₂) ∨ n < k + (2 * n - k) - (p₁ + (n - p₂)) := by omega
      have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
        (k := k + (2 * n - k)) (p := p₁ + (n - p₂)) hgt
      rw [hbot, Submodule.mem_bot] at hwedge
      rw [hwedge, map_zero, map_zero]
    · have hcases : (n < p₁ ∨ n < k - p₁) ∨ (n < p₂ ∨ n < k - p₂) := by omega
      rcases hcases with h1 | h2
      · have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k) (p := p₁) h1
        rw [hbot, Submodule.mem_bot] at hα; rw [hα, formL2Inner_zero_left]
      · have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k) (p := p₂) h2
        rw [hbot, Submodule.mem_bot] at hβ; rw [hβ, formL2Inner_zero_right]
  · simp [formL2Inner, hk]

-- === SECTION 5: Global Formal Adjoints (d*, ∂*, ∂̄*) & Integration by Parts via Stokes ===

/-- **Global Formal Adjoint `d* : Ω^{k+1}(M) →ₗ[ℂ] Ω^k(M)`** (`d* = -⋆ ∘ d ∘ ⋆`) on any Kähler
manifold `(M, g)`! -/
def globalDStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M (k + 1) →ₗ[ℂ] SmoothDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((SmoothDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (globalHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((globalExtDeriv n M (2 * n - (k + 1))).comp (globalHodgeStar g (k + 1))))
  else 0

/-- **Global Holomorphic Formal Adjoint `∂* : Ω^{k+1}(M) →ₗ[ℂ] Ω^k(M)`** (`∂* = -⋆ ∘ ∂̄ ∘ ⋆`)! -/
def globalDelStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M (k + 1) →ₗ[ℂ] SmoothDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((SmoothDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (globalHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((globalDbar n M (2 * n - (k + 1))).comp (globalHodgeStar g (k + 1))))
  else 0

/-- **Global Antiholomorphic Formal Adjoint `∂̄* : Ω^{k+1}(M) →ₗ[ℂ] Ω^k(M)`**
(`∂̄* = -⋆ ∘ ∂ ∘ ⋆`)! -/
def globalDbarStar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M (k + 1) →ₗ[ℂ] SmoothDifferentialForm n M k :=
  if hk : k + 1 ≤ 2 * n then
    -(((SmoothDifferentialForm.castDeg
        (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)).toLinearMap.comp
      (globalHodgeStar g (2 * n - (k + 1) + 1))).comp
      ((globalDel n M (2 * n - (k + 1))).comp (globalHodgeStar g (k + 1))))
  else 0

/-- **Exact Decomposition `d* = ∂* + ∂̄*`** in every degree `k`! -/
theorem globalDStar_eq_delStar_add_dbarStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 1)) :
    globalDStar g k β = globalDelStar g k β + globalDbarStar g k β := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [globalDStar, globalDelStar, globalDbarStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [globalExtDeriv_eq_del_add_dbar, map_add, map_add, neg_add, add_comm]
  · simp [globalDStar, globalDelStar, globalDbarStar, hk]

/-- **Nilpotency of Formal Adjoint `(d*)² = 0`**! -/
theorem globalDStar_sq {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 2)) :
    globalDStar g k (globalDStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [globalDStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    have hstar_cancel :
        globalHodgeStar g (k + 1)
            (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 2) + 1) = k + 1)
              (globalHodgeStar g (2 * n - (k + 2) + 1)
                (globalExtDeriv n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β)))) =
          ((-1 : ℂ) ^ (2 * n - (k + 2) + 1)) •
            SmoothDifferentialForm.castDeg (by omega : 2 * n - (k + 2) + 1 = 2 * n - (k + 1))
              (globalExtDeriv n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β)) := by
      let γ := globalExtDeriv n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β)
      have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 2) + 1 ≤ 2 * n) g γ
      ext e he w v
      by_cases hw : w ∈ e.target
      · have hcast_in : ∀ {a b : ℕ} (hab : a = b) (η : SmoothDifferentialForm n M a)
            (ha : a ≤ 2 * n) (hb : b ≤ 2 * n),
            (globalHodgeStar g b (SmoothDifferentialForm.castDeg hab η)).inChart e he w =
              altDomCast (by omega : 2 * n - a = 2 * n - b)
                ((globalHodgeStar g a η).inChart e he w) := by
          intro a b hab η ha hb
          subst hab
          have h1 : SmoothDifferentialForm.castDeg rfl η = η := by
            ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
          rw [h1, altDomCast_rfl]
        rw [hcast_in (by omega) _ (Nat.sub_le (2 * n) _) hk1]
        have hinv_pt := congrArg (fun f : SmoothDifferentialForm n M (2 * n - (k + 2) + 1) ↦
            f.inChart e he w (v ∘ finCongr (by omega : 2 * n - (k + 2) + 1 = 2 * n - (k + 1)))) hinv
        have hfc :
            (v ∘ finCongr (by omega : 2 * n - (k + 2) + 1 = 2 * n - (k + 1))) ∘
              finCongr (by omega : 2 * n - (2 * n - (2 * n - (k + 2) + 1)) =
                2 * n - (k + 2) + 1) =
            v ∘ finCongr (by omega : 2 * n - (2 * n - (2 * n - (k + 2) + 1)) =
              2 * n - (k + 1)) := by
          funext i; rfl
        simpa [SmoothDifferentialForm.inChart_castDeg, SmoothDifferentialForm.inChart_smul,
          altDomCast_apply, hfc] using hinv_pt
      · rw [(globalHodgeStar g (k + 1) _).zero_outside e he w hw,
          SmoothDifferentialForm.zero_outside _ e he w hw]
    rw [hstar_cancel, map_smul, map_smul, map_smul]
    have hcast_d :
        globalExtDeriv n M (2 * n - (k + 1))
            (SmoothDifferentialForm.castDeg (by omega : 2 * n - (k + 2) + 1 = 2 * n - (k + 1))
              (globalExtDeriv n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β))) = 0 := by
      have hcast_ext : ∀ {a b : ℕ} (h : a = b) (η : SmoothDifferentialForm n M a),
          globalExtDeriv n M b (SmoothDifferentialForm.castDeg h η) =
            SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalExtDeriv n M a η) := by
        intro a b h η; subst h
        have h1 : SmoothDifferentialForm.castDeg rfl η = η := by
          ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
        have h2 : SmoothDifferentialForm.castDeg rfl (globalExtDeriv n M a η) =
            globalExtDeriv n M a η := by
          ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
        rw [h1, h2]
      rw [hcast_ext, globalExtDeriv_sq, map_zero]
    rw [hcast_d, map_zero, map_zero, smul_zero]
  · have hgt : 2 * n < k + 2 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero, map_zero]

/-- **GLOBAL INTEGRATION-BY-PARTS ADJOINT THEOREM FOR `d` (`⟨d α, β⟩_{L²} = ⟨α, d* β⟩_{L²}`)**:
proved directly from **Global Manifold Stokes' Theorem (`smoothManifoldIntegral_extDeriv_eq_zero`)**
and the **Global Graded Leibniz Rule (`globalExtDeriv_wedge`)**! -/
theorem formL2Inner_extDeriv_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : SmoothDifferentialForm n M k) (β : SmoothDifferentialForm n M (k + 1)) :
    formL2Inner g (k + 1) (globalExtDeriv n M k α) β =
      formL2Inner g k α (globalDStar g k β) := by
  by_cases hk : k + 1 ≤ 2 * n
  · have hk0 : k ≤ 2 * n := by omega
    have hn1 : 1 ≤ n := by omega
    rw [formL2Inner_of_le hk, formL2Inner_of_le hk0]
    let γ : SmoothDifferentialForm n M (2 * n - (k + 1)) :=
      globalHodgeStar g (k + 1) (conjForm n M (k + 1) β)
    let η : SmoothDifferentialForm n M (2 * n - 1) :=
      SmoothDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1)) = 2 * n - 1)
        (globalWedge n M k (2 * n - (k + 1)) α γ)
    have hstokes := smoothManifoldIntegral_extDeriv_eq_zero hn1 η
    have hcast_ext : ∀ {a b : ℕ} (h : a = b) (ζ : SmoothDifferentialForm n M a),
        globalExtDeriv n M b (SmoothDifferentialForm.castDeg h ζ) =
          SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalExtDeriv n M a ζ) := by
      intro a b h ζ; subst h
      have h1 : SmoothDifferentialForm.castDeg rfl ζ = ζ := by
        ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      have h2 : SmoothDifferentialForm.castDeg rfl (globalExtDeriv n M a ζ) =
          globalExtDeriv n M a ζ := by
        ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      rw [h1, h2]
    have hdη :
        SmoothDifferentialForm.castDeg (by omega : 2 * n - 1 + 1 = 2 * n)
            (globalExtDeriv n M (2 * n - 1) η) =
          SmoothDifferentialForm.castDeg (by omega : (k + 1) + (2 * n - (k + 1)) = 2 * n)
            (globalWedge n M (k + 1) (2 * n - (k + 1)) (globalExtDeriv n M k α) γ) +
          ((-1 : ℂ) ^ k) •
            SmoothDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1) + 1) = 2 * n)
              (globalWedge n M k (2 * n - (k + 1) + 1) α
                (globalExtDeriv n M (2 * n - (k + 1)) γ)) := by
      dsimp only [η]
      rw [hcast_ext, globalExtDeriv_wedge α γ]
      ext e he w v
      simp only [SmoothDifferentialForm.inChart_castDeg, SmoothDifferentialForm.inChart_add,
        SmoothDifferentialForm.inChart_smul, altDomCast_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply]
      congr 1
    rw [hdη, map_add, map_smul, smul_eq_mul] at hstokes
    have hstar_dstar :
        SmoothDifferentialForm.castDeg (by omega : k + (2 * n - k) = 2 * n)
            (globalWedge n M k (2 * n - k) α
              (globalHodgeStar g k (conjForm n M k (globalDStar g k β)))) =
          (-((-1 : ℂ) ^ k)) •
            SmoothDifferentialForm.castDeg (by omega : k + (2 * n - (k + 1) + 1) = 2 * n)
              (globalWedge n M k (2 * n - (k + 1) + 1) α
                (globalExtDeriv n M (2 * n - (k + 1)) γ)) := by
      have hconj_dstar :
          conjForm n M k (globalDStar g k β) =
            -(SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
              (globalHodgeStar g (2 * n - (k + 1) + 1)
                (globalExtDeriv n M (2 * n - (k + 1)) γ))) := by
        dsimp only [globalDStar, γ]
        simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, map_neg]
        congr 1
        have hconj_cast : ∀ {a b : ℕ} (h : a = b) (ζ : SmoothDifferentialForm n M a),
            conjForm n M b (SmoothDifferentialForm.castDeg h ζ) =
              SmoothDifferentialForm.castDeg h (conjForm n M a ζ) := by
          intro a b h ζ; ext e he w v; rfl
        rw [hconj_cast, ← globalHodgeStar_conj, ← globalExtDeriv_conjForm, ← globalHodgeStar_conj]
      rw [hconj_dstar, map_neg]
      have hstar2 :
          globalHodgeStar g k
              (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
                (globalHodgeStar g (2 * n - (k + 1) + 1)
                  (globalExtDeriv n M (2 * n - (k + 1)) γ))) =
            ((-1 : ℂ) ^ k) •
              SmoothDifferentialForm.castDeg (by omega : 2 * n - (k + 1) + 1 = 2 * n - k)
                (globalExtDeriv n M (2 * n - (k + 1)) γ) := by
        let δ := globalExtDeriv n M (2 * n - (k + 1)) γ
        have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) g δ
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
        ext e he w v
        by_cases hw : w ∈ e.target
        · have hcast_in : ∀ {a b : ℕ} (hab : a = b) (ζ : SmoothDifferentialForm n M a)
              (ha : a ≤ 2 * n) (hb : b ≤ 2 * n),
              (globalHodgeStar g b (SmoothDifferentialForm.castDeg hab ζ)).inChart e he w =
                altDomCast (by omega : 2 * n - a = 2 * n - b)
                  ((globalHodgeStar g a ζ).inChart e he w) := by
            intro a b hab ζ ha hb; subst hab
            have h1 : SmoothDifferentialForm.castDeg rfl ζ = ζ := by
              ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
            rw [h1, altDomCast_rfl]
          rw [hcast_in (by omega) _ (Nat.sub_le (2 * n) _) hk0]
          have hinv_pt := congrArg (fun f : SmoothDifferentialForm n M (2 * n - (k + 1) + 1) ↦
              f.inChart e he w (v ∘ finCongr (by omega : 2 * n - (k + 1) + 1 = 2 * n - k))) hinv
          have hfc :
              (v ∘ finCongr (by omega : 2 * n - (k + 1) + 1 = 2 * n - k)) ∘
                finCongr (by omega : 2 * n - (2 * n - (2 * n - (k + 1) + 1)) =
                  2 * n - (k + 1) + 1) =
              v ∘ finCongr (by omega : 2 * n - (2 * n - (2 * n - (k + 1) + 1)) = 2 * n - k) := by
            funext i; rfl
          simpa [SmoothDifferentialForm.inChart_castDeg, SmoothDifferentialForm.inChart_smul,
            altDomCast_apply, hpow_eq, hfc] using hinv_pt
        · rw [(globalHodgeStar g k _).zero_outside e he w hw,
            SmoothDifferentialForm.zero_outside _ e he w hw]
      rw [hstar2, map_neg, map_neg, map_smul, map_smul, ← neg_smul]
      congr 1
      ext e he w v
      simp only [SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart, altDomCast_apply]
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
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, formL2Inner_zero_right, map_zero,
      formL2Inner_zero_right]

lemma globalDelStar_mem_bidegreeForms {n k r : ℕ} (hr : r ≤ k + 1) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : SmoothDifferentialForm n M (k + 1)}
    (hβ : β ∈ BidegreeForms n M (k + 1) r) :
    (r = 0 → globalDelStar g k β = 0) ∧
    (1 ≤ r → globalDelStar g k β ∈ BidegreeForms n M k (r - 1)) := by
  by_cases hk : k + 1 ≤ 2 * n
  · by_cases hbound : r ≤ n ∧ k + 1 - r ≤ n
    · have hstar : globalHodgeStar g (k + 1) β ∈
          BidegreeForms n M (2 * n - (k + 1)) (n - (k + 1 - r)) :=
        globalHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdbar : globalDbar n M (2 * n - (k + 1)) (globalHodgeStar g (k + 1) β) ∈
          BidegreeForms n M (2 * n - (k + 1) + 1) (n - (k + 1 - r)) := by
        rw [globalDbar_apply_bidegree (by omega) hstar]; exact ⟨_, rfl⟩
      constructor
      · intro hr0
        subst hr0
        have hgt : n < (2 * n - (k + 1) + 1) - (n - (k + 1 - 0)) := by omega
        have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
          (k := 2 * n - (k + 1) + 1) (p := n - (k + 1 - 0)) (Or.inr hgt)
        rw [hbot, Submodule.mem_bot] at hdbar
        dsimp only [globalDelStar]; simp only [hk, ↓reduceDIte]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, hdbar, map_zero, neg_zero]
      · intro hr1
        have hstar2 := globalHodgeStar_mem_bidegreeForms
          (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (by omega) g hdbar
        have hsub : n - (2 * n - (k + 1) + 1 - (n - (k + 1 - r))) = r - 1 := by omega
        rw [hsub] at hstar2
        have hcast_mem : ∀ {a b p : ℕ} (hab : a = b) (hp' : p ≤ a)
            {ζ : SmoothDifferentialForm n M a},
            ζ ∈ BidegreeForms n M a p →
              SmoothDifferentialForm.castDeg hab ζ ∈ BidegreeForms n M b p := by
          intro a b p hab hp' ζ hζ; subst hab
          have h1 : SmoothDifferentialForm.castDeg rfl ζ = ζ := by
            ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
          rwa [h1]
        dsimp only [globalDelStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (hcast_mem (by omega) (by omega) hstar2)
    · have hgt : n < r ∨ n < k + 1 - r := by omega
      have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k + 1) (p := r) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · have hgt : 2 * n < k + 1 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

lemma globalDbarStar_mem_bidegreeForms {n k r : ℕ} (hr : r ≤ k + 1) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : SmoothDifferentialForm n M (k + 1)}
    (hβ : β ∈ BidegreeForms n M (k + 1) r) :
    (r = k + 1 → globalDbarStar g k β = 0) ∧
    (r ≤ k → globalDbarStar g k β ∈ BidegreeForms n M k r) := by
  by_cases hk : k + 1 ≤ 2 * n
  · by_cases hbound : r ≤ n ∧ k + 1 - r ≤ n
    · have hstar : globalHodgeStar g (k + 1) β ∈
          BidegreeForms n M (2 * n - (k + 1)) (n - (k + 1 - r)) :=
        globalHodgeStar_mem_bidegreeForms hk hr g hβ
      have hdel : globalDel n M (2 * n - (k + 1)) (globalHodgeStar g (k + 1) β) ∈
          BidegreeForms n M (2 * n - (k + 1) + 1) (n - (k + 1 - r) + 1) := by
        rw [globalDel_apply_bidegree (by omega) hstar]; exact ⟨_, rfl⟩
      constructor
      · intro hrk
        subst hrk
        have hgt : n < n - (k + 1 - (k + 1)) + 1 := by omega
        have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
          (k := 2 * n - (k + 1) + 1) (p := n - (k + 1 - (k + 1)) + 1) (Or.inl hgt)
        rw [hbot, Submodule.mem_bot] at hdel
        dsimp only [globalDbarStar]; simp only [hk, ↓reduceDIte]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, hdel, map_zero, neg_zero]
      · intro hrk
        have hstar2 := globalHodgeStar_mem_bidegreeForms
          (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (by omega) g hdel
        have hsub : n - (2 * n - (k + 1) + 1 - (n - (k + 1 - r) + 1)) = r := by omega
        rw [hsub] at hstar2
        have hcast_mem : ∀ {a b p : ℕ} (hab : a = b) (hp' : p ≤ a)
            {ζ : SmoothDifferentialForm n M a},
            ζ ∈ BidegreeForms n M a p →
              SmoothDifferentialForm.castDeg hab ζ ∈ BidegreeForms n M b p := by
          intro a b p hab hp' ζ hζ; subst hab
          have h1 : SmoothDifferentialForm.castDeg rfl ζ = ζ := by
            ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
          rwa [h1]
        dsimp only [globalDbarStar]; simp only [hk, ↓reduceDIte]
        exact Submodule.neg_mem _ (hcast_mem (by omega) (by omega) hstar2)
    · have hgt : n < r ∨ n < k + 1 - r := by omega
      have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k + 1) (p := r) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩
  · have hgt : 2 * n < k + 1 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Submodule.zero_mem _⟩

/-- **GLOBAL ADJOINT THEOREM FOR `∂` (`⟨∂ α, β⟩_{L²} = ⟨α, ∂* β⟩_{L²}`)** via Stokes +
bidegree orthogonality! -/
theorem formL2Inner_del_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : SmoothDifferentialForm n M k) (β : SmoothDifferentialForm n M (k + 1)) :
    formL2Inner g (k + 1) (globalDel n M k α) β =
      formL2Inner g k α (globalDelStar g k β) := by
  have hpure : ∀ (p r : ℕ), p ≤ k → r ≤ k + 1 →
      ∀ (a : SmoothDifferentialForm n M k) (b : SmoothDifferentialForm n M (k + 1)),
        a ∈ BidegreeForms n M k p → b ∈ BidegreeForms n M (k + 1) r →
        formL2Inner g (k + 1) (globalDel n M k a) b = formL2Inner g k a (globalDelStar g k b) := by
    intro p r hp hr a b ha hb
    have hdel_a : globalDel n M k a ∈ BidegreeForms n M (k + 1) (p + 1) := by
      rw [globalDel_apply_bidegree hp ha]; exact ⟨_, rfl⟩
    have hdbar_a : globalDbar n M k a ∈ BidegreeForms n M (k + 1) p := by
      rw [globalDbar_apply_bidegree hp ha]; exact ⟨_, rfl⟩
    by_cases hEq : r = p + 1
    · subst hEq
      have h1 : formL2Inner g (k + 1) (globalDbar n M k a) b = 0 :=
        formL2Inner_bidegree_eq_zero (by omega) hr (by omega) g hdbar_a hb
      have h2 : formL2Inner g k a (globalDbarStar g k b) = 0 := by
        by_cases hpk : p + 1 ≤ k
        · exact formL2Inner_bidegree_eq_zero hp hpk (by omega) g ha
            ((globalDbarStar_mem_bidegreeForms hr g hb).2 hpk)
        · have htop : p + 1 = k + 1 := by omega
          rw [(globalDbarStar_mem_bidegreeForms hr g hb).1 htop, formL2Inner_zero_right]
      have htot := formL2Inner_extDeriv_left g a b
      rw [globalExtDeriv_eq_del_add_dbar, formL2Inner_add_left, h1, add_zero,
        globalDStar_eq_delStar_add_dbarStar, formL2Inner_add_right, h2, add_zero] at htot
      exact htot
    · have hL : formL2Inner g (k + 1) (globalDel n M k a) b = 0 :=
        formL2Inner_bidegree_eq_zero (by omega) hr (by omega) g hdel_a hb
      have hR : formL2Inner g k a (globalDelStar g k b) = 0 := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · rw [(globalDelStar_mem_bidegreeForms hr g hb).1 rfl, formL2Inner_zero_right]
        · exact formL2Inner_bidegree_eq_zero hp (by omega) (by omega) g ha
            ((globalDelStar_mem_bidegreeForms hr g hb).2 hrpos)
      rw [hL, hR]
  conv_lhs => rw [← sum_globalBidegreeProj α, ← sum_globalBidegreeProj β]
  conv_rhs => rw [← sum_globalBidegreeProj α, ← sum_globalBidegreeProj β]
  simp_rw [map_sum, formL2Inner_sum_left, formL2Inner_sum_right]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  exact hpure p r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _ _ ⟨α, rfl⟩ ⟨β, rfl⟩

/-- **GLOBAL ADJOINT THEOREM FOR `∂̄` (`⟨∂̄ α, β⟩_{L²} = ⟨α, ∂̄* β⟩_{L²}`)** via Stokes +
`d = ∂ + ∂̄`, `d* = ∂* + ∂̄*`! -/
theorem formL2Inner_dbar_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : SmoothDifferentialForm n M k) (β : SmoothDifferentialForm n M (k + 1)) :
    formL2Inner g (k + 1) (globalDbar n M k α) β =
      formL2Inner g k α (globalDbarStar g k β) := by
  have htot := formL2Inner_extDeriv_left g α β
  have hdel := formL2Inner_del_left g α β
  rw [globalExtDeriv_eq_del_add_dbar, formL2Inner_add_left,
    globalDStar_eq_delStar_add_dbarStar, formL2Inner_add_right] at htot
  linear_combination htot - hdel

-- === SECTION 6: Global Hodge & Dolbeault Laplacians, Harmonicity & Bigraded Cohomology ===

/-- **Global Hodge–de Rham Laplacian `Δ_d = d d* + d* d`** on smooth differential `k`-forms. -/
def globalLaplacianDeRham {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → SmoothDifferentialForm n M k →ₗ[ℂ] SmoothDifferentialForm n M k
  | 0 => (globalDStar g 0).comp (globalExtDeriv n M 0)
  | k + 1 =>
      (globalExtDeriv n M k).comp (globalDStar g k) +
        (globalDStar g (k + 1)).comp (globalExtDeriv n M (k + 1))

/-- **Global `∂`-Laplacian `Δ_∂ = ∂ ∂* + ∂* ∂`** on smooth differential `k`-forms. -/
def globalLaplacianDel {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → SmoothDifferentialForm n M k →ₗ[ℂ] SmoothDifferentialForm n M k
  | 0 => (globalDelStar g 0).comp (globalDel n M 0)
  | k + 1 =>
      (globalDel n M k).comp (globalDelStar g k) +
        (globalDelStar g (k + 1)).comp (globalDel n M (k + 1))

/-- **Global Dolbeault `∂̄`-Laplacian `Δ_{∂̄} = ∂̄ ∂̄* + ∂̄* ∂̄`** on smooth `k`-forms. -/
def globalLaplacianDbar {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (k : ℕ) → SmoothDifferentialForm n M k →ₗ[ℂ] SmoothDifferentialForm n M k
  | 0 => (globalDbarStar g 0).comp (globalDbar n M 0)
  | k + 1 =>
      (globalDbar n M k).comp (globalDbarStar g k) +
        (globalDbarStar g (k + 1)).comp (globalDbar n M (k + 1))

/-- **Energy Identity for `Δ_d`** at degree `0` and degree `k + 1`. -/
theorem formL2Inner_laplacianDeRham_self_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    formL2Inner g 0 (globalLaplacianDeRham g 0 α) α =
      formL2Inner g 1 (globalExtDeriv n M 0 α) (globalExtDeriv n M 0 α) := by
  dsimp [globalLaplacianDeRham]
  rw [← formL2Inner_conj_symm g _ α, ← formL2Inner_extDeriv_left g α _, formL2Inner_conj_symm]

theorem formL2Inner_laplacianDeRham_self_succ {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    formL2Inner g (k + 1) (globalLaplacianDeRham g (k + 1) α) α =
      formL2Inner g k (globalDStar g k α) (globalDStar g k α) +
      formL2Inner g (k + 2) (globalExtDeriv n M (k + 1) α) (globalExtDeriv n M (k + 1) α) := by
  dsimp [globalLaplacianDeRham]
  rw [formL2Inner_add_left, formL2Inner_extDeriv_left g (globalDStar g k α) α]
  congr 1
  rw [← formL2Inner_conj_symm g _ α, ← formL2Inner_extDeriv_left g α _, formL2Inner_conj_symm]

/-- **Harmonic Characterization for `Δ_d`** (`Δ_d α = 0 ↔ d α = 0 ∧ d* α = 0`)! -/
theorem harmonicDeRham_zero_iff {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    globalLaplacianDeRham g 0 α = 0 ↔ globalExtDeriv n M 0 α = 0 := by
  constructor
  · intro h
    have h0 := formL2Inner_laplacianDeRham_self_zero g α
    rw [h, formL2Inner_zero_left] at h0
    exact (formL2Inner_self_eq_zero_iff g (globalExtDeriv n M 0 α)).mp h0.symm
  · intro h
    dsimp [globalLaplacianDeRham]
    rw [h, map_zero]

theorem harmonicDeRham_succ_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    globalLaplacianDeRham g (k + 1) α = 0 ↔
      globalExtDeriv n M (k + 1) α = 0 ∧ globalDStar g k α = 0 := by
  constructor
  · intro h
    have h0 := congrArg Complex.re (formL2Inner_laplacianDeRham_self_succ g α)
    rw [h, formL2Inner_zero_left, Complex.zero_re, Complex.add_re] at h0
    have hn1 := formL2Inner_self_nonneg g (globalDStar g k α)
    have hn2 := formL2Inner_self_nonneg g (globalExtDeriv n M (k + 1) α)
    have hdstar : globalDStar g k α = 0 := by
      by_contra hne
      have hpos := formL2Inner_self_pos g hne
      linarith
    have hd : globalExtDeriv n M (k + 1) α = 0 := by
      by_contra hne
      have hpos := formL2Inner_self_pos g hne
      linarith
    exact ⟨hd, hdstar⟩
  · rintro ⟨hd, hdstar⟩
    dsimp [globalLaplacianDeRham]
    rw [hd, hdstar, map_zero, map_zero, add_zero]

/-- **Harmonic Characterization for `Δ_∂`** (`Δ_∂ α = 0 ↔ ∂ α = 0 ∧ ∂* α = 0`)! -/
theorem harmonicDel_succ_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    globalLaplacianDel g (k + 1) α = 0 ↔
      globalDel n M (k + 1) α = 0 ∧ globalDelStar g k α = 0 := by
  constructor
  · intro h
    have hinner :
        formL2Inner g (k + 1) (globalLaplacianDel g (k + 1) α) α =
          formL2Inner g k (globalDelStar g k α) (globalDelStar g k α) +
          formL2Inner g (k + 2) (globalDel n M (k + 1) α) (globalDel n M (k + 1) α) := by
      dsimp [globalLaplacianDel]
      rw [formL2Inner_add_left, formL2Inner_del_left g (globalDelStar g k α) α]
      congr 1
      rw [← formL2Inner_conj_symm g _ α, ← formL2Inner_del_left g α _, formL2Inner_conj_symm]
    have h0 := congrArg Complex.re hinner
    rw [h, formL2Inner_zero_left, Complex.zero_re, Complex.add_re] at h0
    have hn1 := formL2Inner_self_nonneg g (globalDelStar g k α)
    have hn2 := formL2Inner_self_nonneg g (globalDel n M (k + 1) α)
    refine ⟨?_, ?_⟩
    · by_contra hne; linarith [formL2Inner_self_pos g hne]
    · by_contra hne; linarith [formL2Inner_self_pos g hne]
  · rintro ⟨h1, h2⟩
    dsimp [globalLaplacianDel]; rw [h1, h2, map_zero, map_zero, add_zero]

/-- **Harmonic Characterization for `Δ_{∂̄}`** (`Δ_{∂̄} α = 0 ↔ ∂̄ α = 0 ∧ ∂̄* α = 0`)! -/
theorem harmonicDbar_succ_iff {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    globalLaplacianDbar g (k + 1) α = 0 ↔
      globalDbar n M (k + 1) α = 0 ∧ globalDbarStar g k α = 0 := by
  constructor
  · intro h
    have hinner :
        formL2Inner g (k + 1) (globalLaplacianDbar g (k + 1) α) α =
          formL2Inner g k (globalDbarStar g k α) (globalDbarStar g k α) +
          formL2Inner g (k + 2) (globalDbar n M (k + 1) α) (globalDbar n M (k + 1) α) := by
      dsimp [globalLaplacianDbar]
      rw [formL2Inner_add_left, formL2Inner_dbar_left g (globalDbarStar g k α) α]
      congr 1
      rw [← formL2Inner_conj_symm g _ α, ← formL2Inner_dbar_left g α _, formL2Inner_conj_symm]
    have h0 := congrArg Complex.re hinner
    rw [h, formL2Inner_zero_left, Complex.zero_re, Complex.add_re] at h0
    have hn1 := formL2Inner_self_nonneg g (globalDbarStar g k α)
    have hn2 := formL2Inner_self_nonneg g (globalDbar n M (k + 1) α)
    refine ⟨?_, ?_⟩
    · by_contra hne; linarith [formL2Inner_self_pos g hne]
    · by_contra hne; linarith [formL2Inner_self_pos g hne]
  · rintro ⟨h1, h2⟩
    dsimp [globalLaplacianDbar]; rw [h1, h2, map_zero, map_zero, add_zero]

/-- Space of **de Rham Harmonic `k`-Forms** `ℋ^k(M, g) := ker(Δ_d)` on `(M, g)`. -/
def HarmonicDeRhamForms {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    Submodule ℂ (SmoothDifferentialForm n M k) :=
  LinearMap.ker (globalLaplacianDeRham g k)

lemma harmonicDeRham_closed {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) :
    globalExtDeriv n M k α = 0 := by
  cases k with
  | zero => exact (harmonicDeRham_zero_iff g α).mp hα
  | succ k => exact ((harmonicDeRham_succ_iff g α).mp hα).1

/-- **`L²`-Orthogonality of Harmonic Forms to Exact and Coexact Forms**! -/
theorem harmonic_orthogonal_exact {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M (k + 1)}
    (hα : α ∈ HarmonicDeRhamForms g (k + 1)) (η : SmoothDifferentialForm n M k) :
    formL2Inner g (k + 1) (globalExtDeriv n M k η) α = 0 := by
  rw [formL2Inner_extDeriv_left g η α, ((harmonicDeRham_succ_iff g α).mp hα).2,
    formL2Inner_zero_right]

theorem harmonic_orthogonal_coexact {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) (ζ : SmoothDifferentialForm n M (k + 1)) :
    formL2Inner g k α (globalDStar g k ζ) = 0 := by
  rw [← formL2Inner_extDeriv_left g α ζ, harmonicDeRham_closed g hα, formL2Inner_zero_left]

/-- Canonical `ℂ`-linear map `ℋ^k(M, g) →ₗ[ℂ] H^k_{dR}(M, ℂ)` sending each harmonic form to its
de Rham cohomology class. -/
def harmonicToDeRham {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    HarmonicDeRhamForms g k →ₗ[ℂ] DeRhamCohomology n M k where
  toFun α := deRhamClass α.val (harmonicDeRham_closed g α.prop)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **UNIQUENESS OF HARMONIC REPRESENTATIVES (`ℋ^k(M, g) ↪ H^k_{dR}(M, ℂ)` is INJECTIVE!)**:
a harmonic form on a compact Kähler manifold is exact if and only if it is identically `0`! -/
theorem harmonicToDeRham_injective {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    Function.Injective (harmonicToDeRham g k) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  apply Subtype.ext
  change deRhamClass α.val (harmonicDeRham_closed g α.prop) = 0 at hα
  have hmem : (⟨α.val, harmonicDeRham_closed g α.prop⟩ : ClosedSmoothForms n M k) ∈
      ExactSmoothForms n M k := (Submodule.Quotient.mk_eq_zero _).mp hα
  cases k with
  | zero =>
    change (⟨α.val, _⟩ : ClosedSmoothForms n M 0) ∈ (⊥ : Submodule ℂ _) at hmem
    rw [Submodule.mem_bot] at hmem
    exact congrArg (fun x : ClosedSmoothForms n M 0 ↦ x.val) hmem
  | succ k =>
    obtain ⟨η, hη⟩ := hmem
    have hinner : formL2Inner g (k + 1) α.val α.val = 0 := by
      have h0 := harmonic_orthogonal_exact g α.prop η
      rwa [hη] at h0
    exact (formL2Inner_self_eq_zero_iff g α.val).mp hinner

/-- **ALL KÄHLER POWERS `ω^m` (`m ≤ n`) ARE GLOBALLY HARMONIC (`Δ_d (ω^m) = 0`)** on EVERY
compact Kähler manifold `(M, g)`! -/
theorem kahlerPower_harmonic {n m : ℕ} (hm : m ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    globalTwoFormPower g.kahlerForm m ∈ HarmonicDeRhamForms g (2 * m) := by
  have hclosed : globalExtDeriv n M (2 * m) (globalTwoFormPower g.kahlerForm m) = 0 :=
    globalExtDeriv_twoFormPower_of_closed g.closed m
  cases m with
  | zero =>
    exact (harmonicDeRham_zero_iff g _).mpr hclosed
  | succ m =>
    have hdstar : globalDStar g (2 * m + 1) (globalTwoFormPower g.kahlerForm (m + 1)) = 0 := by
      have hk : (2 * m + 1) + 1 ≤ 2 * n := by omega
      dsimp only [globalDStar]
      simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      have hstar := globalHodgeStar_kahlerPower (m := m + 1) hm g
      have hstar_pow :
          globalHodgeStar g (2 * (m + 1)) (globalTwoFormPower g.kahlerForm (m + 1)) =
            (((m + 1).factorial : ℂ) * (((n - (m + 1)).factorial : ℂ)⁻¹)) •
              SmoothDifferentialForm.castDeg (by omega : 2 * (n - (m + 1)) = 2 * n - 2 * (m + 1))
                (globalTwoFormPower g.kahlerForm (n - (m + 1))) := by
        have hfact : ((m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
        have h1 := congrArg (fun ζ ↦ ((m + 1).factorial : ℂ) •
            SmoothDifferentialForm.castDeg
              (by omega : 2 * (n - (m + 1)) = 2 * n - 2 * (m + 1)) ζ) hstar
        have hcancel :
            SmoothDifferentialForm.castDeg (by omega : 2 * (n - (m + 1)) = 2 * n - 2 * (m + 1))
              (SmoothDifferentialForm.castDeg (by omega : 2 * n - 2 * (m + 1) = 2 * (n - (m + 1)))
                (globalHodgeStar g (2 * (m + 1))
                  ((((m + 1).factorial : ℂ)⁻¹) • globalTwoFormPower g.kahlerForm (m + 1)))) =
            (((m + 1).factorial : ℂ)⁻¹) •
              globalHodgeStar g (2 * (m + 1)) (globalTwoFormPower g.kahlerForm (m + 1)) := by
          rw [map_smul]; ext e he w v; rfl
        rw [hcancel, smul_smul, mul_inv_cancel₀ hfact, one_smul] at h1
        rw [h1, map_smul, smul_smul]
      have hcast_ext : ∀ {a b : ℕ} (h : a = b) (ζ : SmoothDifferentialForm n M a),
          globalExtDeriv n M b (SmoothDifferentialForm.castDeg h ζ) =
            SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalExtDeriv n M a ζ) := by
        intro a b h ζ; subst h
        have h1 : SmoothDifferentialForm.castDeg rfl ζ = ζ := by
          ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
        have h2 : SmoothDifferentialForm.castDeg rfl (globalExtDeriv n M a ζ) =
            globalExtDeriv n M a ζ := by
          ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
        rw [h1, h2]
      change -(SmoothDifferentialForm.castDeg _
        (globalHodgeStar g (2 * n - (2 * (m + 1)) + 1)
          (globalExtDeriv n M (2 * n - 2 * (m + 1))
            (globalHodgeStar g (2 * (m + 1)) (globalTwoFormPower g.kahlerForm (m + 1)))))) = 0
      rw [hstar_pow, map_smul, hcast_ext,
        globalExtDeriv_twoFormPower_of_closed g.closed (n - (m + 1)),
        map_zero, smul_zero, map_zero, map_zero, neg_zero]
    exact (harmonicDeRham_succ_iff g (globalTwoFormPower g.kahlerForm (m + 1))).mpr
      ⟨hclosed, hdstar⟩

/-- **EVEN-DEGREE DE RHAM COHOMOLOGY NON-VANISHING (`[ω^m] ≠ 0 ∈ H^{2m}_{dR}(M, ℂ)`)**:
for EVERY compact Hausdorff nonempty Kähler `n`-manifold `(M, g)` (in particular `ℙ^N_ℂ(ℂ)` and
EVERY compact projective submanifold `M ↪ ℙ^N_ℂ(ℂ)`) and EVERY `0 ≤ m ≤ n`, the `m`-th Kähler
power is nonzero harmonic, hence represents a **NONZERO** de Rham cohomology class! -/
theorem kahlerPower_deRhamClass_ne_zero {n m : ℕ} (hm : m ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (g : KahlerManifoldMetric n M) :
    deRhamClass (globalTwoFormPower g.kahlerForm m)
        (globalExtDeriv_twoFormPower_of_closed g.closed m) ≠ 0 := by
  have hne : globalTwoFormPower g.kahlerForm m ≠ 0 := by
    intro h0
    obtain ⟨x₀⟩ := ‹Nonempty M›
    let e := chartAt (Fin n → ℂ) x₀
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hw : e x₀ ∈ e.target := e.map_source (mem_chart_source _ _)
    obtain ⟨T, hT⟩ := exists_kahler_unitary_diag (g.kahlerForm.inChart e he (e x₀))
      (g.real e he (e x₀)) (g.oneOne e he (e x₀)) (g.pos e he hw)
    let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    let f : Fin m → Fin n := fun i ↦ ⟨i.val, by omega⟩
    have hf : Function.Injective f := fun i₁ i₂ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have hval := altTwoFormPower_stdKahler_basis (n := n) (m := m) f hf
    rw [← hT, ← altTwoFormPower_compCLM] at hval
    have hzero : altTwoFormPower (g.kahlerForm.inChart e he (e x₀)) m = 0 := by
      rw [← globalTwoFormPower_inChart_of_mem g.kahlerForm m e he hw, h0]; rfl
    rw [hzero] at hval
    have h0_eq : (0 : ℂ) = (m.factorial : ℂ) := hval
    have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    exact hm_ne h0_eq.symm
  intro hclass0
  have hinj := harmonicToDeRham_injective g
    (a₁ := ⟨globalTwoFormPower g.kahlerForm m, kahlerPower_harmonic hm g⟩)
    (a₂ := 0) (by
      change deRhamClass (globalTwoFormPower g.kahlerForm m) _ = 0
      exact hclass0)
  exact hne (congrArg Subtype.val hinj)

/-- **Nontriviality of ALL Even-Degree de Rham Cohomology Groups `H^{2m}_{dR}(M, ℂ)` (`m ≤ n`)**
on EVERY compact nonempty Kähler manifold (and every compact projective submanifold)! -/
theorem nontrivial_deRhamCohomology_even {n m : ℕ} (hm : m ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    (g : KahlerManifoldMetric n M) :
    Nontrivial (DeRhamCohomology n M (2 * m)) :=
  ⟨⟨deRhamClass (globalTwoFormPower g.kahlerForm m)
      (globalExtDeriv_twoFormPower_of_closed g.closed m), 0,
    kahlerPower_deRhamClass_ne_zero hm g⟩⟩

/-- **Concrete Projective Corollaries on `ℙ^N_ℂ(ℂ)`**:
1. Every Fubini–Study power `ω_FS^m` (`m ≤ N`) — including `ω_FS` (`1 ≤ N`) and `ω_FS^N / N!` —
   is **globally harmonic** (`Δ_d = 0`)!
2. For EVERY `0 ≤ m ≤ N`, `H^{2m}_{dR}(ℙ^N_ℂ(ℂ), ℂ)` is **NONTRIVIAL** (`[ω_FS^m] ≠ 0`)! -/
theorem fubiniStudyPower_harmonic {N m : ℕ} (hm : m ≤ N) :
    fubiniStudyPower.{u} N m ∈ HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} N) (2 * m) :=
  kahlerPower_harmonic hm (fubiniStudyKahlerMetric.{u} N)

theorem fubiniStudyGlobalForm_harmonic {N : ℕ} (hN : 1 ≤ N) :
    fubiniStudyGlobalForm.{u} N ∈ HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} N) 2 := by
  have h1 : fubiniStudyPower.{u} N 1 = fubiniStudyGlobalForm.{u} N := by
    ext e he w v
    by_cases hw : w ∈ e.target
    · dsimp [fubiniStudyPower]
      rw [globalTwoFormPower_inChart_of_mem _ 1 e he hw]
      change altDomCast (by omega : 0 + 2 = 2)
        (altWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin N → ℂ) (Fin 0) (1 : ℂ))
          ((fubiniStudyGlobalForm.{u} N).inChart e he w)) v = _
      rw [altWedge_zero_deg_left]
      simp
    · rw [(fubiniStudyPower.{u} N 1).zero_outside e he w hw,
        (fubiniStudyGlobalForm.{u} N).zero_outside e he w hw]
  rw [← h1]
  exact fubiniStudyPower_harmonic hN

theorem fubiniStudyVolumeForm_harmonic (N : ℕ) :
    fubiniStudyVolumeForm.{u} N ∈ HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} N) (2 * N) :=
  Submodule.smul_mem _ _ (fubiniStudyPower_harmonic le_rfl)

theorem nontrivial_deRhamCohomology_even_projSpace {N m : ℕ} (hm : m ≤ N) :
    Nontrivial (DeRhamCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) (2 * m)) :=
  nontrivial_deRhamCohomology_even hm (fubiniStudyKahlerMetric.{u} N)

end HodgeConjecture.Cohomology


