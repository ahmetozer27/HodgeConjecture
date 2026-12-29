/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.HodgeStarAndHarmonics
public import HodgeConjecture.Cohomology.DolbeaultKahlerPackage

/-!
# Sub-phase 3D-1: Lefschetz Operators `L, Λ`, Holomorphic Kähler Normal Coordinates,
# Analytic Kähler Identities (`[Λ, ∂̄] = -i ∂*`), `Δ_d = 2 Δ_{∂̄}`, & Harmonic Hodge Splitting

This module implements **Sub-phase 3D-1** of the Zero-Interface-Trap Roadmap (Item 3 — Canonical
Hodge Decomposition), building directly on `HodgeStarAndHarmonics.lean` and
`FrolicherAndCurrents.lean`:

1. **Pointwise & Global Lefschetz Operators (`altLefschetz`, `altDualLefschetz`,
   `globalLefschetz`, `globalDualLefschetz`)**:
   - Proves exact pointwise and global `L²` adjointness (`altInner_lefschetz_left`,
     `formL2Inner_lefschetz_left`), holomorphic pullback naturality (`altDualLefschetz_compCLM`),
     reality (`globalLefschetz_conj`, `globalDualLefschetz_conj`), bidegree shifts `(1, 1)` and
     `(-1, -1)`, and commutation with `d, ∂, ∂̄, ∂*, ∂̄*`.
2. **Flat-Space Algebraic & Analytic Kähler Identities on `ℂ^n`**:
   - Proves the contraction identity `altContractDual_eq_hodgeStar` (`ι_{θ♯} = ⋆(θ ∧ ⋆·)`) and
     `altDualLefschetz_stdKahler_eq_sum_contract` (`Λ_std = ∑_m ι_{e_{2m+1}} ∘ ι_{e_{2m}}`),
     yielding the **pointwise algebraic Kähler identity**
     `stdKahler_pointwise_comm_dualLefschetz_dzBar` (`[Λ_std, dz̄_j ∧ ·] = i ⋆(dz̄_j ∧ ⋆·)`) and
     the **flat-space analytic Kähler identity** `flat_kahler_identity_dbar`
     (`[Λ_std, ∂̄_loc] = -i ∂*_std`).
3. **Holomorphic Quadratic Kähler Normal Coordinates & Global Analytic Kähler Identities**:
   - Constructs explicit degree-2 holomorphic normal coordinates (`exists_kahler_normal_quadratic`)
     at every point of any Kähler manifold (`ωt(0) = ω_std`, `Dωt(0) = 0`), transfers the flat-space
     identity via `fderiv_altHodgeStar_eq_const_of_fderiv_zero`, and proves
     **`[Λ, ∂̄] = -i ∂*`** and **`[Λ, ∂] = i ∂̄*`** globally on EVERY `KahlerManifoldMetric n M`!
4. **Kähler Cross-Vanishing, `Δ_d = Δ_∂ + Δ_{∂̄} = 2 Δ_{∂̄} = 2 Δ_∂`, & `[Δ_d, L] = [Δ_d, Λ] = 0`**:
   - Proves `∂̄ ∂* + ∂* ∂̄ = 0`, `∂ ∂̄* + ∂̄* ∂ = 0`, `Δ_∂ = Δ_{∂̄}`, `Δ_d = 2 Δ_{∂̄} = 2 Δ_∂`,
     `ker Δ_d = ker Δ_{∂̄} = ker Δ_∂`, and commutation of `Δ_d` with `L` and `Λ`.
5. **Direct Instantiation of `KahlerLaplacianPackage`, `BigradedKahlerHarmonicPackage`, &
   Analytic Harmonic Hodge Bidegree Splitting**:
   - Instantiates `KahlerLaplacianPackage` and `BigradedKahlerHarmonicPackage` with ZERO free
     fields on ANY `KahlerManifoldMetric n M`, on `ℙ^N_ℂ(ℂ)`, and on EVERY smooth complex
     projective submanifold `M ↪ ℙ^N_ℂ(ℂ)`.
   - Proves **`isInternal_harmonicBidegree`** (`ℋ^k(M, g) = ⨁_{p+q=k} ℋ^{p,q}(M, g)`),
     conjugation symmetry `conj : ℋ^{p,q} → ℋ^{q,p}`, and `ω_FS^m ∈ ℋ^{m, m}(ℙ^N_ℂ(ℂ))`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum
open MeasureTheory Set HodgeConjecture.Cycles

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Pointwise and Global Lefschetz Operators (L and Λ) ===

/-- Helper: `altDomCast` composition of two degree equalities. -/
private lemma altDomCast_trans {n a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altDomCast h2 (altDomCast h1 α) = altDomCast (h1.trans h2) α := by
  ext v; rfl

/-- Helper: `altHodgeStar` commutes with `altDomCast`. -/
private lemma altHodgeStar_altDomCast {n a b : ℕ} (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hab : a = b)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    altHodgeStar hb ω₀ (altDomCast hab η) =
      altDomCast (by omega : 2 * n - a = 2 * n - b) (altHodgeStar ha ω₀ η) := by
  subst hab
  rw [altDomCast_rfl, altDomCast_rfl]

/-- Helper: `altDomCast` commutes with `conjAltForm`. -/
private lemma conjAltForm_altDomCast {n a b : ℕ} (h : a = b)
    (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    conjAltForm (altDomCast h α) = altDomCast h (conjAltForm α) := by
  ext v; rfl

/-- Helper: `SmoothDifferentialForm.castDeg` commutes with `conjForm`. -/
private lemma conjForm_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : SmoothDifferentialForm n M a) :
    conjForm n M b (SmoothDifferentialForm.castDeg h α) =
      SmoothDifferentialForm.castDeg h (conjForm n M a α) := by
  ext e he w v; rfl

/-- Helper: `SmoothDifferentialForm.castDeg` preserves `BidegreeForms`. -/
lemma castDeg_mem_bidegreeForms {n a b p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) {α : SmoothDifferentialForm n M a} (hα : α ∈ BidegreeForms n M a p) :
    SmoothDifferentialForm.castDeg h α ∈ BidegreeForms n M b p := by
  subst h
  have hid : SmoothDifferentialForm.castDeg rfl α = α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rwa [hid]

/-- Helper: `SmoothDifferentialForm.castDeg` commutes with `globalExtDeriv`. -/
private lemma globalExtDeriv_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : SmoothDifferentialForm n M a) :
    globalExtDeriv n M b (SmoothDifferentialForm.castDeg h α) =
      SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalExtDeriv n M a α) := by
  subst h
  have h1 : SmoothDifferentialForm.castDeg rfl α = α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  have h2 : SmoothDifferentialForm.castDeg rfl (globalExtDeriv n M a α) =
      globalExtDeriv n M a α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [h1, h2]

/-- Helper: `SmoothDifferentialForm.castDeg` commutes with `globalDel`. -/
private lemma globalDel_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : SmoothDifferentialForm n M a) :
    globalDel n M b (SmoothDifferentialForm.castDeg h α) =
      SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalDel n M a α) := by
  subst h
  have h1 : SmoothDifferentialForm.castDeg rfl α = α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  have h2 : SmoothDifferentialForm.castDeg rfl (globalDel n M a α) = globalDel n M a α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [h1, h2]

/-- Helper: `SmoothDifferentialForm.castDeg` commutes with `globalDbar`. -/
private lemma globalDbar_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : a = b) (α : SmoothDifferentialForm n M a) :
    globalDbar n M b (SmoothDifferentialForm.castDeg h α) =
      SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalDbar n M a α) := by
  subst h
  have h1 : SmoothDifferentialForm.castDeg rfl α = α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  have h2 : SmoothDifferentialForm.castDeg rfl (globalDbar n M a α) = globalDbar n M a α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [h1, h2]

/-- Helper: `SmoothDifferentialForm.castDeg` commutes with `globalHodgeStar`. -/
private lemma globalHodgeStar_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (α : SmoothDifferentialForm n M a) :
    globalHodgeStar g b (SmoothDifferentialForm.castDeg h α) =
      SmoothDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - b)
        (globalHodgeStar g a α) := by
  subst h
  have h1 : SmoothDifferentialForm.castDeg rfl α = α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  have h2 : SmoothDifferentialForm.castDeg rfl (globalHodgeStar g a α) =
      globalHodgeStar g a α := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [h1, h2]

/-- Helper: `SmoothDifferentialForm.castDeg` of `castDeg` composes. -/
private lemma castDeg_castDeg {n a b c : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h1 : a = b) (h2 : b = c) (α : SmoothDifferentialForm n M a) :
    SmoothDifferentialForm.castDeg h2 (SmoothDifferentialForm.castDeg h1 α) =
      SmoothDifferentialForm.castDeg (h1.trans h2) α := by
  ext e he w v; rfl

/-- Helper: any `J`-invariant `2`-form `ω₀` satisfies
`ω₀ ![z • u, z • v] = z * star z * ω₀ ![u, v]`. -/
lemma altTwoForm_oneOne_z_smul {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (z : ℂ) (v : Fin 2 → Fin n → ℂ) :
    ω₀ (fun j ↦ z • v j) = z ^ 1 * (star z) ^ (2 - 1) * ω₀ v := by
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  have hzv : (fun j : Fin 2 ↦ z • v j) = ![z • v 0, z • v 1] := by
    funext j; fin_cases j <;> rfl
  rw [hzv]
  conv_rhs => rw [hv]
  have hsplit : ∀ w : Fin n → ℂ, z • w = z.re • w + z.im • (Complex.I • w) := by
    intro w; funext j
    change z * w j = (z.re : ℂ) * w j + (z.im : ℂ) * (Complex.I * w j)
    conv_lhs => rw [(Complex.re_add_im z).symm]
    ring
  have hcross : ω₀ ![v 0, Complex.I • v 1] + ω₀ ![Complex.I • v 0, v 1] = 0 := by
    have h1 : ω₀ ![Complex.I • v 0, v 1] = -ω₀ ![v 0, Complex.I • v 1] := by
      calc
        ω₀ ![Complex.I • v 0, v 1] =
            ω₀ ![Complex.I • (Complex.I • v 0), Complex.I • v 1] := (hJ _ _).symm
        _ = ω₀ ![(-1 : ℝ) • v 0, Complex.I • v 1] := by
            congr 1; funext j; fin_cases j
            · funext m; change Complex.I * (Complex.I * v 0 m) = (-1 : ℝ) • v 0 m
              rw [← mul_assoc, Complex.I_mul_I]; simp
            · rfl
        _ = -ω₀ ![v 0, Complex.I • v 1] := by
            have hu : ![(-1 : ℝ) • v 0, Complex.I • v 1] =
                Function.update ![v 0, Complex.I • v 1] 0 ((-1 : ℝ) • v 0) := by
              funext j; fin_cases j <;> rfl
            have h1' : Function.update ![v 0, Complex.I • v 1] 0 (v 0) =
                ![v 0, Complex.I • v 1] := by funext j; fin_cases j <;> rfl
            rw [hu, ω₀.map_update_smul, h1']; simp
    rw [h1, add_neg_cancel]
  have hadd0 : ∀ a₁ a₂ b : Fin n → ℂ, ω₀ ![a₁ + a₂, b] = ω₀ ![a₁, b] + ω₀ ![a₂, b] := by
    intro a₁ a₂ b
    have hu : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by
      funext j; fin_cases j <;> rfl
    have h1 : Function.update ![a₁, b] 0 a₁ = ![a₁, b] := by funext j; fin_cases j <;> rfl
    have h2 : Function.update ![a₁, b] 0 a₂ = ![a₂, b] := by funext j; fin_cases j <;> rfl
    rw [hu, ω₀.map_update_add, h1, h2]
  have hadd1 : ∀ a b₁ b₂ : Fin n → ℂ, ω₀ ![a, b₁ + b₂] = ω₀ ![a, b₁] + ω₀ ![a, b₂] := by
    intro a b₁ b₂
    have hu : ![a, b₁ + b₂] = Function.update ![a, b₁] 1 (b₁ + b₂) := by
      funext j; fin_cases j <;> rfl
    have h1 : Function.update ![a, b₁] 1 b₁ = ![a, b₁] := by funext j; fin_cases j <;> rfl
    have h2 : Function.update ![a, b₁] 1 b₂ = ![a, b₂] := by funext j; fin_cases j <;> rfl
    rw [hu, ω₀.map_update_add, h1, h2]
  have hsm0 : ∀ (r : ℝ) (a b : Fin n → ℂ), ω₀ ![r • a, b] = (r : ℂ) * ω₀ ![a, b] := by
    intro r a b
    have hu : ![r • a, b] = Function.update ![a, b] 0 (r • a) := by funext j; fin_cases j <;> rfl
    have h1 : Function.update ![a, b] 0 a = ![a, b] := by funext j; fin_cases j <;> rfl
    rw [hu, ω₀.map_update_smul, h1]; simp [Complex.real_smul]
  have hsm1 : ∀ (r : ℝ) (a b : Fin n → ℂ), ω₀ ![a, r • b] = (r : ℂ) * ω₀ ![a, b] := by
    intro r a b
    have hu : ![a, r • b] = Function.update ![a, b] 1 (r • b) := by funext j; fin_cases j <;> rfl
    have h1 : Function.update ![a, b] 1 b = ![a, b] := by funext j; fin_cases j <;> rfl
    rw [hu, ω₀.map_update_smul, h1]; simp [Complex.real_smul]
  rw [hsplit (v 0), hsplit (v 1), hadd0, hadd1, hadd1, hsm0, hsm0, hsm1, hsm1, hsm1, hsm1,
    hsm0, hsm0, hJ]
  have hzz : z ^ 1 * (star z) ^ (2 - 1) =
      (z.re : ℂ) * (z.re : ℂ) + (z.im : ℂ) * (z.im : ℂ) := by
    simp only [pow_one, Nat.reduceSub, Complex.star_def, Complex.mul_conj, Complex.normSq_apply,
      Complex.ofReal_add, Complex.ofReal_mul]
  rw [hzz]
  linear_combination (z.re : ℂ) * (z.im : ℂ) * hcross

/-- Compatibility: every `OneOneForms n M` element belongs to `BidegreeForms n M 2 1`. -/
lemma mem_bidegreeForms_two_one_of_oneOne {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {η : SmoothDifferentialForm n M 2} (hη : η ∈ OneOneForms n M) :
    η ∈ BidegreeForms n M 2 1 := by
  rw [mem_bidegreeForms_iff_z_smul (by omega : 1 ≤ 2)]
  intro e he w z v
  exact altTwoForm_oneOne_z_smul (η.inChart e he w) (hη e he w) z v

/-- **Pointwise Lefschetz Operator `L : Ω^k(ℂ^n) →ₗ[ℂ] Ω^{k+2}(ℂ^n)`** (`α ↦ ω₀ ∧ α`). -/
def altLefschetz {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) where
  toFun α := altDomCast (by omega : 2 + k = k + 2) (altWedge ω₀ α)
  map_add' α₁ α₂ := by rw [altWedge_add_right, map_add]
  map_smul' c α := by rw [altWedge_smul_right, altDomCast_smul_complex]; rfl

lemma altLefschetz_apply {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altLefschetz ω₀ k α = altDomCast (by omega : 2 + k = k + 2) (altWedge ω₀ α) :=
  rfl

/-- **Pointwise Dual Lefschetz Operator `Λ : Ω^{k+2}(ℂ^n) →ₗ[ℂ] Ω^k(ℂ^n)`**
(`β ↦ (-1)^k • ⋆(ω₀ ∧ ⋆β)` for `k + 2 ≤ 2 * n`, and `0` otherwise). -/
def altDualLefschetz {n : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    ((Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  if hk : k + 2 ≤ 2 * n then
    { toFun := fun β ↦
        ((-1 : ℂ) ^ k) •
          altDomCast (by omega : 2 * n - (2 * n - k) = k)
            (altHodgeStar (by omega : 2 * n - k ≤ 2 * n) ω₀
              (altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
                (altWedge ω₀ (altHodgeStar hk ω₀ β))))
      map_add' := fun β₁ β₂ ↦ by
        rw [map_add, altWedge_add_right, map_add, map_add, map_add, smul_add]
      map_smul' := fun c β ↦ by
        simp only [RingHom.id_apply, map_smul, altWedge_smul_right, altDomCast_smul_complex,
          smul_comm ((-1 : ℂ) ^ k) c] }
  else 0

lemma altDualLefschetz_of_le {n k : ℕ} (hk : k + 2 ≤ 2 * n)
    (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ k β =
      ((-1 : ℂ) ^ k) •
        altDomCast (by omega : 2 * n - (2 * n - k) = k)
          (altHodgeStar (by omega : 2 * n - k ≤ 2 * n) ω₀
            (altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
              (altWedge ω₀ (altHodgeStar hk ω₀ β)))) := by
  simp only [altDualLefschetz, hk, ↓reduceDIte]
  rfl

/-- **Pointwise Adjointness of `L` and `Λ`**: `⟨L α, β⟩_g = ⟨α, Λ β⟩_g` for every real
Kähler-positive `(1, 1)`-form `ω₀`! -/
theorem altInner_lefschetz_left {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (hJ : ∀ u v, ω₀ ![Complex.I • u, Complex.I • v] = ω₀ ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ω₀ ![u, Complex.I • u]).re)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altInner ω₀ (k + 2) (altLefschetz ω₀ k α) β =
      altInner ω₀ k α (altDualLefschetz ω₀ k β) := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk0 : k ≤ 2 * n := by omega
    have hvol_eq :
        altInner ω₀ (k + 2) (altLefschetz ω₀ k α) β • volForm ω₀ =
          altInner ω₀ k α (altDualLefschetz ω₀ k β) • volForm ω₀ := by
      rw [← altWedge_hodgeStar hk ω₀ hreal hJ hpos,
        ← altWedge_hodgeStar hk0 ω₀ hreal hJ hpos]
      -- Compute `⋆(Λ β) = ω₀ ∧ ⋆β`:
      have hstar_lam :
          altHodgeStar hk0 ω₀ (altDualLefschetz ω₀ k β) =
            altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
              (altWedge ω₀ (altHodgeStar hk ω₀ β)) := by
        rw [altDualLefschetz_of_le hk, map_smul]
        let γ := altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
          (altWedge ω₀ (altHodgeStar hk ω₀ β))
        have hinv := altHodgeStar_hodgeStar (by omega : 2 * n - k ≤ 2 * n) ω₀ hreal hJ hpos γ
        have hpow_eq : (-1 : ℂ) ^ (2 * n - k) = (-1 : ℂ) ^ k := by
          have hev : Even (2 * n - k + k) := ⟨n, by omega⟩
          have h1 : (-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k = 1 := by
            rw [← pow_add]; exact hev.neg_one_pow
          have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            (-1 : ℂ) ^ (2 * n - k)
              = (-1 : ℂ) ^ (2 * n - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
            _ = ((-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
            _ = (-1 : ℂ) ^ k := by rw [h1, one_mul]
        have hstar_cast :
            altHodgeStar hk0 ω₀ (altDomCast (by omega : 2 * n - (2 * n - k) = k)
                (altHodgeStar (by omega : 2 * n - k ≤ 2 * n) ω₀ γ)) =
              ((-1 : ℂ) ^ k) • γ := by
          rw [altHodgeStar_altDomCast (by omega : 2 * n - (2 * n - k) ≤ 2 * n) hk0, hinv,
            ← hpow_eq]
        rw [hstar_cast, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      rw [hstar_lam, altLefschetz_apply]
      -- Now compare `(ω₀ ∧ α) ∧ ⋆β = α ∧ (ω₀ ∧ ⋆β)` via `altWedge_comm` and `altWedge_assoc`!
      have hcomm : altDomCast (by omega : 2 + k = k + 2) (altWedge ω₀ α) = altWedge α ω₀ := by
        have hc := altWedge_comm α ω₀
        have hev : Even (k * 2) := ⟨k, by ring⟩
        rw [hev.neg_one_pow, one_smul] at hc
        exact hc
      rw [hcomm]
      have hassoc := altWedge_assoc α ω₀ (altHodgeStar hk ω₀ β)
      ext v
      have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (k + (2 + (2 * n - (k + 2))))]→L[ℝ] ℂ ↦
          f (v ∘ finCongr (by omega : k + (2 + (2 * n - (k + 2))) = 2 * n))) hassoc
      simp only [altDomCast_apply] at h1 ⊢
      have hcast_eq :
          altWedge (altWedge α ω₀) (altHodgeStar hk ω₀ β)
              ((v ∘ finCongr (by omega : k + (2 + (2 * n - (k + 2))) = 2 * n)) ∘
                finCongr (Nat.add_assoc k 2 (2 * n - (k + 2)))) =
            altWedge (altWedge α ω₀) (altHodgeStar hk ω₀ β)
              (v ∘ finCongr (by omega : k + 2 + (2 * n - (k + 2)) = 2 * n)) := by
        congr 1
      rw [hcast_eq] at h1
      rw [h1]
      have hden : ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k)
          (Nat.factorial_ne_zero (2 * n - k))
      apply mul_left_cancel₀ hden
      have hfac : ((k.factorial * (2 + (2 * n - (k + 2))).factorial : ℕ) : ℂ) =
          ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) := by
        have hk' : 2 + (2 * n - (k + 2)) = 2 * n - k := by omega
        rw [hk']
      rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr
          (finCongr (by omega : k + (2 + (2 * n - (k + 2))) = k + (2 * n - k)))) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    have heval := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ f (stdRealBasis n))
      hvol_eq
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at heval
    have hvol_ne : volForm ω₀ (stdRealBasis n) ≠ 0 := by
      intro h0
      have hpos_v := (kahlerTwoForm_volume_pos ω₀ hreal hJ hpos).2
      change 0 < (volForm ω₀ (stdRealBasis n)).re at hpos_v
      rw [h0, Complex.zero_re] at hpos_v
      exact lt_irrefl 0 hpos_v
    exact mul_right_cancel₀ hvol_ne heval
  · have hgt : 2 * n < k + 2 := by omega
    rw [alt_eq_zero_of_gt_two_mul hgt β, map_zero]
    simp [altInner]

/-- **Holomorphic Pullback Naturality of `altDualLefschetz`**:
for any invertible `ℂ`-linear `L`, `Λ_{L^* ω₀}(L^* β) = L^*(Λ_{ω₀} β)`! -/
theorem altDualLefschetz_compCLM {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hG₀ : (gramMatrix ω₀).det ≠ 0)
    (L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL_I : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (hL_det : LinearMap.det L.toLinearMap ≠ 0)
    (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (ω₀.compContinuousLinearMap L) k (β.compContinuousLinearMap L) =
      (altDualLefschetz ω₀ k β).compContinuousLinearMap L := by
  by_cases hk : k + 2 ≤ 2 * n
  · rw [altDualLefschetz_of_le hk, altDualLefschetz_of_le hk,
      altHodgeStar_compCLM hk ω₀ hG₀ L hL_I hL_det β,
      ← altWedge_compContinuousLinearMap, ← altDomCast_compCLM,
      altHodgeStar_compCLM (by omega : 2 * n - k ≤ 2 * n) ω₀ hG₀ L hL_I hL_det,
      ← altDomCast_compCLM]
    ext v; rfl
  · simp only [altDualLefschetz, hk, ↓reduceDIte, LinearMap.zero_apply]
    ext v; rfl

/-- **Reality of Pointwise Dual Lefschetz**: `Λ(conj β) = conj(Λ β)`. -/
theorem altDualLefschetz_conj {n k : ℕ} (ω₀ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (ω₀ ![u, v]).im = 0)
    (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz ω₀ k (conjAltForm β) = conjAltForm (altDualLefschetz ω₀ k β) := by
  by_cases hk : k + 2 ≤ 2 * n
  · rw [altDualLefschetz_of_le hk, altDualLefschetz_of_le hk, conjAltForm_smul_complex,
      conjAltForm_altDomCast, ← altHodgeStar_conj (by omega : 2 * n - k ≤ 2 * n) ω₀ hreal,
      conjAltForm_altDomCast, conjAltForm_altWedge, conjAltForm_eq_self_of_real ω₀ hreal,
      ← altHodgeStar_conj hk ω₀ hreal]
    have hpow : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by simp
    rw [hpow]
  · simp [altDualLefschetz, hk]

/-- **Global Lefschetz Operator `L : Ω^k(M) →ₗ[ℂ] Ω^{k+2}(M)`** (`α ↦ ω ∧ α`) on any Kähler
manifold `(M, g)`. -/
def globalLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M k →ₗ[ℂ] SmoothDifferentialForm n M (k + 2) :=
  (SmoothDifferentialForm.castDeg (by omega : 2 + k = k + 2)).toLinearMap.comp
    (globalWedge n M 2 k g.kahlerForm)

lemma globalLefschetz_inChart {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M) (w : Fin n → ℂ) :
    (globalLefschetz g k α).inChart e he w =
      altLefschetz (g.kahlerForm.inChart e he w) k (α.inChart e he w) :=
  rfl

/-- **Global Dual Lefschetz Operator `Λ : Ω^{k+2}(M) →ₗ[ℂ] Ω^k(M)`**
(`β ↦ (-1)^k • ⋆(ω ∧ ⋆β)` for `k + 2 ≤ 2 * n`, and `0` otherwise) on any Kähler manifold. -/
def globalDualLefschetz {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    SmoothDifferentialForm n M (k + 2) →ₗ[ℂ] SmoothDifferentialForm n M k :=
  if hk : k + 2 ≤ 2 * n then
    ((-1 : ℂ) ^ k) •
      (((SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - k) = k)).toLinearMap.comp
        (globalHodgeStar g (2 * n - k))).comp
        (((SmoothDifferentialForm.castDeg
            (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)).toLinearMap.comp
          (globalWedge n M 2 (2 * n - (k + 2)) g.kahlerForm)).comp
          (globalHodgeStar g (k + 2))))
  else 0

lemma globalDualLefschetz_inChart_of_mem {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 2))
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (globalDualLefschetz g k β).inChart e he w =
      altDualLefschetz (g.kahlerForm.inChart e he w) k (β.inChart e he w) := by
  by_cases hk : k + 2 ≤ 2 * n
  · dsimp only [globalDualLefschetz]
    simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [SmoothDifferentialForm.inChart_smul, SmoothDifferentialForm.inChart_castDeg,
      globalHodgeStar_inChart_of_mem (by omega : 2 * n - k ≤ 2 * n) g _ e he hw,
      SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart,
      globalHodgeStar_inChart_of_mem hk g β e he hw, altDualLefschetz_of_le hk]
  · simp [globalDualLefschetz, altDualLefschetz, hk]

/-- **Reality of Global Lefschetz**: `L(conj α) = conj(L α)`. -/
theorem globalLefschetz_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalLefschetz g k (conjForm n M k α) = conjForm n M (k + 2) (globalLefschetz g k α) := by
  ext e he w v
  rw [globalLefschetz_inChart, conjForm_inChart, conjForm_inChart, globalLefschetz_inChart,
    altLefschetz_apply, altLefschetz_apply, conjAltForm_altDomCast, conjAltForm_altWedge,
    conjAltForm_eq_self_of_real _ (g.real e he w)]

/-- **Reality of Global Dual Lefschetz**: `Λ(conj β) = conj(Λ β)`. -/
theorem globalDualLefschetz_conj {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 2)) :
    globalDualLefschetz g k (conjForm n M (k + 2) β) =
      conjForm n M k (globalDualLefschetz g k β) := by
  ext e he w v
  by_cases hw : w ∈ e.target
  · rw [globalDualLefschetz_inChart_of_mem g _ e he hw, conjForm_inChart, conjForm_inChart,
      globalDualLefschetz_inChart_of_mem g β e he hw, altDualLefschetz_conj _ (g.real e he w)]
  · rw [(globalDualLefschetz g k (conjForm n M (k + 2) β)).zero_outside e he w hw,
      (conjForm n M k (globalDualLefschetz g k β)).zero_outside e he w hw]

/-- **Global Lefschetz Bidegree Shift `(1, 1)`**: `L` maps `Ω^{p, k - p}` into
`Ω^{p + 1, k + 1 - p}`! -/
theorem globalLefschetz_mem_bidegreeForms {n k p : ℕ} (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ BidegreeForms n M k p) :
    globalLefschetz g k α ∈ BidegreeForms n M (k + 2) (p + 1) := by
  have hω : g.kahlerForm ∈ BidegreeForms n M 2 1 :=
    mem_bidegreeForms_two_one_of_oneOne g.oneOne
  have hw := globalWedge_mem_bidegreeForms (by omega : 1 ≤ 2) hp hω hα
  rw [Nat.add_comm 1 p] at hw
  exact castDeg_mem_bidegreeForms (by omega : 2 + k = k + 2) hw

/-- **Global Dual Lefschetz Bidegree Shift `(-1, -1)`**:
`Λ` vanishes on `Ω^{0, k+2}` and `Ω^{k+2, 0}`, and maps `Ω^{p, k + 2 - p}` into
`Ω^{p - 1, k + 1 - p}` for `1 ≤ p ≤ k + 1`! -/
theorem globalDualLefschetz_mem_bidegreeForms {n k p : ℕ} (hp : p ≤ k + 2) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {β : SmoothDifferentialForm n M (k + 2)}
    (hβ : β ∈ BidegreeForms n M (k + 2) p) :
    (p = 0 → globalDualLefschetz g k β = 0) ∧
    (p = k + 2 → globalDualLefschetz g k β = 0) ∧
    (1 ≤ p → p ≤ k + 1 → globalDualLefschetz g k β ∈ BidegreeForms n M k (p - 1)) := by
  by_cases hk : k + 2 ≤ 2 * n
  · by_cases hbound : p ≤ n ∧ k + 2 - p ≤ n
    · have hω : g.kahlerForm ∈ BidegreeForms n M 2 1 :=
        mem_bidegreeForms_two_one_of_oneOne g.oneOne
      have hstar : globalHodgeStar g (k + 2) β ∈
          BidegreeForms n M (2 * n - (k + 2)) (n - (k + 2 - p)) :=
        globalHodgeStar_mem_bidegreeForms hk hp g hβ
      have hwedge :
          globalWedge n M 2 (2 * n - (k + 2)) g.kahlerForm (globalHodgeStar g (k + 2) β) ∈
            BidegreeForms n M (2 + (2 * n - (k + 2))) (1 + (n - (k + 2 - p))) :=
        globalWedge_mem_bidegreeForms (by omega) (by omega) hω hstar
      refine ⟨?_, ?_, ?_⟩
      · intro hp0
        subst hp0
        have hgt : n < 2 + (2 * n - (k + 2)) - (1 + (n - (k + 2 - 0))) := by omega
        have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
          (k := 2 + (2 * n - (k + 2))) (p := 1 + (n - (k + 2 - 0))) (Or.inr hgt)
        rw [hbot, Submodule.mem_bot] at hwedge
        dsimp only [globalDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          hwedge, map_zero, smul_zero]
      · intro hptop
        subst hptop
        have hgt : n < 1 + (n - (k + 2 - (k + 2))) := by omega
        have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M)
          (k := 2 + (2 * n - (k + 2))) (p := 1 + (n - (k + 2 - (k + 2)))) (Or.inl hgt)
        rw [hbot, Submodule.mem_bot] at hwedge
        dsimp only [globalDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          hwedge, map_zero, smul_zero]
      · intro hp1 hp2
        have hcast := castDeg_mem_bidegreeForms (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
          hwedge
        have hstar2 := globalHodgeStar_mem_bidegreeForms (by omega : 2 * n - k ≤ 2 * n)
          (by omega : 1 + (n - (k + 2 - p)) ≤ 2 * n - k) g hcast
        have hidx : n - (2 * n - k - (1 + (n - (k + 2 - p)))) = p - 1 := by omega
        rw [hidx] at hstar2
        dsimp only [globalDualLefschetz]
        simp only [hk, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        exact Submodule.smul_mem _ _ (castDeg_mem_bidegreeForms (by omega) hstar2)
    · have hgt : n < p ∨ n < k + 2 - p := by omega
      have hbot := bidegreeForms_eq_bot_of_gt (N := n) (M := M) (k := k + 2) (p := p) hgt
      rw [hbot, Submodule.mem_bot] at hβ
      rw [hβ, map_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Submodule.zero_mem _⟩
  · have hgt : 2 * n < k + 2 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Submodule.zero_mem _⟩

/-- **Global `L²` Adjointness of `L` and `Λ`** (`⟨L α, β⟩_{L²} = ⟨α, Λ β⟩_{L²}`) on every
compact Hausdorff Kähler manifold `(M, g)`! -/
theorem formL2Inner_lefschetz_left {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M)
    (α : SmoothDifferentialForm n M k) (β : SmoothDifferentialForm n M (k + 2)) :
    formL2Inner g (k + 2) (globalLefschetz g k α) β =
      formL2Inner g k α (globalDualLefschetz g k β) := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk0 : k ≤ 2 * n := by omega
    rw [formL2Inner_of_le hk, formL2Inner_of_le hk0]
    congr 1
    ext e he w v
    by_cases hw : w ∈ e.target
    · rw [SmoothDifferentialForm.inChart_castDeg, SmoothDifferentialForm.inChart_castDeg,
        globalWedge_inChart, globalWedge_inChart, globalLefschetz_inChart,
        globalHodgeStar_inChart_of_mem hk g _ e he hw,
        globalHodgeStar_inChart_of_mem hk0 g _ e he hw,
        conjForm_inChart, conjForm_inChart,
        globalDualLefschetz_inChart_of_mem g β e he hw,
        altWedge_hodgeStar hk _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        altWedge_hodgeStar hk0 _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw),
        ← altDualLefschetz_conj _ (g.real e he w),
        altInner_lefschetz_left _ (g.real e he w) (g.oneOne e he w) (g.pos e he hw)]
    · rw [(SmoothDifferentialForm.castDeg _ _).zero_outside e he w hw,
        (SmoothDifferentialForm.castDeg _ _).zero_outside e he w hw]
  · have hgt : 2 * n < k + 2 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, formL2Inner_zero_right, map_zero,
      formL2Inner_zero_right]

/-- **Commutation of `d` and `L`**: `d(L α) = L(d α)` (since `d ω = 0`)! -/
theorem globalExtDeriv_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalExtDeriv n M (k + 2) (globalLefschetz g k α) =
      globalLefschetz g (k + 1) (globalExtDeriv n M k α) := by
  dsimp only [globalLefschetz, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [globalExtDeriv_castDeg, globalExtDeriv_wedge g.kahlerForm α, g.closed]
  have h0 : globalWedge n M 3 k (0 : SmoothDifferentialForm n M 3) α = 0 := by
    ext e he w v; simp
  rw [h0, map_zero, zero_add]
  have hsq : (-1 : ℂ) ^ (2 : ℕ) = 1 := by norm_num
  rw [hsq, one_smul]

/-- **Commutation of `∂` and `L`**: `∂(L α) = L(∂ α)`! -/
theorem globalDel_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalDel n M (k + 2) (globalLefschetz g k α) =
      globalLefschetz g (k + 1) (globalDel n M k α) := by
  have hcomp : ∀ p ∈ Finset.range (k + 1),
      let β := globalBidegreeProj n M k p α
      globalDel n M (k + 2) (globalLefschetz g k β) =
        globalLefschetz g (k + 1) (globalDel n M k β) := by
    intro p hp β
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hβ : β ∈ BidegreeForms n M k p := ⟨α, rfl⟩
    have hLβ : globalLefschetz g k β ∈ BidegreeForms n M (k + 2) (p + 1) :=
      globalLefschetz_mem_bidegreeForms hple g hβ
    have hdβ : globalDel n M k β ∈ BidegreeForms n M (k + 1) (p + 1) := by
      rw [globalDel_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hbβ : globalDbar n M k β ∈ BidegreeForms n M (k + 1) p := by
      rw [globalDbar_apply_bidegree hple hβ]; exact ⟨_, rfl⟩
    have hLd : globalLefschetz g (k + 1) (globalDel n M k β) ∈
        BidegreeForms n M (k + 3) (p + 2) :=
      globalLefschetz_mem_bidegreeForms (by omega) g hdβ
    have hLb : globalLefschetz g (k + 1) (globalDbar n M k β) ∈
        BidegreeForms n M (k + 3) (p + 1) :=
      globalLefschetz_mem_bidegreeForms (by omega) g hbβ
    rw [globalDel_apply_bidegree (by omega) hLβ, globalExtDeriv_lefschetz g β,
      globalExtDeriv_eq_del_add_dbar β, map_add, map_add,
      mem_bidegreeForms_iff_proj_eq.mp hLd, ← mem_bidegreeForms_iff_proj_eq.mp hLb,
      globalBidegreeProj_comp, ite_eq_right (by omega), add_zero]
  conv_lhs => rw [← sum_globalBidegreeProj α]
  conv_rhs => rw [← sum_globalBidegreeProj α]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun p hp ↦ hcomp p hp

/-- **Commutation of `∂̄` and `L`**: `∂̄(L α) = L(∂̄ α)`! -/
theorem globalDbar_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalDbar n M (k + 2) (globalLefschetz g k α) =
      globalLefschetz g (k + 1) (globalDbar n M k α) := by
  have h1 := globalExtDeriv_lefschetz g α
  rw [globalExtDeriv_eq_del_add_dbar, globalExtDeriv_eq_del_add_dbar, map_add,
    globalDel_lefschetz g α] at h1
  exact add_left_cancel h1

/-- **Commutation of `Λ` and `∂̄*`**: `Λ(∂̄* β) = ∂̄*(Λ β)` on ANY Kähler manifold! -/
theorem globalDualLefschetz_dbarStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 3)) :
    globalDualLefschetz g k (globalDbarStar g (k + 2) β) =
      globalDbarStar g k (globalDualLefschetz g (k + 1) β) := by
  by_cases hk : k + 3 ≤ 2 * n
  · have hk2 : k + 2 ≤ 2 * n := by omega
    have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [globalDualLefschetz, globalDbarStar]
    simp only [hk, hk2, hk1, ↓reduceDIte, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_neg, map_smul, smul_neg]
    -- Simplify `⋆(castDeg (⋆ (∂ (⋆ β))))` on LHS:
    have hLHS_star :
        globalHodgeStar g (k + 2)
            (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 3) + 1) = k + 2)
              (globalHodgeStar g (2 * n - (k + 3) + 1)
                (globalDel n M (2 * n - (k + 3)) (globalHodgeStar g (k + 3) β)))) =
          ((-1 : ℂ) ^ (2 * n - (k + 3) + 1)) •
            SmoothDifferentialForm.castDeg
              (by omega : 2 * n - (k + 3) + 1 = 2 * n - (k + 2))
              (globalDel n M (2 * n - (k + 3)) (globalHodgeStar g (k + 3) β)) := by
      rw [globalHodgeStar_castDeg g,
        ← castDeg_castDeg (by omega : 2 * n - (2 * n - (2 * n - (k + 3) + 1)) =
            2 * n - (k + 3) + 1)
          (by omega : 2 * n - (k + 3) + 1 = 2 * n - (k + 2)),
        globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 3) + 1 ≤ 2 * n) g, map_smul]
    -- Simplify `⋆(castDeg (⋆ (ω ∧ ⋆ β)))` on RHS:
    have hRHS_star :
        globalHodgeStar g (k + 1)
            (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 1)) = k + 1)
              (globalHodgeStar g (2 * n - (k + 1))
                (SmoothDifferentialForm.castDeg
                  (by omega : 2 + (2 * n - (k + 3)) = 2 * n - (k + 1))
                  (globalWedge n M 2 (2 * n - (k + 3)) g.kahlerForm
                    (globalHodgeStar g (k + 3) β))))) =
          ((-1 : ℂ) ^ (2 * n - (k + 1))) •
            SmoothDifferentialForm.castDeg
              (by omega : 2 + (2 * n - (k + 3)) = 2 * n - (k + 1))
              (globalWedge n M 2 (2 * n - (k + 3)) g.kahlerForm
                (globalHodgeStar g (k + 3) β)) := by
      rw [globalHodgeStar_castDeg g]
      have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 1) ≤ 2 * n) g
        (SmoothDifferentialForm.castDeg
          (by omega : 2 + (2 * n - (k + 3)) = 2 * n - (k + 1))
          (globalWedge n M 2 (2 * n - (k + 3)) g.kahlerForm (globalHodgeStar g (k + 3) β)))
      simpa only [castDeg_castDeg] using hinv
    rw [hLHS_star, hRHS_star, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      map_smul, smul_smul, smul_smul]
    have hsignL : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * n - (k + 3) + 1) = 1 := by
      have hev : Even (k + (2 * n - (k + 3) + 1)) := ⟨n - 1, by omega⟩
      rw [← pow_add]; exact hev.neg_one_pow
    have hsignR : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (2 * n - (k + 1)) = 1 := by
      have hev : Even ((k + 1) + (2 * n - (k + 1))) := ⟨n, by omega⟩
      rw [← pow_add]; exact hev.neg_one_pow
    rw [hsignL, hsignR, one_smul, one_smul]
    congr 1
    -- Both sides reduce to `castDeg (⋆ (castDeg (ω ∧ ∂(⋆β))))` vs
    -- `castDeg (⋆ (∂ (castDeg (ω ∧ ⋆β))))` up to degree casts.
    have hdelL := globalDel_lefschetz g (globalHodgeStar g (k + 3) β)
    dsimp only [globalLefschetz, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hdelL
    have hcast_eq :
        SmoothDifferentialForm.castDeg (by omega : 2 + (2 * n - (k + 3)) = 2 * n - (k + 1))
            (globalWedge n M 2 (2 * n - (k + 3)) g.kahlerForm (globalHodgeStar g (k + 3) β)) =
          SmoothDifferentialForm.castDeg (by omega : 2 * n - (k + 3) + 2 = 2 * n - (k + 1))
            (SmoothDifferentialForm.castDeg (by omega : 2 + (2 * n - (k + 3)) =
                2 * n - (k + 3) + 2)
              (globalWedge n M 2 (2 * n - (k + 3)) g.kahlerForm
                (globalHodgeStar g (k + 3) β))) := by
      rw [castDeg_castDeg]
    rw [hcast_eq, globalDel_castDeg, hdelL]
    have hmid :
        SmoothDifferentialForm.castDeg (by omega : 2 * n - k = 2 * n - (k + 1) + 1)
          (SmoothDifferentialForm.castDeg (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
            (globalWedge n M 2 (2 * n - (k + 2)) g.kahlerForm
              (SmoothDifferentialForm.castDeg (by omega : 2 * n - (k + 3) + 1 = 2 * n - (k + 2))
                (globalDel n M (2 * n - (k + 3)) (globalHodgeStar g (k + 3) β))))) =
          SmoothDifferentialForm.castDeg
            (by omega : 2 * n - (k + 3) + 2 + 1 = 2 * n - (k + 1) + 1)
            (SmoothDifferentialForm.castDeg
              (by omega : 2 + (2 * n - (k + 3) + 1) = 2 * n - (k + 3) + 1 + 2)
              (globalWedge n M 2 (2 * n - (k + 3) + 1) g.kahlerForm
                (globalDel n M (2 * n - (k + 3)) (globalHodgeStar g (k + 3) β)))) := by
      ext e he w v
      simp only [SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart, altDomCast_apply]
      have hden : (((2 : ℕ).factorial * (2 * n - (k + 2)).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 2)
          (Nat.factorial_ne_zero (2 * n - (k + 2)))
      apply mul_left_cancel₀ hden
      have hfac : (((2 : ℕ).factorial * (2 * n - (k + 3) + 1).factorial : ℕ) : ℂ) =
          (((2 : ℕ).factorial * (2 * n - (k + 2)).factorial : ℕ) : ℂ) := by
        have hk' : 2 * n - (k + 3) + 1 = 2 * n - (k + 2) := by omega
        rw [hk']
      rw [altWedge_eq_perm_sum, ← hfac, altWedge_eq_perm_sum]
      refine Fintype.sum_equiv (Equiv.permCongr
          (finCongr (by omega : 2 + (2 * n - (k + 2)) = 2 + (2 * n - (k + 3) + 1)))) _ _ fun τ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
    have hstar_eq := congrArg (globalHodgeStar g (2 * n - (k + 1) + 1)) hmid
    rw [globalHodgeStar_castDeg g] at hstar_eq
    ext e he w v
    have hpt := congrArg (fun f : SmoothDifferentialForm n M (2 * n - (2 * n - (k + 1) + 1)) ↦
        f.inChart e he w (v ∘ finCongr (by omega : 2 * n - (2 * n - (k + 1) + 1) = k))) hstar_eq
    have hfc :
        (v ∘ finCongr (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)) ∘
          finCongr (by omega : 2 * n - (2 * n - k) = 2 * n - (2 * n - (k + 1) + 1)) =
        v ∘ finCongr (by omega : 2 * n - (2 * n - k) = k) := by
      funext i; rfl
    simpa only [SmoothDifferentialForm.inChart_castDeg, altDomCast_apply, hfc] using hpt
  · have hgt : 2 * n < k + 3 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero, map_zero, map_zero, map_zero]

/-- **Commutation of `Λ` and `∂*`**: `Λ(∂* β) = ∂*(Λ β)` (by conjugation from `Λ ∂̄* = ∂̄* Λ`)! -/
theorem globalDualLefschetz_delStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 3)) :
    globalDualLefschetz g k (globalDelStar g (k + 2) β) =
      globalDelStar g k (globalDualLefschetz g (k + 1) β) := by
  have hconj_delStar : ∀ (m : ℕ) (γ : SmoothDifferentialForm n M (m + 1)),
      conjForm n M m (globalDelStar g m γ) = globalDbarStar g m (conjForm n M (m + 1) γ) := by
    intro m γ
    by_cases hm : m + 1 ≤ 2 * n
    · dsimp only [globalDelStar, globalDbarStar]
      simp only [hm, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_neg]
      rw [conjForm_castDeg, ← globalHodgeStar_conj, (conjForm_del_and_dbar _).2,
        ← globalHodgeStar_conj]
    · simp [globalDelStar, globalDbarStar, hm]
  have h := congrArg (conjForm n M k) (globalDualLefschetz_dbarStar g (conjForm n M (k + 3) β))
  rw [← hconj_delStar (k + 2) β, ← globalDualLefschetz_conj g, conjForm_involutive,
    globalDualLefschetz_conj g, ← hconj_delStar k, conjForm_involutive] at h
  exact h

-- === SECTION 2: Pointwise and Flat-Space Kähler Identity on ℂⁿ ===

/-- Constant coordinate `(1, 0)`-form `dz_j : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ` (`![v] ↦ v j`). -/
def dzForm (n : ℕ) (j : Fin n) : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  coordOneForm j

/-- Constant conjugate coordinate `(0, 1)`-form `dz̄_j : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ`
(`![v] ↦ star (v j)`). -/
def dzBarForm (n : ℕ) (j : Fin n) : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  conjCoordOneForm j

@[simp]
lemma dzForm_apply {n : ℕ} (j : Fin n) (v : Fin 1 → Fin n → ℂ) :
    dzForm n j v = v 0 j :=
  rfl

@[simp]
lemma dzBarForm_apply {n : ℕ} (j : Fin n) (v : Fin 1 → Fin n → ℂ) :
    dzBarForm n j v = star (v 0 j) :=
  rfl

/-- Constant real coordinate `1`-form `e^a` dual to `stdRealBasis n a` on `ℂ^n`. -/
def realCoordOneForm {n : ℕ} (a : Fin (2 * n)) : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℂ) ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) a).comp (realCoordEquiv n).symm.toContinuousLinearMap))

@[simp]
lemma realCoordOneForm_apply {n : ℕ} (a : Fin (2 * n)) (v : Fin 1 → Fin n → ℂ) :
    realCoordOneForm a v = (((realCoordEquiv n).symm (v 0) a : ℝ) : ℂ) :=
  rfl

lemma realCoordOneForm_stdRealBasis {n : ℕ} (a b : Fin (2 * n)) :
    realCoordOneForm a ![stdRealBasis n b] = if a = b then 1 else 0 := by
  rw [realCoordOneForm_apply, Matrix.cons_val_zero, stdRealBasis_eq_realCoordEquiv_single,
    ContinuousLinearEquiv.symm_apply_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- Interior contraction `ι_u : Ω^{k+1}(ℂ^n) →ₗ[ℂ] Ω^k(ℂ^n)` (`(ι_u β)(v) = β(Fin.cons u v)`). -/
def altContract {n k : ℕ} (u : Fin n → ℂ) :
    ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun β :=
    let consU : (Fin k → Fin n → ℂ) → (Fin (k + 1) → Fin n → ℂ) :=
      Fin.cons (α := fun _ ↦ Fin n → ℂ) u
    let alt : (Fin n → ℂ) [⋀^Fin k]→ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ β (consU v)
        map_update_add' := @fun dec v i x y ↦ by
          obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
          have hupd : ∀ z : Fin n → ℂ,
              consU (Function.update v i z) = Function.update (consU v) i.succ z := by
            intro z; funext m
            refine Fin.cases ?_ (fun r ↦ ?_) m
            · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
            · by_cases hr : r = i
              · subst hr; simp [consU]
              · simp [consU, hr, Fin.succ_inj]
          rw [hupd (x + y), hupd x, hupd y, β.map_update_add]
        map_update_smul' := @fun dec v i r x ↦ by
          obtain rfl : dec = instDecidableEqFin k := Subsingleton.elim _ _
          have hupd : ∀ z : Fin n → ℂ,
              consU (Function.update v i z) = Function.update (consU v) i.succ z := by
            intro z; funext m
            refine Fin.cases ?_ (fun r ↦ ?_) m
            · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
            · by_cases hr : r = i
              · subst hr; simp [consU]
              · simp [consU, hr, Fin.succ_inj]
          simp [hupd (r • x), hupd x, β.map_update_smul]
        map_eq_zero_of_eq' := fun v i j hij hne ↦ by
          exact β.map_eq_zero_of_eq (consU v) (i := i.succ) (j := j.succ)
            (by simpa [consU] using hij) (by simpa using hne) }
    alt.mkContinuous (‖β‖ * ‖u‖) fun v ↦ by
      have hprod : ∏ i : Fin (k + 1), ‖consU v i‖ = ‖u‖ * ∏ j : Fin k, ‖v j‖ := by
        rw [Fin.prod_univ_succ]; rfl
      calc
        ‖β (consU v)‖ ≤ ‖β‖ * ∏ i : Fin (k + 1), ‖consU v i‖ := β.le_opNorm _
        _ = ‖β‖ * (‖u‖ * ∏ j : Fin k, ‖v j‖) := by rw [hprod]
        _ = ‖β‖ * ‖u‖ * ∏ j : Fin k, ‖v j‖ := by ring
  map_add' β₁ β₂ := by
    ext v
    change (β₁ + β₂) (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) =
      β₁ (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) + β₂ (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v)
    rfl
  map_smul' c β := by
    ext v
    change (c • β) (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) =
      c * β (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v)
    rfl

@[simp]
lemma altContract_apply {n k : ℕ} (u : Fin n → ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (v : Fin k → Fin n → ℂ) :
    altContract u β v = β (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) := by
  dsimp only [altContract]
  rw [LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mkContinuous]
  rfl

/-- Dual contraction operator `altContractDual θ β = ∑ a, θ ![e_a] • ι_{e_a} β` (adjoint of
`θ ∧ ·` under the standard Euclidean inner product `altInner (stdKahlerAltForm n)`). -/
def altContractDual {n k : ℕ} (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  ∑ a : Fin (2 * n), (θ ![stdRealBasis n a]) • altContract (stdRealBasis n a)

lemma altContractDual_apply {n k : ℕ} (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContractDual θ β =
      ∑ a : Fin (2 * n), θ ![stdRealBasis n a] • altContract (stdRealBasis n a) β := by
  simp [altContractDual]

/-- **1-Form Wedge Expansion Formula**:
`(θ ∧ α)(v) = ∑_{i : Fin (k + 1)} (-1)^i * θ ![v i] * α (i.removeNth v)`. -/
theorem altWedge_one_left {n k : ℕ} (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → Fin n → ℂ) :
    altDomCast (by omega : 1 + k = k + 1) (altWedge θ α) v =
      ∑ i : Fin (k + 1), ((-1 : ℂ) ^ i.val) * θ ![v i] * α (i.removeNth v) := by
  have hfact : (((1 : ℕ).factorial * k.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 1) (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfact
  rw [altDomCast_apply, altWedge_eq_perm_sum]
  let e : Fin (1 + k) ≃ Fin (k + 1) := finCongr (by omega)
  have hreidx :
      (∑ τ : Equiv.Perm (Fin (1 + k)),
          (Equiv.Perm.sign τ : ℤ) •
            (θ (fun r : Fin 1 ↦ (v ∘ e) (τ (Fin.castAdd k r))) *
              α (fun s : Fin k ↦ (v ∘ e) (τ (Fin.natAdd 1 s))))) =
      ∑ τ' : Equiv.Perm (Fin (k + 1)),
          (Equiv.Perm.sign τ' : ℤ) •
            (θ ![v (τ' 0)] * α (fun s : Fin k ↦ v (τ' s.succ))) := by
    refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1; congr 1
    · congr 1; funext r; fin_cases r
      simp only [Function.comp_apply, Equiv.permCongr_apply]
      have h0 : e.symm (0 : Fin (k + 1)) = Fin.castAdd k 0 := Fin.ext rfl
      rw [h0]; rfl
    · congr 1; funext s
      simp only [Function.comp_apply, Equiv.permCongr_apply]
      have hs : e.symm s.succ = Fin.natAdd 1 s := Fin.ext (by simp [e]; omega)
      rw [hs]
  rw [hreidx]
  rw [← Fintype.sum_equiv (insertAtZeroEquiv k)
    (fun p : Fin (k + 1) × Equiv.Perm (Fin k) ↦
      (Equiv.Perm.sign (insertAtZeroPerm p.1 p.2) : ℤ) •
        (θ ![v (insertAtZeroPerm p.1 p.2 0)] *
          α (fun s : Fin k ↦ v (insertAtZeroPerm p.1 p.2 s.succ)))) _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign (insertAtZeroPerm i σ) : ℤ) •
        (θ ![v (insertAtZeroPerm i σ 0)] *
          α (fun s : Fin k ↦ v (insertAtZeroPerm i σ s.succ))) =
      ((-1 : ℂ) ^ i.val) * θ ![v i] * α (i.removeNth v) := by
    intro σ
    rw [sign_insertAtZeroPerm, insertAtZeroPerm_zero]
    have hrem : (fun s : Fin k ↦ v (insertAtZeroPerm i σ s.succ)) = (i.removeNth v) ∘ σ := rfl
    rw [hrem]
    have hperm : α ((i.removeNth v) ∘ σ) = (Equiv.Perm.sign σ : ℤ) • α (i.removeNth v) :=
      α.toAlternatingMap.map_perm (i.removeNth v) σ
    rw [hperm]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    calc
      (-1 : ℂ) ^ i.val * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (θ ![v i] * (((Equiv.Perm.sign σ : ℤ) : ℂ) * α (i.removeNth v)))
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            ((-1 : ℂ) ^ i.val * θ ![v i] * α (i.removeNth v)) := by ring
      _ = (-1 : ℂ) ^ i.val * θ ![v i] * α (i.removeNth v) := by rw [hsq, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp

/-- **Graded Anticommutation of Contraction and 1-Form Wedge** (degree `0`):
`ι_u (θ ∧ η) = θ ![u] • η`. -/
lemma altContract_altWedge_one_left_zero {n : ℕ} (u : Fin n → ℂ)
    (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    altContract u (altDomCast (by omega : 1 + 0 = 0 + 1) (altWedge θ η)) = θ ![u] • η := by
  ext v
  rw [altContract_apply, altWedge_one_left, Fin.sum_univ_one]
  have hv : (0 : Fin 1).removeNth (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) = v := by
    ext j; exact j.elim0
  simp [hv]

/-- **Graded Anticommutation of Contraction and 1-Form Wedge** (degree `m + 1`):
`ι_u (θ ∧ η) = θ ![u] • η - θ ∧ (ι_u η)`! -/
lemma altContract_altWedge_one_left_succ {n m : ℕ} (u : Fin n → ℂ)
    (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ) :
    altContract u (altDomCast (by omega : 1 + (m + 1) = (m + 1) + 1) (altWedge θ η)) =
      θ ![u] • η - altDomCast (by omega : 1 + m = m + 1) (altWedge θ (altContract u η)) := by
  ext v
  rw [altContract_apply, altWedge_one_left, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, altWedge_one_left, Fin.sum_univ_succ]
  have hrem0 : (0 : Fin (m + 2)).removeNth (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) = v := by
    funext j; simp [Fin.removeNth]
  have hrems : ∀ j : Fin (m + 1),
      j.succ.removeNth (Fin.cons (α := fun _ ↦ Fin n → ℂ) u v) =
        Fin.cons (α := fun _ ↦ Fin n → ℂ) u (j.removeNth v) := by
    intro j; funext r
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · simp [Fin.removeNth, Fin.succAbove]
    · simp only [Fin.removeNth, Fin.cons_succ]
      have hss : j.succ.succAbove s.succ = (j.succAbove s).succ := by
        dsimp [Fin.succAbove]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; exact Fin.lt_def.mpr (by simpa [Fin.lt_def] using h1)
        · exfalso; apply h1; exact Fin.lt_def.mpr (by simpa [Fin.lt_def] using h2)
        · rfl
      rw [hss, Fin.cons_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, hrem0, Fin.val_succ, pow_succ,
    Fin.cons_succ, hrems, altContract_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Euclidean Inner-Product Adjointness of `θ ∧ ·` and `altContractDual θ`**:
`⟨θ ∧ α, β⟩_std = ⟨α, altContractDual θ β⟩_std`! -/
theorem altInner_stdKahler_wedge_one_left {n k : ℕ}
    (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altInner (stdKahlerAltForm n) (k + 1)
        (altDomCast (by omega : 1 + k = k + 1) (altWedge θ α)) β =
      altInner (stdKahlerAltForm n) k α (altContractDual θ β) := by
  rw [altInner_stdKahler, altInner_stdKahler]
  simp_rw [altWedge_one_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hconst : ∀ i : Fin (k + 1),
      ∑ I : Fin (k + 1) → Fin (2 * n),
        ((-1 : ℂ) ^ i.val) * θ ![stdRealBasis n (I i)] *
          α (i.removeNth (stdRealBasis n ∘ I)) * β (stdRealBasis n ∘ I) =
      ∑ J : Fin (k + 1) → Fin (2 * n),
        θ ![stdRealBasis n (J 0)] *
          α (fun r : Fin k ↦ stdRealBasis n (J r.succ)) * β (stdRealBasis n ∘ J) := by
    intro i
    let eI : (Fin (k + 1) → Fin (2 * n)) ≃ (Fin (k + 1) → Fin (2 * n)) :=
      Equiv.arrowCongr i.cycleRange (Equiv.refl _)
    refine Fintype.sum_equiv eI _ _ fun I ↦ ?_
    have h0 : eI I 0 = I i := by
      change I (i.cycleRange.symm 0) = I i
      rw [Fin.cycleRange_symm_zero]
    have hsucc : (fun r : Fin k ↦ stdRealBasis n (eI I r.succ)) =
        i.removeNth (stdRealBasis n ∘ I) := by
      funext r
      have hcr : i.cycleRange.symm r.succ = i.succAbove r := by
        apply i.cycleRange.injective; simp [Fin.cycleRange_succAbove]
      change stdRealBasis n (I (i.cycleRange.symm r.succ)) = stdRealBasis n (I (i.succAbove r))
      rw [hcr]
    have hperm : stdRealBasis n ∘ I = (stdRealBasis n ∘ eI I) ∘ i.cycleRange := by
      funext m
      change stdRealBasis n (I m) = stdRealBasis n (I (i.cycleRange.symm (i.cycleRange m)))
      rw [Equiv.symm_apply_apply]
    have hβ : β (stdRealBasis n ∘ I) = ((-1 : ℂ) ^ i.val) * β (stdRealBasis n ∘ eI I) := by
      rw [hperm]
      have hp := β.toAlternatingMap.map_perm (stdRealBasis n ∘ eI I) i.cycleRange
      change β.toAlternatingMap ((stdRealBasis n ∘ eI I) ∘ i.cycleRange) = _
      rw [hp, Fin.sign_cycleRange]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [h0, hsucc, hβ]
    have hsq : (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℂ) ^ i.val * θ ![stdRealBasis n (I i)] * α (i.removeNth (stdRealBasis n ∘ I)) *
          ((-1 : ℂ) ^ i.val * β (stdRealBasis n ∘ eI I))
        = ((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val) *
            (θ ![stdRealBasis n (I i)] * α (i.removeNth (stdRealBasis n ∘ I)) *
              β (stdRealBasis n ∘ eI I)) := by ring
      _ = θ ![stdRealBasis n (I i)] * α (i.removeNth (stdRealBasis n ∘ I)) *
            β (stdRealBasis n ∘ eI I) := by rw [hsq, one_mul]
  simp only [Function.comp_apply]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hfact : (((k + 1).factorial : ℂ)⁻¹) * ((k + 1 : ℕ) : ℂ) = ((k.factorial : ℂ)⁻¹) := by
    rw [Nat.factorial_succ]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    push_cast
    field_simp [hk1, hkf]
  rw [hfact]
  congr 1
  -- Split `J : Fin (k + 1) → Fin (2n)` as `(a, K) ∈ Fin (2n) × (Fin k → Fin (2n))`:
  let eCons : Fin (2 * n) × (Fin k → Fin (2 * n)) ≃ (Fin (k + 1) → Fin (2 * n)) :=
    Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (2 * n))
  rw [← Fintype.sum_equiv eCons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [altContractDual_apply, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcons : stdRealBasis n ∘ eCons (a, K) =
      Fin.cons (α := fun _ ↦ Fin n → ℂ) (stdRealBasis n a) (stdRealBasis n ∘ K) := by
    funext m; refine Fin.cases ?_ (fun r ↦ ?_) m <;> simp [eCons]
  have hsucc : (fun r : Fin k ↦ stdRealBasis n (eCons (a, K) r.succ)) = stdRealBasis n ∘ K := by
    funext r; simp [eCons]
  have he0 : eCons (a, K) 0 = a := rfl
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, altContract_apply, hcons, hsucc,
    he0]
  ring

/-- Helper: nondegeneracy of the standard pointwise bilinear inner product `altInner std`. -/
lemma altInner_stdKahler_eq_of_forall {n k : ℕ} {X Y : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : ∀ α : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      altInner (stdKahlerAltForm n) k α X = altInner (stdKahlerAltForm n) k α Y) :
    X = Y := by
  have hstd_real : ∀ u v, (stdKahlerAltForm n ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm n ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm n ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]
    simp
  have hstd_pos : ∀ u ≠ 0, 0 < (stdKahlerAltForm n ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  let δ := X - Y
  have h0 : altInner (stdKahlerAltForm n) k δ (conjAltForm δ) = 0 := by
    rw [altInner_symm _ hstd_real hstd_J hstd_pos]
    have hsub : altInner (stdKahlerAltForm n) k (conjAltForm δ) (X - Y) =
        altInner (stdKahlerAltForm n) k (conjAltForm δ) X -
        altInner (stdKahlerAltForm n) k (conjAltForm δ) Y := by
      rw [altInner_stdKahler, altInner_stdKahler, altInner_stdKahler, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [ContinuousAlternatingMap.sub_apply]; ring
    rw [hsub, h (conjAltForm δ), sub_self]
  by_contra hne
  have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := (altInner_self_nonneg_and_pos _ hstd_real hstd_J hstd_pos δ).2.2 hδne
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Exact Hodge-Star Identification of Dual Contraction**:
for every `k + 1 ≤ 2 * n`, `1`-form `θ`, and `(k + 1)`-form `β`,
`altContractDual θ β = ⋆(θ ∧ ⋆β)` (exact sign `+1`!)! -/
theorem altContractDual_eq_hodgeStar {n k : ℕ} (hk : k + 1 ≤ 2 * n)
    (θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContractDual θ β =
      altDomCast (by omega : 2 * n - (2 * n - k) = k)
        (altHodgeStar (by omega : 2 * n - k ≤ 2 * n) (stdKahlerAltForm n)
          (altDomCast (by omega : 1 + (2 * n - (k + 1)) = 2 * n - k)
            (altWedge θ (altHodgeStar hk (stdKahlerAltForm n) β)))) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm n ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm n ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm n ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]
    simp
  have hstd_pos : ∀ u ≠ 0, 0 < (stdKahlerAltForm n ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  have hk0 : k ≤ 2 * n := by omega
  apply altInner_stdKahler_eq_of_forall
  intro α
  rw [← altInner_stdKahler_wedge_one_left θ α β]
  -- Compare via `volForm (stdKahlerAltForm n) (stdRealBasis n) = 1`:
  let γ := altDomCast (by omega : 1 + (2 * n - (k + 1)) = 2 * n - k)
    (altWedge θ (altHodgeStar hk (stdKahlerAltForm n) β))
  let RHS := altDomCast (by omega : 2 * n - (2 * n - k) = k)
    (altHodgeStar (by omega : 2 * n - k ≤ 2 * n) (stdKahlerAltForm n) γ)
  have hstar_RHS : altHodgeStar hk0 (stdKahlerAltForm n) RHS = ((-1 : ℂ) ^ k) • γ := by
    have hinv := altHodgeStar_hodgeStar (by omega : 2 * n - k ≤ 2 * n) (stdKahlerAltForm n)
      hstd_real hstd_J hstd_pos γ
    have hpow_eq : (-1 : ℂ) ^ (2 * n - k) = (-1 : ℂ) ^ k := by
      have hev : Even (2 * n - k + k) := ⟨n, by omega⟩
      have h1 : (-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add]; exact hev.neg_one_pow
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℂ) ^ (2 * n - k)
          = (-1 : ℂ) ^ (2 * n - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
        _ = ((-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
        _ = (-1 : ℂ) ^ k := by rw [h1, one_mul]
    rw [altHodgeStar_altDomCast (by omega : 2 * n - (2 * n - k) ≤ 2 * n) hk0, hinv, ← hpow_eq]
  have hvol_eq :
      altInner (stdKahlerAltForm n) (k + 1)
          (altDomCast (by omega : 1 + k = k + 1) (altWedge θ α)) β •
        volForm (stdKahlerAltForm n) =
      altInner (stdKahlerAltForm n) k α RHS • volForm (stdKahlerAltForm n) := by
    rw [← altWedge_hodgeStar hk _ hstd_real hstd_J hstd_pos,
      ← altWedge_hodgeStar hk0 _ hstd_real hstd_J hstd_pos, hstar_RHS,
      altWedge_smul_right, altDomCast_smul_complex]
    have hcomm := altWedge_comm α θ
    rw [mul_one] at hcomm
    rw [hcomm, altWedge_smul_left, altDomCast_smul_complex]
    congr 1
    have hassoc := altWedge_assoc α θ (altHodgeStar hk (stdKahlerAltForm n) β)
    ext v
    have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (k + (1 + (2 * n - (k + 1))))]→L[ℝ] ℂ ↦
        f (v ∘ finCongr (by omega : k + (1 + (2 * n - (k + 1))) = 2 * n))) hassoc
    simp only [altDomCast_apply] at h1 ⊢
    have hcast_eq :
        altWedge (altWedge α θ) (altHodgeStar hk (stdKahlerAltForm n) β)
            ((v ∘ finCongr (by omega : k + (1 + (2 * n - (k + 1))) = 2 * n)) ∘
              finCongr (Nat.add_assoc k 1 (2 * n - (k + 1)))) =
          altWedge (altWedge α θ) (altHodgeStar hk (stdKahlerAltForm n) β)
            (v ∘ finCongr (by omega : k + 1 + (2 * n - (k + 1)) = 2 * n)) := by
      congr 1
    rw [hcast_eq] at h1
    rw [h1]
    have hden : ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k)
        (Nat.factorial_ne_zero (2 * n - k))
    apply mul_left_cancel₀ hden
    have hfac : ((k.factorial * (1 + (2 * n - (k + 1))).factorial : ℕ) : ℂ) =
        ((k.factorial * (2 * n - k).factorial : ℕ) : ℂ) := by
      have hk' : 1 + (2 * n - (k + 1)) = 2 * n - k := by omega
      rw [hk']
    rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
    refine Fintype.sum_equiv (Equiv.permCongr
        (finCongr (by omega : k + (1 + (2 * n - (k + 1))) = k + (2 * n - k)))) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
  have heval := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ ↦ f (stdRealBasis n)) hvol_eq
  simpa only [ContinuousAlternatingMap.smul_apply, volForm_stdKahler_basis, smul_eq_mul,
    mul_one] using heval

/-- Decomposition of `stdKahlerAltForm n` as `∑ m, e^{2m} ∧ e^{2m+1}`. -/
lemma stdKahlerAltForm_eq_sum_wedge (n : ℕ) :
    stdKahlerAltForm n =
      ∑ m : Fin n,
        altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
          (realCoordOneForm ⟨2 * m.val + 1, by omega⟩) := by
  apply alt_ext_on_stdRealBasis
  intro I
  have hI : stdRealBasis n ∘ I = ![stdRealBasis n (I 0), stdRealBasis n (I 1)] := by
    funext k; fin_cases k <;> rfl
  rw [hI, stdKahlerAltForm_stdRealBasis, ContinuousAlternatingMap.sum_apply]
  have hterm : ∀ m : Fin n,
      altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
          (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)
          ![stdRealBasis n (I 0), stdRealBasis n (I 1)] =
        if I 0 = ⟨2 * m.val, by omega⟩ ∧ I 1 = ⟨2 * m.val + 1, by omega⟩ then 1
        else if I 0 = ⟨2 * m.val + 1, by omega⟩ ∧ I 1 = ⟨2 * m.val, by omega⟩ then -1
        else 0 := by
    intro m
    have hw := altWedge_one_left (realCoordOneForm (n := n) ⟨2 * m.val, by omega⟩)
      (realCoordOneForm (n := n) ⟨2 * m.val + 1, by omega⟩)
      ![stdRealBasis n (I 0), stdRealBasis n (I 1)]
    have hcast : altDomCast (by omega : 1 + 1 = 1 + 1)
        (altWedge (realCoordOneForm (n := n) ⟨2 * m.val, by omega⟩)
          (realCoordOneForm (n := n) ⟨2 * m.val + 1, by omega⟩)) =
        altWedge (realCoordOneForm (n := n) ⟨2 * m.val, by omega⟩)
          (realCoordOneForm (n := n) ⟨2 * m.val + 1, by omega⟩) := altDomCast_rfl _
    rw [hcast] at hw
    rw [hw, Fin.sum_univ_two]
    have hrem0 : (0 : Fin 2).removeNth ![stdRealBasis n (I 0), stdRealBasis n (I 1)] =
        ![stdRealBasis n (I 1)] := by funext k; fin_cases k; rfl
    have hrem1 : (1 : Fin 2).removeNth ![stdRealBasis n (I 0), stdRealBasis n (I 1)] =
        ![stdRealBasis n (I 0)] := by funext k; fin_cases k; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, hrem0, Fin.val_one, pow_one,
      Matrix.cons_val_one, hrem1, realCoordOneForm_stdRealBasis]
    have hne : (⟨2 * m.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * m.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases h00 : I 0 = ⟨2 * m.val, by omega⟩
    · by_cases h11 : I 1 = ⟨2 * m.val + 1, by omega⟩
      · simp [h00, h11, hne, hne.symm]
      · simp [h00, h11, Ne.symm h11, hne, hne.symm]
    · by_cases h01 : I 0 = ⟨2 * m.val + 1, by omega⟩
      · by_cases h10 : I 1 = ⟨2 * m.val, by omega⟩
        · simp [h01, h10, hne, hne.symm]
        · simp [h01, h10, Ne.symm h10, hne, hne.symm]
      · have h00' : (⟨2 * m.val, by omega⟩ : Fin (2 * n)) ≠ I 0 := fun h ↦ h00 h.symm
        have h01' : (⟨2 * m.val + 1, by omega⟩ : Fin (2 * n)) ≠ I 0 := fun h ↦ h01 h.symm
        simp [h00, h01, h00', h01']
  simp_rw [hterm]
  by_cases hdiv : (I 0).val / 2 = (I 1).val / 2
  · simp only [hdiv, ↓reduceIte]
    let m₀ : Fin n := ⟨(I 0).val / 2, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · by_cases hp0 : (I 0).val % 2 = 0 <;> by_cases hp1 : (I 1).val % 2 = 1
      · have he0 : I 0 = ⟨2 * m₀.val, by omega⟩ := by ext; dsimp [m₀]; omega
        have he1 : I 1 = ⟨2 * m₀.val + 1, by omega⟩ := by ext; dsimp [m₀]; omega
        simp [he0, he1]
      · have hn0 : I 0 ≠ ⟨2 * m₀.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
        have hn1 : I 1 ≠ ⟨2 * m₀.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
        simp [hp0, hp1, hn0, hn1]
      · have hn0 : I 0 ≠ ⟨2 * m₀.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
        have hn1 : I 1 ≠ ⟨2 * m₀.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
        have hp10 : (I 1).val % 2 ≠ 0 := by omega
        simp [hp0, hp10, hn0, hn1]
      · have hp01 : (I 0).val % 2 = 1 := by omega
        have hp10 : (I 1).val % 2 = 0 := by omega
        have he0 : I 0 = ⟨2 * m₀.val + 1, by omega⟩ := by ext; dsimp [m₀]; omega
        have he1 : I 1 = ⟨2 * m₀.val, by omega⟩ := by ext; dsimp [m₀]; omega
        simp [he0, he1]
    · intro m _ hm
      have hne0 : I 0 ≠ ⟨2 * m.val, by omega⟩ := by
        intro h; apply hm; ext; dsimp [m₀]; have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : I 0 ≠ ⟨2 * m.val + 1, by omega⟩ := by
        intro h; apply hm; ext; dsimp [m₀]; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne0, hne1]
    · intro hnot; exact (hnot (Finset.mem_univ m₀)).elim
  · simp only [hdiv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hn1 : ¬ (I 0 = ⟨2 * m.val, by omega⟩ ∧ I 1 = ⟨2 * m.val + 1, by omega⟩) := by
      rintro ⟨h0, h1⟩; apply hdiv
      have v0 := congrArg Fin.val h0; have v1 := congrArg Fin.val h1; dsimp at v0 v1; omega
    have hn2 : ¬ (I 0 = ⟨2 * m.val + 1, by omega⟩ ∧ I 1 = ⟨2 * m.val, by omega⟩) := by
      rintro ⟨h0, h1⟩; apply hdiv
      have v0 := congrArg Fin.val h0; have v1 := congrArg Fin.val h1; dsimp at v0 v1; omega
    simp [hn1, hn2]

/-- **Contraction Formula for Standard Dual Lefschetz `Λ_std`**:
for ALL `n, k : ℕ` and ALL `(k + 2)`-forms `β`,
`Λ_std β = ∑ m : Fin n, ι_{e_{2m+1}} (ι_{e_{2m}} β)`! -/
theorem altDualLefschetz_stdKahler_eq_sum_contract {n k : ℕ}
    (β : (Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) k β =
      ∑ m : Fin n,
        altContract (stdRealBasis n ⟨2 * m.val + 1, by omega⟩)
          (altContract (stdRealBasis n ⟨2 * m.val, by omega⟩) β) := by
  have hstd_real : ∀ u v, (stdKahlerAltForm n ![u, v]).im = 0 := fun u v ↦ by
    rw [stdKahlerAltForm_apply]; simp
  have hstd_J : ∀ u v, stdKahlerAltForm n ![Complex.I • u, Complex.I • v] =
      stdKahlerAltForm n ![u, v] := fun u v ↦ by
    rw [stdKahlerAltForm_apply, stdKahlerAltForm_apply, stdHermitianInner_smul_left,
      stdHermitianInner_smul_right]
    simp
  have hstd_pos : ∀ u ≠ 0, 0 < (stdKahlerAltForm n ![u, Complex.I • u]).re := fun u hu ↦ by
    rw [stdKahlerAltForm_apply, stdHermitianInner_smul_right, stdHermitianInner_self]
    simp only [Complex.ofReal_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_add, Complex.re_sum, Complex.ofReal_re]
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u j)) (Finset.mem_univ j₀))
  have hdual_real : ∀ {m : ℕ} (a : Fin (2 * n)) (γ : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
      altContractDual (realCoordOneForm a) γ = altContract (stdRealBasis n a) γ := by
    intro m a γ
    rw [altContractDual_apply, Finset.sum_eq_single a]
    · rw [realCoordOneForm_stdRealBasis]; simp
    · intro b _ hba; rw [realCoordOneForm_stdRealBasis, ite_eq_right (Ne.symm hba), zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  apply altInner_stdKahler_eq_of_forall
  intro α
  rw [← altInner_lefschetz_left _ hstd_real hstd_J hstd_pos α β]
  conv_lhs => arg 3; rw [altLefschetz_apply, stdKahlerAltForm_eq_sum_wedge n]
  have hwedge_sum :
      altWedge (∑ m : Fin n,
          altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
            (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α =
        ∑ m : Fin n,
          altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
            (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α := by
    have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ),
        altWedge (∑ m ∈ s, f m) α = ∑ m ∈ s, altWedge (f m) α := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_left, ih]
    exact hgen Finset.univ _
  rw [hwedge_sum, map_sum]
  have hinner_sum_l : ∀ {d : ℕ} (s : Finset (Fin n))
      (f : Fin n → (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) (γ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm n) d (∑ m ∈ s, f m) γ =
        ∑ m ∈ s, altInner (stdKahlerAltForm n) d (f m) γ := by
    intro d s f γ; classical
    induction s using Finset.induction_on with
    | empty => simp [altInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [altInner_stdKahler, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [ContinuousAlternatingMap.add_apply]; ring
  have hinner_sum_r : ∀ {d : ℕ} (s : Finset (Fin n))
      (γ : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) (f : Fin n → (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ),
      altInner (stdKahlerAltForm n) d γ (∑ m ∈ s, f m) =
        ∑ m ∈ s, altInner (stdKahlerAltForm n) d γ (f m) := by
    intro d s γ f; classical
    induction s using Finset.induction_on with
    | empty => simp [altInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [altInner_stdKahler, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
  rw [hinner_sum_l, hinner_sum_r]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hassoc :
      altDomCast (by omega : 2 + k = k + 2)
          (altWedge (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
            (realCoordOneForm ⟨2 * m.val + 1, by omega⟩)) α) =
        altDomCast (by omega : 1 + (k + 1) = k + 2)
          (altWedge (realCoordOneForm ⟨2 * m.val, by omega⟩)
            (altDomCast (by omega : 1 + k = k + 1)
              (altWedge (realCoordOneForm ⟨2 * m.val + 1, by omega⟩) α))) := by
    have ha := altWedge_assoc (realCoordOneForm ⟨2 * m.val, by omega⟩)
      (realCoordOneForm ⟨2 * m.val + 1, by omega⟩) α
    ext v
    have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin (1 + (1 + k))]→L[ℝ] ℂ ↦
        f (v ∘ finCongr (by omega : 1 + (1 + k) = k + 2))) ha
    simp only [altDomCast_apply] at h1 ⊢
    have hl : (v ∘ finCongr (by omega : 1 + (1 + k) = k + 2)) ∘ finCongr (Nat.add_assoc 1 1 k) =
        v ∘ finCongr (by omega : 2 + k = k + 2) := by funext i; rfl
    rw [hl] at h1
    rw [h1]
    have hden : (((1 : ℕ).factorial * (k + 1).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero 1) (Nat.factorial_ne_zero (k + 1))
    apply mul_left_cancel₀ hden
    have hfac : (((1 : ℕ).factorial * (1 + k).factorial : ℕ) : ℂ) =
        (((1 : ℕ).factorial * (k + 1).factorial : ℕ) : ℂ) := by
      have hk' : 1 + k = k + 1 := by omega
      rw [hk']
    rw [← hfac, altWedge_eq_perm_sum, hfac, altWedge_eq_perm_sum]
    refine Fintype.sum_equiv (Equiv.permCongr
        (finCongr (by omega : 1 + (1 + k) = 1 + (k + 1)))) _ _ fun τ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
  rw [hassoc, altInner_stdKahler_wedge_one_left, hdual_real,
    altInner_stdKahler_wedge_one_left, hdual_real]

lemma dzBarForm_stdRealBasis_even {n : ℕ} (j m : Fin n) :
    dzBarForm n j ![stdRealBasis n ⟨2 * m.val, by omega⟩] = if j = m then 1 else 0 := by
  rw [dzBarForm_apply, Matrix.cons_val_zero, stdRealBasis_even]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

lemma dzBarForm_stdRealBasis_odd {n : ℕ} (j m : Fin n) :
    dzBarForm n j ![stdRealBasis n ⟨2 * m.val + 1, by omega⟩] =
      if j = m then -Complex.I else 0 := by
  rw [dzBarForm_apply, Matrix.cons_val_zero, stdRealBasis_odd]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

lemma altContractDual_dzBarForm {n k : ℕ} (j : Fin n)
    (η : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    altContractDual (dzBarForm n j) η =
      altContract (stdRealBasis n ⟨2 * j.val, by omega⟩) η -
        Complex.I • altContract (stdRealBasis n ⟨2 * j.val + 1, by omega⟩) η := by
  rw [altContractDual_apply]
  rw [← Fintype.sum_equiv (finTwoMulEquiv n).symm
    (fun p : Fin n × Fin 2 ↦
      dzBarForm n j ![stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩] •
        altContract (stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩) η) _
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one,
    dzBarForm_stdRealBasis_even, dzBarForm_stdRealBasis_odd]
  rw [Finset.sum_eq_single j]
  · simp [sub_eq_add_neg]
  · intro m _ hm; have hne : j ≠ m := hm.symm; simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- **CORE POINTWISE ALGEBRAIC KÄHLER IDENTITY ON `ℂ^n` (degree `1 → 0`)**:
`Λ_std(dz̄_j ∧ η) = i • ⋆(dz̄_j ∧ ⋆η)` for every `1`-form `η` on `ℂ^n`! -/
theorem stdKahler_pointwise_comm_dualLefschetz_dzBar_zero {n : ℕ} (j : Fin n)
    (η : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) 0
        (altDomCast (by omega : 1 + 1 = 0 + 2) (altWedge (dzBarForm n j) η)) =
      Complex.I •
        altDomCast (by omega : 2 * n - (2 * n - 0) = 0)
          (altHodgeStar (by omega : 2 * n - 0 ≤ 2 * n) (stdKahlerAltForm n)
            (altDomCast (by have := j.isLt; omega : 1 + (2 * n - 1) = 2 * n - 0)
              (altWedge (dzBarForm n j)
                (altHodgeStar (by have := j.isLt; omega : 1 ≤ 2 * n)
                  (stdKahlerAltForm n) η)))) := by
  have hj : 0 + 1 ≤ 2 * n := by have := j.isLt; omega
  rw [altDualLefschetz_stdKahler_eq_sum_contract,
    ← altContractDual_eq_hodgeStar hj (dzBarForm n j) η,
    altContractDual_dzBarForm]
  have hcast : altDomCast (by omega : 1 + 1 = 0 + 2) (altWedge (dzBarForm n j) η) =
      altDomCast (by omega : 1 + 1 = 1 + 1) (altWedge (dzBarForm n j) η) := rfl
  rw [hcast]
  simp_rw [altContract_altWedge_one_left_succ, map_sub, map_smul,
    altContract_altWedge_one_left_zero, dzBarForm_stdRealBasis_even, dzBarForm_stdRealBasis_odd]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_smul, neg_smul, sub_neg_eq_add, smul_sub, smul_smul,
      Complex.I_mul_I]
    exact add_comm _ _
  · intro m _ hm; have hne : j ≠ m := hm.symm; simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- **CORE POINTWISE ALGEBRAIC KÄHLER IDENTITY ON `ℂ^n` (degree `m + 2 → m + 1`)**:
`[Λ_std, dz̄_j ∧ ·](η) = i • ⋆(dz̄_j ∧ ⋆η)` (or `0` if `2 * n < m + 2`) for every `(m + 2)`-form
`η` on `ℂ^n`! -/
theorem stdKahler_pointwise_comm_dualLefschetz_dzBar_succ {n m : ℕ} (j : Fin n)
    (η : (Fin n → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ) :
    altDualLefschetz (stdKahlerAltForm n) (m + 1)
        (altDomCast (by omega : 1 + (m + 2) = (m + 1) + 2) (altWedge (dzBarForm n j) η)) -
      altDomCast (by omega : 1 + m = m + 1)
        (altWedge (dzBarForm n j) (altDualLefschetz (stdKahlerAltForm n) m η)) =
      Complex.I •
        if hm : m + 2 ≤ 2 * n then
          altDomCast (by omega : 2 * n - (2 * n - (m + 1)) = m + 1)
            (altHodgeStar (by omega : 2 * n - (m + 1) ≤ 2 * n) (stdKahlerAltForm n)
              (altDomCast (by omega : 1 + (2 * n - (m + 2)) = 2 * n - (m + 1))
                (altWedge (dzBarForm n j) (altHodgeStar hm (stdKahlerAltForm n) η))))
        else 0 := by
  have hcomm :
      altDualLefschetz (stdKahlerAltForm n) (m + 1)
          (altDomCast (by omega : 1 + (m + 2) = (m + 1) + 2) (altWedge (dzBarForm n j) η)) -
        altDomCast (by omega : 1 + m = m + 1)
          (altWedge (dzBarForm n j) (altDualLefschetz (stdKahlerAltForm n) m η)) =
        Complex.I • altContractDual (dzBarForm n j) η := by
    rw [altDualLefschetz_stdKahler_eq_sum_contract, altDualLefschetz_stdKahler_eq_sum_contract,
      altContractDual_dzBarForm]
    have hwedge_sum :
        altWedge (dzBarForm n j)
            (∑ r : Fin n,
              altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
                (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) η)) =
          ∑ r : Fin n,
            altWedge (dzBarForm n j)
              (altContract (stdRealBasis n ⟨2 * r.val + 1, by omega⟩)
                (altContract (stdRealBasis n ⟨2 * r.val, by omega⟩) η)) := by
      have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n → ℂ) [⋀^Fin m]→L[ℝ] ℂ),
          altWedge (dzBarForm n j) (∑ r ∈ s, f r) = ∑ r ∈ s, altWedge (dzBarForm n j) (f r) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]
      exact hgen Finset.univ _
    rw [hwedge_sum, map_sum, ← Finset.sum_sub_distrib]
    have hcast :
        altDomCast (by omega : 1 + (m + 2) = (m + 1) + 2) (altWedge (dzBarForm n j) η) =
          altDomCast (by omega : 1 + (m + 2) = (m + 2) + 1) (altWedge (dzBarForm n j) η) := rfl
    rw [hcast]
    have hsub_cancel : ∀ x y z : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ,
        x - (y - z) - z = x - y := fun x y z ↦ by abel
    simp_rw [altContract_altWedge_one_left_succ, map_sub, map_smul,
      altContract_altWedge_one_left_succ, hsub_cancel,
      dzBarForm_stdRealBasis_even, dzBarForm_stdRealBasis_odd]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_smul, neg_smul, sub_neg_eq_add, smul_sub, smul_smul,
        Complex.I_mul_I]
      exact add_comm _ _
    · intro r _ hr; have hne : j ≠ r := hr.symm; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  rw [hcomm]
  by_cases hm : m + 2 ≤ 2 * n
  · simp only [hm, ↓reduceDIte]
    rw [altContractDual_eq_hodgeStar hm (dzBarForm n j) η]
  · simp only [hm, ↓reduceDIte, smul_zero]
    rw [alt_eq_zero_of_gt_two_mul (by omega : 2 * n < m + 2) η, map_zero, smul_zero]

/-- Local Wirtinger holomorphic derivative `∂_{z_j} α(w)` of a form-valued function `α` on `ℂ^n`. -/
def localDz {n k : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (w : Fin n → ℂ) (j : Fin n) : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (fderiv ℝ α w (stdRealBasis n ⟨2 * j.val, by omega⟩) -
    Complex.I • fderiv ℝ α w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩))

/-- Local Wirtinger antiholomorphic derivative `∂_{z̄_j} α(w)` of a form-valued function `α`. -/
def localDzBar {n k : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (w : Fin n → ℂ) (j : Fin n) : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (fderiv ℝ α w (stdRealBasis n ⟨2 * j.val, by omega⟩) +
    Complex.I • fderiv ℝ α w (stdRealBasis n ⟨2 * j.val + 1, by omega⟩))

/-- Local `∂` operator on `ℂ^n`: `∂_loc α w = ∑_{p=0}^k π_{p+1}(d(π_p α) w)`. -/
def localDel {n k : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (w : Fin n → ℂ) : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  ∑ p ∈ Finset.range (k + 1),
    pointwiseBidegreeProj n (k + 1) (p + 1)
      (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (α y)) w)

/-- Local `∂̄` operator on `ℂ^n`: `∂̄_loc α w = ∑_{p=0}^k π_p(d(π_p α) w)`. -/
def localDbar {n k : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (w : Fin n → ℂ) : (Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  ∑ p ∈ Finset.range (k + 1),
    pointwiseBidegreeProj n (k + 1) p
      (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (α y)) w)

/-- Local flat-space `∂*_std` operator on `ℂ^n` (`-⋆_std ∘ ∂̄_loc ∘ ⋆_std`). -/
def localDelStarStd {n k : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ))
    (w : Fin n → ℂ) : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  if hk : k + 1 ≤ 2 * n then
    -(altDomCast (by omega : 2 * n - (2 * n - (k + 1) + 1) = k)
      (altHodgeStar (by omega : 2 * n - (k + 1) + 1 ≤ 2 * n) (stdKahlerAltForm n)
        (localDbar (fun y ↦ altHodgeStar hk (stdKahlerAltForm n) (α y)) w)))
  else 0

/-- Helper: Wirtinger decomposition of ANY `ℝ`-linear map `L : (Fin n → ℂ) →L[ℝ] F` where `F` is
a complex vector space! -/
lemma wirtinger_clm_expand {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace F]
    (L : (Fin n → ℂ) →L[ℝ] F) (u : Fin n → ℂ) :
    L u = ∑ j : Fin n,
      (u j • ((1 / 2 : ℂ) • (L (stdRealBasis n ⟨2 * j.val, by omega⟩) -
          Complex.I • L (stdRealBasis n ⟨2 * j.val + 1, by omega⟩))) +
       star (u j) • ((1 / 2 : ℂ) • (L (stdRealBasis n ⟨2 * j.val, by omega⟩) +
          Complex.I • L (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)))) := by
  have hu : u = ∑ j : Fin n,
      ((u j).re • stdRealBasis n ⟨2 * j.val, by omega⟩ +
       (u j).im • stdRealBasis n ⟨2 * j.val + 1, by omega⟩) := by
    have hrepr := ((stdRealBasis n).sum_repr u).symm
    conv_lhs => rw [hrepr]
    rw [← Fintype.sum_equiv (finTwoMulEquiv n).symm
      (fun p : Fin n × Fin 2 ↦
        (stdRealBasis n).repr u ⟨2 * p.1.val + p.2.val, by omega⟩ •
          stdRealBasis n ⟨2 * p.1.val + p.2.val, by omega⟩) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : (stdRealBasis n).repr u ⟨2 * j.val + (0 : Fin 2).val, by omega⟩ = (u j).re := by
      change (realCoordEquiv n).symm u ⟨2 * j.val, by omega⟩ = (u j).re
      have hpar : (2 * j.val) % 2 = 0 := by omega
      have hdiv : (2 * j.val) / 2 = j.val := by omega
      change (if (2 * j.val) % 2 = 0 then (u ⟨(2 * j.val) / 2, by omega⟩).re
        else (u ⟨(2 * j.val) / 2, by omega⟩).im) = (u j).re
      simp [hpar, hdiv]
    have h1 : (stdRealBasis n).repr u ⟨2 * j.val + (1 : Fin 2).val, by omega⟩ = (u j).im := by
      change (realCoordEquiv n).symm u ⟨2 * j.val + 1, by omega⟩ = (u j).im
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      change (if (2 * j.val + 1) % 2 = 0 then (u ⟨(2 * j.val + 1) / 2, by omega⟩).re
        else (u ⟨(2 * j.val + 1) / 2, by omega⟩).im) = (u j).im
      simp [hdiv]
    rw [h0, h1]; rfl
  conv_lhs => rw [hu, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  have hre : (u j).re • L (stdRealBasis n ⟨2 * j.val, by omega⟩) =
      ((u j).re : ℂ) • L (stdRealBasis n ⟨2 * j.val, by omega⟩) :=
    (algebraMap_smul ℂ (u j).re _).symm
  have him : (u j).im • L (stdRealBasis n ⟨2 * j.val + 1, by omega⟩) =
      ((u j).im : ℂ) • L (stdRealBasis n ⟨2 * j.val + 1, by omega⟩) :=
    (algebraMap_smul ℂ (u j).im _).symm
  rw [hre, him]
  have hadd : (u j + star (u j)) * (1 / 2 : ℂ) = ((u j).re : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hsub : (star (u j) - u j) * ((1 / 2 : ℂ) * Complex.I) = ((u j).im : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  simp only [smul_add, smul_sub, smul_smul]
  let a := L (stdRealBasis n ⟨2 * j.val, by omega⟩)
  let b := L (stdRealBasis n ⟨2 * j.val + 1, by omega⟩)
  change ((u j).re : ℂ) • a + ((u j).im : ℂ) • b =
    (u j * (1 / 2 : ℂ)) • a - (u j * ((1 / 2 : ℂ) * Complex.I)) • b +
    ((star (u j) * (1 / 2 : ℂ)) • a + (star (u j) * ((1 / 2 : ℂ) * Complex.I)) • b)
  rw [← hadd, ← hsub, add_mul, sub_mul, add_smul, sub_smul]
  abel

/-- **Wirtinger Expansion of `extDeriv α w`**:
`extDeriv α w = ∑ j, (dz_j ∧ ∂_{z_j} α w + dz̄_j ∧ ∂_{z̄_j} α w)`! -/
theorem extDeriv_eq_sum_dz_add_dzBar {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    extDeriv α w =
      ∑ j : Fin n,
        (altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) (localDz α w j)) +
         altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) (localDzBar α w j))) := by
  ext v
  rw [extDeriv_apply hα, ContinuousAlternatingMap.sum_apply]
  simp_rw [ContinuousAlternatingMap.add_apply, altWedge_one_left, dzForm_apply, dzBarForm_apply,
    Matrix.cons_val_zero, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : fderiv ℝ (fun y ↦ α y (i.removeNth v)) w =
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (i.removeNth v)).comp (fderiv ℝ α w) :=
    ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (i.removeNth v)).hasFDerivAt.comp w
      hα.hasFDerivAt).fderiv
  rw [hev, wirtinger_clm_expand _ (v i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
    localDz, localDzBar, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  ring

/-- Helper: `dz_j ∧ η` has bidegree `(p + 1, k - p)` when `η` has bidegree `(p, k - p)`. -/
private lemma pointwiseBidegreeProj_altWedge_dzForm {n k p : ℕ} (hp : p ≤ k) (j : Fin n)
    {η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : pointwiseBidegreeProj n k p η = η) :
    pointwiseBidegreeProj n (k + 1) (p + 1)
        (altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) η)) =
      altDomCast (by omega : 1 + k = k + 1) (altWedge (dzForm n j) η) := by
  rw [pointwiseBidegreeProj_eq_self_iff (by omega : p + 1 ≤ k + 1)]
  intro z v
  rw [altWedge_one_left, altWedge_one_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hηz := (pointwiseBidegreeProj_eq_self_iff hp η).mp hη z (i.removeNth v)
  have hrem : i.removeNth (fun r ↦ z • v r) = fun r ↦ z • i.removeNth v r := rfl
  rw [hrem, hηz]
  simp only [dzForm_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
  have he : k + 1 - (p + 1) = k - p := by omega
  rw [he, pow_succ]
  ring

/-- Helper: `dz̄_j ∧ η` has bidegree `(p, k + 1 - p)` when `η` has bidegree `(p, k - p)`. -/
private lemma pointwiseBidegreeProj_altWedge_dzBarForm {n k p : ℕ} (hp : p ≤ k) (j : Fin n)
    {η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : pointwiseBidegreeProj n k p η = η) :
    pointwiseBidegreeProj n (k + 1) p
        (altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) η)) =
      altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) η) := by
  rw [pointwiseBidegreeProj_eq_self_iff (by omega : p ≤ k + 1)]
  intro z v
  rw [altWedge_one_left, altWedge_one_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hηz := (pointwiseBidegreeProj_eq_self_iff hp η).mp hη z (i.removeNth v)
  have hrem : i.removeNth (fun r ↦ z • v r) = fun r ↦ z • i.removeNth v r := rfl
  rw [hrem, hηz]
  simp only [dzBarForm_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, star_mul']
  have he : k + 1 - p = (k - p) + 1 := by omega
  rw [he, pow_succ]
  ring

/-- Helper: constant `ℂ`-linear continuous map commutes with `localDzBar`. -/
lemma localDzBar_comp_clm {n k₁ k₂ : ℕ}
    (L : ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k₂]→L[ℝ] ℂ))
    (hL_C : ∀ (c : ℂ) (x : (Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ), L (c • x) = c • L x)
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) (j : Fin n) :
    localDzBar (fun y ↦ L (α y)) w j = L (localDzBar α w j) := by
  dsimp only [localDzBar]
  have hf : fderiv ℝ (fun y ↦ L (α y)) w = L.comp (fderiv ℝ α w) :=
    (L.hasFDerivAt.comp w hα.hasFDerivAt).fderiv
  rw [hf, hL_C, map_add, hL_C]
  rfl

/-- **Exact Wirtinger Formula for `localDbar`**:
`localDbar α w = ∑ j : Fin n, dz̄_j ∧ localDzBar α w j` for EVERY differentiable `α` at `w`! -/
theorem localDbar_eq_sum_dzBar {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    localDbar α w =
      ∑ j : Fin n,
        altDomCast (by omega : 1 + k = k + 1) (altWedge (dzBarForm n j) (localDzBar α w j)) := by
  dsimp only [localDbar]
  have hpiece : ∀ p ∈ Finset.range (k + 1),
      pointwiseBidegreeProj n (k + 1) p
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (α y)) w) =
        ∑ j : Fin n,
          altDomCast (by omega : 1 + k = k + 1)
            (altWedge (dzBarForm n j) (pointwiseBidegreeProj n k p (localDzBar α w j))) := by
    intro p hp
    have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hdiffp : DifferentiableAt ℝ (fun y ↦ pointwiseBidegreeProj n k p (α y)) w :=
      (pointwiseBidegreeProj n k p).differentiableAt.comp w hα
    rw [extDeriv_eq_sum_dz_add_dzBar hdiffp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdz : localDz (fun y ↦ pointwiseBidegreeProj n k p (α y)) w j =
        pointwiseBidegreeProj n k p (localDz α w j) := by
      dsimp only [localDz]
      have hf : fderiv ℝ (fun y ↦ pointwiseBidegreeProj n k p (α y)) w =
          (pointwiseBidegreeProj n k p).comp (fderiv ℝ α w) :=
        ((pointwiseBidegreeProj n k p).hasFDerivAt.comp w hα.hasFDerivAt).fderiv
      rw [hf, pointwiseBidegreeProj_smul_complex, map_sub, pointwiseBidegreeProj_smul_complex]
      rfl
    have hdzb : localDzBar (fun y ↦ pointwiseBidegreeProj n k p (α y)) w j =
        pointwiseBidegreeProj n k p (localDzBar α w j) :=
      localDzBar_comp_clm (pointwiseBidegreeProj n k p)
        (fun c x ↦ pointwiseBidegreeProj_smul_complex c x) hα j
    have hp1 : pointwiseBidegreeProj n k p (pointwiseBidegreeProj n k p (localDz α w j)) =
        pointwiseBidegreeProj n k p (localDz α w j) := by
      simpa using pointwiseBidegreeProj_comp (p₁ := p) (p₂ := p) (localDz α w j)
    have hp2 : pointwiseBidegreeProj n k p (pointwiseBidegreeProj n k p (localDzBar α w j)) =
        pointwiseBidegreeProj n k p (localDzBar α w j) := by
      simpa using pointwiseBidegreeProj_comp (p₁ := p) (p₂ := p) (localDzBar α w j)
    rw [map_add, hdz, hdzb, ← pointwiseBidegreeProj_altWedge_dzForm hple j hp1,
      pointwiseBidegreeProj_comp, ite_eq_right (by omega : p ≠ p + 1), zero_add,
      pointwiseBidegreeProj_altWedge_dzBarForm hple j hp2]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum_w :
      ∑ p ∈ Finset.range (k + 1),
          altDomCast (by omega : 1 + k = k + 1)
            (altWedge (dzBarForm n j) (pointwiseBidegreeProj n k p (localDzBar α w j))) =
        altDomCast (by omega : 1 + k = k + 1)
          (altWedge (dzBarForm n j)
            (∑ p ∈ Finset.range (k + 1), pointwiseBidegreeProj n k p (localDzBar α w j))) := by
    rw [← map_sum]
    congr 1
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
        ∑ p ∈ s, altWedge (dzBarForm n j) (f p) = altWedge (dzBarForm n j) (∑ p ∈ s, f p) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, altWedge_add_right, ih]
    exact hgen (Finset.range (k + 1)) _
  rw [hsum_w, sum_pointwiseBidegreeProj]

/-- Helper: finite-dimensionality gives continuity of any `ℂ`-linear map on alternating forms. -/
private lemma altForm_linearMap_toCLM {n k₁ k₂ : ℕ}
    (L : ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin k₂]→L[ℝ] ℂ)) :
    ∃ LC : ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k₂]→L[ℝ] ℂ),
      ∀ x, LC x = L x := by
  let coords : ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k₁ → Fin (2 * n)) → ℂ) :=
    { toFun := fun η I ↦ η (stdRealBasis n ∘ I)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective coords := fun η₁ η₂ h ↦
    alt_ext_on_stdRealBasis fun I ↦ congrFun h I
  have : Module.Finite ℝ ((Fin n → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) :=
    Module.Finite.of_injective coords hinj
  exact ⟨LinearMap.toContinuousLinearMap (L.restrictScalars ℝ), fun _ ↦ rfl⟩

/-- **FLAT-SPACE ANALYTIC KÄHLER IDENTITY ON `ℂ^n` (degree `1 → 0`)**:
`Λ_std (∂̄_loc α w) = (-i) • ∂*_std α w` for every differentiable `1`-form `α` at `w`! -/
theorem flat_kahler_identity_dbar_zero {n : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    altDualLefschetz (stdKahlerAltForm n) 0 (localDbar α w) =
      (-Complex.I) • localDelStarStd α w := by
  by_cases hn : 1 ≤ 2 * n
  · obtain ⟨starCLM, hstarCLM⟩ :=
      altForm_linearMap_toCLM (altHodgeStar hn (stdKahlerAltForm n))
    have hstar_diff :
        DifferentiableAt ℝ (fun y ↦ altHodgeStar hn (stdKahlerAltForm n) (α y)) w := by
      have hEq : (fun y ↦ altHodgeStar hn (stdKahlerAltForm n) (α y)) = fun y ↦ starCLM (α y) :=
        funext fun y ↦ (hstarCLM (α y)).symm
      rw [hEq]; exact starCLM.differentiableAt.comp w hα
    rw [localDbar_eq_sum_dzBar hα, map_sum]
    dsimp only [localDelStarStd]
    simp only [hn, ↓reduceDIte, smul_neg, neg_smul, neg_neg, localDbar_eq_sum_dzBar hstar_diff]
    rw [map_sum (altHodgeStar (by omega : 2 * n - 1 + 1 ≤ 2 * n) (stdKahlerAltForm n)),
      map_sum (altDomCast (by omega : 2 * n - (2 * n - 1 + 1) = 0)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdzb : localDzBar (fun y ↦ altHodgeStar hn (stdKahlerAltForm n) (α y)) w j =
        altHodgeStar hn (stdKahlerAltForm n) (localDzBar α w j) := by
      have hEq : (fun y ↦ altHodgeStar hn (stdKahlerAltForm n) (α y)) = fun y ↦ starCLM (α y) :=
        funext fun y ↦ (hstarCLM (α y)).symm
      rw [hEq, localDzBar_comp_clm starCLM (fun c x ↦ by rw [hstarCLM, hstarCLM, map_smul]) hα j,
        hstarCLM]
    rw [hdzb, stdKahler_pointwise_comm_dualLefschetz_dzBar_zero j (localDzBar α w j)]
    congr 1
    have hcast_w :
        altDomCast (by omega : 1 + (2 * n - 1) = 2 * n - 0)
            (altWedge (dzBarForm n j) (altHodgeStar hn (stdKahlerAltForm n) (localDzBar α w j))) =
          altDomCast (by omega : 2 * n - 1 + 1 = 2 * n - 0)
            (altDomCast (by omega : 1 + (2 * n - 1) = 2 * n - 1 + 1)
              (altWedge (dzBarForm n j)
                (altHodgeStar hn (stdKahlerAltForm n) (localDzBar α w j)))) := by
      rw [altDomCast_trans]
    rw [hcast_w, altHodgeStar_altDomCast (by omega : 2 * n - 1 + 1 ≤ 2 * n)
      (by omega : 2 * n - 0 ≤ 2 * n), altDomCast_trans]
  · have h0 : n = 0 := by omega
    subst h0
    have hn' : ¬ (0 + 1 ≤ 2 * 0) := by omega
    simp only [localDelStarStd, hn', ↓reduceDIte, smul_zero]
    rw [alt_eq_zero_of_gt_two_mul (by omega : 2 * 0 < 2) (localDbar α w), map_zero]

/-- **FLAT-SPACE ANALYTIC KÄHLER IDENTITY ON `ℂ^n` (degree `m + 2 → m + 1`)**:
`[Λ_std, ∂̄_loc] α w = (-i) • ∂*_std α w` for every differentiable `(m + 2)`-form `α` at `w`! -/
theorem flat_kahler_identity_dbar_succ {n m : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (m + 2)]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α w) :
    altDualLefschetz (stdKahlerAltForm n) (m + 1) (localDbar α w) -
      localDbar (fun y ↦ altDualLefschetz (stdKahlerAltForm n) m (α y)) w =
      (-Complex.I) • localDelStarStd α w := by
  obtain ⟨lamCLM, hlamCLM⟩ :=
    altForm_linearMap_toCLM (altDualLefschetz (stdKahlerAltForm n) m)
  have hlam_diff :
      DifferentiableAt ℝ (fun y ↦ altDualLefschetz (stdKahlerAltForm n) m (α y)) w := by
    have hEq : (fun y ↦ altDualLefschetz (stdKahlerAltForm n) m (α y)) = fun y ↦ lamCLM (α y) :=
      funext fun y ↦ (hlamCLM (α y)).symm
    rw [hEq]; exact lamCLM.differentiableAt.comp w hα
  rw [localDbar_eq_sum_dzBar hα, localDbar_eq_sum_dzBar hlam_diff, map_sum,
    ← Finset.sum_sub_distrib]
  have hlam_dzb : ∀ j : Fin n,
      localDzBar (fun y ↦ altDualLefschetz (stdKahlerAltForm n) m (α y)) w j =
        altDualLefschetz (stdKahlerAltForm n) m (localDzBar α w j) := fun j ↦ by
    have hEq : (fun y ↦ altDualLefschetz (stdKahlerAltForm n) m (α y)) = fun y ↦ lamCLM (α y) :=
      funext fun y ↦ (hlamCLM (α y)).symm
    rw [hEq, localDzBar_comp_clm lamCLM (fun c x ↦ by rw [hlamCLM, hlamCLM, map_smul]) hα j,
      hlamCLM]
  simp_rw [hlam_dzb]
  have hsum_id :
      (∑ j : Fin n,
        (altDualLefschetz (stdKahlerAltForm n) (m + 1)
            (altDomCast (by omega : 1 + (m + 2) = (m + 1) + 2)
              (altWedge (dzBarForm n j) (localDzBar α w j))) -
          altDomCast (by omega : 1 + m = m + 1)
            (altWedge (dzBarForm n j)
              (altDualLefschetz (stdKahlerAltForm n) m (localDzBar α w j))))) =
      ∑ j : Fin n,
        Complex.I •
          if hm : m + 2 ≤ 2 * n then
            altDomCast (by omega : 2 * n - (2 * n - (m + 1)) = m + 1)
              (altHodgeStar (by omega : 2 * n - (m + 1) ≤ 2 * n) (stdKahlerAltForm n)
                (altDomCast (by omega : 1 + (2 * n - (m + 2)) = 2 * n - (m + 1))
                  (altWedge (dzBarForm n j)
                    (altHodgeStar hm (stdKahlerAltForm n) (localDzBar α w j)))))
          else 0 :=
    Finset.sum_congr rfl fun j _ ↦
      stdKahler_pointwise_comm_dualLefschetz_dzBar_succ j (localDzBar α w j)
  rw [hsum_id]
  by_cases hm : m + 2 ≤ 2 * n
  · obtain ⟨starCLM, hstarCLM⟩ :=
      altForm_linearMap_toCLM (altHodgeStar hm (stdKahlerAltForm n))
    have hstar_diff :
        DifferentiableAt ℝ (fun y ↦ altHodgeStar hm (stdKahlerAltForm n) (α y)) w := by
      have hEq : (fun y ↦ altHodgeStar hm (stdKahlerAltForm n) (α y)) = fun y ↦ starCLM (α y) :=
        funext fun y ↦ (hstarCLM (α y)).symm
      rw [hEq]; exact starCLM.differentiableAt.comp w hα
    dsimp only [localDelStarStd]
    simp only [hm, ↓reduceDIte, smul_neg, neg_smul, neg_neg, localDbar_eq_sum_dzBar hstar_diff]
    rw [map_sum (altHodgeStar (by omega : 2 * n - (m + 2) + 1 ≤ 2 * n) (stdKahlerAltForm n)),
      map_sum (altDomCast (by omega : 2 * n - (2 * n - (m + 2) + 1) = m + 1)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdzb : localDzBar (fun y ↦ altHodgeStar hm (stdKahlerAltForm n) (α y)) w j =
        altHodgeStar hm (stdKahlerAltForm n) (localDzBar α w j) := by
      have hEq : (fun y ↦ altHodgeStar hm (stdKahlerAltForm n) (α y)) = fun y ↦ starCLM (α y) :=
        funext fun y ↦ (hstarCLM (α y)).symm
      rw [hEq, localDzBar_comp_clm starCLM (fun c x ↦ by rw [hstarCLM, hstarCLM, map_smul]) hα j,
        hstarCLM]
    rw [hdzb]
    congr 1
    have hcast_w :
        altDomCast (by omega : 1 + (2 * n - (m + 2)) = 2 * n - (m + 1))
            (altWedge (dzBarForm n j) (altHodgeStar hm (stdKahlerAltForm n) (localDzBar α w j))) =
          altDomCast (by omega : 2 * n - (m + 2) + 1 = 2 * n - (m + 1))
            (altDomCast (by omega : 1 + (2 * n - (m + 2)) = 2 * n - (m + 2) + 1)
              (altWedge (dzBarForm n j)
                (altHodgeStar hm (stdKahlerAltForm n) (localDzBar α w j)))) := by
      rw [altDomCast_trans]
    rw [hcast_w, altHodgeStar_altDomCast (by omega : 2 * n - (m + 2) + 1 ≤ 2 * n)
      (by omega : 2 * n - (m + 1) ≤ 2 * n), altDomCast_trans]
  · simp [localDelStarStd, hm]

-- === SECTION 3: Holomorphic Quadratic Kähler Normal Coordinates & Global Kähler Identities ===

/-- Helper: an alternating form-valued map has zero Fréchet derivative at `z₀` iff every vector
evaluation `z ↦ f z v` has zero Fréchet derivative at `z₀`. -/
lemma hasFDerivAt_altForm_zero_of_apply {n k : ℕ}
    {f : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {z₀ : Fin n → ℂ}
    (h : ∀ v : Fin k → Fin n → ℂ, HasFDerivAt (fun z ↦ f z v) (0 : (Fin n → ℂ) →L[ℝ] ℂ) z₀) :
    HasFDerivAt f (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)) z₀ := by
  let coords : ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (2 * n)) → ℂ) :=
    { toFun := fun η I ↦ η (stdRealBasis n ∘ I)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective coords := fun η₁ η₂ hEq ↦
    alt_ext_on_stdRealBasis fun I ↦ congrFun hEq I
  have : Module.Finite ℝ ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    Module.Finite.of_injective coords hinj
  obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let recCLM : ((Fin k → Fin (2 * n)) → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap recLin
  have hpi : HasFDerivAt (fun z ↦ coords (f z)) 0 z₀ :=
    hasFDerivAt_pi.mpr fun I ↦ h (stdRealBasis n ∘ I)
  have hcomp := recCLM.hasFDerivAt.comp z₀ hpi
  have hEq : (fun z ↦ recCLM (coords (f z))) = f :=
    funext fun z ↦ LinearMap.congr_fun hrec (f z)
  have h0 : recCLM.comp (0 : (Fin n → ℂ) →L[ℝ] ((Fin k → Fin (2 * n)) → ℂ)) = 0 := by
    ext x v; simp
  simpa only [Function.comp_def, hEq, h0] using hcomp

/-- Helper: an alternating form-valued map is `ℝ`-differentiable at `z₀` iff every vector
evaluation `z ↦ f z v` is `ℝ`-differentiable at `z₀`. -/
lemma differentiableAt_altForm_of_apply {n k : ℕ}
    {f : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {z₀ : Fin n → ℂ}
    (h : ∀ v : Fin k → Fin n → ℂ, DifferentiableAt ℝ (fun z ↦ f z v) z₀) :
    DifferentiableAt ℝ f z₀ := by
  let coords : ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (2 * n)) → ℂ) :=
    { toFun := fun η I ↦ η (stdRealBasis n ∘ I)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective coords := fun η₁ η₂ hEq ↦
    alt_ext_on_stdRealBasis fun I ↦ congrFun hEq I
  have : Module.Finite ℝ ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    Module.Finite.of_injective coords hinj
  obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let recCLM : ((Fin k → Fin (2 * n)) → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap recLin
  have hpi : DifferentiableAt ℝ (fun z ↦ coords (f z)) z₀ :=
    differentiableAt_pi.mpr fun I ↦ h (stdRealBasis n ∘ I)
  have hcomp := recCLM.differentiableAt.comp z₀ hpi
  have hEq : (fun z ↦ recCLM (coords (f z))) = f :=
    funext fun z ↦ LinearMap.congr_fun hrec (f z)
  simpa only [Function.comp_def, hEq] using hcomp

/-- Pullback of a differentiable `k`-form along a `C^ω` map `Φ` is `ℝ`-differentiable at `z₀`. -/
lemma differentiableAt_pullback {n k : ℕ}
    {α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {z₀ : Fin n → ℂ}
    (hα : DifferentiableAt ℝ α (Φ z₀)) (hΦ : ContDiffAt ℝ ω Φ z₀) :
    DifferentiableAt ℝ
      (fun z ↦ (α (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) z₀ := by
  refine differentiableAt_altForm_of_apply fun v ↦ ?_
  have hbasis : ∀ (η : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (u : Fin k → Fin n → ℂ),
      η u = ∑ I : Fin k → Fin (2 * n),
        (((∏ r : Fin k, (stdRealBasis n).repr (u r) (I r) : ℝ) : ℂ)) *
          η (stdRealBasis n ∘ I) := by
    intro η u
    have hu : u = fun r ↦ ∑ a : Fin (2 * n),
        (stdRealBasis n).repr (u r) a • stdRealBasis n a :=
      funext fun r ↦ ((stdRealBasis n).sum_repr (u r)).symm
    conv_lhs => rw [hu]
    change η.toAlternatingMap.toMultilinearMap
        (fun r ↦ ∑ a ∈ (Finset.univ : Finset (Fin (2 * n))),
          (stdRealBasis n).repr (u r) a • stdRealBasis n a) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change η (fun r ↦ (stdRealBasis n).repr (u r) (I r) • stdRealBasis n (I r)) = _
    rw [η.map_smul_univ, Complex.real_smul]
    rfl
  have hEq :
      (fun z ↦ ((α (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) v) =
      fun z ↦ ∑ I : Fin k → Fin (2 * n),
        Complex.ofRealCLM
          (∏ r : Fin k, (stdRealBasis n).repr (fderiv ℝ Φ z (v r)) (I r)) *
          α (Φ z) (stdRealBasis n ∘ I) := by
    funext z
    exact hbasis (α (Φ z)) (fderiv ℝ Φ z ∘ v)
  rw [hEq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) z₀ :=
    (hΦ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hΦd : DifferentiableAt ℝ Φ z₀ := hΦ.differentiableAt (by simp)
  refine DifferentiableAt.fun_sum fun I _ ↦ DifferentiableAt.mul ?_ ?_
  · refine Complex.ofRealCLM.differentiableAt.comp z₀ ?_
    have hprod : ∀ (s : Finset (Fin k)),
        DifferentiableAt ℝ
          (fun z ↦ ∏ r ∈ s, (stdRealBasis n).repr (fderiv ℝ Φ z (v r)) (I r)) z₀ := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hrs ih =>
        have hEq_p :
            (fun z ↦ ∏ j ∈ insert r s, (stdRealBasis n).repr (fderiv ℝ Φ z (v j)) (I j)) =
            fun z ↦ (stdRealBasis n).repr (fderiv ℝ Φ z (v r)) (I r) *
              ∏ j ∈ s, (stdRealBasis n).repr (fderiv ℝ Φ z (v j)) (I j) := by
          funext z; exact Finset.prod_insert hrs
        rw [hEq_p]
        let coordCLM : (Fin n → ℂ) →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap ((stdRealBasis n).coord (I r))
        have h1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Φ z (v r)) z₀ :=
          (ContinuousLinearMap.apply ℝ (Fin n → ℂ) (v r)).differentiableAt.comp z₀ hdf
        exact (coordCLM.differentiableAt.comp z₀ h1).mul ih
    exact hprod Finset.univ
  · exact (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
      (stdRealBasis n ∘ I)).differentiableAt.comp z₀ (hα.comp z₀ hΦd)

/-- Hermitian matrix associated to a pointwise real `(1, 1)` `2`-form `η`:
`H_{s r} = Re(η(e_s, i e_r)) + i • Re(η(e_s, e_r))`. -/
def hermitianMatrixOfTwoForm {n : ℕ} (η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) (s r : Fin n) : ℂ :=
  ((η ![Pi.single s (1 : ℂ), Complex.I • Pi.single r (1 : ℂ)]).re : ℂ) +
    ((η ![Pi.single s (1 : ℂ), Pi.single r (1 : ℂ)]).re : ℂ) * Complex.I

lemma hermitianMatrixOfTwoForm_conj_symm {n : ℕ}
    (η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (s r : Fin n) :
    star (hermitianMatrixOfTwoForm η r s) = hermitianMatrixOfTwoForm η s r := by
  have hswap_gen : ∀ u v : Fin n → ℂ, η ![v, u] = -η ![u, v] := fun u v ↦ by
    have hEq : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
      funext k; fin_cases k <;> rfl
    rw [← hEq]
    exact η.map_swap ![u, v] (by decide)
  have hswap1 : η ![Pi.single r (1 : ℂ), Pi.single s (1 : ℂ)] =
      -η ![Pi.single s (1 : ℂ), Pi.single r (1 : ℂ)] := hswap_gen _ _
  have hswap2 : η ![Pi.single r (1 : ℂ), Complex.I • Pi.single s (1 : ℂ)] =
      η ![Pi.single s (1 : ℂ), Complex.I • Pi.single r (1 : ℂ)] := by
    have h1 := hJ (Pi.single r (1 : ℂ)) (Complex.I • Pi.single s (1 : ℂ))
    have hI2 : Complex.I • (Complex.I • Pi.single s (1 : ℂ)) = (-1 : ℝ) • Pi.single s (1 : ℂ) := by
      ext m
      change Complex.I * (Complex.I * (Pi.single s (1 : ℂ) : Fin n → ℂ) m) =
        (-1 : ℝ) • (Pi.single s (1 : ℂ) : Fin n → ℂ) m
      rw [← mul_assoc, Complex.I_mul_I, Complex.real_smul]; simp
    rw [hI2] at h1
    have hupd : ![Complex.I • Pi.single r (1 : ℂ), (-1 : ℝ) • Pi.single s (1 : ℂ)] =
        Function.update ![Complex.I • Pi.single r (1 : ℂ), Pi.single s (1 : ℂ)] 1
          ((-1 : ℝ) • Pi.single s (1 : ℂ)) := by
      funext k; fin_cases k <;> rfl
    have hupd' : Function.update ![Complex.I • Pi.single r (1 : ℂ), Pi.single s (1 : ℂ)] 1
        (Pi.single s (1 : ℂ)) =
        ![Complex.I • Pi.single r (1 : ℂ), Pi.single s (1 : ℂ)] := by
      funext k; fin_cases k <;> rfl
    rw [hupd, η.map_update_smul, hupd', hswap_gen, neg_one_smul, neg_neg] at h1
    exact h1.symm
  dsimp only [hermitianMatrixOfTwoForm]
  rw [hswap1, hswap2]
  apply Complex.ext <;> simp

lemma hermitianMatrixOfTwoForm_stdKahler {n : ℕ} (s r : Fin n) :
    hermitianMatrixOfTwoForm (stdKahlerAltForm n) s r = if s = r then 1 else 0 := by
  dsimp only [hermitianMatrixOfTwoForm]
  have hs_ev : stdRealBasis n ⟨2 * s.val, by omega⟩ = Pi.single s (1 : ℂ) := stdRealBasis_even n s
  have hr_ev : stdRealBasis n ⟨2 * r.val, by omega⟩ = Pi.single r (1 : ℂ) := stdRealBasis_even n r
  have hr_od : stdRealBasis n ⟨2 * r.val + 1, by omega⟩ = Pi.single r Complex.I :=
    stdRealBasis_odd n r
  have h1 : stdKahlerAltForm n ![Pi.single s (1 : ℂ), Complex.I • Pi.single r (1 : ℂ)] =
      if s = r then 1 else 0 := by
    have hI : Complex.I • Pi.single r (1 : ℂ) = Pi.single r Complex.I := by
      funext m; by_cases hm : m = r <;> simp [hm]
    rw [hI, ← hs_ev, ← hr_od, stdKahlerAltForm_stdRealBasis]
    have h1' : (2 * s.val) / 2 = s.val := by omega
    have h2' : (2 * r.val + 1) / 2 = r.val := by omega
    have h3' : (2 * s.val) % 2 = 0 := by omega
    have h4' : (2 * r.val + 1) % 2 = 1 := by omega
    by_cases hsr : s = r
    · subst hsr; simp [h1', h2', h3', h4']
    · have hval : s.val ≠ r.val := fun h ↦ hsr (Fin.ext h)
      simp [h1', h2', hval, hsr]
  have h2 : stdKahlerAltForm n ![Pi.single s (1 : ℂ), Pi.single r (1 : ℂ)] = 0 := by
    rw [← hs_ev, ← hr_ev, stdKahlerAltForm_stdRealBasis]
    have h3' : (2 * s.val) % 2 = 0 := by omega
    have h4' : (2 * r.val) % 2 = 0 := by omega
    simp [h3', h4']
  rw [h1, h2]
  by_cases hsr : s = r <;> simp [hsr]

/-- **Hermitian `(1, 1)`-Form Coordinate Formula**: every real `(1, 1)` `2`-form `η` satisfies
`η = (i/2) • ∑_{s, r} H_{s r} • (dz_r ∧ dz̄_s)`! -/
lemma twoForm_eq_sum_dz_wedge_dzBar {n : ℕ} (η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (hreal : ∀ u v, (η ![u, v]).im = 0)
    (hJ : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    η = (Complex.I / 2 : ℂ) • ∑ s : Fin n, ∑ r : Fin n,
      hermitianMatrixOfTwoForm η s r • altWedge (dzForm n r) (dzBarForm n s) := by
  have heval_rhs : ∀ u v : Fin n → ℂ,
      ((Complex.I / 2 : ℂ) • ∑ s : Fin n, ∑ r : Fin n,
        hermitianMatrixOfTwoForm η s r • altWedge (dzForm n r) (dzBarForm n s)) ![u, v] =
      (Complex.I / 2 : ℂ) * ∑ s : Fin n, ∑ r : Fin n,
        hermitianMatrixOfTwoForm η s r * (u r * star (v s) - v r * star (u s)) := by
    intro u v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hw := altWedge_one_left (dzForm n r) (dzBarForm n s) ![u, v]
    have hr1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by funext m; fin_cases m; rfl
    simpa [altDomCast_apply, Fin.sum_univ_two, Fin.succAbove_zero, hr1,
      dzForm_apply, dzBarForm_apply, sub_eq_add_neg] using hw
  apply alt_ext_on_stdRealBasis
  intro I
  have hI : stdRealBasis n ∘ I = ![stdRealBasis n (I 0), stdRealBasis n (I 1)] := by
    funext m; fin_cases m <;> rfl
  rw [hI, heval_rhs]
  let a : Fin n := ⟨(I 0).val / 2, by omega⟩
  let b : Fin n := ⟨(I 1).val / 2, by omega⟩
  have hreal_eq : ∀ u v, ((η ![u, v]).re : ℂ) = η ![u, v] := fun u v ↦
    Complex.ext (by simp) (by simp [hreal u v])
  have hswap_gen : ∀ u v : Fin n → ℂ, η ![v, u] = -η ![u, v] := fun u v ↦ by
    have hEq : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by
      funext k; fin_cases k <;> rfl
    rw [← hEq]
    exact η.map_swap ![u, v] (by decide)
  have hconj_ab : star (hermitianMatrixOfTwoForm η b a) = hermitianMatrixOfTwoForm η a b :=
    hermitianMatrixOfTwoForm_conj_symm η hJ a b
  have hba_sub : hermitianMatrixOfTwoForm η b a - hermitianMatrixOfTwoForm η a b =
      (-2 * Complex.I) * η ![Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)] := by
    have hre1 : (hermitianMatrixOfTwoForm η b a).re = (hermitianMatrixOfTwoForm η a b).re := by
      have := congrArg Complex.re hconj_ab; simpa using this
    have him1 : (hermitianMatrixOfTwoForm η b a).im = -(hermitianMatrixOfTwoForm η a b).im := by
      have := congrArg Complex.im hconj_ab; simp at this; linarith
    have him_ab : (hermitianMatrixOfTwoForm η a b).im =
        (η ![Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)]).re := by
      simp [hermitianMatrixOfTwoForm]
    rw [← hreal_eq]
    apply Complex.ext
    · simp [hre1]
    · simp only [Complex.sub_im, him1, him_ab, Complex.mul_im, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      norm_num; ring
  have hba_add : hermitianMatrixOfTwoForm η b a + hermitianMatrixOfTwoForm η a b =
      (2 : ℂ) * η ![Pi.single a (1 : ℂ), Complex.I • Pi.single b (1 : ℂ)] := by
    have hre1 : (hermitianMatrixOfTwoForm η b a).re = (hermitianMatrixOfTwoForm η a b).re := by
      have := congrArg Complex.re hconj_ab; simpa using this
    have him1 : (hermitianMatrixOfTwoForm η b a).im = -(hermitianMatrixOfTwoForm η a b).im := by
      have := congrArg Complex.im hconj_ab; simp at this; linarith
    have hre_ab : (hermitianMatrixOfTwoForm η a b).re =
        (η ![Pi.single a (1 : ℂ), Complex.I • Pi.single b (1 : ℂ)]).re := by
      simp [hermitianMatrixOfTwoForm]
    rw [← hreal_eq]
    apply Complex.ext
    · simp only [Complex.add_re, hre1, hre_ab, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num; ring
    · simp [him1]
  have hI0_even : (I 0).val % 2 = 0 → stdRealBasis n (I 0) = Pi.single a (1 : ℂ) := fun h ↦ by
    have hEq : I 0 = ⟨2 * a.val, by omega⟩ := by ext; dsimp [a]; omega
    rw [hEq, stdRealBasis_even]
  have hI0_odd : (I 0).val % 2 ≠ 0 → stdRealBasis n (I 0) = Complex.I • Pi.single a (1 : ℂ) :=
    fun h ↦ by
      have hEq : I 0 = ⟨2 * a.val + 1, by omega⟩ := by ext; dsimp [a]; omega
      rw [hEq, stdRealBasis_odd]
      funext m; by_cases hm : m = a <;> simp [hm]
  have hI1_even : (I 1).val % 2 = 0 → stdRealBasis n (I 1) = Pi.single b (1 : ℂ) := fun h ↦ by
    have hEq : I 1 = ⟨2 * b.val, by omega⟩ := by ext; dsimp [b]; omega
    rw [hEq, stdRealBasis_even]
  have hI1_odd : (I 1).val % 2 ≠ 0 → stdRealBasis n (I 1) = Complex.I • Pi.single b (1 : ℂ) :=
    fun h ↦ by
      have hEq : I 1 = ⟨2 * b.val + 1, by omega⟩ := by ext; dsimp [b]; omega
      rw [hEq, stdRealBasis_odd]
      funext m; by_cases hm : m = b <;> simp [hm]
  by_cases h0 : (I 0).val % 2 = 0 <;> by_cases h1 : (I 1).val % 2 = 0
  · rw [hI0_even h0, hI1_even h1]
    have hsum :
        ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Pi.single a (1 : ℂ) : Fin n → ℂ) r * star ((Pi.single b (1 : ℂ) : Fin n → ℂ) s) -
             (Pi.single b (1 : ℂ) : Fin n → ℂ) r * star ((Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
        hermitianMatrixOfTwoForm η b a - hermitianMatrixOfTwoForm η a b := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro r _ hra; simp [Pi.single_eq_of_ne hra]
          · intro hn; exact (hn (Finset.mem_univ a)).elim
        · intro s _ hsb
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsb]
        · intro hn; exact (hn (Finset.mem_univ b)).elim
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        · intro s _ hsa
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsa]
        · intro hn; exact (hn (Finset.mem_univ a)).elim
    rw [hsum, hba_sub]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination η ![Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)] * hI2
  · rw [hI0_even h0, hI1_odd h1]
    have hsum :
        ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Pi.single a (1 : ℂ) : Fin n → ℂ) r *
              star ((Complex.I • Pi.single b (1 : ℂ) : Fin n → ℂ) s) -
             (Complex.I • Pi.single b (1 : ℂ) : Fin n → ℂ) r *
              star ((Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
        (-Complex.I) * (hermitianMatrixOfTwoForm η b a + hermitianMatrixOfTwoForm η a b) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
      have hs1 : ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Pi.single a (1 : ℂ) : Fin n → ℂ) r *
              star (Complex.I * (Pi.single b (1 : ℂ) : Fin n → ℂ) s)) =
          (-Complex.I) * hermitianMatrixOfTwoForm η b a := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [mul_comm]
          · intro r _ hra; simp [Pi.single_eq_of_ne hra]
          · intro hn; exact (hn (Finset.mem_univ a)).elim
        · intro s _ hsb
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsb]
        · intro hn; exact (hn (Finset.mem_univ b)).elim
      have hs2 : ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            (Complex.I * (Pi.single b (1 : ℂ) : Fin n → ℂ) r *
              star ((Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
          Complex.I * hermitianMatrixOfTwoForm η a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        · intro s _ hsa
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsa]
        · intro hn; exact (hn (Finset.mem_univ a)).elim
      rw [hs1, hs2]; ring
    rw [hsum, hba_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination η ![Pi.single a (1 : ℂ), Complex.I • Pi.single b (1 : ℂ)] * hI2
  · rw [hI0_odd h0, hI1_even h1]
    have hsw_lhs : η ![Complex.I • Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)] =
        -η ![Pi.single b (1 : ℂ), Complex.I • Pi.single a (1 : ℂ)] := hswap_gen _ _
    have hab_add : hermitianMatrixOfTwoForm η a b + hermitianMatrixOfTwoForm η b a =
        (2 : ℂ) * η ![Pi.single b (1 : ℂ), Complex.I • Pi.single a (1 : ℂ)] := by
      have hconj_ba : star (hermitianMatrixOfTwoForm η a b) = hermitianMatrixOfTwoForm η b a :=
        hermitianMatrixOfTwoForm_conj_symm η hJ b a
      have hre1 : (hermitianMatrixOfTwoForm η a b).re = (hermitianMatrixOfTwoForm η b a).re := by
        have := congrArg Complex.re hconj_ba; simpa using this
      have him1 : (hermitianMatrixOfTwoForm η a b).im = -(hermitianMatrixOfTwoForm η b a).im := by
        have := congrArg Complex.im hconj_ba; simp at this; linarith
      have hre_ba : (hermitianMatrixOfTwoForm η b a).re =
          (η ![Pi.single b (1 : ℂ), Complex.I • Pi.single a (1 : ℂ)]).re := by
        simp [hermitianMatrixOfTwoForm]
      rw [← hreal_eq]
      apply Complex.ext
      · simp only [Complex.add_re, hre1, hre_ba, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im]
        norm_num; ring
      · simp [him1]
    have hsum :
        ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Complex.I • Pi.single a (1 : ℂ) : Fin n → ℂ) r *
              star ((Pi.single b (1 : ℂ) : Fin n → ℂ) s) -
             (Pi.single b (1 : ℂ) : Fin n → ℂ) r *
              star ((Complex.I • Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
        Complex.I * (hermitianMatrixOfTwoForm η a b + hermitianMatrixOfTwoForm η b a) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
      have hs1 : ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            (Complex.I * (Pi.single a (1 : ℂ) : Fin n → ℂ) r *
              star ((Pi.single b (1 : ℂ) : Fin n → ℂ) s)) =
          Complex.I * hermitianMatrixOfTwoForm η b a := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [mul_comm]
          · intro r _ hra; simp [Pi.single_eq_of_ne hra]
          · intro hn; exact (hn (Finset.mem_univ a)).elim
        · intro s _ hsb
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsb]
        · intro hn; exact (hn (Finset.mem_univ b)).elim
      have hs2 : ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Pi.single b (1 : ℂ) : Fin n → ℂ) r *
              star (Complex.I * (Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
          (-Complex.I) * hermitianMatrixOfTwoForm η a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        · intro s _ hsa
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsa]
        · intro hn; exact (hn (Finset.mem_univ a)).elim
      rw [hs1, hs2]; ring
    rw [hsw_lhs, hsum, hab_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -η ![Pi.single b (1 : ℂ), Complex.I • Pi.single a (1 : ℂ)] * hI2
  · rw [hI0_odd h0, hI1_odd h1, hJ]
    have hsum :
        ∑ s : Fin n, ∑ r : Fin n,
          hermitianMatrixOfTwoForm η s r *
            ((Complex.I • Pi.single a (1 : ℂ) : Fin n → ℂ) r *
              star ((Complex.I • Pi.single b (1 : ℂ) : Fin n → ℂ) s) -
             (Complex.I • Pi.single b (1 : ℂ) : Fin n → ℂ) r *
              star ((Complex.I • Pi.single a (1 : ℂ) : Fin n → ℂ) s)) =
        hermitianMatrixOfTwoForm η b a - hermitianMatrixOfTwoForm η a b := by
      simp only [mul_sub, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
      have hIstar : Complex.I * star Complex.I = 1 := by simp
      congr 1
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [Complex.I_mul_I]
          · intro r _ hra; simp [Pi.single_eq_of_ne hra]
          · intro hn; exact (hn (Finset.mem_univ a)).elim
        · intro s _ hsb
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsb]
        · intro hn; exact (hn (Finset.mem_univ b)).elim
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [Complex.I_mul_I]
          · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        · intro s _ hsa
          exact Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hsa]
        · intro hn; exact (hn (Finset.mem_univ a)).elim
    rw [hsum, hba_sub]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination η ![Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)] * hI2

/-- Explicit `(2, 1)`-extractor on `3`-forms (applies `eval(e) - i eval(ie)` to slots `0, 1` and
`eval(e) + i eval(ie)` to slot `2`), isolating the `(2, 1)`-component cleanly! -/
def proj21Eval {n : ℕ} (l r s : Fin n) :
    ((Fin n → ℂ) [⋀^Fin 3]→L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun η :=
    let e : Fin n → Fin n → ℂ := fun k ↦ Pi.single k (1 : ℂ)
    let ie : Fin n → Fin n → ℂ := fun k ↦ Complex.I • e k
    (η ![e l, e r, e s] - Complex.I * η ![ie l, e r, e s] -
      Complex.I * η ![e l, ie r, e s] - η ![ie l, ie r, e s]) +
    Complex.I *
      (η ![e l, e r, ie s] - Complex.I * η ![ie l, e r, ie s] -
        Complex.I * η ![e l, ie r, ie s] - η ![ie l, ie r, ie s])
  map_add' η₁ η₂ := by simp; ring
  map_smul' c η := by simp; ring

lemma altWedge_three_apply {n : ℕ}
    (θ₁ θ₂ θ₃ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (u v w : Fin n → ℂ) :
    altDomCast (by omega : 1 + 2 = 3) (altWedge θ₁ (altWedge θ₂ θ₃)) ![u, v, w] =
      θ₁ ![u] * (θ₂ ![v] * θ₃ ![w] - θ₂ ![w] * θ₃ ![v]) -
      θ₁ ![v] * (θ₂ ![u] * θ₃ ![w] - θ₂ ![w] * θ₃ ![u]) +
      θ₁ ![w] * (θ₂ ![u] * θ₃ ![v] - θ₂ ![v] * θ₃ ![u]) := by
  have h1 : altWedge θ₁ (altWedge θ₂ θ₃) (![u, v, w] ∘ finCongr (by omega : 1 + 2 = 3)) =
      ∑ i : Fin 3, (-1 : ℂ) ^ i.val * θ₁ ![![u, v, w] i] *
        altWedge θ₂ θ₃ (i.removeNth ![u, v, w]) :=
    altWedge_one_left θ₁ (altWedge θ₂ θ₃) ![u, v, w]
  have h2 : ∀ a b : Fin n → ℂ, altWedge θ₂ θ₃ ![a, b] =
      θ₂ ![a] * θ₃ ![b] - θ₂ ![b] * θ₃ ![a] := fun a b ↦ by
    have hw := altWedge_one_left θ₂ θ₃ ![a, b]
    have hr1 : Fin.removeNth (1 : Fin 2) ![a, b] = ![a] := by funext m; fin_cases m; rfl
    simpa [altDomCast_apply, Fin.sum_univ_two, Fin.succAbove_zero, hr1, sub_eq_add_neg] using hw
  rw [Fin.sum_univ_three] at h1
  have hr0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
    funext m; fin_cases m <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
    funext m; fin_cases m <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
    funext m; fin_cases m <;> rfl
  have hcast : altDomCast (by omega : 1 + 2 = 3) (altWedge θ₁ (altWedge θ₂ θ₃)) ![u, v, w] =
      altWedge θ₁ (altWedge θ₂ θ₃) (![u, v, w] ∘ finCongr (by omega : 1 + 2 = 3)) := rfl
  have h0v : ![u, v, w] 0 = u := rfl
  have h1v : ![u, v, w] 1 = v := rfl
  have h2v : ![u, v, w] 2 = w := rfl
  rw [hcast, h1, hr0, hr1, hr2, h0v, h1v, h2v, h2 v w, h2 u w, h2 u v]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

lemma proj21Eval_dzBar_dz_dzBar {n : ℕ} (a b c l r s : Fin n) :
    proj21Eval l r s
      (altDomCast (by omega : 1 + 2 = 3)
        (altWedge (dzBarForm n a) (altWedge (dzForm n b) (dzBarForm n c)))) = 0 := by
  have hdz_e : ∀ p q : Fin n, dzForm n p ![Pi.single q (1 : ℂ)] = if p = q then 1 else 0 := by
    intro p q; rw [dzForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdz_ie : ∀ p q : Fin n,
      dzForm n p ![Complex.I • Pi.single q (1 : ℂ)] =
        Complex.I * (if p = q then 1 else 0) := by
    intro p q; rw [dzForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdzb_e : ∀ p q : Fin n, dzBarForm n p ![Pi.single q (1 : ℂ)] = if p = q then 1 else 0 := by
    intro p q; rw [dzBarForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdzb_ie : ∀ p q : Fin n,
      dzBarForm n p ![Complex.I • Pi.single q (1 : ℂ)] =
        (-Complex.I) * (if p = q then 1 else 0) := by
    intro p q; rw [dzBarForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  dsimp only [proj21Eval, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [altWedge_three_apply, hdz_e, hdz_ie, hdzb_e, hdzb_ie]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  ring

lemma proj21Eval_dz_dz_dzBar {n : ℕ} (a b c l r s : Fin n) :
    proj21Eval l r s
      (altDomCast (by omega : 1 + 2 = 3)
        (altWedge (dzForm n a) (altWedge (dzForm n b) (dzBarForm n c)))) =
      (8 : ℂ) * (if c = s then 1 else 0) *
        ((if a = l then 1 else 0) * (if b = r then 1 else 0) -
         (if a = r then 1 else 0) * (if b = l then 1 else 0)) := by
  have hdz_e : ∀ p q : Fin n, dzForm n p ![Pi.single q (1 : ℂ)] = if p = q then 1 else 0 := by
    intro p q; rw [dzForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdz_ie : ∀ p q : Fin n,
      dzForm n p ![Complex.I • Pi.single q (1 : ℂ)] =
        Complex.I * (if p = q then 1 else 0) := by
    intro p q; rw [dzForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdzb_e : ∀ p q : Fin n, dzBarForm n p ![Pi.single q (1 : ℂ)] = if p = q then 1 else 0 := by
    intro p q; rw [dzBarForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  have hdzb_ie : ∀ p q : Fin n,
      dzBarForm n p ![Complex.I • Pi.single q (1 : ℂ)] =
        (-Complex.I) * (if p = q then 1 else 0) := by
    intro p q; rw [dzBarForm_apply, Matrix.cons_val_zero]; by_cases h : p = q <;> simp [h]
  dsimp only [proj21Eval, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [altWedge_three_apply, hdz_e, hdz_ie, hdzb_e, hdzb_ie]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  ring

/-- **LOCAL HOLOMORPHIC QUADRATIC KÄHLER NORMAL COORDINATES**:
Given any smooth real `(1, 1)` Kähler `2`-form `ωf` near `w₀ ∈ U` with `d ωf(w₀) = 0`, there
exists a quadratic holomorphic polynomial coordinate change `Φ : ℂ^n → ℂ^n` (`Φ(0) = w₀`,
`det D_ℝ Φ ≠ 0` on an open neighborhood `V` of `0`) whose pullback `ωt(z) = (Φ^* ωf)(z)`
osculates the flat Euclidean Kähler form to **second order**:
`ωt(0) = stdKahlerAltForm n` AND **`fderiv ℝ ωt 0 = 0`**! -/
theorem exists_kahler_normal_quadratic {n : ℕ} {U : Set (Fin n → ℂ)} {w₀ : Fin n → ℂ}
    (hU : IsOpen U) (hw₀ : w₀ ∈ U)
    {ωf : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hω_cd : ContDiffOn ℝ ω ωf U)
    (hreal : ∀ w ∈ U, ∀ u v, (ωf w ![u, v]).im = 0)
    (hJ : ∀ w ∈ U, ∀ u v, ωf w ![Complex.I • u, Complex.I • v] = ωf w ![u, v])
    (hpos : ∀ u ≠ 0, 0 < (ωf w₀ ![u, Complex.I • u]).re)
    (hclosed : extDeriv ωf w₀ = 0) :
    ∃ (Φ : (Fin n → ℂ) → (Fin n → ℂ)) (V : Set (Fin n → ℂ)),
      ContDiff ℂ ω Φ ∧
      IsOpen V ∧
      (0 : Fin n → ℂ) ∈ V ∧
      Φ 0 = w₀ ∧
      (∀ z ∈ V, Φ z ∈ U) ∧
      (∀ z ∈ V, LinearMap.det (fderiv ℝ Φ z).toLinearMap ≠ 0) ∧
      (∀ z v, fderiv ℝ Φ z (Complex.I • v) = Complex.I • fderiv ℝ Φ z v) ∧
      ((ωf (Φ 0)).compContinuousLinearMap (fderiv ℝ Φ 0) = stdKahlerAltForm n) ∧
      HasFDerivAt (fun z ↦ (ωf (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z))
        (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0 := by
  -- Step 1: Unitary diagonalization at `w₀` via `exists_kahler_unitary_diag`.
  obtain ⟨T, hT⟩ := exists_kahler_unitary_diag (ωf w₀) (hreal w₀ hw₀) (hJ w₀ hw₀) hpos
  let TC : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := T.toLinearMap.toContinuousLinearMap
  let TR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := (T.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let aff : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ w₀ + T z
  have haff_cdC : ContDiff ℂ ω aff := contDiff_const.add TC.contDiff
  have haff_cdR : ContDiff ℝ ω aff := haff_cdC.restrict_scalars ℝ
  have haff_fderivC : ∀ z, fderiv ℂ aff z = TC := fun z ↦ by
    have h1 : HasFDerivAt (fun x ↦ w₀ + TC x) (0 + TC) z :=
      (hasFDerivAt_const w₀ z).add (TC.hasFDerivAt (x := z))
    rw [zero_add] at h1
    exact h1.fderiv
  have haff_fderivR : ∀ z, fderiv ℝ aff z = TR := fun z ↦ by
    have h1 : HasFDerivAt (fun x ↦ w₀ + TR x) (0 + TR) z :=
      (hasFDerivAt_const w₀ z).add (TR.hasFDerivAt (x := z))
    rw [zero_add] at h1
    exact h1.fderiv
  let U₁ : Set (Fin n → ℂ) := aff ⁻¹' U
  have hU₁_open : IsOpen U₁ := hU.preimage haff_cdR.continuous
  have h0_U₁ : (0 : Fin n → ℂ) ∈ U₁ := by simp [U₁, aff, hw₀]
  let ω₁ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    fun z ↦ (ωf (aff z)).compContinuousLinearMap TR
  have hω₁_0 : ω₁ 0 = stdKahlerAltForm n := by
    dsimp only [ω₁, aff]
    simp only [map_zero, add_zero]
    exact hT
  have hω₁_real : ∀ z ∈ U₁, ∀ u v, (ω₁ z ![u, v]).im = 0 := fun z hz u v ↦ by
    dsimp only [ω₁]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hc : TR ∘ ![u, v] = ![TR u, TR v] := by funext k; fin_cases k <;> rfl
    rw [hc]
    exact hreal (aff z) hz (TR u) (TR v)
  have hω₁_J : ∀ z ∈ U₁, ∀ u v, ω₁ z ![Complex.I • u, Complex.I • v] = ω₁ z ![u, v] := by
    intro z hz u v
    have hI : ∀ x, TR (Complex.I • x) = Complex.I • TR x := fun x ↦ T.map_smul Complex.I x
    dsimp only [ω₁]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hc1 : TR ∘ ![Complex.I • u, Complex.I • v] = ![Complex.I • TR u, Complex.I • TR v] := by
      funext k; fin_cases k <;> simp [hI]
    have hc2 : TR ∘ ![u, v] = ![TR u, TR v] := by funext k; fin_cases k <;> rfl
    rw [hc1, hc2, hJ (aff z) hz]
  have hωf_diff0 : DifferentiableAt ℝ ωf (aff 0) := by
    have haff0 : aff 0 = w₀ := by simp [aff]
    rw [haff0]
    exact (hω_cd.contDiffAt (hU.mem_nhds hw₀)).differentiableAt (by simp)
  have hω₁_diff : DifferentiableAt ℝ ω₁ 0 := by
    have h1 := differentiableAt_pullback hωf_diff0 haff_cdR.contDiffAt
    have hEq : (fun z ↦ (ωf (aff z)).compContinuousLinearMap (fderiv ℝ aff z)) = ω₁ :=
      funext fun z ↦ by rw [haff_fderivR z]
    rwa [hEq] at h1
  have hω₁_closed : extDeriv ω₁ 0 = 0 := by
    have hEq : ω₁ = fun z ↦ (ωf (aff z)).compContinuousLinearMap (fderiv ℝ aff z) :=
      funext fun z ↦ by rw [haff_fderivR z]
    have hpb := extDeriv_pullback hωf_diff0 (haff_cdR.contDiffAt (x := 0)) (by simp)
    rw [hEq, hpb, show aff 0 = w₀ by simp [aff], hclosed]
    ext v; rfl
  -- Step 2: Hermitian matrix `h z s r` and its Wirtinger derivatives `b s r l = ∂h_{sr}/∂z_l (0)`.
  let h : (Fin n → ℂ) → Fin n → Fin n → ℂ := fun z s r ↦ hermitianMatrixOfTwoForm (ω₁ z) s r
  have hh_diff : ∀ s r : Fin n, DifferentiableAt ℝ (fun z ↦ h z s r) 0 := by
    intro s r
    let ev1 : ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
        ![Pi.single s (1 : ℂ), Complex.I • Pi.single r (1 : ℂ)]
    let ev2 : ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
        ![Pi.single s (1 : ℂ), Pi.single r (1 : ℂ)]
    have hEq : (fun z ↦ h z s r) =
        fun z ↦ Complex.ofRealCLM (Complex.reCLM (ev1 (ω₁ z))) +
          Complex.ofRealCLM (Complex.reCLM (ev2 (ω₁ z))) * Complex.I := rfl
    rw [hEq]
    exact ((Complex.ofRealCLM.comp (Complex.reCLM.comp ev1)).differentiableAt.comp 0 hω₁_diff).add
      (((Complex.ofRealCLM.comp (Complex.reCLM.comp ev2)).differentiableAt.comp 0 hω₁_diff).mul
        (differentiableAt_const _))
  let D_h : Fin n → Fin n → Fin n → ℂ := fun s r l ↦
    (1 / 2 : ℂ) * (fderiv ℝ (fun z ↦ h z s r) 0 (stdRealBasis n ⟨2 * l.val, by omega⟩) -
      Complex.I * fderiv ℝ (fun z ↦ h z s r) 0 (stdRealBasis n ⟨2 * l.val + 1, by omega⟩))
  let Dbar_h : Fin n → Fin n → Fin n → ℂ := fun s r l ↦
    (1 / 2 : ℂ) * (fderiv ℝ (fun z ↦ h z s r) 0 (stdRealBasis n ⟨2 * l.val, by omega⟩) +
      Complex.I * fderiv ℝ (fun z ↦ h z s r) 0 (stdRealBasis n ⟨2 * l.val + 1, by omega⟩))
  have hDbar_eq_star : ∀ s r l : Fin n, Dbar_h s r l = star (D_h r s l) := by
    intro s r l
    have hev : (fun z ↦ h z s r) =ᶠ[𝓝 0] fun z ↦ Complex.conjCLE (h z r s) := by
      filter_upwards [hU₁_open.mem_nhds h0_U₁] with z hz
      exact (hermitianMatrixOfTwoForm_conj_symm (ω₁ z) (hω₁_J z hz) s r).symm
    have hfd : fderiv ℝ (fun z ↦ h z s r) 0 =
        Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun z ↦ h z r s) 0) := by
      have hhas := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0
        (hh_diff r s).hasFDerivAt
      rw [hev.fderiv_eq]
      exact hhas.fderiv
    dsimp only [Dbar_h, D_h]
    rw [hfd]
    simp [star_mul, sub_eq_add_neg]
    ring
  have hh_fderiv_expand : ∀ (s r : Fin n) (w : Fin n → ℂ),
      fderiv ℝ (fun z ↦ h z s r) 0 w =
        ∑ l : Fin n, (w l * D_h s r l + star (w l) * star (D_h r s l)) := by
    intro s r w
    simpa only [D_h, Dbar_h, hDbar_eq_star, smul_eq_mul] using
      wirtinger_clm_expand (fderiv ℝ (fun z ↦ h z s r) 0) w
  -- Step 3: Prove symmetry `D_h s r l = D_h s l r` directly from `extDeriv ω₁ 0 = 0`!
  have hsymm : ∀ s r l : Fin n, D_h s r l = D_h s l r := by
    intro s r l
    have hω₁_ev : ω₁ =ᶠ[𝓝 0] fun z ↦ (Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
        h z c b • altWedge (dzForm n b) (dzBarForm n c) := by
      filter_upwards [hU₁_open.mem_nhds h0_U₁] with z hz
      exact twoForm_eq_sum_dz_wedge_dzBar (ω₁ z) (hω₁_real z hz) (hω₁_J z hz)
    have hω₁_fd : ∀ u : Fin n → ℂ,
        fderiv ℝ ω₁ 0 u = (Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
          fderiv ℝ (fun z ↦ h z c b) 0 u • altWedge (dzForm n b) (dzBarForm n c) := by
      intro u
      let smulC : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ]
          ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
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
      let termCLM (b c : Fin n) : ℂ →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
        smulC.flip (altWedge (dzForm n b) (dzBarForm n c))
      have hterm_has : ∀ c b : Fin n,
          HasFDerivAt (fun z ↦ h z c b • altWedge (dzForm n b) (dzBarForm n c))
            ((termCLM b c).comp (fderiv ℝ (fun z ↦ h z c b) 0)) 0 := fun c b ↦
        (termCLM b c).hasFDerivAt.comp 0 (hh_diff c b).hasFDerivAt
      have hsum_has :
          HasFDerivAt (fun z ↦ ∑ c : Fin n, ∑ b : Fin n,
              h z c b • altWedge (dzForm n b) (dzBarForm n c))
            (∑ c : Fin n, ∑ b : Fin n,
              (termCLM b c).comp (fderiv ℝ (fun z ↦ h z c b) 0)) 0 := by
        have h1 : ∀ c : Fin n,
            HasFDerivAt (fun z ↦ ∑ b : Fin n,
                h z c b • altWedge (dzForm n b) (dzBarForm n c))
              (∑ b : Fin n, (termCLM b c).comp (fderiv ℝ (fun z ↦ h z c b) 0)) 0 := fun c ↦ by
          simpa using HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ hterm_has c b
        simpa using HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦ h1 c
      have htot_has := (smulC (Complex.I / 2 : ℂ)).hasFDerivAt.comp 0 hsum_has
      have htot_fd := htot_has.fderiv
      rw [hω₁_ev.fderiv_eq]
      change (fderiv ℝ (⇑(smulC (Complex.I / 2 : ℂ)) ∘ fun z ↦ ∑ c : Fin n, ∑ b : Fin n,
        h z c b • altWedge (dzForm n b) (dzBarForm n c)) 0) u = _
      rw [htot_fd]
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smulC, termCLM,
        ContinuousLinearMap.flip_apply, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
    have hlocalDz : ∀ a : Fin n,
        localDz ω₁ 0 a = (Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
          D_h c b a • altWedge (dzForm n b) (dzBarForm n c) := by
      intro a
      dsimp only [localDz, D_h]
      rw [hω₁_fd, hω₁_fd, smul_comm Complex.I (Complex.I / 2 : ℂ), ← smul_sub,
        smul_comm (1 / 2 : ℂ) (Complex.I / 2 : ℂ)]
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul, ← sub_smul, smul_smul]
    have hlocalDzBar : ∀ a : Fin n,
        localDzBar ω₁ 0 a = (Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
          Dbar_h c b a • altWedge (dzForm n b) (dzBarForm n c) := by
      intro a
      dsimp only [localDzBar, Dbar_h]
      rw [hω₁_fd, hω₁_fd, smul_comm Complex.I (Complex.I / 2 : ℂ), ← smul_add,
        smul_comm (1 / 2 : ℂ) (Complex.I / 2 : ℂ)]
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul, ← add_smul, smul_smul]
    have h0_eval := congrArg (proj21Eval l r s) hω₁_closed
    rw [map_zero, extDeriv_eq_sum_dz_add_dzBar hω₁_diff, map_sum] at h0_eval
    have hterm_eval : ∀ a : Fin n,
        proj21Eval l r s
          (altDomCast (by omega : 1 + 2 = 3) (altWedge (dzForm n a) (localDz ω₁ 0 a)) +
           altDomCast (by omega : 1 + 2 = 3) (altWedge (dzBarForm n a) (localDzBar ω₁ 0 a))) =
        (4 * Complex.I) *
          ((if a = l then 1 else 0) * D_h s r a - (if a = r then 1 else 0) * D_h s l a) := by
      intro a
      have hw_sum : ∀ {θ : (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ}
          (coeff : Fin n → Fin n → ℂ),
          altDomCast (by omega : 1 + 2 = 3)
            (altWedge θ ((Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
              coeff c b • altWedge (dzForm n b) (dzBarForm n c))) =
          (Complex.I / 2 : ℂ) • ∑ c : Fin n, ∑ b : Fin n,
            coeff c b • altDomCast (by omega : 1 + 2 = 3)
              (altWedge θ (altWedge (dzForm n b) (dzBarForm n c))) := by
        intro θ coeff
        have hcast_smul : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin (1 + 2)]→L[ℝ] ℂ),
            altDomCast (by omega : 1 + 2 = 3) (c • η) =
              c • altDomCast (by omega : 1 + 2 = 3) η := fun _ _ ↦ by ext _; rfl
        rw [altWedge_smul_right, hcast_smul]
        congr 1
        have h1 : ∀ (t : Finset (Fin n)) (f : Fin n → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ),
            altWedge θ (∑ x ∈ t, f x) = ∑ x ∈ t, altWedge θ (f x) := by
          intro t f; classical
          induction t using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            have h0 := altWedge_smul_right (q := 2) (0 : ℂ) θ 0
            simpa only [zero_smul] using h0
          | insert x t hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, altWedge_add_right, ih]
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [altWedge_smul_right, hcast_smul]
      rw [map_add, hlocalDz a, hlocalDzBar a, hw_sum, hw_sum]
      simp only [map_smul, map_sum, smul_eq_mul, proj21Eval_dzBar_dz_dzBar,
        mul_zero, Finset.sum_const_zero, add_zero, proj21Eval_dz_dz_dzBar]
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte, mul_one, mul_sub, Finset.sum_sub_distrib]
        have hb1 : ∑ b : Fin n, D_h s b a *
            ((8 : ℂ) * ((if a = l then 1 else 0) * (if b = r then 1 else 0))) =
            (8 : ℂ) * ((if a = l then 1 else 0) * D_h s r a) := by
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte, mul_one]; ring
          · intro b _ hbr; simp [hbr]
          · intro hn; exact (hn (Finset.mem_univ r)).elim
        have hb2 : ∑ b : Fin n, D_h s b a *
            ((8 : ℂ) * ((if a = r then 1 else 0) * (if b = l then 1 else 0))) =
            (8 : ℂ) * ((if a = r then 1 else 0) * D_h s l a) := by
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte, mul_one]; ring
          · intro b _ hbl; simp [hbl]
          · intro hn; exact (hn (Finset.mem_univ l)).elim
        rw [hb1, hb2]; ring
      · intro c _ hcs; exact Finset.sum_eq_zero fun b _ ↦ by simp [hcs]
      · intro hn; exact (hn (Finset.mem_univ s)).elim
    simp_rw [hterm_eval, ← Finset.mul_sum, Finset.sum_sub_distrib] at h0_eval
    have ha1 : ∑ a : Fin n, (if a = l then (1 : ℂ) else 0) * D_h s r a = D_h s r l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro a _ hal; simp [hal]
      · intro hn; exact (hn (Finset.mem_univ l)).elim
    have ha2 : ∑ a : Fin n, (if a = r then (1 : ℂ) else 0) * D_h s l a = D_h s l r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ har; simp [har]
      · intro hn; exact (hn (Finset.mem_univ r)).elim
    rw [ha1, ha2] at h0_eval
    have h4i : (4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0_eval).resolve_left h4i)
  -- Step 4: Construct quadratic holomorphic change `Q(z)_s = z_s - (1/2) ∑ b_{s r l} z_r z_l`
  -- and `Φ(z) = w₀ + T(Q(z))`, and prove `ωt(0) = stdKahlerAltForm n` and `fderiv ℝ ωt 0 = 0`!
  let Q : (Fin n → ℂ) → (Fin n → ℂ) := fun z s ↦
    z s - (1 / 2 : ℂ) * ∑ r : Fin n, ∑ l : Fin n, D_h s r l * z r * z l
  let DQ : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun z ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun u s ↦ u s - ∑ r : Fin n, ∑ l : Fin n, D_h s r l * u r * z l
        map_add' := fun u₁ u₂ ↦ by
          funext s
          simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun c u ↦ by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring }
  have hQ_0 : Q 0 = 0 := by funext s; simp [Q]
  have hDQ_0 : DQ 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    ext u s; simp [DQ]
  have hQ_cdC : ContDiff ℂ ω Q := by
    rw [contDiff_pi]
    intro s
    refine (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) s).sub (contDiff_const.mul ?_)
    refine ContDiff.sum fun r _ ↦ ContDiff.sum fun l _ ↦ ?_
    exact (contDiff_const.mul (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) r)).mul
      (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) l)
  have hQ_hasFDerivC : ∀ z, HasFDerivAt Q (DQ z) z := by
    intro z
    have hDQ_pi : DQ z = ContinuousLinearMap.pi (fun s ↦
        (ContinuousLinearMap.proj (R := ℂ) s).comp (DQ z)) := by
      ext u s; rfl
    rw [hDQ_pi, hasFDerivAt_pi]
    intro s
    have hlin : HasFDerivAt (fun x : Fin n → ℂ ↦ x s)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) s).hasFDerivAt
    have hquad :
        HasFDerivAt (fun x : Fin n → ℂ ↦
            (1 / 2 : ℂ) * ∑ r : Fin n, ∑ l : Fin n, D_h s r l * x r * x l)
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun u : Fin n → ℂ ↦ ∑ r : Fin n, ∑ l : Fin n, D_h s r l * u r * z l
               map_add' := fun u₁ u₂ ↦ by
                 simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
               map_smul' := fun c u ↦ by
                 simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                 refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring } :
              (Fin n → ℂ) →ₗ[ℂ] ℂ))
          z := by
      have hterm : ∀ r l : Fin n,
          HasFDerivAt (fun x : Fin n → ℂ ↦ D_h s r l * x r * x l)
            ((z l * D_h s r l) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) +
              (D_h s r l * z r) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l))
            z := fun r l ↦ by
        have h1 : HasFDerivAt (fun x : Fin n → ℂ ↦ D_h s r l * x r)
            (D_h s r l • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) z :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r).hasFDerivAt.const_mul
            (D_h s r l)
        have h2 : HasFDerivAt (fun x : Fin n → ℂ ↦ x l)
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l) z :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).hasFDerivAt
        convert h1.mul h2 using 1
        ext u; simp [smul_smul]; ring
      have hsum : HasFDerivAt
          (fun x : Fin n → ℂ ↦ ∑ r : Fin n, ∑ l : Fin n, D_h s r l * x r * x l)
          (∑ r : Fin n, ∑ l : Fin n,
            ((z l * D_h s r l) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) +
              (D_h s r l * z r) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l)))
          z := by
        have h1 : ∀ r : Fin n, HasFDerivAt
            (fun x : Fin n → ℂ ↦ ∑ l : Fin n, D_h s r l * x r * x l)
            (∑ l : Fin n,
              ((z l * D_h s r l) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) r) +
                (D_h s r l * z r) •
                  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l))) z := fun r ↦ by
          simpa using HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm r l
        simpa using HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ h1 r
      convert hsum.const_mul (1 / 2 : ℂ) using 1
      ext u
      simp only [smul_apply, sum_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_add_distrib]
      have hswap :
          ∑ r : Fin n, ∑ l : Fin n, D_h s r l * z r * u l =
            ∑ r : Fin n, ∑ l : Fin n, D_h s r l * u r * z l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hsymm s l r]; ring
      have hfirst :
          ∑ r : Fin n, ∑ l : Fin n, z l * D_h s r l * u r =
            ∑ r : Fin n, ∑ l : Fin n, D_h s r l * u r * z l :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hfirst, hswap]
      ring
    convert hlin.sub hquad using 1
    ext u
    rfl
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ aff (Q z)
  have hΦ_cdC : ContDiff ℂ ω Φ := haff_cdC.comp hQ_cdC
  have hΦ_0 : Φ 0 = w₀ := by simp [Φ, aff, hQ_0]
  have hΦ_hasFDerivC : ∀ z, HasFDerivAt Φ (TC.comp (DQ z)) z := fun z ↦ by
    have h1 := ((haff_cdC.differentiable (by simp) (Q z)).hasFDerivAt).comp z (hQ_hasFDerivC z)
    rwa [haff_fderivC (Q z)] at h1
  have hΦ_fderivC : ∀ z, fderiv ℂ Φ z = TC.comp (DQ z) := fun z ↦ (hΦ_hasFDerivC z).fderiv
  have hΦ_fderivR : ∀ z, fderiv ℝ Φ z = TR.comp ((DQ z).restrictScalars ℝ) := fun z ↦ by
    have h1 := (hΦ_hasFDerivC z).restrictScalars ℝ
    rw [h1.fderiv]
    ext u; rfl
  have hΦ_I : ∀ z v, fderiv ℝ Φ z (Complex.I • v) = Complex.I • fderiv ℝ Φ z v := fun z v ↦ by
    rw [(hΦ_hasFDerivC z).restrictScalars ℝ |>.fderiv]
    exact (TC.comp (DQ z)).map_smul Complex.I v
  -- Define open neighborhood `V = (Φ ⁻¹' U) ∩ {z | det_ℂ(D Φ z) ≠ 0}` around `0`.
  let V : Set (Fin n → ℂ) :=
    (Φ ⁻¹' U) ∩ {z : Fin n → ℂ | LinearMap.det (fderiv ℂ Φ z).toLinearMap ≠ 0}
  have hdet_cont : Continuous (fun z : Fin n → ℂ ↦ LinearMap.det (fderiv ℂ Φ z).toLinearMap) := by
    have hEq : (fun z : Fin n → ℂ ↦ LinearMap.det (fderiv ℂ Φ z).toLinearMap) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ j : Fin n, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (σ j) := by
      funext z
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin n)), Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [hEq]
    have hdfC : Continuous (fderiv ℂ Φ) :=
      (hΦ_cdC.fderiv_right (m := 1) (by simp)).continuous
    have hcont_sum : ∀ (s : Finset (Equiv.Perm (Fin n))),
        Continuous (fun z : Fin n → ℂ ↦ ∑ σ ∈ s,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ j : Fin n, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (σ j)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert σ s hσ ih =>
        have hEq_s : (fun z : Fin n → ℂ ↦ ∑ τ ∈ insert σ s,
            ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ j : Fin n, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (τ j)) =
            fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (∏ j : Fin n, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (σ j)) +
              ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                ∏ j : Fin n, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (τ j) := by
          funext z; exact Finset.sum_insert hσ
        rw [hEq_s]
        refine (continuous_const.mul ?_).add ih
        have hcont_prod : ∀ (t : Finset (Fin n)),
            Continuous (fun z : Fin n → ℂ ↦
              ∏ j ∈ t, (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (σ j)) := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert j t hjt iht =>
            have hEq_p : (fun z : Fin n → ℂ ↦
                ∏ k ∈ insert j t, (fderiv ℂ Φ z (Pi.single k (1 : ℂ))) (σ k)) =
                fun z ↦ (fderiv ℂ Φ z (Pi.single j (1 : ℂ))) (σ j) *
                  ∏ k ∈ t, (fderiv ℂ Φ z (Pi.single k (1 : ℂ))) (σ k) := by
              funext z; exact Finset.prod_insert hjt
            rw [hEq_p]
            exact ((continuous_apply (σ j)).comp
              ((ContinuousLinearMap.apply ℂ (Fin n → ℂ)
                (Pi.single j (1 : ℂ))).continuous.comp hdfC)).mul iht
        exact hcont_prod Finset.univ
    exact hcont_sum Finset.univ
  have hV_open : IsOpen V :=
    (hU.preimage hΦ_cdC.continuous).inter (isOpen_ne.preimage hdet_cont)
  have h0_V : (0 : Fin n → ℂ) ∈ V := by
    refine ⟨by simpa [hΦ_0] using hw₀, ?_⟩
    change LinearMap.det (fderiv ℂ Φ 0).toLinearMap ≠ 0
    rw [hΦ_fderivC 0, hDQ_0, ContinuousLinearMap.comp_id]
    have hunit : IsUnit T.toLinearMap.det := by
      have hmul : T.toLinearMap.det * T.symm.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.det_id]
      exact isUnit_iff_exists_inv.mpr ⟨T.symm.toLinearMap.det, hmul⟩
    exact hunit.ne_zero
  have hV_detR : ∀ z ∈ V, LinearMap.det (fderiv ℝ Φ z).toLinearMap ≠ 0 := by
    intro z hz
    have hR : (fderiv ℝ Φ z).toLinearMap = (fderiv ℂ Φ z).toLinearMap.restrictScalars ℝ := by
      rw [(hΦ_hasFDerivC z).restrictScalars ℝ |>.fderiv, hΦ_fderivC z]; rfl
    rw [hR, det_restrictScalars_complex]
    exact (Complex.normSq_pos.mpr hz.2).ne'
  have hωt_0 : (ωf (Φ 0)).compContinuousLinearMap (fderiv ℝ Φ 0) = stdKahlerAltForm n := by
    rw [hΦ_0, hΦ_fderivR 0, hDQ_0]
    ext v
    exact congrArg (fun f : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ ↦ f v) hT
  -- Step 5: Prove `HasFDerivAt ωt 0 0` via exact 3-term cancellation!
  have hωt_fderiv0 :
      HasFDerivAt (fun z ↦ (ωf (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z))
        (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0 := by
    refine hasFDerivAt_altForm_zero_of_apply fun v ↦ ?_
    have hv_eq : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv_eq]
    -- Show the bilinear `(a, b)` sum `∑ s, ∑ r, h(Q z)_{s r} * (DQ_z a)_r * star((DQ_z b)_s)`
    -- has ZERO derivative at `0` for ANY fixed `a, b : Fin n → ℂ`!
    have hbilin_zero : ∀ a b : Fin n → ℂ,
        HasFDerivAt
          (fun z ↦ ∑ s : Fin n, ∑ r : Fin n,
            h (Q z) s r * (DQ z a r * star (DQ z b s)))
          (0 : (Fin n → ℂ) →L[ℝ] ℂ) 0 := by
      intro a b
      let dA (r : Fin n) : (Fin n → ℂ) →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ -∑ c : Fin n, ∑ l : Fin n, D_h r c l * a c * w l
            map_add' := fun w₁ w₂ ↦ by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
            map_smul' := fun t w ↦ by
              simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, mul_neg,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring }
      let dB (s : Fin n) : (Fin n → ℂ) →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ -∑ c : Fin n, ∑ l : Fin n,
              star (D_h s c l) * star (b c) * star (w l)
            map_add' := fun w₁ w₂ ↦ by
              simp only [Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib, neg_add]
            map_smul' := fun t w ↦ by
              simp only [Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
                Complex.conj_ofReal, RingHom.id_apply, mul_neg, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring }
      have hdA : ∀ r : Fin n, HasFDerivAt (fun z ↦ DQ z a r) (dA r) 0 := by
        intro r
        have hEq : (fun z ↦ DQ z a r) = fun z ↦ a r + dA r z := by
          funext z; simp [DQ, dA, sub_eq_add_neg]
        rw [hEq]
        have h1 : HasFDerivAt (fun z ↦ a r + dA r z) (0 + dA r) 0 :=
          (hasFDerivAt_const (a r) (0 : Fin n → ℂ)).add (dA r).hasFDerivAt
        rw [zero_add] at h1
        exact h1
      have hdB : ∀ s : Fin n, HasFDerivAt (fun z ↦ star (DQ z b s)) (dB s) 0 := by
        intro s
        have hEq : (fun z ↦ star (DQ z b s)) = fun z ↦ star (b s) + dB s z := by
          funext z
          simp only [DQ, dB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            sub_eq_add_neg]
          rw [star_add, star_neg, star_sum]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by simp only [star_mul]; ring
        rw [hEq]
        have h1 : HasFDerivAt (fun z ↦ star (b s) + dB s z) (0 + dB s) 0 :=
          (hasFDerivAt_const (star (b s)) (0 : Fin n → ℂ)).add (dB s).hasFDerivAt
        rw [zero_add] at h1
        exact h1
      have hterm : ∀ s r : Fin n,
          HasFDerivAt (fun z ↦ h (Q z) s r * (DQ z a r * star (DQ z b s)))
            ((a r * star (b s)) • (fderiv ℝ (fun z ↦ h z s r) 0) +
              (if s = r then (1 : ℂ) else 0) •
                (star (b s) • dA r + a r • dB s)) 0 := by
        intro s r
        have hhQ : HasFDerivAt (fun z ↦ h (Q z) s r) (fderiv ℝ (fun z ↦ h z s r) 0) 0 := by
          have h1 : HasFDerivAt (fun z ↦ h z s r) (fderiv ℝ (fun z ↦ h z s r) 0) (Q 0) := by
            rw [hQ_0]; exact (hh_diff s r).hasFDerivAt
          have hcomp := h1.comp 0 ((hQ_hasFDerivC 0).restrictScalars ℝ)
          have hid : ((DQ 0).restrictScalars ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
            rw [hDQ_0]; rfl
          rw [hid, ContinuousLinearMap.comp_id] at hcomp
          exact hcomp
        have hAB : HasFDerivAt (fun z ↦ DQ z a r * star (DQ z b s))
            (star (b s) • dA r + a r • dB s) 0 := by
          have h1 := (hdA r).mul (hdB s)
          have hA0 : DQ 0 a r = a r := by simp [hDQ_0]
          have hB0 : star (DQ 0 b s) = star (b s) := by simp [hDQ_0]
          rw [hA0, hB0] at h1
          convert h1 using 1
          ext w; simp [smul_eq_mul]; ring
        have hmul := hhQ.mul hAB
        have hh0 : h (Q 0) s r = if s = r then 1 else 0 := by
          rw [hQ_0]; dsimp only [h]; rw [hω₁_0]; exact hermitianMatrixOfTwoForm_stdKahler s r
        have hAB0 : DQ 0 a r * star (DQ 0 b s) = a r * star (b s) := by simp [hDQ_0]
        rw [hh0, hAB0] at hmul
        convert hmul using 1
        ext w; simp [smul_eq_mul]; ring
      have hsum_has : HasFDerivAt
          (fun z ↦ ∑ s : Fin n, ∑ r : Fin n,
            h (Q z) s r * (DQ z a r * star (DQ z b s)))
          (∑ s : Fin n, ∑ r : Fin n,
            ((a r * star (b s)) • (fderiv ℝ (fun z ↦ h z s r) 0) +
              (if s = r then (1 : ℂ) else 0) •
                (star (b s) • dA r + a r • dB s))) 0 := by
        have h1 : ∀ s : Fin n, HasFDerivAt
            (fun z ↦ ∑ r : Fin n, h (Q z) s r * (DQ z a r * star (DQ z b s)))
            (∑ r : Fin n, ((a r * star (b s)) • (fderiv ℝ (fun z ↦ h z s r) 0) +
              (if s = r then (1 : ℂ) else 0) • (star (b s) • dA r + a r • dB s))) 0 := fun s ↦ by
          simpa using HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hterm s r
        simpa using HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) ↦ h1 s
      convert hsum_has using 1
      ext w
      simp only [zero_apply, sum_apply,
        add_apply, smul_apply, smul_eq_mul,
        Finset.sum_add_distrib]
      have hdiag :
          ∑ s : Fin n, ∑ r : Fin n,
            (if s = r then (1 : ℂ) else 0) * (star (b s) * dA r w + a r * dB s w) =
          ∑ s : Fin n, (star (b s) * dA s w + a s * dB s w) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs; simp [Ne.symm hrs]
        · intro hn; exact (hn (Finset.mem_univ s)).elim
      rw [hdiag, Finset.sum_add_distrib]
      have hT1 :
          ∑ s : Fin n, ∑ r : Fin n, a r * star (b s) * fderiv ℝ (fun z ↦ h z s r) 0 w =
          (∑ s : Fin n, ∑ r : Fin n, ∑ l : Fin n, D_h s r l * a r * star (b s) * w l) +
          (∑ s : Fin n, ∑ r : Fin n, ∑ l : Fin n,
            star (D_h r s l) * a r * star (b s) * star (w l)) := by
        simp_rw [hh_fderiv_expand, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
        · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
      have hT2 :
          ∑ s : Fin n, star (b s) * dA s w =
          -(∑ s : Fin n, ∑ r : Fin n, ∑ l : Fin n, D_h s r l * a r * star (b s) * w l) := by
        dsimp only [dA, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      have hT3 :
          ∑ s : Fin n, a s * dB s w =
          -(∑ s : Fin n, ∑ r : Fin n, ∑ l : Fin n,
            star (D_h r s l) * a r * star (b s) * star (w l)) := by
        dsimp only [dB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hT1, hT2, hT3]; ring
    have hdiff_sub := ((hbilin_zero (v 0) (v 1)).sub (hbilin_zero (v 1) (v 0))).const_mul
      (Complex.I / 2 : ℂ)
    have h0_clm : (Complex.I / 2 : ℂ) • ((0 : (Fin n → ℂ) →L[ℝ] ℂ) - 0) = 0 := by simp
    rw [h0_clm] at hdiff_sub
    have hev_eval :
        (fun z ↦ ((ωf (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) ![v 0, v 1]) =ᶠ[𝓝 0]
        fun z ↦ (Complex.I / 2 : ℂ) *
          ((∑ s : Fin n, ∑ r : Fin n, h (Q z) s r * (DQ z (v 0) r * star (DQ z (v 1) s))) -
           (∑ s : Fin n, ∑ r : Fin n, h (Q z) s r * (DQ z (v 1) r * star (DQ z (v 0) s)))) := by
      have hnhds : Q ⁻¹' U₁ ∈ 𝓝 (0 : Fin n → ℂ) :=
        (hU₁_open.preimage hQ_cdC.continuous).mem_nhds (by simpa [hQ_0] using h0_U₁)
      filter_upwards [hnhds] with z hz
      have hpull : ((ωf (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) ![v 0, v 1] =
          ω₁ (Q z) ![DQ z (v 0), DQ z (v 1)] := by
        rw [hΦ_fderivR z]
        dsimp only [ω₁, Φ]
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1
        funext k; fin_cases k <;> rfl
      rw [hpull, twoForm_eq_sum_dz_wedge_dzBar (ω₁ (Q z)) (hω₁_real (Q z) hz) (hω₁_J (Q z) hz)]
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
        smul_eq_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_sub]
      congr 1
      have hw := altWedge_one_left (dzForm n r) (dzBarForm n s) ![DQ z (v 0), DQ z (v 1)]
      have hr1 : Fin.removeNth (1 : Fin 2) ![DQ z (v 0), DQ z (v 1)] = ![DQ z (v 0)] := by
        funext m; fin_cases m; rfl
      simpa [altDomCast_apply, Fin.sum_univ_two, Fin.succAbove_zero, hr1,
        dzForm_apply, dzBarForm_apply, sub_eq_add_neg] using hw
    exact hdiff_sub.congr_of_eventuallyEq hev_eval
  exact ⟨Φ, V, hΦ_cdC, hV_open, h0_V, hΦ_0, fun z hz ↦ hz.1, hV_detR, hΦ_I, hωt_0, hωt_fderiv0⟩

/-- Helper: if two differentiable maps have the same Fréchet derivative at `w`, then their local
`∂̄` operators coincide at `w`. -/
lemma localDbar_eq_of_fderiv_eq {n k : ℕ}
    {F G : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w)
    (hfd : fderiv ℝ F w = fderiv ℝ G w) :
    localDbar F w = localDbar G w := by
  dsimp only [localDbar]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  dsimp only [extDeriv]
  congr 1
  have h1 : fderiv ℝ (fun y ↦ pointwiseBidegreeProj n k p (F y)) w =
      (pointwiseBidegreeProj n k p).comp (fderiv ℝ F w) := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      fderiv_comp w (pointwiseBidegreeProj n k p).differentiableAt hF
  have h2 : fderiv ℝ (fun y ↦ pointwiseBidegreeProj n k p (G y)) w =
      (pointwiseBidegreeProj n k p).comp (fderiv ℝ G w) := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      fderiv_comp w (pointwiseBidegreeProj n k p).differentiableAt hG
  rw [h1, h2, hfd]

/-- **DERIVATIVE-VANISHING TRANSFER LEMMA FOR `altHodgeStar`**:
If `ωt 0 = stdKahlerAltForm n` and `HasFDerivAt ωt 0 0` (normal coordinates!), then for ANY
differentiable `k`-form `β` at `0`:
`fderiv ℝ (fun z ↦ altHodgeStar hk (ωt z) (β z)) 0` equals the flat-space derivative
`fderiv ℝ (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0`! -/
theorem hasFDerivAt_altHodgeStar_eq_const_of_fderiv_zero {n k : ℕ} (hk : k ≤ 2 * n)
    {ωt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hω0 : ωt 0 = stdKahlerAltForm n)
    (hωd : HasFDerivAt ωt (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0)
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    (hβ : DifferentiableAt ℝ β 0) :
    HasFDerivAt (fun z ↦ altHodgeStar hk (ωt z) (β z))
      (fderiv ℝ (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0) 0 := by
  -- 1. `gramMatrix (ωt z) a b` has derivative `0` at `0`.
  have hG_entry : ∀ a b : Fin (2 * n),
      HasFDerivAt (fun z ↦ gramMatrix (ωt z) a b) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
    intro a b
    let ev : ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
        ![stdRealBasis n a, Complex.I • stdRealBasis n b]
    have hcomp := (Complex.reCLM.comp ev).hasFDerivAt.comp 0 hωd
    rw [ContinuousLinearMap.comp_zero] at hcomp
    exact hcomp
  have hprod_zero : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℝ),
      (∀ i ∈ s, HasFDerivAt (f i) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0) →
      HasFDerivAt (fun z ↦ ∏ i ∈ s, f i z) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
    intro ι s f hf; classical
    induction s using Finset.induction_on with
    | empty =>
      have hEq : (fun z : Fin n → ℂ ↦ ∏ i ∈ (∅ : Finset ι), f i z) = fun _ ↦ (1 : ℝ) := by
        funext _; simp
      rw [hEq]
      exact hasFDerivAt_const (1 : ℝ) (0 : Fin n → ℂ)
    | insert a s ha ih =>
      have hEq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
        funext z; exact Finset.prod_insert ha
      rw [hEq]
      have hmul := (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [smul_zero, smul_zero, add_zero] at hmul
      exact hmul
  have hdet_zero : ∀ (M : (Fin n → ℂ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
      (∀ a b, HasFDerivAt (fun z ↦ M z a b) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0) →
      HasFDerivAt (fun z ↦ (M z).det) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
    intro M hM
    have hEq : (fun z ↦ (M z).det) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin (2 * n), M z (σ a) a := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * n)),
        HasFDerivAt (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin (2 * n), M z (σ a) a)
          (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := fun σ ↦ by
      have hp := (hprod_zero (Finset.univ : Finset (Fin (2 * n))) (fun a z ↦ M z (σ a) a)
        fun a _ ↦ hM (σ a) a).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
      rw [smul_zero] at hp
      exact hp
    have hsum := HasFDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ hterm σ
    rw [Finset.sum_const_zero] at hsum
    exact hsum
  -- 2. `(gramMatrix (ωt z))⁻¹ i j` has derivative `0` at `0`.
  have hGinv : ∀ i j : Fin (2 * n),
      HasFDerivAt (fun z ↦ (gramMatrix (ωt z))⁻¹ i j) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
    intro i j
    have hdetG : HasFDerivAt (fun z ↦ (gramMatrix (ωt z)).det) (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 :=
      hdet_zero (fun z ↦ gramMatrix (ωt z)) hG_entry
    have hdet0 : (gramMatrix (ωt 0)).det ≠ 0 := by
      rw [hω0, gramMatrix_stdKahler, Matrix.det_one]; exact one_ne_zero
    have hinv_det : HasFDerivAt (fun z ↦ ((gramMatrix (ωt z)).det)⁻¹)
        (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
      have hi := (hasDerivAt_inv hdet0).comp_hasFDerivAt (0 : Fin n → ℂ) hdetG
      rw [smul_zero] at hi
      exact hi
    have hadj : HasFDerivAt (fun z ↦ (gramMatrix (ωt z)).adjugate i j)
        (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 := by
      have hEq : (fun z ↦ (gramMatrix (ωt z)).adjugate i j) =
          fun z ↦ ((gramMatrix (ωt z)).updateRow j (Pi.single i (1 : ℝ))).det := by
        funext z; exact Matrix.adjugate_apply (gramMatrix (ωt z)) i j
      rw [hEq]
      refine hdet_zero _ fun a b ↦ ?_
      by_cases ha : a = j
      · subst ha
        have hc : (fun z ↦ ((gramMatrix (ωt z)).updateRow a (Pi.single i (1 : ℝ))) a b) =
            fun _ ↦ (Pi.single i (1 : ℝ) : Fin (2 * n) → ℝ) b := by
          funext z; simp [Matrix.updateRow_self]
        rw [hc]; exact hasFDerivAt_const _ 0
      · have hne : (fun z ↦ ((gramMatrix (ωt z)).updateRow j (Pi.single i (1 : ℝ))) a b) =
            fun z ↦ gramMatrix (ωt z) a b := by funext z; simp [Matrix.updateRow_ne ha]
        rw [hne]; exact hG_entry a b
    have hEq : (fun z ↦ (gramMatrix (ωt z))⁻¹ i j) =
        fun z ↦ ((gramMatrix (ωt z)).det)⁻¹ * (gramMatrix (ωt z)).adjugate i j := by
      funext z; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hEq]
    have hm := hinv_det.mul hadj
    rw [smul_zero, smul_zero, add_zero] at hm
    exact hm
  -- 3. `volForm (ωt z)` has derivative `0` at `0`.
  have hpow_zero : ∀ m : ℕ,
      HasFDerivAt (fun z ↦ altTwoFormPower (ωt z) m)
        (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * m)]→L[ℝ] ℂ)) 0 := by
    intro m
    induction m with
    | zero => exact hasFDerivAt_const _ 0
    | succ m ih =>
      have hpair : HasFDerivAt (fun z ↦ (altTwoFormPower (ωt z) m, ωt z))
          (0 : (Fin n → ℂ) →L[ℝ]
            (((Fin n → ℂ) [⋀^Fin (2 * m)]→L[ℝ] ℂ) × ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ))) 0 := by
        convert ih.prodMk hωd using 1
        ext w <;> rfl
      have hbil : HasFDerivAt (fun z ↦ altWedge (altTwoFormPower (ωt z) m) (ωt z))
          (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * m + 2)]→L[ℝ] ℂ)) 0 := by
        have hb := (altWedgeCLM n (2 * m) 2).isBoundedBilinearMap.hasFDerivAt
          (altTwoFormPower (ωt 0) m, ωt 0)
        have hcomp := hb.comp (0 : Fin n → ℂ) hpair
        rw [ContinuousLinearMap.comp_zero] at hcomp
        exact hcomp
      let castCLM : ((Fin n → ℂ) [⋀^Fin (2 * m + 2)]→L[ℝ] ℂ) →L[ℝ]
          ((Fin n → ℂ) [⋀^Fin (2 * (m + 1))]→L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          ((altDomCast (by omega : 2 * m + 2 = 2 * (m + 1))).toLinearMap.restrictScalars ℝ)
          1 fun η ↦ by
            rw [one_mul]
            exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg η) fun v ↦ by
              have hval : ((altDomCast (by omega : 2 * m + 2 = 2 * (m + 1))) η) v =
                  η (v ∘ finCongr (by omega : 2 * m + 2 = 2 * (m + 1))) :=
                altDomCast_apply _ η v
              change ‖((altDomCast (by omega : 2 * m + 2 = 2 * (m + 1))) η) v‖ ≤
                ‖η‖ * ∏ i, ‖v i‖
              rw [hval]
              have hprod :
                  ∏ i : Fin (2 * m + 2),
                    ‖(v ∘ finCongr (by omega : 2 * m + 2 = 2 * (m + 1))) i‖ =
                  ∏ j : Fin (2 * (m + 1)), ‖v j‖ :=
                Fintype.prod_equiv (finCongr (by omega : 2 * m + 2 = 2 * (m + 1))) _ _
                  (fun _ ↦ rfl)
              simpa only [hprod] using
                η.le_opNorm (v ∘ finCongr (by omega : 2 * m + 2 = 2 * (m + 1)))
      have hcast := castCLM.hasFDerivAt.comp (0 : Fin n → ℂ) hbil
      rw [ContinuousLinearMap.comp_zero] at hcast
      exact hcast
  have hvol_zero : HasFDerivAt (fun z ↦ volForm (ωt z))
      (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ)) 0 := by
    let smulV : ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) →L[ℝ]
        ((Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun η ↦ ((n.factorial : ℂ)⁻¹) • η
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun r η ↦ by ext v; simp [Complex.real_smul]; ring }
        ‖((n.factorial : ℂ)⁻¹)‖ fun η ↦ by
          exact ContinuousAlternatingMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg _) (norm_nonneg η)) fun v ↦ by
              change ‖((n.factorial : ℂ)⁻¹) • η v‖ ≤ ‖((n.factorial : ℂ)⁻¹)‖ * ‖η‖ * ∏ i, ‖v i‖
              rw [norm_smul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg _)
    have hv := smulV.hasFDerivAt.comp (0 : Fin n → ℂ) (hpow_zero n)
    rw [ContinuousLinearMap.comp_zero] at hv
    exact hv
  -- 4. Combine every `(I, J)` term in `altHodgeStar hk (ωt z) (β z)`!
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
  have hsmulBilin : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ),
      smulBilin c η = c • η := fun _ _ ↦ rfl
  have hterm : ∀ (I J : Fin k → Fin (2 * n)),
      HasFDerivAt
        (fun z ↦
          ((((∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
              β z (stdRealBasis n ∘ I)) •
            altFixFirst hk (volForm (ωt z)) (stdRealBasis n ∘ J))
        ((smulBilin.flip (altFixFirst hk (volForm (stdKahlerAltForm n))
          (stdRealBasis n ∘ J))).comp
          ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
            ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
              (fderiv ℝ β 0)))) 0 := by
    intro I J
    have hc : HasFDerivAt
        (fun z ↦ (((∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r) : ℝ) : ℂ)))
        (0 : (Fin n → ℂ) →L[ℝ] ℂ) 0 := by
      have hp : HasFDerivAt
          (fun z ↦ ∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r))
          (0 : (Fin n → ℂ) →L[ℝ] ℝ) 0 :=
        hprod_zero Finset.univ (fun r z ↦ (gramMatrix (ωt z))⁻¹ (I r) (J r))
          fun r _ ↦ hGinv (I r) (J r)
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin n → ℂ) hp
      rw [ContinuousLinearMap.comp_zero] at h1
      exact h1
    have hbI : HasFDerivAt (fun z ↦ β z (stdRealBasis n ∘ I))
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
          (fderiv ℝ β 0)) 0 :=
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
        (stdRealBasis n ∘ I)).hasFDerivAt.comp 0 hβ.hasFDerivAt
    have hsc : HasFDerivAt
        (fun z ↦ (((∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
          β z (stdRealBasis n ∘ I))
        ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
          ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
            (fderiv ℝ β 0))) 0 := by
      have hm := hc.mul hbI
      rw [hω0, smul_zero, add_zero] at hm
      exact hm
    have hV : HasFDerivAt (fun z ↦ altFixFirst hk (volForm (ωt z)) (stdRealBasis n ∘ J))
        (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ)) 0 := by
      have h1 := (altFixFirstCLM hk (stdRealBasis n ∘ J)).hasFDerivAt.comp
        (0 : Fin n → ℂ) hvol_zero
      rw [ContinuousLinearMap.comp_zero] at h1
      exact h1
    have hbil := (smulBilin.isBoundedBilinearMap.hasFDerivAt
      ((((∏ r : Fin k, (gramMatrix (ωt 0))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
        β 0 (stdRealBasis n ∘ I),
       altFixFirst hk (volForm (ωt 0)) (stdRealBasis n ∘ J))).comp 0 (hsc.prodMk hV)
    have hderiv_eq :
        smulBilin.isBoundedBilinearMap.deriv
          ((((∏ r : Fin k, (gramMatrix (ωt 0))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
            β 0 (stdRealBasis n ∘ I),
           altFixFirst hk (volForm (ωt 0)) (stdRealBasis n ∘ J)) ∘L
          (((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
              ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
                (fderiv ℝ β 0))).prod 0) =
        (smulBilin.flip (altFixFirst hk (volForm (stdKahlerAltForm n))
          (stdRealBasis n ∘ J))).comp
          ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
            ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
              (fderiv ℝ β 0))) := by
      ext w v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply, zero_apply, map_zero, zero_add, hω0]
      rfl
    rw [hderiv_eq] at hbil
    exact hbil
  have hsum_has : HasFDerivAt
      (fun z ↦ ∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        ((((∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
            β z (stdRealBasis n ∘ I)) •
          altFixFirst hk (volForm (ωt z)) (stdRealBasis n ∘ J))
      (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
        (smulBilin.flip (altFixFirst hk (volForm (stdKahlerAltForm n))
          (stdRealBasis n ∘ J))).comp
          ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
            ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
              (fderiv ℝ β 0)))) 0 := by
    have h1 : ∀ I : Fin k → Fin (2 * n), HasFDerivAt
        (fun z ↦ ∑ J : Fin k → Fin (2 * n),
          ((((∏ r : Fin k, (gramMatrix (ωt z))⁻¹ (I r) (J r) : ℝ) : ℂ)) *
              β z (stdRealBasis n ∘ I)) •
            altFixFirst hk (volForm (ωt z)) (stdRealBasis n ∘ J))
        (∑ J : Fin k → Fin (2 * n),
          (smulBilin.flip (altFixFirst hk (volForm (stdKahlerAltForm n))
            (stdRealBasis n ∘ J))).comp
            ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
              ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
                (fderiv ℝ β 0)))) 0 := fun I ↦
      HasFDerivAt.fun_sum fun J (_ : J ∈ Finset.univ) ↦ hterm I J
    exact HasFDerivAt.fun_sum fun I (_ : I ∈ Finset.univ) ↦ h1 I
  have htot := (smulBilin ((k.factorial : ℂ)⁻¹)).hasFDerivAt.comp 0 hsum_has
  obtain ⟨starCLM, hstarCLM⟩ :=
    altForm_linearMap_toCLM (altHodgeStar hk (stdKahlerAltForm n))
  have hflat_fd : fderiv ℝ (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0 =
      starCLM.comp (fderiv ℝ β 0) := by
    have hEq : (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) = starCLM ∘ β :=
      funext fun z ↦ (hstarCLM (β z)).symm
    rw [hEq, (starCLM.hasFDerivAt.comp 0 hβ.hasFDerivAt).fderiv]
  have hderiv_tot :
      (smulBilin ((k.factorial : ℂ)⁻¹)).comp
        (∑ I : Fin k → Fin (2 * n), ∑ J : Fin k → Fin (2 * n),
          (smulBilin.flip (altFixFirst hk (volForm (stdKahlerAltForm n))
            (stdRealBasis n ∘ J))).comp
            ((((∏ r : Fin k, (gramMatrix (stdKahlerAltForm n))⁻¹ (I r) (J r) : ℝ) : ℂ)) •
              ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (stdRealBasis n ∘ I)).comp
                (fderiv ℝ β 0)))) =
      starCLM.comp (fderiv ℝ β 0) := by
    ext w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hstarCLM]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousAlternatingMap.apply_apply,
      hsmulBilin, smul_eq_mul]
    rfl
  rw [hflat_fd, ← hderiv_tot]
  exact htot

/-- **DERIVATIVE-VANISHING TRANSFER LEMMA FOR `extDeriv` AND `localDbar` OF `altHodgeStar`**! -/
theorem extDeriv_altHodgeStar_eq_const_of_fderiv_zero {n k : ℕ} (hk : k ≤ 2 * n)
    {ωt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hω0 : ωt 0 = stdKahlerAltForm n)
    (hωd : HasFDerivAt ωt (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0)
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    (hβ : DifferentiableAt ℝ β 0) :
    extDeriv (fun z ↦ altHodgeStar hk (ωt z) (β z)) 0 =
      extDeriv (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0 ∧
    localDbar (fun z ↦ altHodgeStar hk (ωt z) (β z)) 0 =
      localDbar (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0 := by
  have hfd_has := hasFDerivAt_altHodgeStar_eq_const_of_fderiv_zero hk hω0 hωd hβ
  have hfd : fderiv ℝ (fun z ↦ altHodgeStar hk (ωt z) (β z)) 0 =
      fderiv ℝ (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0 := hfd_has.fderiv
  obtain ⟨starCLM, hstarCLM⟩ :=
    altForm_linearMap_toCLM (altHodgeStar hk (stdKahlerAltForm n))
  have hdiff_flat : DifferentiableAt ℝ (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) 0 := by
    have hEq : (fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)) = fun z ↦ starCLM (β z) :=
      funext fun z ↦ (hstarCLM (β z)).symm
    rw [hEq]; exact starCLM.differentiableAt.comp 0 hβ
  exact ⟨by dsimp only [extDeriv]; rw [hfd],
    localDbar_eq_of_fderiv_eq hfd_has.differentiableAt hdiff_flat hfd⟩

/-- **DERIVATIVE-VANISHING TRANSFER LEMMA FOR `altDualLefschetz`**:
in normal coordinates (`ωt 0 = stdKahlerAltForm n`, `HasFDerivAt ωt 0 0`), `localDbar` of
`z ↦ altDualLefschetz (ωt z) k (β z)` at `0` equals the flat-space `localDbar`! -/
theorem localDbar_altDualLefschetz_eq_const_of_fderiv_zero {n k : ℕ}
    {ωt : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)}
    (hω0 : ωt 0 = stdKahlerAltForm n)
    (hωd : HasFDerivAt ωt (0 : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)) 0)
    {β : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ)}
    (hβ : DifferentiableAt ℝ β 0) :
    localDbar (fun z ↦ altDualLefschetz (ωt z) k (β z)) 0 =
      localDbar (fun z ↦ altDualLefschetz (stdKahlerAltForm n) k (β z)) 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · -- Step 1: `γ₁(z) = ⋆_{ωt z}(β z)` matches flat `γ₁₀(z) = ⋆_std(β z)` at `0` to 1st order.
    let γ₁ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n - (k + 2))]→L[ℝ] ℂ) :=
      fun z ↦ altHodgeStar hk (ωt z) (β z)
    let γ₁₀ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n - (k + 2))]→L[ℝ] ℂ) :=
      fun z ↦ altHodgeStar hk (stdKahlerAltForm n) (β z)
    have hγ₁_has := hasFDerivAt_altHodgeStar_eq_const_of_fderiv_zero hk hω0 hωd hβ
    have hγ₁_0 : γ₁ 0 = γ₁₀ 0 := by dsimp [γ₁, γ₁₀]; rw [hω0]
    obtain ⟨star1CLM, hstar1CLM⟩ :=
      altForm_linearMap_toCLM (altHodgeStar hk (stdKahlerAltForm n))
    have hγ₁₀_diff : DifferentiableAt ℝ γ₁₀ 0 := by
      have hEq : γ₁₀ = fun z ↦ star1CLM (β z) := funext fun z ↦ (hstar1CLM (β z)).symm
      rw [hEq]; exact star1CLM.differentiableAt.comp 0 hβ
    -- Step 2: `γ₂(z) = cast (ωt z ∧ γ₁ z)` matches flat `γ₂₀(z) = cast (ω_std ∧ γ₁₀ z)`.
    let γ₂ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
      fun z ↦ altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k) (altWedge (ωt z) (γ₁ z))
    let γ₂₀ : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
      fun z ↦ altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)
        (altWedge (stdKahlerAltForm n) (γ₁₀ z))
    let cast1CLM : ((Fin n → ℂ) [⋀^Fin (2 + (2 * n - (k + 2)))]→L[ℝ] ℂ) →L[ℝ]
        ((Fin n → ℂ) [⋀^Fin (2 * n - k)]→L[ℝ] ℂ) :=
      (altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k)).toContinuousLinearMap
    have hcast1CLM : ∀ η, cast1CLM η =
        altDomCast (by omega : 2 + (2 * n - (k + 2)) = 2 * n - k) η := fun _ ↦ rfl
    have hγ₂_has : HasFDerivAt γ₂ (fderiv ℝ γ₂₀ 0) 0 := by
      have hbil := ((altWedgeCLM n 2 (2 * n - (k + 2))).isBoundedBilinearMap.hasFDerivAt
        (ωt 0, γ₁ 0)).comp 0 (hωd.prodMk hγ₁_has)
      have hcomp := cast1CLM.hasFDerivAt.comp 0 hbil
      have hγ₂_eq : γ₂ = fun z ↦ cast1CLM (altWedge (ωt z) (γ₁ z)) :=
        funext fun z ↦ (hcast1CLM _).symm
      have hγ₂₀_has : HasFDerivAt γ₂₀
          ((cast1CLM.comp (altWedgeCLM n 2 (2 * n - (k + 2)) (stdKahlerAltForm n))).comp
            (fderiv ℝ γ₁₀ 0)) 0 := by
        have hEq : γ₂₀ = fun z ↦
            cast1CLM ((altWedgeCLM n 2 (2 * n - (k + 2)) (stdKahlerAltForm n)) (γ₁₀ z)) :=
          funext fun z ↦ (hcast1CLM _).symm
        rw [hEq]
        exact (cast1CLM.comp
          (altWedgeCLM n 2 (2 * n - (k + 2)) (stdKahlerAltForm n))).hasFDerivAt.comp 0
          hγ₁₀_diff.hasFDerivAt
      have hcomp' : HasFDerivAt γ₂
          (cast1CLM.comp (((altWedgeCLM n 2 (2 * n - (k + 2))).isBoundedBilinearMap.deriv
            (ωt 0, γ₁ 0)).comp (ContinuousLinearMap.prod 0 (fderiv ℝ γ₁₀ 0)))) 0 := hcomp
      rw [hγ₂₀_has.fderiv]
      convert hcomp' using 1
      ext w v
      simp [hω0]
    have hγ₂₀_diff : DifferentiableAt ℝ γ₂₀ 0 := by
      have hEq : γ₂₀ = fun z ↦
          cast1CLM ((altWedgeCLM n 2 (2 * n - (k + 2)) (stdKahlerAltForm n)) (γ₁₀ z)) :=
        funext fun z ↦ (hcast1CLM _).symm
      rw [hEq]
      exact (cast1CLM.comp
        (altWedgeCLM n 2 (2 * n - (k + 2)) (stdKahlerAltForm n))).differentiableAt.comp 0 hγ₁₀_diff
    -- Step 3: `⋆_{ωt z}(γ₂ z)` matches `⋆_std(γ₂₀ z)` at `0`!
    have hk' : 2 * n - k ≤ 2 * n := by omega
    have hγ₃_has :=
      hasFDerivAt_altHodgeStar_eq_const_of_fderiv_zero hk' hω0 hωd hγ₂_has.differentiableAt
    obtain ⟨star2CLM, hstar2CLM⟩ :=
      altForm_linearMap_toCLM (altHodgeStar hk' (stdKahlerAltForm n))
    have hγ₃_fd : fderiv ℝ (fun z ↦ altHodgeStar hk' (ωt z) (γ₂ z)) 0 =
        fderiv ℝ (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) 0 := by
      rw [hγ₃_has.fderiv]
      have hEq1 : (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂ z)) =
          fun z ↦ star2CLM (γ₂ z) := funext fun z ↦ (hstar2CLM _).symm
      have hEq2 : (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) =
          fun z ↦ star2CLM (γ₂₀ z) := funext fun z ↦ (hstar2CLM _).symm
      have h1 : fderiv ℝ (fun z ↦ star2CLM (γ₂ z)) 0 = star2CLM.comp (fderiv ℝ γ₂₀ 0) :=
        (star2CLM.hasFDerivAt.comp 0 hγ₂_has).fderiv
      have h2 : fderiv ℝ (fun z ↦ star2CLM (γ₂₀ z)) 0 = star2CLM.comp (fderiv ℝ γ₂₀ 0) :=
        (star2CLM.hasFDerivAt.comp 0 hγ₂₀_diff.hasFDerivAt).fderiv
      rw [hEq1, hEq2, h1, h2]
    -- Step 4: Multiply by `(-1)^k` and cast degree!
    let postLin : ((Fin n → ℂ) [⋀^Fin (2 * n - (2 * n - k))]→L[ℝ] ℂ) →ₗ[ℂ]
        ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
      { toFun := fun η ↦ ((-1 : ℂ) ^ k) • altDomCast (by omega : 2 * n - (2 * n - k) = k) η
        map_add' := fun η₁ η₂ ↦ by ext v; simp
        map_smul' := fun c η ↦ by ext v; simp; ring }
    obtain ⟨postCLM, hpostCLM⟩ := altForm_linearMap_toCLM postLin
    have hL_eq : (fun z ↦ altDualLefschetz (ωt z) k (β z)) =
        fun z ↦ postCLM (altHodgeStar hk' (ωt z) (γ₂ z)) := by
      funext z
      rw [hpostCLM]
      dsimp only [altDualLefschetz, postLin, γ₂, γ₁]
      simp [hk]
    have hR_eq : (fun z ↦ altDualLefschetz (stdKahlerAltForm n) k (β z)) =
        fun z ↦ postCLM (altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) := by
      funext z
      rw [hpostCLM]
      dsimp only [altDualLefschetz, postLin, γ₂₀, γ₁₀]
      simp [hk]
    have hdiff_R3 : DifferentiableAt ℝ
        (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) 0 := by
      have hEq : (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) =
          fun z ↦ star2CLM (γ₂₀ z) := funext fun z ↦ (hstar2CLM _).symm
      rw [hEq]; exact star2CLM.differentiableAt.comp 0 hγ₂₀_diff
    rw [hL_eq, hR_eq]
    refine localDbar_eq_of_fderiv_eq
      (postCLM.differentiableAt.comp 0 hγ₃_has.differentiableAt)
      (postCLM.differentiableAt.comp 0 hdiff_R3) ?_
    have h1 : fderiv ℝ (fun z ↦ postCLM (altHodgeStar hk' (ωt z) (γ₂ z))) 0 =
        postCLM.comp (fderiv ℝ (fun z ↦ altHodgeStar hk' (ωt z) (γ₂ z)) 0) :=
      (postCLM.hasFDerivAt.comp 0 hγ₃_has.differentiableAt.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun z ↦ postCLM (altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z))) 0 =
        postCLM.comp (fderiv ℝ (fun z ↦ altHodgeStar hk' (stdKahlerAltForm n) (γ₂₀ z)) 0) :=
      (postCLM.hasFDerivAt.comp 0 hdiff_R3.hasFDerivAt).fderiv
    rw [h1, h2, hγ₃_fd]
  · have h0 : ∀ ω₀, (fun z ↦ altDualLefschetz ω₀ k (β z)) = 0 := fun ω₀ ↦ by
      funext z; simp [altDualLefschetz, hk]
    have hL0 : (fun z ↦ altDualLefschetz (ωt z) k (β z)) = 0 := by
      funext z; simp [altDualLefschetz, hk]
    rw [hL0, h0]

/-- Local `∂̄` agrees on functions that are eventually equal near `w`. -/
lemma localDbar_eq_of_eventuallyEq {n k : ℕ}
    {F G : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)} {w : Fin n → ℂ}
    (h : F =ᶠ[𝓝 w] G) :
    localDbar F w = localDbar G w := by
  dsimp only [localDbar]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact (h.fun_comp (pointwiseBidegreeProj n k p)).extDeriv_eq

/-- Holomorphic pullback commutes with `localDbar`:
`localDbar (Φ^* η) z = (localDbar η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)`! -/
lemma localDbar_pullback {n k : ℕ}
    {η : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {Φ : (Fin n → ℂ) → (Fin n → ℂ)} {z₀ : Fin n → ℂ}
    (hη : DifferentiableAt ℝ η (Φ z₀))
    (hΦ : ContDiffAt ℝ ω Φ z₀)
    (hΦ_I : ∀ z v, fderiv ℝ Φ z (Complex.I • v) = Complex.I • fderiv ℝ Φ z v) :
    localDbar (fun z ↦ (η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z)) z₀ =
      (localDbar η (Φ z₀)).compContinuousLinearMap (fderiv ℝ Φ z₀) := by
  dsimp only [localDbar]
  have hsum_comp :
      (∑ p ∈ Finset.range (k + 1),
        pointwiseBidegreeProj n (k + 1) p
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) =
      ∑ p ∈ Finset.range (k + 1),
        (pointwiseBidegreeProj n (k + 1) p
          (extDeriv (fun y ↦ pointwiseBidegreeProj n k p (η y)) (Φ z₀))).compContinuousLinearMap
        (fderiv ℝ Φ z₀) := by
    ext v; simp
  rw [hsum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner :
      (fun z ↦ pointwiseBidegreeProj n k p ((η (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z))) =
      fun z ↦ (pointwiseBidegreeProj n k p (η (Φ z))).compContinuousLinearMap (fderiv ℝ Φ z) :=
    funext fun z ↦ (pointwiseBidegreeProj_compCLM (η (Φ z)) (fderiv ℝ Φ z) (hΦ_I z)).symm
  let fp : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    fun y ↦ pointwiseBidegreeProj n k p (η y)
  have hfp : DifferentiableAt ℝ fp (Φ z₀) :=
    (pointwiseBidegreeProj n k p).differentiableAt.comp (Φ z₀) hη
  rw [hinner, extDeriv_pullback hfp hΦ (by simp),
    ← pointwiseBidegreeProj_compCLM _ (fderiv ℝ Φ z₀) (hΦ_I z₀)]

/-- Chart formula for `globalDbar` at interior points `w ∈ e.target`: agrees verbatim with
`localDbar`! -/
lemma globalDbar_inChart_of_mem {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k)
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (globalDbar n M k α).inChart e he w = localDbar (α.inChart e he) w := by
  dsimp only [globalDbar, localDbar]
  rw [LinearMap.sum_apply]
  have hin : ∀ (s : Finset ℕ) (f : ℕ → SmoothDifferentialForm n M (k + 1)),
      (∑ p ∈ s, f p).inChart e he w = ∑ p ∈ s, (f p).inChart e he w := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothDifferentialForm.inChart_add, ih]
  rw [hin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [LinearMap.comp_apply, globalBidegreeProj_inChart,
    globalExtDeriv_inChart_of_mem _ e he hw]
  rfl

/-- Cancellation of pullback along an invertible linear map `L` (`det L ≠ 0`). -/
lemma compContinuousLinearMap_injective_of_det_ne_zero {n k : ℕ}
    {L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hL : LinearMap.det L.toLinearMap ≠ 0)
    {α β : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hEq : α.compContinuousLinearMap L = β.compContinuousLinearMap L) :
    α = β := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n) L.toLinearMap
  have hM : IsUnit M.det := by rw [LinearMap.det_toMatrix]; exact Ne.isUnit hL
  let Linv : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    Matrix.toLin (stdRealBasis n) (stdRealBasis n) M⁻¹
  have hright : ∀ y : Fin n → ℂ, L (Linv y) = y := fun y ↦ by
    have hcomp : L.toLinearMap.comp Linv = LinearMap.id := by
      apply (LinearMap.toMatrix (stdRealBasis n) (stdRealBasis n)).injective
      rw [LinearMap.toMatrix_comp (stdRealBasis n) (stdRealBasis n) (stdRealBasis n),
        LinearMap.toMatrix_toLin, LinearMap.toMatrix_id]
      exact Matrix.mul_nonsing_inv M hM
    exact LinearMap.congr_fun hcomp y
  ext v
  have h1 := congrArg (fun f : (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ f (Linv ∘ v)) hEq
  have hcomp : L ∘ (Linv ∘ v) = v := funext fun i ↦ hright (v i)
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp] using h1

/-- **GLOBAL ANALYTIC KÄHLER IDENTITY (degree `1 → 0`)**:
On EVERY Kähler manifold `(M, g)` (no compactness needed!), for every smooth `1`-form `α`:
**`Λ(∂̄ α) = (-i) • ∂* α`**! -/
theorem global_kahler_identity_dbar_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 1) :
    globalDualLefschetz g 0 (globalDbar n M 1 α) = (-Complex.I) • globalDelStar g 0 α := by
  ext e he w₀ v
  by_cases hw₀ : w₀ ∈ e.target
  · -- Local holomorphic quadratic Kähler normal coordinates `Φ` centered at `w₀`.
    have hclosed : extDeriv (g.kahlerForm.inChart e he) w₀ = 0 := by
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
        ((globalDualLefschetz g 0 (globalDbar n M 1 α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (((-Complex.I) • globalDelStar g 0 α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) by
      exact congrArg (fun f : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ ↦ f v)
        (compContinuousLinearMap_injective_of_det_ne_zero (hV_detR 0 h0_V) hEq)
    -- Compute LHS pulled back by `fderiv ℝ Φ 0`:
    have hdetG0 : (gramMatrix (g.kahlerForm.inChart e he w₀)).det ≠ 0 :=
      (det_gramMatrix_pos _ (g.real e he w₀) (g.oneOne e he w₀) (g.pos e he hw₀)).ne'
    have hLHS :
        ((globalDualLefschetz g 0 (globalDbar n M 1 α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        altDualLefschetz (stdKahlerAltForm n) 0 (localDbar αt 0) := by
      rw [globalDualLefschetz_inChart_of_mem g _ e he hw₀,
        globalDbar_inChart_of_mem α he hw₀,
        ← altDualLefschetz_compCLM _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V),
        ← hΦ_0, hωt_0, ← localDbar_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt hΦ_I]
    -- Compute RHS pulled back by `fderiv ℝ Φ 0`:
    have hRHS :
        (((-Complex.I) • globalDelStar g 0 α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (-Complex.I) • localDelStarStd αt 0 := by
      rw [SmoothDifferentialForm.inChart_smul]
      have hsmul_comp : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
          (c • η).compContinuousLinearMap (fderiv ℝ Φ 0) =
            c • (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ _ ↦ by ext _; rfl
      rw [hsmul_comp]
      congr 1
      by_cases hn : 1 ≤ 2 * n
      · dsimp only [globalDelStar, localDelStarStd]
        simp only [hn, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hin_neg : ∀ (γ : SmoothDifferentialForm n M 0),
            (-γ).inChart e he w₀ = -(γ.inChart e he w₀) := fun _ ↦ rfl
        rw [hin_neg, SmoothDifferentialForm.inChart_castDeg]
        have hneg_comp : ∀ (η : (Fin n → ℂ) [⋀^Fin 0]→L[ℝ] ℂ),
            (-η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              -(η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ ↦ by ext _; rfl
        have hcast_comp : ∀ {a b : ℕ} (hab : a = b) (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
            (altDomCast hab η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              altDomCast hab (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun hab _ ↦ by
          subst hab; ext _; rfl
        rw [hneg_comp, hcast_comp]
        congr 1; congr 1
        rw [globalHodgeStar_inChart_of_mem (by omega : 2 * n - 1 + 1 ≤ 2 * n) g _ e he hw₀,
          globalDbar_inChart_of_mem _ he hw₀,
          ← altHodgeStar_compCLM (by omega) _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V)]
        have hstar_diff : DifferentiableAt ℝ ((globalHodgeStar g 1 α).inChart e he) w₀ :=
          (((globalHodgeStar g 1 α).contDiffOn e he).contDiffAt
            (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
        rw [← hΦ_0, hωt_0,
          ← localDbar_pullback (by simpa [hΦ_0] using hstar_diff) hΦ_cdR.contDiffAt hΦ_I]
        have hev_star :
            (fun z ↦ ((globalHodgeStar g 1 α).inChart e he (Φ z)).compContinuousLinearMap
              (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
            fun z ↦ altHodgeStar hn (ωt z) (αt z) := by
          filter_upwards [hV_open.mem_nhds h0_V] with z hz
          have hzU : Φ z ∈ e.target := hV_sub z hz
          have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
            (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
              (g.pos e he hzU)).ne'
          rw [globalHodgeStar_inChart_of_mem hn g α e he hzU,
            ← altHodgeStar_compCLM hn _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
        rw [localDbar_eq_of_eventuallyEq hev_star,
          (extDeriv_altHodgeStar_eq_const_of_fderiv_zero hn hωt_0 hωt_fd0 hαt_diff).2]
      · dsimp only [globalDelStar, localDelStarStd]
        simp only [hn, ↓reduceDIte]
        ext _; rfl
    rw [hLHS, hRHS]
    exact flat_kahler_identity_dbar_zero hαt_diff
  · rw [(globalDualLefschetz g 0 (globalDbar n M 1 α)).zero_outside e he w₀ hw₀,
      ((-Complex.I) • globalDelStar g 0 α).zero_outside e he w₀ hw₀]

/-- **GLOBAL ANALYTIC KÄHLER IDENTITY (degree `m + 2 → m + 1`)**:
On EVERY Kähler manifold `(M, g)` (no compactness needed!), for every smooth `(m + 2)`-form `α`:
**`[Λ, ∂̄] α = Λ(∂̄ α) - ∂̄(Λ α) = (-i) • ∂* α`**! -/
theorem global_kahler_identity_dbar_succ {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (m + 2)) :
    globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α) -
      globalDbar n M m (globalDualLefschetz g m α) =
      (-Complex.I) • globalDelStar g (m + 1) α := by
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
        ((globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α) -
          globalDbar n M m (globalDualLefschetz g m α)).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (((-Complex.I) • globalDelStar g (m + 1) α).inChart e he w₀).compContinuousLinearMap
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
        ((globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α)).inChart e he w₀
          ).compContinuousLinearMap (fderiv ℝ Φ 0) =
        altDualLefschetz (stdKahlerAltForm n) (m + 1) (localDbar αt 0) := by
      rw [globalDualLefschetz_inChart_of_mem g _ e he hw₀,
        globalDbar_inChart_of_mem α he hw₀,
        ← altDualLefschetz_compCLM _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V),
        ← hΦ_0, hωt_0, ← localDbar_pullback (by simpa [hΦ_0] using hα_diff) hΦ_cdR.contDiffAt hΦ_I]
    have hLHS2 :
        ((globalDbar n M m (globalDualLefschetz g m α)).inChart e he w₀
          ).compContinuousLinearMap (fderiv ℝ Φ 0) =
        localDbar (fun z ↦ altDualLefschetz (stdKahlerAltForm n) m (αt z)) 0 := by
      have hlam_diff : DifferentiableAt ℝ ((globalDualLefschetz g m α).inChart e he) w₀ :=
        (((globalDualLefschetz g m α).contDiffOn e he).contDiffAt
          (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
      rw [globalDbar_inChart_of_mem _ he hw₀, ← hΦ_0,
        ← localDbar_pullback (by simpa [hΦ_0] using hlam_diff) hΦ_cdR.contDiffAt hΦ_I]
      have hev_lam :
          (fun z ↦ ((globalDualLefschetz g m α).inChart e he (Φ z)).compContinuousLinearMap
            (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
          fun z ↦ altDualLefschetz (ωt z) m (αt z) := by
        filter_upwards [hV_open.mem_nhds h0_V] with z hz
        have hzU : Φ z ∈ e.target := hV_sub z hz
        have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
          (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
            (g.pos e he hzU)).ne'
        rw [globalDualLefschetz_inChart_of_mem g α e he hzU,
          ← altDualLefschetz_compCLM _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
      rw [localDbar_eq_of_eventuallyEq hev_lam,
        localDbar_altDualLefschetz_eq_const_of_fderiv_zero hωt_0 hωt_fd0 hαt_diff]
    have hRHS :
        (((-Complex.I) • globalDelStar g (m + 1) α).inChart e he w₀).compContinuousLinearMap
          (fderiv ℝ Φ 0) =
        (-Complex.I) • localDelStarStd αt 0 := by
      rw [SmoothDifferentialForm.inChart_smul]
      have hsmul_comp : ∀ (c : ℂ) (η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
          (c • η).compContinuousLinearMap (fderiv ℝ Φ 0) =
            c • (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ _ ↦ by ext _; rfl
      rw [hsmul_comp]
      congr 1
      by_cases hm : m + 2 ≤ 2 * n
      · dsimp only [globalDelStar, localDelStarStd]
        simp only [hm, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hin_neg : ∀ (γ : SmoothDifferentialForm n M (m + 1)),
            (-γ).inChart e he w₀ = -(γ.inChart e he w₀) := fun _ ↦ rfl
        rw [hin_neg, SmoothDifferentialForm.inChart_castDeg]
        have hneg_comp : ∀ (η : (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ),
            (-η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              -(η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun _ ↦ by ext _; rfl
        have hcast_comp : ∀ {a b : ℕ} (hab : a = b) (η : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ),
            (altDomCast hab η).compContinuousLinearMap (fderiv ℝ Φ 0) =
              altDomCast hab (η.compContinuousLinearMap (fderiv ℝ Φ 0)) := fun hab _ ↦ by
          subst hab; ext _; rfl
        rw [hneg_comp, hcast_comp]
        congr 1; congr 1
        rw [globalHodgeStar_inChart_of_mem (by omega : 2 * n - (m + 2) + 1 ≤ 2 * n) g _ e he hw₀,
          globalDbar_inChart_of_mem _ he hw₀,
          ← altHodgeStar_compCLM (by omega) _ hdetG0 (fderiv ℝ Φ 0) (hΦ_I 0) (hV_detR 0 h0_V)]
        have hstar_diff : DifferentiableAt ℝ ((globalHodgeStar g (m + 2) α).inChart e he) w₀ :=
          (((globalHodgeStar g (m + 2) α).contDiffOn e he).contDiffAt
            (e.open_target.mem_nhds hw₀)).differentiableAt (by simp)
        rw [← hΦ_0, hωt_0,
          ← localDbar_pullback (by simpa [hΦ_0] using hstar_diff) hΦ_cdR.contDiffAt hΦ_I]
        have hev_star :
            (fun z ↦ ((globalHodgeStar g (m + 2) α).inChart e he (Φ z)).compContinuousLinearMap
              (fderiv ℝ Φ z)) =ᶠ[𝓝 0]
            fun z ↦ altHodgeStar hm (ωt z) (αt z) := by
          filter_upwards [hV_open.mem_nhds h0_V] with z hz
          have hzU : Φ z ∈ e.target := hV_sub z hz
          have hdetGz : (gramMatrix (g.kahlerForm.inChart e he (Φ z))).det ≠ 0 :=
            (det_gramMatrix_pos _ (g.real e he (Φ z)) (g.oneOne e he (Φ z))
              (g.pos e he hzU)).ne'
          rw [globalHodgeStar_inChart_of_mem hm g α e he hzU,
            ← altHodgeStar_compCLM hm _ hdetGz (fderiv ℝ Φ z) (hΦ_I z) (hV_detR z hz)]
        rw [localDbar_eq_of_eventuallyEq hev_star,
          (extDeriv_altHodgeStar_eq_const_of_fderiv_zero hm hωt_0 hωt_fd0 hαt_diff).2]
      · dsimp only [globalDelStar, localDelStarStd]
        simp only [hm, ↓reduceDIte]
        ext _; rfl
    have hin_sub : ∀ (γ₁ γ₂ : SmoothDifferentialForm n M (m + 1)),
        (γ₁ - γ₂).inChart e he w₀ = γ₁.inChart e he w₀ - γ₂.inChart e he w₀ := fun _ _ ↦ rfl
    rw [hin_sub, hsub_comp, hLHS1, hLHS2, hRHS]
    exact flat_kahler_identity_dbar_succ hαt_diff
  · rw [(globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α) -
      globalDbar n M m (globalDualLefschetz g m α)).zero_outside e he w₀ hw₀,
      ((-Complex.I) • globalDelStar g (m + 1) α).zero_outside e he w₀ hw₀]

/-- Reality conjugation relation between `∂*` and `∂̄*`: `conj(∂* α) = ∂̄*(conj α)`. -/
lemma conjForm_delStar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    conjForm n M k (globalDelStar g k α) = globalDbarStar g k (conjForm n M (k + 1) α) := by
  by_cases hk : k + 1 ≤ 2 * n
  · dsimp only [globalDelStar, globalDbarStar]
    simp only [hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg]
    rw [conjForm_castDeg, ← globalHodgeStar_conj, (conjForm_del_and_dbar _).2,
      ← globalHodgeStar_conj]
  · simp [globalDelStar, globalDbarStar, hk]

/-- **CONJUGATE GLOBAL ANALYTIC KÄHLER IDENTITY (degree `1 → 0`)**:
On EVERY Kähler manifold `(M, g)`, for every smooth `1`-form `α`:
**`Λ(∂ α) = i • ∂̄* α`**! -/
theorem global_kahler_identity_del_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 1) :
    globalDualLefschetz g 0 (globalDel n M 1 α) = Complex.I • globalDbarStar g 0 α := by
  have h := congrArg (conjForm n M 0) (global_kahler_identity_dbar_zero g (conjForm n M 1 α))
  rw [← globalDualLefschetz_conj, (conjForm_del_and_dbar _).2, conjForm_involutive,
    conjForm_smul_complex, conjForm_delStar, conjForm_involutive] at h
  simpa using h

/-- **CONJUGATE GLOBAL ANALYTIC KÄHLER IDENTITY (degree `m + 2 → m + 1`)**:
On EVERY Kähler manifold `(M, g)`, for every smooth `(m + 2)`-form `α`:
**`[Λ, ∂] α = Λ(∂ α) - ∂(Λ α) = i • ∂̄* α`**! -/
theorem global_kahler_identity_del_succ {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (m + 2)) :
    globalDualLefschetz g (m + 1) (globalDel n M (m + 2) α) -
      globalDel n M m (globalDualLefschetz g m α) =
      Complex.I • globalDbarStar g (m + 1) α := by
  have h := congrArg (conjForm n M (m + 1))
    (global_kahler_identity_dbar_succ g (conjForm n M (m + 2) α))
  rw [map_sub, ← globalDualLefschetz_conj, (conjForm_del_and_dbar _).2,
    (conjForm_del_and_dbar _).2, ← globalDualLefschetz_conj, conjForm_involutive,
    conjForm_smul_complex, conjForm_delStar, conjForm_involutive] at h
  simpa using h

-- === SECTION 4: Kähler Laplacian Identities (Δ_d = 2 Δ_{∂̄} = 2 Δ_∂) & Lefschetz Commutation ===

/-- **First Kähler Cross-Vanishing Identity at Degree `0`**: `∂* (∂̄ α) = 0` for every `0`-form! -/
theorem globalDbar_delStar_anticomm_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    globalDelStar g 0 (globalDbar n M 0 α) = 0 := by
  have h := global_kahler_identity_dbar_zero g (globalDbar n M 0 α)
  rw [(globalDolbeault_identities α).2.1, map_zero] at h
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact (smul_eq_zero.mp h.symm).resolve_left hne

/-- **First Kähler Cross-Vanishing Identity (`∂̄ ∂* + ∂* ∂̄ = 0`)** in every positive degree! -/
theorem globalDbar_delStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    globalDbar n M k (globalDelStar g k α) + globalDelStar g (k + 1) (globalDbar n M (k + 1) α) =
      0 := by
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  suffices h : (-Complex.I) •
      (globalDbar n M k (globalDelStar g k α) +
        globalDelStar g (k + 1) (globalDbar n M (k + 1) α)) = 0 from
    (smul_eq_zero.mp h).resolve_left hne
  rw [smul_add, ← map_smul]
  cases k with
  | zero =>
    rw [← global_kahler_identity_dbar_zero g α,
      ← global_kahler_identity_dbar_succ g (globalDbar n M 1 α),
      (globalDolbeault_identities α).2.1, map_zero]
    abel
  | succ m =>
    rw [← global_kahler_identity_dbar_succ g α,
      ← global_kahler_identity_dbar_succ g (globalDbar n M (m + 2) α),
      (globalDolbeault_identities α).2.1, map_zero, map_sub,
      (globalDolbeault_identities (globalDualLefschetz g m α)).2.1]
    abel

/-- **Second Kähler Cross-Vanishing Identity at Degree `0`**: `∂̄* (∂ α) = 0` for every `0`-form! -/
theorem globalDel_dbarStar_anticomm_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    globalDbarStar g 0 (globalDel n M 0 α) = 0 := by
  have h := global_kahler_identity_del_zero g (globalDel n M 0 α)
  rw [(globalDolbeault_identities α).1, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

/-- **Second Kähler Cross-Vanishing Identity (`∂ ∂̄* + ∂̄* ∂ = 0`)** in every positive degree! -/
theorem globalDel_dbarStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    globalDel n M k (globalDbarStar g k α) + globalDbarStar g (k + 1) (globalDel n M (k + 1) α) =
      0 := by
  suffices h : Complex.I •
      (globalDel n M k (globalDbarStar g k α) +
        globalDbarStar g (k + 1) (globalDel n M (k + 1) α)) = 0 from
    (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [smul_add, ← map_smul]
  cases k with
  | zero =>
    rw [← global_kahler_identity_del_zero g α,
      ← global_kahler_identity_del_succ g (globalDel n M 1 α),
      (globalDolbeault_identities α).1, map_zero]
    abel
  | succ m =>
    rw [← global_kahler_identity_del_succ g α,
      ← global_kahler_identity_del_succ g (globalDel n M (m + 2) α),
      (globalDolbeault_identities α).1, map_zero, map_sub,
      (globalDolbeault_identities (globalDualLefschetz g m α)).1]
    abel

/-- **FUNDAMENTAL KÄHLER LAPLACIAN EQUALITY (`Δ_∂ = Δ_{∂̄}`)** in EVERY degree `k` on EVERY
Kähler manifold `(M, g)` (without compactness)! -/
theorem globalLaplacianDel_eq_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalLaplacianDel g k α = globalLaplacianDbar g k α := by
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  apply sub_eq_zero.mp
  suffices h : (-Complex.I) • (globalLaplacianDel g k α - globalLaplacianDbar g k α) = 0 from
    (smul_eq_zero.mp h).resolve_left hne
  have hnegI_sub : ∀ x y : SmoothDifferentialForm n M k,
      (-Complex.I) • (x - y) = (-Complex.I) • x + Complex.I • y := fun x y ↦ by
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  rw [hnegI_sub]
  match k with
  | 0 =>
    dsimp only [globalLaplacianDel, globalLaplacianDbar, LinearMap.comp_apply]
    have hanti : globalDbar n M 1 (globalDel n M 0 α) + globalDel n M 1 (globalDbar n M 0 α) =
        0 :=
      (add_comm _ _).trans (globalDolbeault_identities α).2.2
    rw [← global_kahler_identity_dbar_zero g (globalDel n M 0 α),
      ← global_kahler_identity_del_zero g (globalDbar n M 0 α), ← map_add, hanti, map_zero]
  | 1 =>
    dsimp only [globalLaplacianDel, globalLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [smul_add, smul_add,
      ← map_smul (globalDel n M 0) (-Complex.I) (globalDelStar g 0 α),
      ← map_smul (globalDbar n M 0) Complex.I (globalDbarStar g 0 α),
      ← global_kahler_identity_dbar_zero g α,
      ← global_kahler_identity_dbar_succ g (globalDel n M 1 α),
      ← global_kahler_identity_del_zero g α,
      ← global_kahler_identity_del_succ g (globalDbar n M 1 α)]
    have hsum :
        globalDel n M 0 (globalDualLefschetz g 0 (globalDbar n M 1 α)) +
        (globalDualLefschetz g 1 (globalDbar n M 2 (globalDel n M 1 α)) -
          globalDbar n M 0 (globalDualLefschetz g 0 (globalDel n M 1 α))) +
        (globalDbar n M 0 (globalDualLefschetz g 0 (globalDel n M 1 α)) +
        (globalDualLefschetz g 1 (globalDel n M 2 (globalDbar n M 1 α)) -
          globalDel n M 0 (globalDualLefschetz g 0 (globalDbar n M 1 α)))) =
        globalDualLefschetz g 1
          (globalDel n M 2 (globalDbar n M 1 α) + globalDbar n M 2 (globalDel n M 1 α)) := by
      rw [map_add]; abel
    rw [hsum, (globalDolbeault_identities α).2.2, map_zero]
  | m + 2 =>
    dsimp only [globalLaplacianDel, globalLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [smul_add, smul_add,
      ← map_smul (globalDel n M (m + 1)) (-Complex.I) (globalDelStar g (m + 1) α),
      ← map_smul (globalDbar n M (m + 1)) Complex.I (globalDbarStar g (m + 1) α),
      ← global_kahler_identity_dbar_succ g α,
      ← global_kahler_identity_dbar_succ g (globalDel n M (m + 2) α),
      ← global_kahler_identity_del_succ g α,
      ← global_kahler_identity_del_succ g (globalDbar n M (m + 2) α),
      map_sub, map_sub]
    have hsum :
        globalDel n M (m + 1) (globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α)) -
          globalDel n M (m + 1) (globalDbar n M m (globalDualLefschetz g m α)) +
        (globalDualLefschetz g (m + 2) (globalDbar n M (m + 3) (globalDel n M (m + 2) α)) -
          globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) (globalDel n M (m + 2) α))) +
        (globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) (globalDel n M (m + 2) α)) -
          globalDbar n M (m + 1) (globalDel n M m (globalDualLefschetz g m α)) +
        (globalDualLefschetz g (m + 2) (globalDel n M (m + 3) (globalDbar n M (m + 2) α)) -
          globalDel n M (m + 1) (globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) α)))) =
        globalDualLefschetz g (m + 2)
          (globalDel n M (m + 3) (globalDbar n M (m + 2) α) +
            globalDbar n M (m + 3) (globalDel n M (m + 2) α)) -
        (globalDel n M (m + 1) (globalDbar n M m (globalDualLefschetz g m α)) +
          globalDbar n M (m + 1) (globalDel n M m (globalDualLefschetz g m α))) := by
      rw [map_add]; abel
    rw [hsum, (globalDolbeault_identities α).2.2,
      (globalDolbeault_identities (globalDualLefschetz g m α)).2.2, map_zero, sub_self]

/-- **FUNDAMENTAL KÄHLER LAPLACIAN THEOREM (`Δ_d = Δ_∂ + Δ_{∂̄} = 2 Δ_{∂̄} = 2 Δ_∂`)**
on EVERY Kähler manifold `(M, g)` in EVERY degree `k`! -/
theorem globalLaplacianDeRham_eq_two_dbar {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalLaplacianDeRham g k α = globalLaplacianDel g k α + globalLaplacianDbar g k α ∧
    globalLaplacianDeRham g k α = (2 : ℂ) • globalLaplacianDbar g k α ∧
    globalLaplacianDeRham g k α = (2 : ℂ) • globalLaplacianDel g k α := by
  have hsum : globalLaplacianDeRham g k α =
      globalLaplacianDel g k α + globalLaplacianDbar g k α := by
    cases k with
    | zero =>
      dsimp only [globalLaplacianDeRham, globalLaplacianDel, globalLaplacianDbar,
        LinearMap.comp_apply]
      rw [globalExtDeriv_eq_del_add_dbar, globalDStar_eq_delStar_add_dbarStar, map_add, map_add,
        globalDbar_delStar_anticomm_zero g α, globalDel_dbarStar_anticomm_zero g α, add_zero,
        zero_add (globalDbarStar g 0 (globalDbar n M 0 α))]
    | succ k =>
      dsimp only [globalLaplacianDeRham, globalLaplacianDel, globalLaplacianDbar,
        LinearMap.add_apply, LinearMap.comp_apply]
      rw [globalDStar_eq_delStar_add_dbarStar, globalExtDeriv_eq_del_add_dbar, map_add, map_add,
        globalExtDeriv_eq_del_add_dbar, globalDStar_eq_delStar_add_dbarStar, map_add, map_add]
      have hrearr :
          (globalDel n M k (globalDelStar g k α) + globalDel n M k (globalDbarStar g k α) +
            (globalDbar n M k (globalDelStar g k α) + globalDbar n M k (globalDbarStar g k α))) +
          (globalDelStar g (k + 1) (globalDel n M (k + 1) α) +
            globalDelStar g (k + 1) (globalDbar n M (k + 1) α) +
            (globalDbarStar g (k + 1) (globalDel n M (k + 1) α) +
              globalDbarStar g (k + 1) (globalDbar n M (k + 1) α))) =
          (globalDel n M k (globalDelStar g k α) +
            globalDelStar g (k + 1) (globalDel n M (k + 1) α)) +
          (globalDbar n M k (globalDbarStar g k α) +
            globalDbarStar g (k + 1) (globalDbar n M (k + 1) α)) +
          (globalDel n M k (globalDbarStar g k α) +
            globalDbarStar g (k + 1) (globalDel n M (k + 1) α)) +
          (globalDbar n M k (globalDelStar g k α) +
            globalDelStar g (k + 1) (globalDbar n M (k + 1) α)) := by
        abel
      rw [hrearr, globalDel_dbarStar_anticomm g α, globalDbar_delStar_anticomm g α,
        add_zero, add_zero]
  have hEq := globalLaplacianDel_eq_dbar g α
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, hEq, ← two_smul ℂ]
  · rw [hsum, ← hEq, ← two_smul ℂ]

/-- **Harmonic Kernel Equality (`ker Δ_d = ker Δ_{∂̄} = ker Δ_∂`)** on EVERY Kähler manifold! -/
theorem harmonicDeRham_eq_harmonicDbar_and_del {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    HarmonicDeRhamForms g k = LinearMap.ker (globalLaplacianDbar g k) ∧
    HarmonicDeRhamForms g k = LinearMap.ker (globalLaplacianDel g k) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  constructor
  · ext α
    simp only [HarmonicDeRhamForms, LinearMap.mem_ker, (globalLaplacianDeRham_eq_two_dbar g α).2.1,
      smul_eq_zero, h2, false_or]
  · ext α
    simp only [HarmonicDeRhamForms, LinearMap.mem_ker, (globalLaplacianDeRham_eq_two_dbar g α).2.2,
      smul_eq_zero, h2, false_or]

/-- Anticommutation of formal adjoints `∂* ∂̄* + ∂̄* ∂* = 0` (dual to `∂ ∂̄ + ∂̄ ∂ = 0`). -/
theorem globalDelStar_dbarStar_anticomm {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M (k + 2)) :
    globalDelStar g k (globalDbarStar g (k + 1) β) +
      globalDbarStar g k (globalDelStar g (k + 1) β) = 0 := by
  by_cases hk : k + 2 ≤ 2 * n
  · have hk1 : k + 1 ≤ 2 * n := by omega
    dsimp only [globalDelStar, globalDbarStar]
    simp only [hk1, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg, neg_neg]
    have hstar2 : ∀ (γ : SmoothDifferentialForm n M (2 * n - (k + 2) + 1)),
        globalHodgeStar g (k + 1)
            (SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 2) + 1) = k + 1)
              (globalHodgeStar g (2 * n - (k + 2) + 1) γ)) =
          ((-1 : ℂ) ^ (2 * n - (k + 2) + 1)) •
            SmoothDifferentialForm.castDeg
              (by omega : 2 * n - (k + 2) + 1 = 2 * n - (k + 1)) γ := by
      intro γ
      have hinv := globalHodgeStar_hodgeStar (by omega : 2 * n - (k + 2) + 1 ≤ 2 * n) g γ
      ext e he w v
      by_cases hw : w ∈ e.target
      · rw [globalHodgeStar_castDeg g]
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
    rw [hstar2, hstar2, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add,
      ← map_add, ← map_add]
    have hcast_del : ∀ {a b : ℕ} (h : a = b) (η : SmoothDifferentialForm n M a),
        globalDel n M b (SmoothDifferentialForm.castDeg h η) =
          SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalDel n M a η) := by
      intro a b h η; subst h
      have h1 : SmoothDifferentialForm.castDeg rfl η = η := by
        ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      have h2 : SmoothDifferentialForm.castDeg rfl (globalDel n M a η) = globalDel n M a η := by
        ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      rw [h1, h2]
    have hcast_dbar : ∀ {a b : ℕ} (h : a = b) (η : SmoothDifferentialForm n M a),
        globalDbar n M b (SmoothDifferentialForm.castDeg h η) =
          SmoothDifferentialForm.castDeg (congrArg (· + 1) h) (globalDbar n M a η) := by
      intro a b h η; subst h
      have h1 : SmoothDifferentialForm.castDeg rfl η = η := by
        ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      have h2 : SmoothDifferentialForm.castDeg rfl (globalDbar n M a η) = globalDbar n M a η := by
        ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
      rw [h1, h2]
    have hanti :
        globalDbar n M (2 * n - (k + 2) + 1)
            (globalDel n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β)) +
          globalDel n M (2 * n - (k + 2) + 1)
            (globalDbar n M (2 * n - (k + 2)) (globalHodgeStar g (k + 2) β)) = 0 :=
      (add_comm _ _).trans (globalDolbeault_identities (globalHodgeStar g (k + 2) β)).2.2
    rw [hcast_dbar, hcast_del, ← map_add, hanti, map_zero, map_zero, map_zero, smul_zero]
  · have hgt : 2 * n < k + 2 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt β, map_zero, map_zero, map_zero, map_zero,
      add_zero]

/-- **Commutation of `Δ_{∂̄}` with `Λ`**: `Λ(Δ_{∂̄} α) = Δ_{∂̄}(Λ α)`! -/
theorem globalLaplacianDbar_comm_dualLefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 2)) :
    globalDualLefschetz g k (globalLaplacianDbar g (k + 2) α) =
      globalLaplacianDbar g k (globalDualLefschetz g k α) := by
  cases k with
  | zero =>
    dsimp only [globalLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [map_add, global_kahler_identity_dbar_zero g (globalDbarStar g 1 α),
      globalDualLefschetz_dbarStar g (globalDbar n M 2 α)]
    have h2 := global_kahler_identity_dbar_succ g α
    have h2' : globalDualLefschetz g 1 (globalDbar n M 2 α) =
        globalDbar n M 0 (globalDualLefschetz g 0 α) + (-Complex.I) • globalDelStar g 1 α := by
      exact eq_add_of_sub_eq' h2
    rw [h2', map_add, map_smul]
    have hanti := globalDelStar_dbarStar_anticomm g α
    calc
      (-Complex.I) • globalDelStar g 0 (globalDbarStar g 1 α) +
        (globalDbarStar g 0 (globalDbar n M 0 (globalDualLefschetz g 0 α)) +
          (-Complex.I) • globalDbarStar g 0 (globalDelStar g 1 α))
        = globalDbarStar g 0 (globalDbar n M 0 (globalDualLefschetz g 0 α)) +
          (-Complex.I) • (globalDelStar g 0 (globalDbarStar g 1 α) +
            globalDbarStar g 0 (globalDelStar g 1 α)) := by rw [smul_add]; abel
      _ = globalDbarStar g 0 (globalDbar n M 0 (globalDualLefschetz g 0 α)) := by
          rw [hanti, smul_zero, add_zero]
  | succ m =>
    dsimp only [globalLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
    rw [map_add, globalDualLefschetz_dbarStar g (globalDbar n M (m + 3) α)]
    have h1 := global_kahler_identity_dbar_succ g (globalDbarStar g (m + 2) α)
    have h1' : globalDualLefschetz g (m + 1) (globalDbar n M (m + 2) (globalDbarStar g (m + 2) α)) =
        globalDbar n M m (globalDualLefschetz g m (globalDbarStar g (m + 2) α)) +
          (-Complex.I) • globalDelStar g (m + 1) (globalDbarStar g (m + 2) α) :=
      eq_add_of_sub_eq' h1
    have h2 := global_kahler_identity_dbar_succ g α
    have h2' : globalDualLefschetz g (m + 2) (globalDbar n M (m + 3) α) =
        globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) α) +
          (-Complex.I) • globalDelStar g (m + 2) α :=
      eq_add_of_sub_eq' h2
    rw [h1', globalDualLefschetz_dbarStar g α, h2', map_add, map_smul]
    have hanti := globalDelStar_dbarStar_anticomm g α
    calc
      globalDbar n M m (globalDbarStar g m (globalDualLefschetz g (m + 1) α)) +
        (-Complex.I) • globalDelStar g (m + 1) (globalDbarStar g (m + 2) α) +
        (globalDbarStar g (m + 1) (globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) α)) +
          (-Complex.I) • globalDbarStar g (m + 1) (globalDelStar g (m + 2) α))
        = (globalDbar n M m (globalDbarStar g m (globalDualLefschetz g (m + 1) α)) +
            globalDbarStar g (m + 1) (globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) α))) +
          (-Complex.I) • (globalDelStar g (m + 1) (globalDbarStar g (m + 2) α) +
            globalDbarStar g (m + 1) (globalDelStar g (m + 2) α)) := by rw [smul_add]; abel
      _ = globalDbar n M m (globalDbarStar g m (globalDualLefschetz g (m + 1) α)) +
          globalDbarStar g (m + 1) (globalDbar n M (m + 1) (globalDualLefschetz g (m + 1) α)) := by
          rw [hanti, smul_zero, add_zero]

/-- **Commutation of `Δ_d` with `Λ`**: `Λ(Δ_d α) = Δ_d(Λ α)` on EVERY Kähler manifold! -/
theorem globalLaplacianDeRham_comm_dualLefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 2)) :
    globalDualLefschetz g k (globalLaplacianDeRham g (k + 2) α) =
      globalLaplacianDeRham g k (globalDualLefschetz g k α) := by
  rw [(globalLaplacianDeRham_eq_two_dbar g _).2.1, (globalLaplacianDeRham_eq_two_dbar g _).2.1,
    map_smul, globalLaplacianDbar_comm_dualLefschetz g α]

/-- Helper: `d* ∘ d` commutes with `castDeg`. -/
lemma globalDStar_extDeriv_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (η : SmoothDifferentialForm n M a) :
    SmoothDifferentialForm.castDeg h.symm
      (globalDStar g b (globalExtDeriv n M b (SmoothDifferentialForm.castDeg h η))) =
      globalDStar g a (globalExtDeriv n M a η) := by
  subst h
  have hc : ∀ {d : ℕ} (ζ : SmoothDifferentialForm n M d),
      SmoothDifferentialForm.castDeg rfl ζ = ζ := fun ζ ↦ by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [hc, hc]

/-- Helper: `Δ_d` commutes with `castDeg`. -/
lemma globalLaplacianDeRham_castDeg {n a b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (h : a = b) (η : SmoothDifferentialForm n M a) :
    globalLaplacianDeRham g b (SmoothDifferentialForm.castDeg h η) =
      SmoothDifferentialForm.castDeg h (globalLaplacianDeRham g a η) := by
  subst h
  have h1 : ∀ {d : ℕ} (ζ : SmoothDifferentialForm n M d),
      SmoothDifferentialForm.castDeg rfl ζ = ζ := fun ζ ↦ by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [h1, h1]

/-- **Commutation of `⋆` with `Δ_d`**: `⋆(Δ_d α) = Δ_d(⋆ α)` for all `k ≤ 2 * n`! -/
theorem globalHodgeStar_laplacianDeRham {n k : ℕ} (hk : k ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalHodgeStar g k (globalLaplacianDeRham g k α) =
      globalLaplacianDeRham g (2 * n - k) (globalHodgeStar g k α) := by
  -- Helper: `⋆_a (cast (⋆_{2n-a} ζ)) = (-1)^a • cast ζ`.
  have hstar_inv : ∀ {a b : ℕ} (ha : a ≤ 2 * n) (hab : 2 * n - a = b)
      (ζ : SmoothDifferentialForm n M a),
      globalHodgeStar g b (SmoothDifferentialForm.castDeg hab (globalHodgeStar g a ζ)) =
        ((-1 : ℂ) ^ a) • SmoothDifferentialForm.castDeg (by omega : a = 2 * n - b) ζ := by
    intro a b ha hab ζ
    subst hab
    have hinv := globalHodgeStar_hodgeStar ha g ζ
    ext e he w v
    have hpt := congrArg (fun f : SmoothDifferentialForm n M a ↦
        f.inChart e he w (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a)))) hinv
    have hcast_id : SmoothDifferentialForm.castDeg rfl (globalHodgeStar g a ζ) =
        globalHodgeStar g a ζ := by
      ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
    have hfc :
        (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a))) ∘
          finCongr (by omega : 2 * n - (2 * n - a) = a) = v := by funext i; rfl
    simpa only [hcast_id, SmoothDifferentialForm.inChart_castDeg,
      SmoothDifferentialForm.inChart_smul, altDomCast_apply,
      ContinuousAlternatingMap.smul_apply, hfc] using hpt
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
  -- Helper 1: `⋆_a (d*_a β) = (-((-1)^a)) • castDeg (d_{2n-(a+1)} (⋆_{a+1} β))`.
  have hstar_dstar : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (β : SmoothDifferentialForm n M (a + 1)),
      globalHodgeStar g a (globalDStar g a β) =
        (-((-1 : ℂ) ^ a)) •
          SmoothDifferentialForm.castDeg (by omega : 2 * n - (a + 1) + 1 = 2 * n - a)
            (globalExtDeriv n M (2 * n - (a + 1)) (globalHodgeStar g (a + 1) β)) := by
    intro a ha β
    dsimp only [globalDStar]
    simp only [ha, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_neg]
    rw [hstar_inv (by omega : 2 * n - (a + 1) + 1 ≤ 2 * n) (by omega) _, ← neg_smul]
    have hsign : (-1 : ℂ) ^ (2 * n - (a + 1) + 1) = (-1 : ℂ) ^ a := by
      have h1 : 2 * n - (a + 1) + 1 = 2 * n - a := by omega
      rw [h1, hpow_compl a (by omega)]
    rw [hsign]
  -- Helper 2: `d*_{2n-(a+1)} (castDeg (⋆_a γ)) = (-((-1)^a)) • castDeg (⋆_{a+1} (d_a γ))`.
  have hdstar_star : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (γ : SmoothDifferentialForm n M a),
      globalDStar g (2 * n - (a + 1))
          (SmoothDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - (a + 1) + 1)
            (globalHodgeStar g a γ)) =
        (-((-1 : ℂ) ^ a)) •
          SmoothDifferentialForm.castDeg (by omega : 2 * n - (a + 1) = 2 * n - (a + 1))
            (globalHodgeStar g (a + 1) (globalExtDeriv n M a γ)) := by
    intro a ha γ
    have ha' : 2 * n - (a + 1) + 1 ≤ 2 * n := by omega
    dsimp only [globalDStar]
    simp only [ha', ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [hstar_inv (by omega : a ≤ 2 * n) (by omega) γ, map_smul, globalExtDeriv_castDeg,
      map_smul, globalHodgeStar_castDeg g, map_smul, ← neg_smul, castDeg_castDeg]
  -- Helper 3: `⋆_a (d*_a (d_a γ)) = castDeg (d_{2n-(a+1)} (d*_{2n-(a+1)} (castDeg (⋆_a γ))))`.
  have hpart1 : ∀ (a : ℕ) (ha : a + 1 ≤ 2 * n) (γ : SmoothDifferentialForm n M a),
      globalHodgeStar g a (globalDStar g a (globalExtDeriv n M a γ)) =
        SmoothDifferentialForm.castDeg (by omega : 2 * n - (a + 1) + 1 = 2 * n - a)
          (globalExtDeriv n M (2 * n - (a + 1))
            (globalDStar g (2 * n - (a + 1))
              (SmoothDifferentialForm.castDeg (by omega : 2 * n - a = 2 * n - (a + 1) + 1)
                (globalHodgeStar g a γ)))) := by
    intro a ha γ
    rw [hstar_dstar a ha (globalExtDeriv n M a γ), hdstar_star a ha γ, map_smul, map_smul,
      globalExtDeriv_castDeg, castDeg_castDeg]
  -- Helper 4: `⋆_{b+1} (d_b (d*_b γ)) = d*_{2n-(b+1)} (d_{2n-(b+1)} (⋆_{b+1} γ))`.
  have hpart2 : ∀ (b : ℕ) (hb : b + 1 ≤ 2 * n) (γ : SmoothDifferentialForm n M (b + 1)),
      globalHodgeStar g (b + 1) (globalExtDeriv n M b (globalDStar g b γ)) =
        globalDStar g (2 * n - (b + 1))
          (globalExtDeriv n M (2 * n - (b + 1)) (globalHodgeStar g (b + 1) γ)) := by
    intro b hb γ
    have hc_ne : (-((-1 : ℂ) ^ b)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero b (by norm_num))
    have h1 := hdstar_star b hb (globalDStar g b γ)
    rw [hstar_dstar b hb γ, map_smul, map_smul] at h1
    have hcast_eq :
        SmoothDifferentialForm.castDeg (by omega : 2 * n - b = 2 * n - (b + 1) + 1)
          (SmoothDifferentialForm.castDeg (by omega : 2 * n - (b + 1) + 1 = 2 * n - b)
            (globalExtDeriv n M (2 * n - (b + 1)) (globalHodgeStar g (b + 1) γ))) =
        globalExtDeriv n M (2 * n - (b + 1)) (globalHodgeStar g (b + 1) γ) := by
      ext e he w v; rfl
    have hcast_id :
        SmoothDifferentialForm.castDeg (by omega : 2 * n - (b + 1) = 2 * n - (b + 1))
          (globalHodgeStar g (b + 1) (globalExtDeriv n M b (globalDStar g b γ))) =
        globalHodgeStar g (b + 1) (globalExtDeriv n M b (globalDStar g b γ)) := by
      ext e he w v; rfl
    rw [hcast_eq, hcast_id] at h1
    exact (smul_right_injective _ hc_ne h1).symm
  -- Dispatch the 3 degree regimes (`k = 0`, `k = 2 * n`, `0 < k < 2 * n`):
  cases k with
  | zero =>
    by_cases hn : 1 ≤ 2 * n
    · have h2n : 2 * n - 0 = (2 * n - 1) + 1 := by omega
      have hcast_lap := globalLaplacianDeRham_castDeg g h2n (globalHodgeStar g 0 α)
      have hLHS : globalHodgeStar g 0 (globalLaplacianDeRham g 0 α) =
          SmoothDifferentialForm.castDeg h2n.symm
            (globalExtDeriv n M (2 * n - 1)
              (globalDStar g (2 * n - 1)
                (SmoothDifferentialForm.castDeg h2n (globalHodgeStar g 0 α)))) :=
        hpart1 0 hn α
      have htop0 : globalExtDeriv n M ((2 * n - 1) + 1)
          (SmoothDifferentialForm.castDeg h2n (globalHodgeStar g 0 α)) = 0 :=
        smoothDifferentialForm_eq_zero_of_gt (by omega : 2 * n < (2 * n - 1) + 1 + 1) _
      have hRHS_cast : globalLaplacianDeRham g ((2 * n - 1) + 1)
          (SmoothDifferentialForm.castDeg h2n (globalHodgeStar g 0 α)) =
          globalExtDeriv n M (2 * n - 1)
            (globalDStar g (2 * n - 1)
              (SmoothDifferentialForm.castDeg h2n (globalHodgeStar g 0 α))) := by
        dsimp only [globalLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
        rw [htop0, map_zero, add_zero]
      rw [hRHS_cast] at hcast_lap
      have hfinal := congrArg (SmoothDifferentialForm.castDeg h2n.symm) hcast_lap
      have hcancel : ∀ (η : SmoothDifferentialForm n M (2 * n - 0)),
          SmoothDifferentialForm.castDeg h2n.symm (SmoothDifferentialForm.castDeg h2n η) = η := by
        intro η; ext e he w v; rfl
      rw [hcancel] at hfinal
      rw [hLHS, hfinal]
    · have hn0 : n = 0 := by omega
      subst hn0
      change globalHodgeStar g 0 (globalDStar g 0 (globalExtDeriv 0 M 0 α)) =
        globalDStar g 0 (globalExtDeriv 0 M 0 (globalHodgeStar g 0 α))
      have h0 : globalExtDeriv 0 M 0 α = 0 :=
        smoothDifferentialForm_eq_zero_of_gt (by omega : 2 * 0 < 1) _
      have h0' : globalExtDeriv 0 M 0 (globalHodgeStar g 0 α) = 0 :=
        smoothDifferentialForm_eq_zero_of_gt (by omega : 2 * 0 < 1) _
      rw [h0, h0', map_zero, map_zero]
  | succ b =>
    by_cases htop : b + 1 = 2 * n
    · have h0 : globalExtDeriv n M (b + 1) α = 0 :=
        smoothDifferentialForm_eq_zero_of_gt (by omega : 2 * n < b + 2) _
      have hsub0 : 2 * n - (b + 1) = 0 := by omega
      conv_lhs => dsimp only [globalLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [h0, map_zero, add_zero, hpart2 b hk α]
      have hlap_eq := globalLaplacianDeRham_castDeg g hsub0 (globalHodgeStar g (b + 1) α)
      have h1 := globalDStar_extDeriv_castDeg g hsub0 (globalHodgeStar g (b + 1) α)
      rw [← h1]
      change SmoothDifferentialForm.castDeg hsub0.symm
          (globalLaplacianDeRham g 0
            (SmoothDifferentialForm.castDeg hsub0 (globalHodgeStar g (b + 1) α))) = _
      rw [hlap_eq]
      ext e he w v; rfl
    · have hb2 : (b + 1) + 1 ≤ 2 * n := by omega
      have hsub : 2 * n - (b + 1) = (2 * n - (b + 2)) + 1 := by omega
      conv_lhs => dsimp only [globalLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [map_add, hpart2 b hk α, hpart1 (b + 1) hb2 α]
      have hlap_cast := globalLaplacianDeRham_castDeg g hsub (globalHodgeStar g (b + 1) α)
      have hfinal := congrArg (SmoothDifferentialForm.castDeg hsub.symm) hlap_cast
      have hcancel : ∀ (η : SmoothDifferentialForm n M (2 * n - (b + 1))),
          SmoothDifferentialForm.castDeg hsub.symm (SmoothDifferentialForm.castDeg hsub η) = η := by
        intro η; ext e he w v; rfl
      rw [hcancel] at hfinal
      rw [← hfinal]
      dsimp only [globalLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply]
      rw [map_add]
      refine Eq.trans ?_ (add_comm _ _)
      congr 1
      exact (globalDStar_extDeriv_castDeg g hsub (globalHodgeStar g (b + 1) α)).symm

/-- **Hodge-Star Duality Between `L` and `Λ`**: for `k + 2 ≤ 2 * n`,
`L_k β = (-1)^k • castDeg (⋆ (Λ_{2n - (k + 2)} (castDeg (⋆_k β))))`! -/
lemma globalLefschetz_eq_star_dualLefschetz_star {n k : ℕ} (hk : k + 2 ≤ 2 * n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (β : SmoothDifferentialForm n M k) :
    globalLefschetz g k β =
      ((-1 : ℂ) ^ k) •
        SmoothDifferentialForm.castDeg (by omega : 2 * n - (2 * n - (k + 2)) = k + 2)
          (globalHodgeStar g (2 * n - (k + 2))
            (globalDualLefschetz g (2 * n - (k + 2))
              (SmoothDifferentialForm.castDeg (by omega : 2 * n - k = (2 * n - (k + 2)) + 2)
                (globalHodgeStar g k β)))) := by
  have hk' : (2 * n - (k + 2)) + 2 ≤ 2 * n := by omega
  have hstar_inv : ∀ {a b : ℕ} (ha : a ≤ 2 * n) (hab : 2 * n - a = b)
      (ζ : SmoothDifferentialForm n M a),
      globalHodgeStar g b (SmoothDifferentialForm.castDeg hab (globalHodgeStar g a ζ)) =
        ((-1 : ℂ) ^ a) • SmoothDifferentialForm.castDeg (by omega : a = 2 * n - b) ζ := by
    intro a b ha hab ζ; subst hab
    have hinv := globalHodgeStar_hodgeStar ha g ζ
    ext e he w v
    have hpt := congrArg (fun f : SmoothDifferentialForm n M a ↦
        f.inChart e he w (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a)))) hinv
    have hcast_id : SmoothDifferentialForm.castDeg rfl (globalHodgeStar g a ζ) =
        globalHodgeStar g a ζ := by
      ext e' he' w' v'; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
    have hfc :
        (v ∘ finCongr (by omega : a = 2 * n - (2 * n - a))) ∘
          finCongr (by omega : 2 * n - (2 * n - a) = a) = v := by funext i; rfl
    simpa only [hcast_id, SmoothDifferentialForm.inChart_castDeg,
      SmoothDifferentialForm.inChart_smul, altDomCast_apply,
      ContinuousAlternatingMap.smul_apply, hfc] using hpt
  dsimp only [globalDualLefschetz]
  simp only [hk', ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, map_smul]
  rw [hstar_inv (by omega : k ≤ 2 * n) (by omega) β]
  have hcast_w :
      SmoothDifferentialForm.castDeg
          (by omega : 2 + (2 * n - (2 * n - (k + 2) + 2)) = 2 * n - (2 * n - (k + 2)))
          (globalWedge n M 2 (2 * n - (2 * n - (k + 2) + 2)) g.kahlerForm
            (((-1 : ℂ) ^ k) • SmoothDifferentialForm.castDeg
              (by omega : k = 2 * n - (2 * n - (k + 2) + 2)) β)) =
      ((-1 : ℂ) ^ k) •
        SmoothDifferentialForm.castDeg (by omega : k + 2 = 2 * n - (2 * n - (k + 2)))
          (globalLefschetz g k β) := by
    rw [map_smul, map_smul]
    congr 1
    dsimp only [globalLefschetz, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    ext e he w v
    simp only [SmoothDifferentialForm.inChart_castDeg, globalWedge_inChart, altDomCast_apply]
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
    globalHodgeStar_castDeg g (by omega : k + 2 = 2 * n - (2 * n - (k + 2)))
      (globalLefschetz g k β),
    castDeg_castDeg]
  have hcast_id :
      SmoothDifferentialForm.castDeg (rfl : 2 * n - (k + 2) = 2 * n - (k + 2))
        (globalHodgeStar g (k + 2) (globalLefschetz g k β)) =
      globalHodgeStar g (k + 2) (globalLefschetz g k β) := by
    ext e he w v; rw [SmoothDifferentialForm.inChart_castDeg, altDomCast_rfl]
  rw [hcast_id]
  have hinv2 := globalHodgeStar_hodgeStar hk g (globalLefschetz g k β)
  rw [hinv2, smul_smul, smul_smul, smul_smul]
  have hsign :
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * n - (k + 2)) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 2) = 1 := by
    have hev : Even (k + (2 * n - (k + 2)) + k + (k + 2)) := ⟨n + k, by omega⟩
    rw [← pow_add, ← pow_add, ← pow_add]
    exact hev.neg_one_pow
  rw [hsign, one_smul]

/-- **Commutation of `Δ_d` with `L`**: `L(Δ_d α) = Δ_d(L α)` on EVERY Kähler manifold! -/
theorem globalLaplacianDeRham_comm_lefschetz {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalLefschetz g k (globalLaplacianDeRham g k α) =
      globalLaplacianDeRham g (k + 2) (globalLefschetz g k α) := by
  by_cases hk : k + 2 ≤ 2 * n
  · rw [globalLefschetz_eq_star_dualLefschetz_star hk g (globalLaplacianDeRham g k α),
      globalLefschetz_eq_star_dualLefschetz_star hk g α,
      globalHodgeStar_laplacianDeRham (by omega : k ≤ 2 * n) g α,
      ← globalLaplacianDeRham_castDeg g (by omega : 2 * n - k = (2 * n - (k + 2)) + 2),
      globalLaplacianDeRham_comm_dualLefschetz g _,
      globalHodgeStar_laplacianDeRham (by omega : 2 * n - (k + 2) ≤ 2 * n) g _,
      ← globalLaplacianDeRham_castDeg g (by omega : 2 * n - (2 * n - (k + 2)) = k + 2),
      map_smul]
  · have hgt : 2 * n < k + 2 := by omega
    rw [smoothDifferentialForm_eq_zero_of_gt hgt (globalLefschetz g k _),
      smoothDifferentialForm_eq_zero_of_gt hgt (globalLaplacianDeRham g (k + 2) _)]

/-- **Lefschetz Operator Preserves Harmonic Forms**: `α ∈ ℋ^k(M, g) → L α ∈ ℋ^{k+2}(M, g)`! -/
theorem globalLefschetz_mem_harmonicDeRham {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) :
    globalLefschetz g k α ∈ HarmonicDeRhamForms g (k + 2) := by
  rw [HarmonicDeRhamForms, LinearMap.mem_ker, ← globalLaplacianDeRham_comm_lefschetz g α,
    show globalLaplacianDeRham g k α = 0 from hα, map_zero]

/-- **Dual Lefschetz Operator Preserves Harmonic Forms**: `α ∈ ℋ^{k+2}(M, g) → Λ α ∈ ℋ^k(M, g)`! -/
theorem globalDualLefschetz_mem_harmonicDeRham {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M (k + 2)}
    (hα : α ∈ HarmonicDeRhamForms g (k + 2)) :
    globalDualLefschetz g k α ∈ HarmonicDeRhamForms g k := by
  rw [HarmonicDeRhamForms, LinearMap.mem_ker, ← globalLaplacianDeRham_comm_dualLefschetz g α,
    show globalLaplacianDeRham g (k + 2) α = 0 from hα, map_zero]

-- === SECTION 5: Concrete KahlerLaplacianPackage, BigradedKahlerHarmonicPackage & Harmonic Hodge ===

/-- Total graded `∂*` operator on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalDelStar {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun
    | 0 => 0
    | k + 1 => (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k).comp (globalDelStar g k)

/-- Total graded `∂̄*` operator on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalDbarStar {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun
    | 0 => 0
    | k + 1 => (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k).comp (globalDbarStar g k)

/-- Total graded Lefschetz operator `L` on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalLefschetz {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun k ↦
    (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 2)).comp (globalLefschetz g k)

/-- Total graded Dual Lefschetz operator `Λ` on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalDualLefschetz {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun
    | 0 => 0
    | 1 => 0
    | k + 2 => (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k).comp (globalDualLefschetz g k)

/-- Total graded `(p, q)`-bidegree projection `π_{p, q} : A•(M) →ₗ[ℂ] A•(M)`. -/
def totalBidegreeProj (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (p q : ℕ) : Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun k ↦
    if k = p + q then
      (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k).comp (globalBidegreeProj n M k p)
    else 0

/-- **Dolbeault Laplacian Preserves Every `(p, k - p)`-Bidegree Subspace**
(`Δ_{∂̄} Ω^{p,q} ⊆ Ω^{p,q}`), hence commutes with `globalBidegreeProj n M k p`! -/
theorem globalBidegreeProj_comm_laplacianDbar {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M k) :
    globalBidegreeProj n M k p (globalLaplacianDbar g k α) =
      globalLaplacianDbar g k (globalBidegreeProj n M k p α) := by
  have hmem : ∀ (r : ℕ), r ≤ k → ∀ {β : SmoothDifferentialForm n M k},
      β ∈ BidegreeForms n M k r → globalLaplacianDbar g k β ∈ BidegreeForms n M k r := by
    intro r hr β hβ
    have h2 : globalDbarStar g k (globalDbar n M k β) ∈ BidegreeForms n M k r := by
      have hd : globalDbar n M k β ∈ BidegreeForms n M (k + 1) r := by
        rw [globalDbar_apply_bidegree hr hβ]; exact ⟨_, rfl⟩
      exact (globalDbarStar_mem_bidegreeForms (Nat.le_succ_of_le hr) g hd).2 hr
    cases k with
    | zero => exact h2
    | succ m =>
      dsimp only [globalLaplacianDbar, LinearMap.add_apply, LinearMap.comp_apply]
      refine Submodule.add_mem _ ?_ h2
      by_cases hrm : r ≤ m
      · have hs : globalDbarStar g m β ∈ BidegreeForms n M m r :=
          (globalDbarStar_mem_bidegreeForms hr g hβ).2 hrm
        rw [globalDbar_apply_bidegree hrm hs]; exact ⟨_, rfl⟩
      · have htop : r = m + 1 := by omega
        rw [(globalDbarStar_mem_bidegreeForms hr g hβ).1 htop, map_zero]
        exact Submodule.zero_mem _
  by_cases hpk : p ≤ k
  · conv_lhs => rw [← sum_globalBidegreeProj α]
    rw [map_sum, map_sum]
    have hp_mem : p ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpk)
    rw [Finset.sum_eq_single p]
    · exact mem_bidegreeForms_iff_proj_eq.mp (hmem p hpk ⟨α, rfl⟩)
    · intro r hr hrp
      have hrl : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfix := mem_bidegreeForms_iff_proj_eq.mp (hmem r hrl ⟨α, rfl⟩)
      rw [← hfix, globalBidegreeProj_comp, ite_eq_right hrp.symm]
    · intro hnot; exact (hnot hp_mem).elim
  · have hzero : ∀ γ : SmoothDifferentialForm n M k, globalBidegreeProj n M k p γ = 0 := fun γ ↦ by
      ext e he w v
      change pointwiseBidegreeProj n k p (γ.inChart e he w) v = 0
      rw [pointwiseBidegreeProj_apply]
      have hemp : Finset.powersetCard p (Finset.univ : Finset (Fin k)) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      rw [hemp, Finset.sum_empty]
    rw [hzero, hzero, map_zero]

/-- Helper evaluation lemmas on degree-`k` direct summands `DirectSum.lof ... k α`. -/
lemma totalDelStar_lof_zero {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    totalDelStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) 0 α) = 0 := by
  dsimp only [totalDelStar]; rw [DirectSum.toModule_lof]; rfl

lemma totalDelStar_lof_succ {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    totalDelStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1) α) =
      DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k (globalDelStar g k α) := by
  dsimp only [totalDelStar]; rw [DirectSum.toModule_lof]; rfl

lemma totalDbarStar_lof_zero {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M 0) :
    totalDbarStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) 0 α) = 0 := by
  dsimp only [totalDbarStar]; rw [DirectSum.toModule_lof]; rfl

lemma totalDbarStar_lof_succ {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (α : SmoothDifferentialForm n M (k + 1)) :
    totalDbarStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1) α) =
      DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k (globalDbarStar g k α) := by
  dsimp only [totalDbarStar]; rw [DirectSum.toModule_lof]; rfl

lemma totalBidegreeProj_lof {n k p q : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) :
    totalBidegreeProj n M p q (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α) =
      if k = p + q then
        DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k (globalBidegreeProj n M k p α)
      else 0 := by
  dsimp only [totalBidegreeProj]
  rw [DirectSum.toModule_lof]
  split_ifs <;> rfl

/-- Total graded holomorphic differential `∂` on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalDel (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun k ↦
    (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1)).comp (globalDel n M k)

/-- Total graded Dolbeault differential `∂̄` on `TotalSmoothForms n M = ⨁_k Ω^k(M)`. -/
def totalDbar (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    Module.End ℂ (TotalSmoothForms n M) :=
  DirectSum.toModule ℂ ℕ (TotalSmoothForms n M) fun k ↦
    (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1)).comp (globalDbar n M k)

lemma totalDel_lof {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) :
    totalDel n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α) =
      DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1) (globalDel n M k α) := by
  dsimp only [totalDel]; rw [DirectSum.toModule_lof]; rfl

lemma totalDbar_lof {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) :
    totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α) =
      DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1) (globalDbar n M k α) := by
  dsimp only [totalDbar]; rw [DirectSum.toModule_lof]; rfl

lemma totalDel_sq (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    (totalDel n M).comp (totalDel n M) = 0 := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDel n M (totalDel n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) = 0
  rw [totalDel_lof, totalDel_lof, (globalDolbeault_identities α).1, map_zero]

lemma totalDbar_sq (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    (totalDbar n M).comp (totalDbar n M) = 0 := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDbar n M (totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) = 0
  rw [totalDbar_lof, totalDbar_lof, (globalDolbeault_identities α).2.1, map_zero]

lemma totalDel_dbar_anticomm (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    (totalDel n M).comp (totalDbar n M) + (totalDbar n M).comp (totalDel n M) = 0 := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDel n M (totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
      totalDbar n M (totalDel n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) = 0
  rw [totalDbar_lof, totalDel_lof, totalDel_lof, totalDbar_lof, ← map_add,
    (globalDolbeault_identities α).2.2, map_zero]

lemma totalDel_dbarStar_anticomm {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (totalDel n M).comp (totalDbarStar g) + (totalDbarStar g).comp (totalDel n M) = 0 := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDel n M (totalDbarStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
      totalDbarStar g (totalDel n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) = 0
  cases k with
  | zero =>
    rw [totalDbarStar_lof_zero, map_zero, zero_add, totalDel_lof, totalDbarStar_lof_succ,
      globalDel_dbarStar_anticomm_zero g α, map_zero]
  | succ k =>
    rw [totalDbarStar_lof_succ, totalDel_lof, totalDel_lof, totalDbarStar_lof_succ, ← map_add,
      globalDel_dbarStar_anticomm g α, map_zero]

lemma totalDbar_delStar_anticomm {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (totalDbar n M).comp (totalDelStar g) + (totalDelStar g).comp (totalDbar n M) = 0 := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDbar n M (totalDelStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
      totalDelStar g (totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) = 0
  cases k with
  | zero =>
    rw [totalDelStar_lof_zero, map_zero, zero_add, totalDbar_lof, totalDelStar_lof_succ,
      globalDbar_delStar_anticomm_zero g α, map_zero]
  | succ k =>
    rw [totalDelStar_lof_succ, totalDbar_lof, totalDbar_lof, totalDelStar_lof_succ, ← map_add,
      globalDbar_delStar_anticomm g α, map_zero]

lemma totalLaplacianDel_eq_dbar {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) :
    (totalDel n M).comp (totalDelStar g) + (totalDelStar g).comp (totalDel n M) =
      (totalDbar n M).comp (totalDbarStar g) + (totalDbarStar g).comp (totalDbar n M) := by
  apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
  change totalDel n M (totalDelStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
      totalDelStar g (totalDel n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) =
    totalDbar n M (totalDbarStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
      totalDbarStar g (totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α))
  cases k with
  | zero =>
    rw [totalDelStar_lof_zero, totalDbarStar_lof_zero, map_zero, map_zero, zero_add, zero_add,
      totalDel_lof, totalDbar_lof, totalDelStar_lof_succ, totalDbarStar_lof_succ]
    exact congrArg (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) 0)
      (globalLaplacianDel_eq_dbar g α)
  | succ k =>
    rw [totalDelStar_lof_succ, totalDbarStar_lof_succ, totalDel_lof, totalDel_lof,
      totalDbar_lof, totalDbar_lof, totalDelStar_lof_succ, totalDbarStar_lof_succ,
      ← map_add, ← map_add]
    exact congrArg (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1))
      (globalLaplacianDel_eq_dbar g α)

/-- **CONCRETE INSTANTIATION OF PHASE 11's `KahlerLaplacianPackage` ON EVERY KÄHLER MANIFOLD**:
ZERO free fields, ZERO axioms — built directly from `totalDel`, `totalDbar`, `totalDelStar`,
`totalDbarStar`, `globalDel_dbarStar_anticomm`, `globalDbar_delStar_anticomm`,
and `globalLaplacianDel_eq_dbar`! -/
def kahlerManifoldLaplacianPackage {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : KahlerLaplacianPackage.{u} where
  Forms := TotalSmoothForms n M
  del := totalDel n M
  dbar := totalDbar n M
  del_sq := totalDel_sq n M
  dbar_sq := totalDbar_sq n M
  del_dbar_anticomm := totalDel_dbar_anticomm n M
  delStar := totalDelStar g
  dbarStar := totalDbarStar g
  del_dbarStar_anticomm := totalDel_dbarStar_anticomm g
  dbar_delStar_anticomm := totalDbar_delStar_anticomm g
  laplacian_del_eq_dbar := totalLaplacianDel_eq_dbar g

/-- **CONCRETE INSTANTIATION OF PHASE 13's `BigradedKahlerHarmonicPackage` ON EVERY KÄHLER
MANIFOLD `(M, g)`**:
ZERO free fields, ZERO axioms — unlocks `kahler_laplacianDeRham_eq_add_and_two_dbar`,
`kahler_harmonic_deRham_eq_dolbeault`, AND `frolicher_harmonic_bidegree_proj_mem` on EVERY
concrete Kähler manifold! -/
def kahlerManifoldBigradedHarmonicPackage {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) : BigradedKahlerHarmonicPackage.{u} where
  Forms := TotalSmoothForms n M
  del := totalDel n M
  dbar := totalDbar n M
  del_sq := totalDel_sq n M
  dbar_sq := totalDbar_sq n M
  del_dbar_anticomm := totalDel_dbar_anticomm n M
  delStar := totalDelStar g
  dbarStar := totalDbarStar g
  del_dbarStar_anticomm := totalDel_dbarStar_anticomm g
  dbar_delStar_anticomm := totalDbar_delStar_anticomm g
  laplacian_del_eq_dbar := totalLaplacianDel_eq_dbar g
  bidegreeProj := totalBidegreeProj n M
  bidegreeProj_idem p q := by
    apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
    change totalBidegreeProj n M p q
        (totalBidegreeProj n M p q (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) =
      totalBidegreeProj n M p q (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)
    rw [totalBidegreeProj_lof]
    by_cases hk : k = p + q
    · simp only [hk, ↓reduceIte, totalBidegreeProj_lof, globalBidegreeProj_idem]
    · simp only [hk, ↓reduceIte, map_zero]
  bidegreeProj_comm_laplacianDbar p q := by
    apply DirectSum.linearMap_ext ℂ; intro k; apply LinearMap.ext; intro α
    change totalBidegreeProj n M p q
        (totalDbar n M (totalDbarStar g (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)) +
          totalDbarStar g (totalDbar n M (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α))) =
      totalDbar n M (totalDbarStar g
          (totalBidegreeProj n M p q (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α))) +
        totalDbarStar g (totalDbar n M
          (totalBidegreeProj n M p q (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) k α)))
    cases k with
    | zero =>
      rw [totalDbarStar_lof_zero, map_zero, zero_add, totalDbar_lof, totalDbarStar_lof_succ,
        totalBidegreeProj_lof, totalBidegreeProj_lof]
      by_cases h0 : 0 = p + q
      · simp only [h0, ↓reduceIte, totalDbarStar_lof_zero, map_zero, zero_add, totalDbar_lof,
          totalDbarStar_lof_succ]
        exact congrArg (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) 0)
          (globalBidegreeProj_comm_laplacianDbar g α)
      · simp only [h0, ↓reduceIte, map_zero, add_zero]
    | succ k =>
      rw [totalDbarStar_lof_succ, totalDbar_lof, totalDbar_lof, totalDbarStar_lof_succ,
        ← map_add, totalBidegreeProj_lof, totalBidegreeProj_lof]
      by_cases hk : k + 1 = p + q
      · simp only [hk, ↓reduceIte, totalDbarStar_lof_succ, totalDbar_lof, ← map_add]
        exact congrArg (DirectSum.lof ℂ ℕ (SmoothDifferentialForm n M) (k + 1))
          (globalBidegreeProj_comm_laplacianDbar g α)
      · simp only [hk, ↓reduceIte, map_zero, add_zero]

/-- **Concrete `BigradedKahlerHarmonicPackage` on Complex Projective Space `ℙ^N_ℂ(ℂ)`** with
the Fubini–Study metric! -/
def projSpaceBigradedHarmonicPackage (N : ℕ) : BigradedKahlerHarmonicPackage.{u} :=
  kahlerManifoldBigradedHarmonicPackage (fubiniStudyKahlerMetric.{u} N)

/-- **Concrete `BigradedKahlerHarmonicPackage` on ANY Smooth Complex Projective Submanifold
`ι : M ↪ ℙ^N_ℂ(ℂ)`** with the induced Fubini–Study Kähler metric! -/
def HolomorphicImmersion.bigradedHarmonicPackage {n N : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (ι : HolomorphicImmersion n N M (ComplexPoints (projSpaceToSpecC.{v} N))) :
    BigradedKahlerHarmonicPackage.{u} :=
  kahlerManifoldBigradedHarmonicPackage ι.inducedKahlerMetric

/-- Space of **Harmonic `(p, k - p)`-Forms** `ℋ^{p, k - p}(M, g) := ℋ^k(M, g) ∩ Ω^{p, k - p}(M)`. -/
def HarmonicBidegreeForms {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k p : ℕ) :
    Submodule ℂ (SmoothDifferentialForm n M k) :=
  HarmonicDeRhamForms g k ⊓ BidegreeForms n M k p

/-- `ℋ^{p, k - p}(M, g)` viewed as a submodule of `ℋ^k(M, g)` for the internal direct sum
`ℋ^k(M, g) = ⨁_{p=0}^k ℋ^{p, k - p}(M, g)`. -/
def HarmonicBidegreeSubmodule {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (p : Fin (k + 1)) :
    Submodule ℂ (HarmonicDeRhamForms g k) :=
  (BidegreeForms n M k p.val).comap (HarmonicDeRhamForms g k).subtype

/-- **Bidegree Projection Preserves Harmonic Forms**:
if `α ∈ ℋ^k(M, g)`, then `π_p(α) ∈ ℋ^k(M, g)` (hence `π_p(α) ∈ ℋ^{p, k - p}(M, g)`)! -/
theorem globalBidegreeProj_mem_harmonicDeRham {n k p : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) :
    globalBidegreeProj n M k p α ∈ HarmonicDeRhamForms g k := by
  rw [(harmonicDeRham_eq_harmonicDbar_and_del g).1] at hα ⊢
  rw [LinearMap.mem_ker, ← globalBidegreeProj_comm_laplacianDbar g α,
    show globalLaplacianDbar g k α = 0 from hα, map_zero]

/-- **HARMONIC HODGE DECOMPOSITION (`ℋ^k(M, g) = ⨁_{p+q=k} ℋ^{p, q}(M, g)`)**:
On EVERY Kähler manifold `(M, g)` (in particular `ℙ^N_ℂ(ℂ)` and every projective submanifold!),
the space of global harmonic `k`-forms decomposes as the internal direct sum of its `(p, k - p)`
harmonic bidegree subspaces! -/
theorem isInternal_harmonicBidegree {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    DirectSum.IsInternal (HarmonicBidegreeSubmodule g k) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro p
    rw [Submodule.disjoint_def]
    intro α hαp hαsup
    apply Subtype.ext
    have hfix : globalBidegreeProj n M k p.val α.val = α.val :=
      mem_bidegreeForms_iff_proj_eq.mp hαp
    have hkill : globalBidegreeProj n M k p.val α.val = 0 := by
      have hle : (⨆ (j : Fin (k + 1)) (_ : j ≠ p), HarmonicBidegreeSubmodule g k j) ≤
          LinearMap.ker ((globalBidegreeProj n M k p.val).comp (HarmonicDeRhamForms g k).subtype) :=
        by
          refine iSup₂_le fun j hjp ↦ ?_
          intro β hβ
          rw [LinearMap.mem_ker, LinearMap.comp_apply]
          change globalBidegreeProj n M k p.val β.val = 0
          have hβ' : β.val ∈ BidegreeForms n M k j.val := hβ
          rw [← mem_bidegreeForms_iff_proj_eq.mp hβ', globalBidegreeProj_comp]
          have hne : p.val ≠ j.val := fun h ↦ hjp (Fin.ext h.symm)
          simp [hne]
      exact hle hαsup
    exact hfix.symm.trans hkill
  · rw [eq_top_iff]
    intro α _
    let comp : Fin (k + 1) → HarmonicDeRhamForms g k := fun p ↦
      ⟨globalBidegreeProj n M k p.val α.val, globalBidegreeProj_mem_harmonicDeRham g α.prop⟩
    have hsum : ∑ p : Fin (k + 1), comp p = α := by
      apply Subtype.ext
      have hval : (∑ p : Fin (k + 1), comp p).val =
          ∑ p : Fin (k + 1), globalBidegreeProj n M k p.val α.val :=
        map_sum (HarmonicDeRhamForms g k).subtype comp Finset.univ
      rw [hval, Fin.sum_univ_eq_sum_range (fun p ↦ globalBidegreeProj n M k p α.val)]
      exact sum_globalBidegreeProj α.val
    rw [← hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.mem_iSup_of_mem p (show (comp p).val ∈ BidegreeForms n M k p.val from ⟨α.val, rfl⟩)

/-- **Complex Conjugation Preserves Harmonic Forms** (`conj(ℋ^k) ⊆ ℋ^k`)! -/
theorem conjForm_mem_harmonicDeRham {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicDeRhamForms g k) :
    conjForm n M k α ∈ HarmonicDeRhamForms g k := by
  have hconj_dstar : ∀ (m : ℕ) (γ : SmoothDifferentialForm n M (m + 1)),
      conjForm n M m (globalDStar g m γ) = globalDStar g m (conjForm n M (m + 1) γ) := by
    intro m γ
    by_cases hm : m + 1 ≤ 2 * n
    · dsimp only [globalDStar]
      simp only [hm, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_neg]
      rw [conjForm_castDeg, ← globalHodgeStar_conj, ← globalExtDeriv_conjForm,
        ← globalHodgeStar_conj]
    · simp [globalDStar, hm]
  rw [HarmonicDeRhamForms, LinearMap.mem_ker] at hα ⊢
  cases k with
  | zero =>
    dsimp only [globalLaplacianDeRham, LinearMap.comp_apply] at hα ⊢
    rw [globalExtDeriv_conjForm, ← hconj_dstar, hα, map_zero]
  | succ k =>
    dsimp only [globalLaplacianDeRham, LinearMap.add_apply, LinearMap.comp_apply] at hα ⊢
    rw [← hconj_dstar, globalExtDeriv_conjForm, globalExtDeriv_conjForm, ← hconj_dstar,
      ← map_add, hα, map_zero]

/-- **HARMONIC HODGE SYMMETRY (`conj(ℋ^{p, k - p}) ⊆ ℋ^{k - p, p}`)**:
complex conjugation maps harmonic `(p, q)`-forms bijectively onto harmonic `(q, p)`-forms! -/
theorem conjForm_mem_harmonicBidegree {n k p : ℕ} (hp : p ≤ k) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (g : KahlerManifoldMetric n M) {α : SmoothDifferentialForm n M k}
    (hα : α ∈ HarmonicBidegreeForms g k p) :
    conjForm n M k α ∈ HarmonicBidegreeForms g k (k - p) :=
  ⟨conjForm_mem_harmonicDeRham g hα.1, conjForm_mem_bidegreeForms hp hα.2⟩

/-- **All Kähler Powers `ω^m` (`m ≤ n`) Are Harmonic `(m, m)`-Forms (`ω^m ∈ ℋ^{m, m}(M, g)`)**
on EVERY compact Hausdorff Kähler manifold! -/
theorem harmonicBidegree_kahlerPower {n m : ℕ} (hm : m ≤ n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) :
    globalTwoFormPower g.kahlerForm m ∈ HarmonicBidegreeForms g (2 * m) m := by
  refine ⟨kahlerPower_harmonic hm g, ?_⟩
  induction m with
  | zero =>
    change globalTwoFormPower g.kahlerForm 0 ∈ BidegreeForms n M 0 0
    rw [mem_bidegreeForms_iff_z_smul le_rfl]
    intro e he w z v
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ m ih =>
    have hpow : globalTwoFormPower g.kahlerForm (m + 1) =
        SmoothDifferentialForm.castDeg (by omega : 2 * m + 2 = 2 * (m + 1))
          (globalWedge n M (2 * m) 2 (globalTwoFormPower g.kahlerForm m) g.kahlerForm) := rfl
    rw [hpow]
    have hω : g.kahlerForm ∈ BidegreeForms n M 2 1 :=
      mem_bidegreeForms_two_one_of_oneOne g.oneOne
    have hw := globalWedge_mem_bidegreeForms (by omega : m ≤ 2 * m) (by omega : 1 ≤ 2)
      (ih (Nat.le_of_succ_le hm)) hω
    exact castDeg_mem_bidegreeForms (by omega : 2 * m + 2 = 2 * (m + 1)) hw

/-- **Concrete Projective Corollary**: Every Fubini–Study power `ω_FS^m` (`m ≤ N`) on `ℙ^N_ℂ(ℂ)`
is a **harmonic `(m, m)`-form** (`ω_FS^m ∈ ℋ^{m, m}(ℙ^N_ℂ(ℂ))`)! -/
theorem harmonicBidegree_fubiniStudyPower {N m : ℕ} (hm : m ≤ N) :
    fubiniStudyPower.{u} N m ∈ HarmonicBidegreeForms (fubiniStudyKahlerMetric.{u} N) (2 * m) m :=
  harmonicBidegree_kahlerPower hm (fubiniStudyKahlerMetric.{u} N)

end HodgeConjecture.Cohomology
