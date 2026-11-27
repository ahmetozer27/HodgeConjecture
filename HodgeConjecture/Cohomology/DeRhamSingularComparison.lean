/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.KahlerIdentities
public import HodgeConjecture.Cohomology.SingularCupProduct
public import HodgeConjecture.Cohomology.ProjectiveHyperplaneClass
public import HodgeConjecture.Cycles.CycleClassMap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Sub-phase 3D-2: Smooth Singular Simplices, Manifold Simplicial Stokes' Theorem,
# & Canonical de Rham–Singular Comparison Span

This module implements **Sub-phase 3D-2** of the Zero-Interface-Trap Roadmap (Item 3 — Canonical
Hodge Decomposition), constructing the genuine integration-based comparison span
`H^k_{dR}(M, ℂ) → H^k_{sm}(M, ℂ) ← ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` with **zero `sorry`** and **zero
custom axioms**:

1. **Standard Euclidean `k`-Simplex & Compatibility with Mathlib's `StdSimplex`**:
   - Defines `stdEuclideanSimplex k`, `stdEuclideanSimplexInterior k`, proves compactness,
     measurability, and Lebesgue nullity of the boundary `Δ^k \ int(Δ^k)` (`k ≥ 1`).
   - Builds the canonical homeomorphism `simplexEmbedToStd k` / `stdToEuclideanSimplex k` with
     Mathlib's `StdSimplex ℝ (Fin (k + 1))`, affine simplicial maps `simplexAffineMap f`, and
     face embeddings `faceEmbed k i` with exact Jacobian formulas.
2. **Euclidean Simplicial Stokes' Theorem (`euclidean_simplex_stokes`)**:
   - Proves `∑ i, (-1)^i ∫_{Δ^k} (faceEmbed k i)^* η = ∫_{Δ^{k+1}} dη` for every `k : ℕ` and
     every `C^∞` `k`-form `η` defined on an open neighborhood of `Δ^{k+1}`, via Fubini
     (`MeasurableEquiv.piFinSuccAbove`), 1D FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`),
     measure-preserving unimodular affine reparametrizations `τ_r`, and an alternating-form
     expansion for the `0`-th face.
3. **Smooth Singular Simplicial Set `SmoothSingularSet n M`, `∫_σ ω`, & Global Manifold Stokes**:
   - Defines `IsSmoothSimplex`, the simplicial set `SmoothSingularSet n M : SSet.{u}`, canonical
     inclusion `smoothToContSSet`, holomorphic pushforward `smoothSingularSetMap`, chart-independent
     smooth pullback `pullbackAlongSmoothMap`, extension-independent `simplexIntegral`, and
     **Global Manifold Simplicial Stokes' Theorem (`simplexIntegral_extDeriv`)**.
4. **Smooth Singular Cohomology & Canonical de Rham–Singular Comparison Span**:
   - Constructs `SmoothSingularCohomology n M k`, `deRhamToSmoothSingular`,
     `singularToSmoothSingular`, and `harmonicToSmoothSingular` with holomorphic naturality.
5. **Concrete Geometric Verifications (`Spec ℂ ≅ ℙ⁰_ℂ` & `ℙ^N_ℂ(ℂ)`) and Bridges**:
   - Proves bijectivity at `Spec ℂ ≅ ℙ⁰_ℂ` and builds `specComplexDeRhamSingularTopBridge`.
   - Constructs an explicit smooth `ℙ¹` 2-cycle `σ₊ - σ₋` on `ℙ^N_ℂ(ℂ)` (`N ≥ 1`), proving
     non-vanishing of both `deRhamToSmoothSingular [ω_FS]` and
     `singularToSmoothSingular (1 ⊗ c₁(𝒪(1)))`.
   - Proves conjugation compatibility and builds the `HarmonicSingularComparisonIso` →
     `canonicalHodgePieceOfHarmonics` bridge (`DirectSum.IsInternal` + Hodge conjugation symmetry).
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff BigOperators Topology Matrix DirectSum Simplicial TensorProduct
open MeasureTheory Set HodgeConjecture.Cycles CategoryTheory Convexity Opposite

universe u

namespace HodgeConjecture.Cohomology

-- === BÖLÜM 1: Standart Öklid k-Simpleksi, Afin Simpleks Haritaları & StdSimplex Uyumu ===

/-- The standard Euclidean `k`-simplex
`Δ^k = { x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 }`. -/
def stdEuclideanSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  { x | (∀ j, 0 ≤ x j) ∧ ∑ j : Fin k, x j ≤ 1 }

/-- The open interior of the standard Euclidean `k`-simplex:
`int(Δ^k) = { x : Fin k → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1 }`. -/
def stdEuclideanSimplexInterior (k : ℕ) : Set (Fin k → ℝ) :=
  { x | (∀ j, 0 < x j) ∧ ∑ j : Fin k, x j < 1 }

lemma stdEuclideanSimplexInterior_subset (k : ℕ) :
    stdEuclideanSimplexInterior k ⊆ stdEuclideanSimplex k :=
  fun _ hx ↦ ⟨fun j ↦ le_of_lt (hx.1 j), le_of_lt hx.2⟩

lemma isClosed_stdEuclideanSimplex (k : ℕ) : IsClosed (stdEuclideanSimplex k) := by
  have hEq : stdEuclideanSimplex k =
      (⋂ j : Fin k, Set.ofPred (fun x : Fin k → ℝ ↦ (0 : ℝ) ≤ x j)) ∩
        Set.ofPred (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j ≤ 1) := by
    ext x
    simp [stdEuclideanSimplex, Set.mem_ofPred_eq]
  rw [hEq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  · exact isClosed_le (by fun_prop) continuous_const

lemma isCompact_stdEuclideanSimplex (k : ℕ) : IsCompact (stdEuclideanSimplex k) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ ↦ (1 : ℝ)))
    (isClosed_stdEuclideanSimplex k) ?_
  intro x hx
  refine ⟨fun j ↦ hx.1 j, fun j ↦ ?_⟩
  exact le_trans (Finset.single_le_sum (fun i _ ↦ hx.1 i) (Finset.mem_univ j)) hx.2

lemma measurableSet_stdEuclideanSimplex (k : ℕ) : MeasurableSet (stdEuclideanSimplex k) :=
  (isClosed_stdEuclideanSimplex k).measurableSet

lemma isOpen_stdEuclideanSimplexInterior (k : ℕ) : IsOpen (stdEuclideanSimplexInterior k) := by
  have hEq : stdEuclideanSimplexInterior k =
      (⋂ j : Fin k, Set.ofPred (fun x : Fin k → ℝ ↦ (0 : ℝ) < x j)) ∩
        Set.ofPred (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j < 1) := by
    ext x
    simp [stdEuclideanSimplexInterior, Set.mem_ofPred_eq]
  rw [hEq]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  · exact isOpen_lt (by fun_prop) continuous_const

/-- For every `k ≥ 1`, the boundary `Δ^k \ int(Δ^k)` is covered by `k + 1` affine hyperplanes,
hence has Lebesgue measure `0`! -/
theorem volume_stdEuclideanSimplex_diff_interior {k : ℕ} (hk : 1 ≤ k) :
    volume (stdEuclideanSimplex k \ stdEuclideanSimplexInterior k) = 0 := by
  let Hcoord : Fin k → Set (Fin k → ℝ) := fun j ↦ { x | x j = 0 }
  let Htop : Set (Fin k → ℝ) := { x | ∑ j : Fin k, x j = 1 }
  have hsub : stdEuclideanSimplex k \ stdEuclideanSimplexInterior k ⊆
      Htop ∪ ⋃ j : Fin k, Hcoord j := by
    intro x ⟨hx, hnot⟩
    by_cases hsum : ∑ j : Fin k, x j = 1
    · exact Or.inl hsum
    · right
      have hlt : ∑ j : Fin k, x j < 1 := lt_of_le_of_ne hx.2 hsum
      by_contra hall
      simp only [Set.mem_iUnion, Hcoord, Set.mem_ofPred_eq, not_exists] at hall
      exact hnot ⟨fun j ↦ lt_of_le_of_ne (hx.1 j) (Ne.symm (hall j)), hlt⟩
  have hHcoord : ∀ j : Fin k, volume (Hcoord j) = 0 := by
    intro j
    let S : Submodule ℝ (Fin k → ℝ) := LinearMap.ker (LinearMap.proj j)
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : Pi.single j (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
      have h0 : (Pi.single j (1 : ℝ) : Fin k → ℝ) j = 0 := hmem
      simp at h0
    have hEq : Hcoord j = (S : Set (Fin k → ℝ)) := by ext x; rfl
    rw [hEq]
    exact Measure.addHaar_submodule volume S hS_ne
  have hHtop : volume Htop = 0 := by
    let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ j : Fin k, x j
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
    let j₀ : Fin k := ⟨0, by omega⟩
    let p₀ : Fin k → ℝ := Pi.single j₀ (1 : ℝ)
    let A : AffineSubspace ℝ (Fin k → ℝ) := AffineSubspace.mk' p₀ (LinearMap.ker L)
    have hA_eq : Htop = (A : Set (Fin k → ℝ)) := by
      ext x
      simp only [Htop, A, Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, map_sub]
      have hp₀ : L p₀ = 1 := by
        change ∑ j : Fin k, (Pi.single j₀ (1 : ℝ) : Fin k → ℝ) j = 1
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      rw [hp₀, sub_eq_zero]
      rfl
    have hA_ne : A ≠ ⊤ := by
      intro htop
      have h0 : (0 : Fin k → ℝ) ∈ (A : Set (Fin k → ℝ)) := by rw [htop]; trivial
      rw [← hA_eq] at h0
      simp [Htop] at h0
    rw [hA_eq]
    exact Measure.addHaar_affineSubspace volume A hA_ne
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨hHtop, measure_iUnion_null hHcoord⟩

/-- Barycentric embedding `Fin k → ℝ → Fin (k + 1) → ℝ` sending `0 ↦ 1 - ∑ x` and `j.succ ↦ x j`. -/
def simplexEmbed (k : ℕ) (x : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ j : Fin k, x j) x

@[simp]
lemma simplexEmbed_zero (k : ℕ) (x : Fin k → ℝ) :
    simplexEmbed k x 0 = 1 - ∑ j : Fin k, x j :=
  rfl

@[simp]
lemma simplexEmbed_succ (k : ℕ) (x : Fin k → ℝ) (j : Fin k) :
    simplexEmbed k x j.succ = x j :=
  rfl

lemma sum_simplexEmbed (k : ℕ) (x : Fin k → ℝ) :
    ∑ r : Fin (k + 1), simplexEmbed k x r = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [simplexEmbed_zero, simplexEmbed_succ]
  ring

lemma simplexEmbed_nonneg {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ stdEuclideanSimplex k)
    (r : Fin (k + 1)) : 0 ≤ simplexEmbed k x r := by
  refine Fin.cases ?_ ?_ r
  · rw [simplexEmbed_zero]; linarith [hx.2]
  · intro j; rw [simplexEmbed_succ]; exact hx.1 j

/-- Canonical map `Δ^k → StdSimplex ℝ (Fin (k + 1))`. -/
def simplexEmbedToStd (k : ℕ) (x : stdEuclideanSimplex k) : StdSimplex ℝ (Fin (k + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (simplexEmbed k x.val)
  nonneg := fun r ↦ simplexEmbed_nonneg x.prop r
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact sum_simplexEmbed k x.val

@[simp]
lemma simplexEmbedToStd_weights (k : ℕ) (x : stdEuclideanSimplex k) (r : Fin (k + 1)) :
    (simplexEmbedToStd k x).weights r = simplexEmbed k x.val r :=
  rfl

/-- Canonical projection `StdSimplex ℝ (Fin (k + 1)) → (Fin k → ℝ)` dropping coordinate `0`. -/
def stdToEuclideanSimplex (k : ℕ) (t : StdSimplex ℝ (Fin (k + 1))) : Fin k → ℝ :=
  fun j ↦ t.weights j.succ

lemma stdToEuclideanSimplex_mem (k : ℕ) (t : StdSimplex ℝ (Fin (k + 1))) :
    stdToEuclideanSimplex k t ∈ stdEuclideanSimplex k := by
  refine ⟨fun j ↦ t.weights_nonneg j.succ, ?_⟩
  have htot : t.weights 0 + ∑ j : Fin k, t.weights j.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact t.total_of_fintype
  dsimp [stdToEuclideanSimplex]
  linarith [t.weights_nonneg (0 : Fin (k + 1))]

@[simp]
lemma stdToEuclideanSimplex_simplexEmbedToStd (k : ℕ) (x : stdEuclideanSimplex k) :
    stdToEuclideanSimplex k (simplexEmbedToStd k x) = x.val :=
  rfl

@[simp]
lemma simplexEmbedToStd_stdToEuclideanSimplex (k : ℕ) (t : StdSimplex ℝ (Fin (k + 1))) :
    simplexEmbedToStd k ⟨stdToEuclideanSimplex k t, stdToEuclideanSimplex_mem k t⟩ = t := by
  ext r
  rw [simplexEmbedToStd_weights]
  refine Fin.cases ?_ ?_ r
  · rw [simplexEmbed_zero]
    have htot : t.weights 0 + ∑ j : Fin k, t.weights j.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact t.total_of_fintype
    dsimp [stdToEuclideanSimplex]
    linarith
  · intro j
    rfl

lemma continuous_simplexEmbedToStd (k : ℕ) : Continuous (simplexEmbedToStd k) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous_iff]
  refine continuous_pi fun r ↦ ?_
  change Continuous (fun x : stdEuclideanSimplex k ↦ simplexEmbed k x.val r)
  refine Fin.cases ?_ ?_ r
  · change Continuous (fun x : stdEuclideanSimplex k ↦ 1 - ∑ j : Fin k, x.val j)
    fun_prop
  · intro j
    exact (continuous_apply j).comp continuous_subtypeVal

lemma continuous_stdToEuclideanSimplex (k : ℕ) : Continuous (stdToEuclideanSimplex k) :=
  continuous_pi fun j ↦ StdSimplex.continuous_weights_apply (R := ℝ) j.succ

/-- Affine simplicial map `ℝ^j → ℝ^k` induced by ANY morphism `f : ⦋j⦌ ⟶ ⦋k⦌` in
`SimplexCategory`. -/
def simplexAffineMap {j k : ℕ} (f : ⦋j⦌ ⟶ ⦋k⦌) (x : Fin j → ℝ) : Fin k → ℝ :=
  fun m ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (j + 1) ↦ f.toOrderHom r = m.succ),
    simplexEmbed j x r

lemma contDiff_simplexEmbed (k : ℕ) (r : Fin (k + 1)) :
    ContDiff ℝ ∞ (fun x : Fin k → ℝ ↦ simplexEmbed k x r) := by
  refine Fin.cases ?_ ?_ r
  · change ContDiff ℝ ∞ (fun x : Fin k → ℝ ↦ 1 - ∑ j : Fin k, x j)
    exact contDiff_const.sub (ContDiff.sum fun j _ ↦ contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j)
  · intro j
    exact contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j

theorem contDiff_simplexAffineMap {j k : ℕ} (f : ⦋j⦌ ⟶ ⦋k⦌) :
    ContDiff ℝ ∞ (simplexAffineMap f) := by
  rw [contDiff_pi]
  intro m
  exact ContDiff.sum fun r _ ↦ contDiff_simplexEmbed j r

/-- Exact barycentric fiber formula for `simplexAffineMap f` at EVERY coordinate `q : Fin (k + 1)`
(including `q = 0`)! -/
lemma simplexEmbed_simplexAffineMap_coord {j k : ℕ} (f : ⦋j⦌ ⟶ ⦋k⦌)
    (x : Fin j → ℝ) (q : Fin (k + 1)) :
    simplexEmbed k (simplexAffineMap f x) q =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (j + 1) ↦ f.toOrderHom r = q),
        simplexEmbed j x r := by
  refine Fin.cases ?_ ?_ q
  · rw [simplexEmbed_zero]
    have hpart :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (j + 1) ↦ f.toOrderHom r = 0),
            simplexEmbed j x r) +
        (∑ m : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin (j + 1) ↦ f.toOrderHom r = m.succ),
            simplexEmbed j x r) =
        ∑ r : Fin (j + 1), simplexEmbed j x r := by
      have hbi :
          ∑ q' : Fin (k + 1),
              ∑ r ∈ Finset.univ.filter (fun r : Fin (j + 1) ↦ f.toOrderHom r = q'),
                simplexEmbed j x r =
            ∑ r : Fin (j + 1), simplexEmbed j x r := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun r : Fin (j + 1) ↦ f.toOrderHom r) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      rw [← hbi, Fin.sum_univ_succ]
    rw [sum_simplexEmbed] at hpart
    dsimp [simplexAffineMap]
    linarith
  · intro m
    rfl

theorem simplexAffineMap_mapsTo {j k : ℕ} (f : ⦋j⦌ ⟶ ⦋k⦌) :
    Set.MapsTo (simplexAffineMap f) (stdEuclideanSimplex j) (stdEuclideanSimplex k) := by
  intro x hx
  refine ⟨fun m ↦ Finset.sum_nonneg fun r _ ↦ simplexEmbed_nonneg hx r, ?_⟩
  have h0 : 0 ≤ simplexEmbed k (simplexAffineMap f x) 0 := by
    rw [simplexEmbed_simplexAffineMap_coord]
    exact Finset.sum_nonneg fun r _ ↦ simplexEmbed_nonneg hx r
  rw [simplexEmbed_zero] at h0
  linarith

/-- **Exact Compatibility with Mathlib's `StdSimplex.map`**:
on `stdEuclideanSimplex j`, `simplexAffineMap f` matches `StdSimplex.map f.toOrderHom`! -/
theorem simplexEmbed_simplexAffineMap {j k : ℕ} (f : ⦋j⦌ ⟶ ⦋k⦌)
    (x : Fin j → ℝ) (hx : x ∈ stdEuclideanSimplex j) :
    simplexEmbedToStd k ⟨simplexAffineMap f x, simplexAffineMap_mapsTo f hx⟩ =
      StdSimplex.map f.toOrderHom (simplexEmbedToStd j ⟨x, hx⟩) := by
  ext q
  rw [simplexEmbedToStd_weights, simplexEmbed_simplexAffineMap_coord, StdSimplex.weights_map,
    Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun r : Fin (j + 1) ↦ f.toOrderHom r = q) Finset.univ)]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfq : f.toOrderHom r = q := (Finset.mem_filter.mp hr).2
    rw [hfq, Finsupp.single_eq_same]
    rfl
  · intro r _ hnot
    have hne : f.toOrderHom r ≠ q := by simpa using hnot
    exact Finsupp.single_eq_of_ne' hne

/-- The `i`-th face embedding `faceEmbed k i : ℝ^k → ℝ^{k+1}` (`simplexAffineMap (δ i)`). -/
def faceEmbed (k : ℕ) (i : Fin (k + 2)) : (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
  simplexAffineMap (SimplexCategory.δ i)

lemma contDiff_faceEmbed (k : ℕ) (i : Fin (k + 2)) :
    ContDiff ℝ ∞ (faceEmbed k i) :=
  contDiff_simplexAffineMap (SimplexCategory.δ i)

lemma faceEmbed_mapsTo (k : ℕ) (i : Fin (k + 2)) :
    Set.MapsTo (faceEmbed k i) (stdEuclideanSimplex k) (stdEuclideanSimplex (k + 1)) :=
  simplexAffineMap_mapsTo (SimplexCategory.δ i)

/-- Explicit formula for the `0`-th face embedding: `faceEmbed k 0 x = simplexEmbed k x`. -/
theorem faceEmbed_zero (k : ℕ) (x : Fin k → ℝ) :
    faceEmbed k 0 x = simplexEmbed k x := by
  funext m
  dsimp [faceEmbed, simplexAffineMap]
  rw [Finset.sum_eq_single m]
  · intro r hr hne
    exfalso
    have hmem : (0 : Fin (k + 2)).succAbove r = m.succ := (Finset.mem_filter.mp hr).2
    have hsucc : r.succ = m.succ := by simpa using hmem
    exact hne (Fin.succ_injective _ hsucc)
  · intro hnot
    exfalso
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
    change (0 : Fin (k + 2)).succAbove m = m.succ
    exact congrFun Fin.succAbove_zero m

/-- Explicit formula for the `(m + 1)`-st face embedding:
`faceEmbed k m.succ x = Fin.insertNth m 0 x`. -/
theorem faceEmbed_succ (k : ℕ) (m : Fin (k + 1)) (x : Fin k → ℝ) :
    faceEmbed k m.succ x = Fin.insertNth (α := fun _ ↦ ℝ) m (0 : ℝ) x := by
  funext q
  dsimp [faceEmbed, simplexAffineMap]
  refine Fin.succAboveCases m ?_ ?_ q
  · rw [Fin.insertNth_apply_same]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hmem : m.succ.succAbove r = m.succ := (Finset.mem_filter.mp hr).2
    exact (Fin.succAbove_ne m.succ r hmem).elim
  · intro j
    rw [Fin.insertNth_apply_succAbove]
    rw [Finset.sum_eq_single j.succ]
    · rfl
    · intro r hr hne
      exfalso
      have hmem : m.succ.succAbove r = (m.succAbove j).succ := (Finset.mem_filter.mp hr).2
      have hmem' : m.succ.succAbove r = m.succ.succAbove j.succ := by
        rw [Fin.succ_succAbove_succ]
        exact hmem
      exact hne (Fin.succAbove_right_injective hmem')
    · intro hnot
      exfalso
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j.succ, ?_⟩
      change m.succ.succAbove j.succ = (m.succAbove j).succ
      exact Fin.succ_succAbove_succ m j

/-- Linear part of `faceEmbed k 0`. -/
private def faceEmbedZeroCLM (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Fin.cons (-∑ j : Fin k, v j) v
      map_add' := fun u v ↦ by
        funext r
        refine Fin.cases ?_ (fun j ↦ rfl) r
        simp [Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        funext r
        refine Fin.cases ?_ (fun j ↦ rfl) r
        simp [Finset.mul_sum] }

/-- Exact Jacobian of `faceEmbed k 0`: `D(faceEmbed k 0)(e_j) = e_{j+1} - e_0`. -/
theorem fderiv_faceEmbed_zero (k : ℕ) (x : Fin k → ℝ) (j : Fin k) :
    fderiv ℝ (faceEmbed k 0) x (Pi.single j (1 : ℝ)) =
      Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (k + 1)) (1 : ℝ) := by
  have hEq : faceEmbed k 0 = fun y ↦ Fin.cons (1 : ℝ) (0 : Fin k → ℝ) + faceEmbedZeroCLM k y := by
    funext y r
    rw [faceEmbed_zero]
    refine Fin.cases ?_ (fun i ↦ by simp [faceEmbedZeroCLM]) r
    simp [faceEmbedZeroCLM, sub_eq_add_neg]
  have hhas : HasFDerivAt (faceEmbed k 0) (faceEmbedZeroCLM k) x := by
    rw [hEq]
    simpa using (hasFDerivAt_const (Fin.cons (1 : ℝ) (0 : Fin k → ℝ)) x).add
      (faceEmbedZeroCLM k).hasFDerivAt
  rw [hhas.fderiv]
  funext r
  refine Fin.cases ?_ ?_ r
  · simp [faceEmbedZeroCLM]
  · intro i
    simp only [faceEmbedZeroCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Fin.cons_succ, Pi.sub_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.succ ≠ j.succ := fun hs ↦ h (Fin.succ_injective _ hs)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

/-- Linear map `Fin.insertNth m 0` as a continuous linear map. -/
private def faceEmbedSuccCLM (k : ℕ) (m : Fin (k + 1)) : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Fin.insertNth (α := fun _ ↦ ℝ) m (0 : ℝ) v
      map_add' := fun u v ↦ by
        funext r
        refine Fin.succAboveCases m (by simp) (fun i ↦ by simp) r
      map_smul' := fun c v ↦ by
        funext r
        refine Fin.succAboveCases m (by simp) (fun i ↦ by simp) r }

/-- Exact Jacobian of `faceEmbed k m.succ`: `D(faceEmbed k m.succ)(e_j) = e_{m.succAbove j}`. -/
theorem fderiv_faceEmbed_succ (k : ℕ) (m : Fin (k + 1)) (x : Fin k → ℝ) (j : Fin k) :
    fderiv ℝ (faceEmbed k m.succ) x (Pi.single j (1 : ℝ)) =
      Pi.single (m.succAbove j) (1 : ℝ) := by
  have hEq : faceEmbed k m.succ = faceEmbedSuccCLM k m := by
    funext y
    exact faceEmbed_succ k m y
  have hhas : HasFDerivAt (faceEmbed k m.succ) (faceEmbedSuccCLM k m) x := by
    rw [hEq]
    exact (faceEmbedSuccCLM k m).hasFDerivAt
  rw [hhas.fderiv]
  funext r
  refine Fin.succAboveCases m ?_ ?_ r
  · simp [faceEmbedSuccCLM]
  · intro i
    simp only [faceEmbedSuccCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Fin.insertNth_apply_succAbove]
    by_cases h : i = j
    · subst h; simp
    · have hne : m.succAbove i ≠ m.succAbove j :=
        fun hs ↦ h (Fin.succAbove_right_injective hs)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

-- === BÖLÜM 2: Öklid Simpleks Stokes Teoremi (euclidean_simplex_stokes) ===

/-- Integration of a `k`-form on the standard Euclidean `k`-simplex `Δ^k`. -/
def euclideanSimplexIntegral (k : ℕ)
    (α : (Fin k → ℝ) → ((Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℂ)) : ℂ :=
  match k with
  | 0 => α 0 Fin.elim0
  | m + 1 => ∫ x in stdEuclideanSimplex (m + 1), α x (fun j ↦ Pi.single j (1 : ℝ))

/-- Algebraic alternating-form identity for the `0`-th face Jacobian:
`α(e_1 - e_0, …, e_{m+1} - e_0) = ∑ r : Fin (m + 2), (-1)^r • α(e_{r.succAbove 0}, …)`. -/
private lemma alt_faceZero_basis {m : ℕ}
    (α : (Fin (m + 2) → ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℂ) :
    α (fun j : Fin (m + 1) ↦ Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (m + 2)) (1 : ℝ)) =
      ∑ r : Fin (m + 2),
        ((-1 : ℂ) ^ r.val) * α (fun j : Fin (m + 1) ↦ Pi.single (r.succAbove j) (1 : ℝ)) := by
  let g : Fin (m + 1) → Bool → (Fin (m + 2) → ℝ) := fun j b ↦
    if b then -Pi.single (0 : Fin (m + 2)) (1 : ℝ) else Pi.single j.succ (1 : ℝ)
  have hsum_arg :
      (fun j : Fin (m + 1) ↦ Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (m + 2)) (1 : ℝ)) =
        fun j ↦ ∑ b : Bool, g j b := by
    funext j
    simp [g, sub_eq_add_neg, add_comm]
  rw [hsum_arg]
  change α.toAlternatingMap.toMultilinearMap (fun j ↦ ∑ b ∈ (Finset.univ : Finset Bool), g j b) = _
  rw [MultilinearMap.map_sum_finset]
  let pick : Fin (m + 2) → (Fin (m + 1) → Bool) := fun r ↦
    Fin.cases (fun _ ↦ false) (fun a j ↦ decide (j = a)) r
  have hpick_inj : Function.Injective pick := by
    intro r₁ r₂ h
    rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨a₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨a₂, rfl⟩
    · rfl
    · exfalso
      have ha := congrFun h a₂
      simp [pick] at ha
    · exfalso
      have ha := congrFun h a₁
      simp [pick] at ha
    · congr 1
      simpa [pick] using congrFun h a₁
  have hzero_outside : ∀ t : Fin (m + 1) → Bool,
      t ∉ Finset.univ.image pick → α (fun j ↦ g j (t j)) = 0 := by
    intro t ht
    by_cases hex : ∃ a : Fin (m + 1), t a = true
    · obtain ⟨a, ha⟩ := hex
      have hex2 : ∃ b : Fin (m + 1), b ≠ a ∧ t b = true := by
        by_contra hall
        push Not at hall
        apply ht
        refine Finset.mem_image.mpr ⟨a.succ, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = a
        · subst hj; simp [pick, ha]
        · have hf : t j = false := Bool.eq_false_iff.mpr (hall j hj)
          simp [pick, hj, hf]
      obtain ⟨b, hba, hb⟩ := hex2
      exact α.map_eq_zero_of_eq (fun j ↦ g j (t j)) (i := b) (j := a)
        (by simp [g, ha, hb]) hba
    · exfalso
      push Not at hex
      apply ht
      refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      funext j
      simp [pick, Bool.eq_false_iff.mpr (hex j)]
  have hfilt :
      ∑ t : Fin (m + 1) → Bool, α (fun j ↦ g j (t j)) =
        ∑ t ∈ Finset.univ.image pick, α (fun j ↦ g j (t j)) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ hzero_outside t hnot
  change ∑ t : Fin (m + 1) → Bool, α (fun j ↦ g j (t j)) = _
  rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hpick_inj h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Fin.cases ?_ ?_ r
  · simp [pick, g]
  · intro a
    have hupd : (fun j : Fin (m + 1) ↦ g j (pick a.succ j)) =
        Function.update (fun j : Fin (m + 1) ↦ Pi.single j.succ (1 : ℝ)) a
          ((-1 : ℝ) • Pi.single (0 : Fin (m + 2)) (1 : ℝ)) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [pick, g]
      · simp [pick, g, hj]
    rw [hupd, α.map_update_smul]
    let u : (s : ℕ) → (hs : s ≤ a.val) → Fin (m + 1) → (Fin (m + 2) → ℝ) :=
      fun s _ j ↦
        if j.val = s then Pi.single (0 : Fin (m + 2)) (1 : ℝ)
        else if j.val < s then Pi.single j.succ (1 : ℝ)
        else if j.val ≤ a.val then Pi.single j.castSucc (1 : ℝ)
        else Pi.single j.succ (1 : ℝ)
    have hbubble : ∀ (s : ℕ) (hs : s ≤ a.val),
        α (u s hs) = ((-1 : ℂ) ^ s) * α (u 0 (Nat.zero_le a.val)) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        let i₁ : Fin (m + 1) := ⟨s, by omega⟩
        let i₂ : Fin (m + 1) := ⟨s + 1, by omega⟩
        have hne : i₁ ≠ i₂ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
        have hswap : u (s + 1) hs = u s (Nat.le_of_succ_le hs) ∘ Equiv.swap i₁ i₂ := by
          funext j
          change u (s + 1) hs j = u s (Nat.le_of_succ_le hs) (Equiv.swap i₁ i₂ j)
          by_cases h1 : j = i₁
          · subst h1
            rw [Equiv.swap_apply_left]
            dsimp [u, i₁, i₂]
            have hlt : s < s + 1 := Nat.lt_succ_self s
            have hne1 : s ≠ s + 1 := Nat.ne_of_lt hlt
            have hne2 : s + 1 ≠ s := hne1.symm
            have hnotlt : ¬ (s + 1 < s) := by omega
            simp only [hne1, hlt, hne2, hnotlt, hs, ↓reduceIte]
          · by_cases h2 : j = i₂
            · subst h2
              rw [Equiv.swap_apply_right]
              dsimp [u, i₁, i₂]
              simp
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              have hv1 : j.val ≠ s := fun h ↦ h1 (Fin.ext h)
              have hv2 : j.val ≠ s + 1 := fun h ↦ h2 (Fin.ext h)
              have hlt_iff : j.val < s + 1 ↔ j.val < s := by omega
              dsimp [u]
              simp only [hv1, hv2, hlt_iff, ↓reduceIte]
        have hms : α (u s (Nat.le_of_succ_le hs) ∘ Equiv.swap i₁ i₂) =
            -α (u s (Nat.le_of_succ_le hs)) :=
          α.toAlternatingMap.map_swap (u s (Nat.le_of_succ_le hs)) hne
        rw [hswap, hms, ih (Nat.le_of_succ_le hs), pow_succ]
        ring
    have hu_a : Function.update (fun j : Fin (m + 1) ↦ Pi.single j.succ (1 : ℝ)) a
        (Pi.single (0 : Fin (m + 2)) (1 : ℝ)) = u a.val le_rfl := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [u]
      · have hne : j.val ≠ a.val := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < a.val
        · simp [u, hj, hne, hlt]
        · have hnotle : ¬ (j ≤ a) := fun h ↦ hlt (lt_of_le_of_ne h hne)
          simp [u, hj, hne, hlt, hnotle]
    have hu_0 : u 0 (Nat.zero_le a.val) =
        fun j : Fin (m + 1) ↦ Pi.single (a.succ.succAbove j) (1 : ℝ) := by
      funext j
      dsimp [u]
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        simp [Fin.succAbove]
      · simp only [hj0, ↓reduceIte]
        by_cases hle : j.val ≤ a.val
        · simp only [hle, ↓reduceIte]
          have hlt : j.castSucc < a.succ := by
            change j.val < a.val + 1; omega
          rw [Fin.succAbove_of_castSucc_lt a.succ j hlt]
        · simp only [hle, ↓reduceIte]
          have hge : a.succ ≤ j.castSucc := by
            change a.val + 1 ≤ j.val; omega
          rw [Fin.succAbove_of_le_castSucc a.succ j hge]
    rw [hu_a, hbubble a.val le_rfl, hu_0]
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Fin.val_succ, pow_succ]
    ring

/-- Unimodular affine bijection `τ_r : ℝ^{m+1} → ℝ^{m+1}` reparametrizing the slanted face
`Fin.insertNth r (1 - ∑ x) x` to `faceEmbed (m + 1) 0 (τ_r x)`. -/
private def simplexSlantEquivFun {m : ℕ} (r : Fin (m + 2)) (x : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  fun j ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x j.succ

/-- Inverse unimodular affine bijection `σ_r : ℝ^{m+1} → ℝ^{m+1}`. -/
private def simplexSlantInvFun {m : ℕ} (r : Fin (m + 2)) (u : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  fun j ↦ simplexEmbed (m + 1) u (r.succAbove j)

private lemma faceEmbed_zero_simplexSlantEquivFun {m : ℕ} (r : Fin (m + 2))
    (x : Fin (m + 1) → ℝ) :
    faceEmbed (m + 1) 0 (simplexSlantEquivFun r x) =
      Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x := by
  rw [faceEmbed_zero]
  funext q
  refine Fin.cases ?_ (fun j ↦ rfl) q
  rw [simplexEmbed_zero]
  have hsum :
      Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x 0 +
        ∑ j : Fin (m + 1), simplexSlantEquivFun r x j = 1 := by
    have h1 := Fin.sum_univ_succ
      (f := Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x)
    have h2 := Fin.sum_univ_succAbove
      (f := Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x) r
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h2
    dsimp [simplexSlantEquivFun]
    linarith
  linarith

private lemma simplexSlantInv_comp_equiv {m : ℕ} (r : Fin (m + 2)) (x : Fin (m + 1) → ℝ) :
    simplexSlantInvFun r (simplexSlantEquivFun r x) = x := by
  funext j
  dsimp [simplexSlantInvFun]
  rw [← faceEmbed_zero, faceEmbed_zero_simplexSlantEquivFun, Fin.insertNth_apply_succAbove]

private lemma simplexSlantEquiv_comp_inv {m : ℕ} (r : Fin (m + 2)) (u : Fin (m + 1) → ℝ) :
    simplexSlantEquivFun r (simplexSlantInvFun r u) = u := by
  have hsum : 1 - ∑ i : Fin (m + 1), simplexSlantInvFun r u i = simplexEmbed (m + 1) u r := by
    have h1 := Fin.sum_univ_succAbove (f := simplexEmbed (m + 1) u) r
    rw [sum_simplexEmbed] at h1
    dsimp [simplexSlantInvFun]
    linarith
  have hins :
      Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), simplexSlantInvFun r u i)
          (simplexSlantInvFun r u) = simplexEmbed (m + 1) u := by
    funext q
    refine Fin.succAboveCases r ?_ ?_ q
    · rw [Fin.insertNth_apply_same, hsum]
    · intro j; rw [Fin.insertNth_apply_succAbove]; rfl
  funext j
  dsimp [simplexSlantEquivFun]
  rw [hins]
  rfl

private lemma simplexSlantEquiv_preimage {m : ℕ} (r : Fin (m + 2)) :
    simplexSlantEquivFun r ⁻¹' stdEuclideanSimplex (m + 1) = stdEuclideanSimplex (m + 1) := by
  ext x
  simp only [Set.mem_preimage]
  constructor
  · intro hτ
    have hy : ∀ q : Fin (m + 2),
        0 ≤ Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x q := by
      intro q
      rw [← faceEmbed_zero_simplexSlantEquivFun r x, faceEmbed_zero]
      exact simplexEmbed_nonneg hτ q
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h := hy (r.succAbove j)
      rwa [Fin.insertNth_apply_succAbove] at h
    · have h := hy r
      rw [Fin.insertNth_apply_same] at h
      linarith
  · intro hx
    have hy : ∀ q : Fin (m + 2),
        0 ≤ Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x q := by
      intro q
      refine Fin.succAboveCases r ?_ ?_ q
      · rw [Fin.insertNth_apply_same]; linarith [hx.2]
      · intro j; rw [Fin.insertNth_apply_succAbove]; exact hx.1 j
    refine ⟨fun j ↦ hy j.succ, ?_⟩
    have h0 : 0 ≤ faceEmbed (m + 1) 0 (simplexSlantEquivFun r x) 0 := by
      rw [faceEmbed_zero_simplexSlantEquivFun]
      exact hy 0
    rw [faceEmbed_zero, simplexEmbed_zero] at h0
    linarith

/-- The unimodular affine bijection `τ_r` preserves Lebesgue measure on `Fin (m + 1) → ℝ`! -/
private lemma measurePreserving_simplexSlantEquiv {m : ℕ} (r : Fin (m + 2)) :
    MeasurePreserving (simplexSlantEquivFun r) volume volume := by
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x j ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), x i) x j.succ
      map_add' := fun x y ↦ by
        funext j
        change Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), (x + y) i) (x + y) j.succ =
          Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), x i) x j.succ +
            Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), y i) y j.succ
        generalize j.succ = q
        refine Fin.succAboveCases r ?_ ?_ q
        · simp [Finset.sum_add_distrib]; ring
        · intro k; simp
      map_smul' := fun c x ↦ by
        funext j
        change Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), (c • x) i) (c • x) j.succ =
          c * Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ i : Fin (m + 1), x i) x j.succ
        generalize j.succ = q
        refine Fin.succAboveCases r ?_ ?_ q
        · simp [Finset.mul_sum]
        · intro k; simp }
  let L' : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun u j ↦ Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), u i) u (r.succAbove j)
      map_add' := fun u v ↦ by
        funext j
        change Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), (u + v) i) (u + v) (r.succAbove j) =
          Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), u i) u (r.succAbove j) +
            Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), v i) v (r.succAbove j)
        generalize r.succAbove j = q
        refine Fin.cases ?_ (fun k ↦ by simp) q
        simp [Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        funext j
        change Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), (c • u) i) (c • u) (r.succAbove j) =
          c * Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), u i) u (r.succAbove j)
        generalize r.succAbove j = q
        refine Fin.cases ?_ (fun k ↦ by simp) q
        simp [Finset.mul_sum] }
  let c₀ : Fin (m + 1) → ℝ := simplexSlantEquivFun r 0
  have haff : simplexSlantEquivFun r = fun x ↦ c₀ + L x := by
    funext x j
    dsimp [c₀, simplexSlantEquivFun, L]
    refine Fin.succAboveCases r ?_ ?_ j.succ
    · simp [sub_eq_add_neg]
    · intro k; simp
  have hL_comp_L' : L.comp L' = LinearMap.id := by
    apply LinearMap.ext
    intro u
    funext j
    have h0 : simplexSlantEquivFun r (simplexSlantInvFun r u) = u := simplexSlantEquiv_comp_inv r u
    have h1 : simplexSlantEquivFun r (simplexSlantInvFun r 0) = 0 := simplexSlantEquiv_comp_inv r 0
    have hinv_aff : simplexSlantInvFun r u = simplexSlantInvFun r 0 + L' u := by
      funext i
      dsimp [simplexSlantInvFun, L', simplexEmbed]
      refine Fin.cases ?_ (fun k ↦ by simp) (r.succAbove i)
      simp [sub_eq_add_neg]
    have h0j := congrFun h0 j
    have h1j := congrFun h1 j
    rw [haff, hinv_aff] at h0j
    rw [haff] at h1j
    dsimp only at h0j h1j
    rw [map_add] at h0j
    simp only [Pi.add_apply, Pi.zero_apply] at h0j h1j
    change L (L' u) j = u j
    linarith
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun j i ↦ Fin.insertNth (α := fun _ ↦ ℤ) r (-1 : ℤ) (Pi.single i (1 : ℤ)) j.succ
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun j i ↦ Fin.cons (α := fun _ ↦ ℤ) (-1 : ℤ) (Pi.single i (1 : ℤ)) (r.succAbove j)
  have hA_eq : LinearMap.toMatrix' L = A.map (Int.cast : ℤ → ℝ) := by
    ext j i
    rw [LinearMap.toMatrix'_apply, Matrix.map_apply]
    change Fin.insertNth (α := fun _ ↦ ℝ) r (-∑ k : Fin (m + 1), (Pi.single i (1 : ℝ)) k)
        (Pi.single i (1 : ℝ)) j.succ =
      ((Fin.insertNth (α := fun _ ↦ ℤ) r (-1 : ℤ) (Pi.single i (1 : ℤ)) j.succ : ℤ) : ℝ)
    have hsum1 : ∑ k : Fin (m + 1), (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) k = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [hsum1]
    refine Fin.succAboveCases r ?_ ?_ j.succ
    · simp
    · intro k
      simp only [Fin.insertNth_apply_succAbove]
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
  have hB_eq : LinearMap.toMatrix' L' = B.map (Int.cast : ℤ → ℝ) := by
    ext j i
    rw [LinearMap.toMatrix'_apply, Matrix.map_apply]
    change Fin.cons (α := fun _ ↦ ℝ) (-∑ k : Fin (m + 1), (Pi.single i (1 : ℝ)) k)
        (Pi.single i (1 : ℝ)) (r.succAbove j) =
      ((Fin.cons (α := fun _ ↦ ℤ) (-1 : ℤ) (Pi.single i (1 : ℤ)) (r.succAbove j) : ℤ) : ℝ)
    have hsum1 : ∑ k : Fin (m + 1), (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) k = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [hsum1]
    refine Fin.cases ?_ ?_ (r.succAbove j)
    · simp
    · intro k
      simp only [Fin.cons_succ]
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
  have hAB_R : (A * B).map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).map
      (Int.cast : ℤ → ℝ) := by
    have hmul : (A * B).map (Int.cast : ℤ → ℝ) =
        A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmul, ← hA_eq, ← hB_eq, ← LinearMap.toMatrix'_comp, hL_comp_L', LinearMap.toMatrix'_id]
    ext j i
    by_cases h : j = i <;> simp [Matrix.one_apply, h]
  have hAB : A * B = 1 := by
    ext j i
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hAB_R j) i)
  have hdet_mul : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdetA_abs : |(A.det : ℝ)| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1]
    · simp [h1]
  have hdetL : |LinearMap.det L| = 1 := by
    rw [← LinearMap.det_toMatrix', hA_eq]
    have hd : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [hd]
    exact hdetA_abs
  have hdetL_ne : LinearMap.det L ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdetL; exact zero_ne_one hdetL
  have hmp_L : MeasurePreserving L volume volume := by
    refine ⟨L.toContinuousLinearMap.continuous.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdetL_ne, abs_inv, hdetL, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hmp_add : MeasurePreserving (fun u : Fin (m + 1) → ℝ ↦ c₀ + u) volume volume :=
    MeasureTheory.measurePreserving_add_left volume c₀
  rw [haff]
  exact hmp_add.comp hmp_L

/-- **EUCLIDEAN SIMPLICIAL STOKES' THEOREM (`euclidean_simplex_stokes`)**:
For EVERY `k : ℕ`, EVERY open `U ⊇ stdEuclideanSimplex (k + 1)`, and EVERY `C^∞` `k`-form
`η` on `U`:
`∑ i : Fin (k + 2), (-1)^i * ∫_{Δ^k} (faceEmbed k i)^* η = ∫_{Δ^{k+1}} dη`! -/
theorem euclidean_simplex_stokes {k : ℕ}
    {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U) (hsub : stdEuclideanSimplex (k + 1) ⊆ U)
    {η : (Fin (k + 1) → ℝ) → ((Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℂ)}
    (hη : ContDiffOn ℝ ∞ η U) :
    ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
        euclideanSimplexIntegral k
          (fun x ↦ (η (faceEmbed k i x)).compContinuousLinearMap (fderiv ℝ (faceEmbed k i) x)) =
      euclideanSimplexIntegral (k + 1) (extDeriv η) := by
  cases k with
  | zero =>
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
    dsimp only [euclideanSimplexIntegral, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hf0 : faceEmbed 0 0 0 = fun _ : Fin 1 ↦ (1 : ℝ) := by
      rw [faceEmbed_zero]; funext i; fin_cases i; simp
    have hf1 : faceEmbed 0 1 0 = fun _ : Fin 1 ↦ (0 : ℝ) := by
      have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [h1, faceEmbed_succ]; funext i; fin_cases i; simp
    have hcomp0 : (fderiv ℝ (faceEmbed 0 0) 0 ∘ Fin.elim0) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hcomp1 : (fderiv ℝ (faceEmbed 0 1) 0 ∘ Fin.elim0) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [hcomp0, hcomp1, hf0, hf1, ← sub_eq_add_neg]
    let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hmp1 : MeasurePreserving e1 volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : e1 ⁻¹' stdEuclideanSimplex 1 = Set.Icc (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, stdEuclideanSimplex, Set.mem_ofPred_eq, Set.mem_Icc, e1,
        MeasurableEquiv.funUnique]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨h0 0, by simpa using h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨fun i ↦ by fin_cases i; exact h0, by simpa using h1⟩
    rw [← hmp1.setIntegral_preimage_emb e1.measurableEmbedding, hpre,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℂ := fun t ↦ η (fun _ : Fin 1 ↦ t) Fin.elim0
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (extDeriv η (e1 t) (fun j : Fin 1 ↦ Pi.single j (1 : ℝ))) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht_mem : e1 t ∈ stdEuclideanSimplex 1 := by
        rw [← hpre] at ht; exact ht
      have hη_at : DifferentiableAt ℝ η (e1 t) :=
        (hη.contDiffAt (hU.mem_nhds (hsub ht_mem))).differentiableAt (by simp)
      rw [extDeriv_apply hη_at, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]
      have hrem :
          Fin.removeNth (α := fun _ ↦ Fin 1 → ℝ) (0 : Fin 1)
              (fun j : Fin 1 ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) j (1 : ℝ)) =
            (Fin.elim0 : Fin 0 → Fin 1 → ℝ) :=
        Subsingleton.elim _ _
      rw [hrem]
      let line : ℝ →L[ℝ] (Fin 1 → ℝ) :=
        ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
      have h1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ η y Fin.elim0)
          (fderiv ℝ (fun y : Fin 1 → ℝ ↦ η y Fin.elim0) (e1 t)) (e1 t) :=
        ((ContinuousAlternatingMap.apply ℝ (Fin 1 → ℝ) ℂ Fin.elim0).differentiableAt.comp
          (e1 t) hη_at).hasFDerivAt
      have hcomp : HasDerivAt (fun s : ℝ ↦ η (line s) Fin.elim0)
          ((fderiv ℝ (fun y : Fin 1 → ℝ ↦ η y Fin.elim0) (e1 t)) (line (1 : ℝ))) t :=
        (h1.comp t line.hasFDerivAt).hasDerivAt
      have hline1 : line (1 : ℝ) = Pi.single (0 : Fin 1) (1 : ℝ) := by
        funext i; fin_cases i; simp [line]
      rw [hline1] at hcomp
      exact hcomp
    have hint : IntervalIntegrable
        (fun t ↦ extDeriv η (e1 t) (fun j : Fin 1 ↦ Pi.single j (1 : ℝ))) volume 0 1 := by
      have hcd_ext : ContDiffOn ℝ ∞ (extDeriv η) U := by
        have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ η U) U :=
          hη.fderivWithin hU.uniqueDiffOn (by simp)
        refine ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin 1 → ℝ)
          ℂ).contDiff.comp_contDiffOn hfw).congr fun x hx ↦ ?_
        change extDeriv η x = ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ η U x)
        rw [extDeriv, fderivWithin_of_isOpen hU hx]
      have hcont_on : ContinuousOn
          (fun t ↦ extDeriv η (e1 t) (fun j : Fin 1 ↦ Pi.single j (1 : ℝ))) (Set.Icc 0 1) := by
        have hc1 : ContinuousOn (fun y ↦ extDeriv η y (fun j : Fin 1 ↦ Pi.single j (1 : ℝ))) U :=
          ((ContinuousAlternatingMap.apply ℝ (Fin 1 → ℝ) ℂ
            (fun j : Fin 1 ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn hcd_ext).continuousOn
        have hc_e1 : Continuous e1 := continuous_pi fun _ ↦ continuous_id
        exact hc1.comp hc_e1.continuousOn fun t ht ↦ hsub (by rwa [← hpre] at ht)
      exact hcont_on.intervalIntegrable_of_Icc zero_le_one
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint).symm
  | succ m =>
    let f : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℂ := fun r y ↦
      η y (fun j : Fin (m + 1) ↦ Pi.single (r.succAbove j) (1 : ℝ))
    let df : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℂ := fun r y ↦
      fderiv ℝ (f r) y (Pi.single r (1 : ℝ))
    have hf_cd : ∀ r : Fin (m + 2), ContDiffOn ℝ ∞ (f r) U := fun r ↦
      (ContinuousAlternatingMap.apply ℝ (Fin (m + 2) → ℝ) ℂ
        (fun j : Fin (m + 1) ↦ Pi.single (r.succAbove j) (1 : ℝ))).contDiff.comp_contDiffOn hη
    have hdf_cd : ∀ r : Fin (m + 2), ContDiffOn ℝ ∞ (df r) U := fun r ↦ by
      have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ (f r) U) U :=
        (hf_cd r).fderivWithin hU.uniqueDiffOn (by simp)
      refine ((ContinuousLinearMap.apply ℝ ℂ (Pi.single r (1 : ℝ))).contDiff.comp_contDiffOn
        hfw).congr fun y hy ↦ ?_
      change df r y = fderivWithin ℝ (f r) U y (Pi.single r (1 : ℝ))
      rw [fderivWithin_of_isOpen hU hy]
    have hext_eq : ∀ y ∈ stdEuclideanSimplex (m + 2),
        extDeriv η y (fun j : Fin (m + 2) ↦ Pi.single j (1 : ℝ)) =
          ∑ r : Fin (m + 2), ((-1 : ℂ) ^ r.val) * df r y := by
      intro y hy
      have hη_at : DifferentiableAt ℝ η y :=
        (hη.contDiffAt (hU.mem_nhds (hsub hy))).differentiableAt (by simp)
      rw [extDeriv_apply hη_at]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrem :
          r.removeNth (fun j : Fin (m + 2) ↦ Pi.single (M := fun _ : Fin (m + 2) ↦ ℝ) j (1 : ℝ)) =
            fun j : Fin (m + 1) ↦
              Pi.single (M := fun _ : Fin (m + 2) ↦ ℝ) (r.succAbove j) (1 : ℝ) := by
        funext j; rfl
      rw [hrem]
      simp [df, f, zsmul_eq_mul]
    have hdf_int : ∀ r : Fin (m + 2),
        IntegrableOn (fun y ↦ ((-1 : ℂ) ^ r.val) * df r y)
          (stdEuclideanSimplex (m + 2)) volume := fun r ↦
      ((continuousOn_const.mul (hdf_cd r).continuousOn).mono hsub).integrableOn_compact
        (isCompact_stdEuclideanSimplex (m + 2))
    have hftc_r : ∀ r : Fin (m + 2),
        ∫ y in stdEuclideanSimplex (m + 2), df r y =
          (∫ x in stdEuclideanSimplex (m + 1),
            f r (Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x)) -
          (∫ x in stdEuclideanSimplex (m + 1),
            f r (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x)) := by
      intro r
      let er : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) r
      have hmpr : MeasurePreserving er volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) r
      let S : Set (ℝ × (Fin (m + 1) → ℝ)) := er.symm ⁻¹' stdEuclideanSimplex (m + 2)
      have hS_iff : ∀ p : ℝ × (Fin (m + 1) → ℝ),
          p ∈ S ↔ p.2 ∈ stdEuclideanSimplex (m + 1) ∧
            p.1 ∈ Set.Icc (0 : ℝ) (1 - ∑ i : Fin (m + 1), p.2 i) := by
        rintro ⟨t, x⟩
        simp only [S, Set.mem_preimage, stdEuclideanSimplex, Set.mem_ofPred_eq, Set.mem_Icc]
        have hsym : er.symm (t, x) = Fin.insertNth (α := fun _ ↦ ℝ) r t x := rfl
        rw [hsym, Fin.sum_univ_succAbove _ r]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        constructor
        · rintro ⟨hnn, hle⟩
          have ht0 : 0 ≤ t := by have := hnn r; simpa using this
          have hx0 : ∀ j : Fin (m + 1), 0 ≤ x j := fun j ↦ by
            have := hnn (r.succAbove j); simpa using this
          exact ⟨⟨hx0, by linarith⟩, ht0, by linarith⟩
        · rintro ⟨⟨hx0, _⟩, ht0, htle⟩
          refine ⟨fun q ↦ Fin.succAboveCases r
              (by simpa using ht0) (fun j ↦ by simpa using hx0 j) q,
            by linarith⟩
      have hstep1 : ∫ y in stdEuclideanSimplex (m + 2), df r y =
          ∫ p : ℝ × (Fin (m + 1) → ℝ), S.indicator (fun p ↦ df r (er.symm p)) p
            ∂(volume.prod volume) := by
        rw [← MeasureTheory.integral_indicator (measurableSet_stdEuclideanSimplex (m + 2)),
          ← hmpr.symm.integral_comp']
        rfl
      have hint_ind : Integrable (S.indicator (fun p ↦ df r (er.symm p))) (volume.prod volume) := by
        have hint0 : IntegrableOn (df r) (stdEuclideanSimplex (m + 2)) volume :=
          ((hdf_cd r).continuousOn.mono hsub).integrableOn_compact
            (isCompact_stdEuclideanSimplex (m + 2))
        have hint1 : Integrable ((stdEuclideanSimplex (m + 2)).indicator (df r)) volume :=
          (integrable_indicator_iff (measurableSet_stdEuclideanSimplex (m + 2))).mpr hint0
        have hint2 := (hmpr.symm.integrable_comp_emb er.symm.measurableEmbedding).mpr hint1
        refine hint2.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        by_cases hp : er.symm p ∈ stdEuclideanSimplex (m + 2)
        · have hpS : p ∈ S := hp
          simp [hp, hpS]
        · have hpS : p ∉ S := hp
          simp [hp, hpS]
      rw [hstep1, MeasureTheory.integral_prod_symm _ hint_ind]
      have hinner : ∀ x : Fin (m + 1) → ℝ,
          (∫ t : ℝ, S.indicator (fun p ↦ df r (er.symm p)) (t, x)) =
            (stdEuclideanSimplex (m + 1)).indicator
              (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x) -
                f r (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x)) x := by
        intro x
        by_cases hx : x ∈ stdEuclideanSimplex (m + 1)
        · rw [Set.indicator_of_mem hx]
          have hsub_ind : (fun t : ℝ ↦ S.indicator (fun p ↦ df r (er.symm p)) (t, x)) =
              (Set.Icc (0 : ℝ) (1 - ∑ i : Fin (m + 1), x i)).indicator
                (fun t ↦ df r (Fin.insertNth (α := fun _ ↦ ℝ) r t x)) := by
            funext t
            by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - ∑ i : Fin (m + 1), x i)
            · have hmem : (t, x) ∈ S := (hS_iff (t, x)).mpr ⟨hx, ht⟩
              simp [hmem, ht, er]
            · have hnot : (t, x) ∉ S := fun h ↦ ht ((hS_iff (t, x)).mp h).2
              simp [hnot, ht]
          rw [hsub_ind, MeasureTheory.integral_indicator measurableSet_Icc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith [hx.2])]
          let γ : ℝ → Fin (m + 2) → ℝ := fun t ↦ Fin.insertNth (α := fun _ ↦ ℝ) r t x
          have hγ_deriv : ∀ t : ℝ,
              HasDerivAt γ (Pi.single (M := fun _ : Fin (m + 2) ↦ ℝ) r (1 : ℝ)) t := by
            intro t
            let v : Fin (m + 2) → ℝ := Pi.single (M := fun _ : Fin (m + 2) ↦ ℝ) r (1 : ℝ)
            let l : ℝ →L[ℝ] (Fin (m + 2) → ℝ) :=
              ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
            have hEq : γ = fun s ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x + l s := by
              funext s q
              refine Fin.succAboveCases r ?_ ?_ q
              · simp [γ, l, v]
              · intro j; simp [γ, l, v]
            rw [hEq]
            have hfd := (l.hasFDerivAt (x := t)).const_add
              (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x)
            have hl1 : l (1 : ℝ) = v := by simp [l]
            have hd := hfd.hasDerivAt
            rwa [hl1] at hd
          have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - ∑ i : Fin (m + 1), x i),
              HasDerivAt (fun s ↦ f r (γ s)) (df r (γ t)) t := by
            intro t ht
            rw [Set.uIcc_of_le (by linarith [hx.2])] at ht
            have hγt : γ t ∈ stdEuclideanSimplex (m + 2) := (hS_iff (t, x)).mpr ⟨hx, ht⟩
            have hfd : HasFDerivAt (f r) (fderiv ℝ (f r) (γ t)) (γ t) :=
              (((hf_cd r).contDiffAt (hU.mem_nhds (hsub hγt))).differentiableAt
                (by simp)).hasFDerivAt
            exact hfd.comp_hasDerivAt t (hγ_deriv t)
          have hint_t : IntervalIntegrable (fun t ↦ df r (γ t)) volume
              0 (1 - ∑ i : Fin (m + 1), x i) := by
            have hγ_cont : Continuous γ := by
              refine continuous_pi fun q ↦ ?_
              refine Fin.succAboveCases r ?_ ?_ q
              · simp only [γ, Fin.insertNth_apply_same]; exact continuous_id
              · intro j; simpa [γ] using (continuous_const : Continuous (fun _ : ℝ ↦ x j))
            have hc : ContinuousOn (fun t ↦ df r (γ t))
                (Set.Icc 0 (1 - ∑ i : Fin (m + 1), x i)) :=
              (hdf_cd r).continuousOn.comp hγ_cont.continuousOn fun t ht ↦
                hsub ((hS_iff (t, x)).mpr ⟨hx, ht⟩)
            exact hc.intervalIntegrable_of_Icc (by linarith [hx.2])
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t
        · rw [Set.indicator_of_notMem hx]
          have hzero : (fun t : ℝ ↦ S.indicator (fun p ↦ df r (er.symm p)) (t, x)) =
              fun _ ↦ (0 : ℂ) := by
            funext t
            have hnot : (t, x) ∉ S := fun h ↦ hx ((hS_iff (t, x)).mp h).1
            simp [hnot]
          rw [hzero, integral_zero]
      simp_rw [hinner]
      rw [MeasureTheory.integral_indicator (measurableSet_stdEuclideanSimplex (m + 1))]
      have hcont1 : ContinuousOn
          (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x))
          (stdEuclideanSimplex (m + 1)) := by
        have hmap : Continuous
            (fun x : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x) := by
          refine continuous_pi fun q ↦ ?_
          refine Fin.succAboveCases r ?_ ?_ q
          · simp only [Fin.insertNth_apply_same]; fun_prop
          · intro j; simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply j
        exact (hf_cd r).continuousOn.comp hmap.continuousOn fun x hx ↦
          hsub (by
            rw [← faceEmbed_zero_simplexSlantEquivFun r x]
            exact faceEmbed_mapsTo (m + 1) 0 (by rwa [← simplexSlantEquiv_preimage r] at hx))
      have hcont0 : ContinuousOn
          (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x))
          (stdEuclideanSimplex (m + 1)) := by
        have hmap : Continuous (faceEmbed (m + 1) r.succ) :=
          (contDiff_faceEmbed (m + 1) r.succ).continuous
        have hEq : (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x)) =
            fun x ↦ f r (faceEmbed (m + 1) r.succ x) := by
          funext x; rw [faceEmbed_succ]
        rw [hEq]
        exact (hf_cd r).continuousOn.comp hmap.continuousOn fun x hx ↦
          hsub (faceEmbed_mapsTo (m + 1) r.succ hx)
      exact MeasureTheory.integral_sub
        (hcont1.integrableOn_compact (isCompact_stdEuclideanSimplex (m + 1)))
        (hcont0.integrableOn_compact (isCompact_stdEuclideanSimplex (m + 1)))
    have hslants : ∀ r : Fin (m + 2),
        ∫ x in stdEuclideanSimplex (m + 1),
            f r (Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x) =
          ∫ u in stdEuclideanSimplex (m + 1), f r (faceEmbed (m + 1) 0 u) := by
      intro r
      have hEq : (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (1 - ∑ i : Fin (m + 1), x i) x)) =
          fun x ↦ f r (faceEmbed (m + 1) 0 (simplexSlantEquivFun r x)) := by
        funext x; rw [faceEmbed_zero_simplexSlantEquivFun]
      rw [hEq]
      let eτ : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
        { toFun := simplexSlantEquivFun r
          invFun := simplexSlantInvFun r
          left_inv := simplexSlantInv_comp_equiv r
          right_inv := simplexSlantEquiv_comp_inv r
          measurable_toFun := (measurePreserving_simplexSlantEquiv r).measurable
          measurable_invFun := (continuous_pi fun j ↦ by
            dsimp [simplexSlantInvFun]
            exact (contDiff_simplexEmbed (m + 1) (r.succAbove j)).continuous).measurable }
      have hmp : MeasurePreserving eτ volume volume := measurePreserving_simplexSlantEquiv r
      have hpre : eτ ⁻¹' stdEuclideanSimplex (m + 1) = stdEuclideanSimplex (m + 1) :=
        simplexSlantEquiv_preimage r
      have hres := hmp.setIntegral_preimage_emb eτ.measurableEmbedding
        (fun u ↦ f r (faceEmbed (m + 1) 0 u)) (stdEuclideanSimplex (m + 1))
      rwa [hpre] at hres
    have hRHS :
        euclideanSimplexIntegral (m + 2) (extDeriv η) =
          (∫ u in stdEuclideanSimplex (m + 1),
            ∑ r : Fin (m + 2), ((-1 : ℂ) ^ r.val) * f r (faceEmbed (m + 1) 0 u)) +
          ∑ r : Fin (m + 2), ((-1 : ℂ) ^ r.succ.val) *
            ∫ x in stdEuclideanSimplex (m + 1), f r (faceEmbed (m + 1) r.succ x) := by
      dsimp only [euclideanSimplexIntegral]
      rw [setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 2)) hext_eq,
        MeasureTheory.integral_finsetSum Finset.univ (fun r _ ↦ hdf_int r)]
      have hterm : ∀ r : Fin (m + 2),
          ∫ y in stdEuclideanSimplex (m + 2), ((-1 : ℂ) ^ r.val) * df r y =
            ((-1 : ℂ) ^ r.val) *
              (∫ u in stdEuclideanSimplex (m + 1), f r (faceEmbed (m + 1) 0 u)) +
            ((-1 : ℂ) ^ r.succ.val) *
              (∫ x in stdEuclideanSimplex (m + 1), f r (faceEmbed (m + 1) r.succ x)) := by
        intro r
        rw [MeasureTheory.integral_const_mul, hftc_r r, hslants r]
        have hfsucc : (fun x ↦ f r (Fin.insertNth (α := fun _ ↦ ℝ) r (0 : ℝ) x)) =
            fun x ↦ f r (faceEmbed (m + 1) r.succ x) := by
          funext x; rw [faceEmbed_succ]
        rw [hfsucc, Fin.val_succ, pow_succ]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hint0 : ∀ r : Fin (m + 2),
          IntegrableOn (fun u ↦ ((-1 : ℂ) ^ r.val) * f r (faceEmbed (m + 1) 0 u))
            (stdEuclideanSimplex (m + 1)) volume := fun r ↦ by
        have hc : ContinuousOn (fun u ↦ ((-1 : ℂ) ^ r.val) * f r (faceEmbed (m + 1) 0 u))
            (stdEuclideanSimplex (m + 1)) :=
          continuousOn_const.mul ((hf_cd r).continuousOn.comp
            (contDiff_faceEmbed (m + 1) 0).continuous.continuousOn
            fun u hu ↦ hsub (faceEmbed_mapsTo (m + 1) 0 hu))
        exact hc.integrableOn_compact (isCompact_stdEuclideanSimplex (m + 1))
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun r _ ↦ hint0 r)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
    rw [hRHS, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      dsimp only [euclideanSimplexIntegral]
      refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun u _ ↦ ?_
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have harg : (fderiv ℝ (faceEmbed (m + 1) 0) u ∘ fun j : Fin (m + 1) ↦ Pi.single j (1 : ℝ)) =
          fun j : Fin (m + 1) ↦ Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (m + 2)) (1 : ℝ) :=
        funext fun j ↦ fderiv_faceEmbed_zero (m + 1) u j
      rw [harg]
      exact alt_faceZero_basis (η (faceEmbed (m + 1) 0 u))
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      dsimp only [euclideanSimplexIntegral]
      refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x _ ↦ ?_
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have harg :
          (fderiv ℝ (faceEmbed (m + 1) r.succ) x ∘ fun j : Fin (m + 1) ↦ Pi.single j (1 : ℝ)) =
            fun j : Fin (m + 1) ↦ Pi.single (r.succAbove j) (1 : ℝ) :=
        funext fun j ↦ fderiv_faceEmbed_succ (m + 1) r x j
      rw [harg]

-- === BÖLÜM 3: Pürüzsüz Tekil Simpleks Kümesi, ∫_σ α & Global Manifold Simpleks Stokes ===

/-- A singular `k`-simplex `σ : Δ^k → M` is **smooth** (`IsSmoothSimplex`) if it extends to a
`C^∞` map `g : U → M` on an open neighborhood `U ⊇ stdEuclideanSimplex k`. -/
def IsSmoothSimplex (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  ∃ (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M),
    IsOpen U ∧ stdEuclideanSimplex k ⊆ U ∧ ContinuousOn g U ∧
    (∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩)) ∧
    (∀ (e : OpenPartialHomeomorph M (Fin n → ℂ)), e ∈ atlas (Fin n → ℂ) M →
      ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))

/-- Smooth simplices are closed under ALL simplicial structure maps `f : ⦋j⦌ ⟶ ⦋k⦌` (faces and
degeneracies), via composition with `simplexAffineMap f`! -/
theorem isSmoothSimplex_map {n j k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (f : ⦋j⦌ ⟶ ⦋k⦌) {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌}
    (hσ : IsSmoothSimplex n M k σ) :
    IsSmoothSimplex n M j ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) := by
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

/-- **The Smooth Singular Simplicial Set `SmoothSingularSet n M : SSet.{u}`** of any complex
analytic manifold `M`. -/
def SmoothSingularSet (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    SSet.{u} where
  obj m := { σ : (TopCat.toSSet.obj (TopCat.of M)).obj m // IsSmoothSimplex n M m.unop.len σ }
  map f := TypeCat.ofHom fun σ ↦
    ⟨(TopCat.toSSet.obj (TopCat.of M)).map f σ.val, isSmoothSimplex_map f.unop σ.prop⟩
  map_id _ := by
    ext σ
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_id _) σ.val
  map_comp f g := by
    ext σ
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_comp f g) σ.val

/-- Canonical inclusion morphism `SmoothSingularSet n M ⟶ TopCat.toSSet.obj (TopCat.of M)`. -/
def smoothToContSSet (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M] :
    SmoothSingularSet n M ⟶ TopCat.toSSet.obj (TopCat.of M) where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- Holomorphic maps push forward smooth singular simplices to smooth singular simplices! -/
theorem isSmoothSimplex_holomorphic_pushforward {n₁ n₂ k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    {σ : (TopCat.toSSet.obj (TopCat.of M₁)) _⦋k⦌} (hσ : IsSmoothSimplex n₁ M₁ k σ) :
    IsSmoothSimplex n₂ M₂ k
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩)).app (op ⦋k⦌) σ) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := hσ
  refine ⟨U, f.toFun ∘ g, hU, hsub, f.contMDiff.continuous.comp_continuousOn hg_cont,
    fun x hx ↦ congrArg f.toFun (hagree x hx), fun e₂ he₂ x hx ↦ ?_⟩
  let e₁ := chartAt (Fin n₁ → ℂ) (g x)
  have he₁ : e₁ ∈ atlas (Fin n₁ → ℂ) M₁ := chart_mem_atlas _ _
  have hx1 : g x ∈ e₁.source := mem_chart_source _ _
  have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) :=
    hg_cont.isOpen_inter_preimage hU e₁.open_source
  have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  have hcd_f : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
    (((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).of_le (by simp)).contDiffAt
      (hopen_mid.mem_nhds ⟨e₁.map_source hx1, by simpa [e₁.left_inv hx1] using hx.2⟩)
  have hcd_g : ContDiffAt ℝ ∞ (e₁ ∘ g) x :=
    (hg_cd e₁ he₁).contDiffAt (hopen1.mem_nhds ⟨hx.1, hx1⟩)
  have hev : (e₂ ∘ f.toFun ∘ g) =ᶠ[𝓝 x] ((e₂ ∘ f.toFun ∘ e₁.symm) ∘ (e₁ ∘ g)) := by
    filter_upwards [hopen1.mem_nhds ⟨hx.1, hx1⟩] with y hy
    change e₂ (f.toFun (g y)) = e₂ (f.toFun (e₁.symm (e₁ (g y))))
    rw [e₁.left_inv hy.2]
  exact ((hcd_f.comp x hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Functorial pushforward morphism `SmoothSingularSet n₁ M₁ ⟶ SmoothSingularSet n₂ M₂` induced
by any holomorphic map `f : HolomorphicMap n₁ n₂ M₁ M₂`. -/
def smoothSingularSetMap {n₁ n₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) :
    SmoothSingularSet n₁ M₁ ⟶ SmoothSingularSet n₂ M₂ where
  app m := TypeCat.ofHom fun σ ↦
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩)).app m σ.val,
      isSmoothSimplex_holomorphic_pushforward f σ.prop⟩
  naturality _ _ h := by
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩)).naturality h) σ.val

lemma smoothSingularSetMap_comm {n₁ n₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) :
    smoothSingularSetMap f ≫ smoothToContSSet n₂ M₂ =
      smoothToContSSet n₁ M₁ ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩) :=
  rfl

open Classical in
/-- Pullback of a global smooth differential `d`-form `α` on `M` along a smooth map
`g : U → M` (`U ⊆ ℝ^k` open) to an alternating `d`-form on `Fin k → ℝ`. -/
def pullbackAlongSmoothMap (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k d : ℕ) (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M)
    (α : SmoothDifferentialForm n M d) :
    (Fin k → ℝ) → ((Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) :=
  fun x ↦
    if x ∈ U then
      let e := chartAt (Fin n → ℂ) (g x)
      (α.inChart e (chart_mem_atlas _ _) (e (g x))).compContinuousLinearMap (fderiv ℝ (e ∘ g) x)
    else 0

/-- **Chart Independence of `pullbackAlongSmoothMap`**: at any `x ∈ U` and for ANY chart
`e ∈ atlas (Fin n → ℂ) M` containing `g x`, `pullbackAlongSmoothMap` computes `g^* α` via `e`! -/
theorem pullbackAlongSmoothMap_chart_indep {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : SmoothDifferentialForm n M d)
    {e : OpenPartialHomeomorph M (Fin n → ℂ)} (he : e ∈ atlas (Fin n → ℂ) M)
    {x : Fin k → ℝ} (hxU : x ∈ U) (hxe : g x ∈ e.source) :
    pullbackAlongSmoothMap n M k d U g α x =
      (α.inChart e he (e (g x))).compContinuousLinearMap (fderiv ℝ (e ∘ g) x) := by
  classical
  change (if x ∈ U then _ else 0) = _
  simp only [hxU, ↓reduceIte]
  let e₀ := chartAt (Fin n → ℂ) (g x)
  have he₀ : e₀ ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hx0 : g x ∈ e₀.source := mem_chart_source _ _
  let φ : (Fin n → ℂ) → (Fin n → ℂ) := e₀.symm.trans e
  have htr_mem : e₀ (g x) ∈ (e₀.symm.trans e).source := by
    refine ⟨e₀.map_source hx0, ?_⟩
    simpa [e₀.left_inv hx0] using hxe
  have hcompat := α.pullback_compat e₀ he₀ e he (e₀ (g x)) htr_mem
  have hφ_eq : φ (e₀ (g x)) = e (g x) := by simp [φ, e₀.left_inv hx0]
  have hopen0 : IsOpen (U ∩ g ⁻¹' e₀.source) :=
    hg_cont.isOpen_inter_preimage hU e₀.open_source
  have hopen1 : IsOpen (U ∩ g ⁻¹' e.source) :=
    hg_cont.isOpen_inter_preimage hU e.open_source
  have hd0 : DifferentiableAt ℝ (e₀ ∘ g) x :=
    ((hg_cd e₀ he₀).contDiffAt (hopen0.mem_nhds ⟨hxU, hx0⟩)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ (e₀ (g x)) :=
    ((chartTransition_contDiffOn_real he₀ he).contDiffAt
      ((e₀.symm.trans e).open_source.mem_nhds htr_mem)).differentiableAt (by simp)
  have hev : (e ∘ g) =ᶠ[𝓝 x] φ ∘ (e₀ ∘ g) := by
    filter_upwards [(hopen0.inter hopen1).mem_nhds ⟨⟨hxU, hx0⟩, ⟨hxU, hxe⟩⟩] with y hy
    change e (g y) = e (e₀.symm (e₀ (g y)))
    rw [e₀.left_inv hy.1.2]
  have hfd : fderiv ℝ (e ∘ g) x = (fderiv ℝ φ (e₀ (g x))).comp (fderiv ℝ (e₀ ∘ g) x) := by
    rw [hev.fderiv_eq, fderiv_comp x hdφ hd0]; rfl
  dsimp only [φ] at hφ_eq hfd
  rw [← hcompat, hφ_eq, hfd]
  ext v
  rfl

/-- **`C^∞` Smoothness of `pullbackAlongSmoothMap`** on the open domain `U`. -/
theorem contDiffOn_pullbackAlongSmoothMap {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : SmoothDifferentialForm n M d) :
    ContDiffOn ℝ ∞ (pullbackAlongSmoothMap n M k d U g α) U := by
  intro x hxU
  let e := chartAt (Fin n → ℂ) (g x)
  have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hxe : g x ∈ e.source := mem_chart_source _ _
  let V : Set (Fin k → ℝ) := U ∩ g ⁻¹' e.source
  have hV_open : IsOpen V := hg_cont.isOpen_inter_preimage hU e.open_source
  have hxV : x ∈ V := ⟨hxU, hxe⟩
  have hgV_cd : ContDiffOn ℝ ∞ (e ∘ g) V := hg_cd e he
  have hα_cd : ContDiffOn ℝ ∞ (fun y ↦ α.inChart e he (e (g y))) V :=
    ((α.contDiffOn e he).of_le (by simp)).comp hgV_cd fun y hy ↦ e.map_source hy.2
  have hdg_cd : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ g)) V := by
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ (e ∘ g) V) V :=
      hgV_cd.fderivWithin hV_open.uniqueDiffOn (by simp)
    exact hfw.congr fun y hy ↦ (fderivWithin_of_isOpen hV_open hy).symm
  have hcomp_cd : ContDiffOn ℝ ∞
      (fun y ↦ (α.inChart e he (e (g y))).compContinuousLinearMap (fderiv ℝ (e ∘ g) y)) V := by
    let bfN := Module.finBasis ℝ (Fin n → ℂ)
    let mN := Module.finrank ℝ (Fin n → ℂ)
    have hbasisN : ∀ (η : (Fin n → ℂ) [⋀^Fin d]→L[ℝ] ℂ) (u : Fin d → Fin n → ℂ),
        η u = ∑ t : Fin d → Fin mN, (∏ j : Fin d, bfN.repr (u j) (t j)) • η (bfN ∘ t) := by
      intro η u
      have hu : u = fun j ↦ ∑ i : Fin mN, bfN.repr (u j) i • bfN i :=
        funext fun j ↦ (bfN.sum_repr (u j)).symm
      conv_lhs => rw [hu]
      change η.toAlternatingMap.toMultilinearMap
          (fun j ↦ ∑ i ∈ (Finset.univ : Finset (Fin mN)), bfN.repr (u j) i • bfN i) = _
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change η (fun j ↦ bfN.repr (u j) (t j) • bfN (t j)) = _
      rw [η.map_smul_univ]
      rfl
    have hsmooth_eval : ∀ (v : Fin d → Fin k → ℝ),
        ContDiffOn ℝ ∞ (fun y ↦ (α.inChart e he (e (g y))) (fderiv ℝ (e ∘ g) y ∘ v)) V := by
      intro v
      have hEq : (fun y ↦ (α.inChart e he (e (g y))) (fderiv ℝ (e ∘ g) y ∘ v)) =
          fun y ↦ ∑ t : Fin d → Fin mN,
            Complex.ofRealCLM (∏ j : Fin d, bfN.repr (fderiv ℝ (e ∘ g) y (v j)) (t j)) *
              (α.inChart e he (e (g y))) (bfN ∘ t) := by
        funext y
        simpa [Complex.real_smul] using hbasisN (α.inChart e he (e (g y))) (fderiv ℝ (e ∘ g) y ∘ v)
      rw [hEq]
      refine ContDiffOn.sum fun t _ ↦ ContDiffOn.mul ?_ ?_
      · refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
        refine contDiffOn_prod fun j _ ↦ ?_
        have hcoord : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ bfN.repr z (t j)) :=
          (LinearMap.toContinuousLinearMap (bfN.coord (t j))).contDiff
        exact hcoord.comp_contDiffOn
          ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) (v j)).contDiff.comp_contDiffOn hdg_cd)
      · exact (ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ
          (bfN ∘ t)).contDiff.comp_contDiffOn hα_cd
    let bf := Pi.basisFun ℝ (Fin k)
    let coords : ((Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin d → Fin k) → ℂ) :=
      { toFun := fun η t ↦ η (bf ∘ t)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcoords_inj : Function.Injective coords := by
      intro η₁ η₂ hEq
      ext v
      have hbasis_eq : ∀ (η : (Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) (u : Fin d → Fin k → ℝ),
          η u = ∑ t : Fin d → Fin k, (∏ j : Fin d, bf.repr (u j) (t j)) • η (bf ∘ t) := by
        intro η u
        have hu : u = fun j ↦ ∑ i : Fin k, bf.repr (u j) i • bf i :=
          funext fun j ↦ (bf.sum_repr (u j)).symm
        conv_lhs => rw [hu]
        change η.toAlternatingMap.toMultilinearMap
            (fun j ↦ ∑ i ∈ (Finset.univ : Finset (Fin k)), bf.repr (u j) i • bf i) = _
        rw [MultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change η (fun j ↦ bf.repr (u j) (t j) • bf (t j)) = _
        rw [η.map_smul_univ]
        rfl
      rw [hbasis_eq η₁ v, hbasis_eq η₂ v]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg _ (congrFun hEq t)
    have hfin : Module.Finite ℝ ((Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) :=
      Module.Finite.of_injective coords hcoords_inj
    obtain ⟨recLin, hrec⟩ := coords.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hcoords_inj)
    let recCLM : ((Fin d → Fin k) → ℂ) →L[ℝ] ((Fin k → ℝ) [⋀^Fin d]→L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap recLin
    have hcoords_cd : ContDiffOn ℝ ∞
        (fun y ↦ coords ((α.inChart e he (e (g y))).compContinuousLinearMap
          (fderiv ℝ (e ∘ g) y))) V := by
      rw [contDiffOn_pi]
      intro t
      exact hsmooth_eval (bf ∘ t)
    exact (recCLM.contDiff.comp_contDiffOn hcoords_cd).congr fun y _ ↦
      (LinearMap.congr_fun hrec _).symm
  have hev : pullbackAlongSmoothMap n M k d U g α =ᶠ[𝓝 x]
      fun y ↦ (α.inChart e he (e (g y))).compContinuousLinearMap (fderiv ℝ (e ∘ g) y) := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    exact pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he hy.1 hy.2
  exact ((hcomp_cd.contDiffAt (hV_open.mem_nhds hxV)).congr_of_eventuallyEq hev).contDiffWithinAt

lemma pullbackAlongSmoothMap_add {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M)
    (α β : SmoothDifferentialForm n M d) (x : Fin k → ℝ) :
    pullbackAlongSmoothMap n M k d U g (α + β) x =
      pullbackAlongSmoothMap n M k d U g α x + pullbackAlongSmoothMap n M k d U g β x := by
  classical
  dsimp [pullbackAlongSmoothMap]
  by_cases hx : x ∈ U
  · simp only [hx, ↓reduceIte]; ext v; rfl
  · simp [hx]

lemma pullbackAlongSmoothMap_smul {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M)
    (c : ℂ) (α : SmoothDifferentialForm n M d) (x : Fin k → ℝ) :
    pullbackAlongSmoothMap n M k d U g (c • α) x =
      c • pullbackAlongSmoothMap n M k d U g α x := by
  classical
  dsimp [pullbackAlongSmoothMap]
  by_cases hx : x ∈ U
  · simp only [hx, ↓reduceIte]; ext v; rfl
  · simp [hx]

lemma pullbackAlongSmoothMap_conj {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → M)
    (α : SmoothDifferentialForm n M d) (x : Fin k → ℝ) (v : Fin d → Fin k → ℝ) :
    pullbackAlongSmoothMap n M k d U g (conjForm n M d α) x v =
      star (pullbackAlongSmoothMap n M k d U g α x v) := by
  classical
  dsimp [pullbackAlongSmoothMap]
  by_cases hx : x ∈ U
  · simp only [hx, ↓reduceIte]; rfl
  · simp [hx]

/-- **Exterior Derivative Commutation (`d(g^* α) = g^*(d α)`)** on the open domain `U`! -/
theorem extDeriv_pullbackAlongSmoothMap {n k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : SmoothDifferentialForm n M d) {x : Fin k → ℝ} (hxU : x ∈ U) :
    extDeriv (pullbackAlongSmoothMap n M k d U g α) x =
      pullbackAlongSmoothMap n M k (d + 1) U g (globalExtDeriv n M d α) x := by
  let e := chartAt (Fin n → ℂ) (g x)
  have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hxe : g x ∈ e.source := mem_chart_source _ _
  let V : Set (Fin k → ℝ) := U ∩ g ⁻¹' e.source
  have hV_open : IsOpen V := hg_cont.isOpen_inter_preimage hU e.open_source
  have hev : pullbackAlongSmoothMap n M k d U g α =ᶠ[𝓝 x]
      fun y ↦ (α.inChart e he ((e ∘ g) y)).compContinuousLinearMap (fderiv ℝ (e ∘ g) y) := by
    filter_upwards [hV_open.mem_nhds ⟨hxU, hxe⟩] with y hy
    exact pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he hy.1 hy.2
  have hα_diff : DifferentiableAt ℝ (α.inChart e he) (e (g x)) :=
    ((α.contDiffOn e he).contDiffAt
      (e.open_target.mem_nhds (e.map_source hxe))).differentiableAt (by simp)
  have hg_at : ContDiffAt ℝ ∞ (e ∘ g) x := (hg_cd e he).contDiffAt (hV_open.mem_nhds ⟨hxU, hxe⟩)
  rw [hev.extDeriv_eq, extDeriv_pullback (f := e ∘ g) hα_diff hg_at (by simp),
    pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd (globalExtDeriv n M d α) he hxU hxe,
    globalExtDeriv_inChart_of_mem α e he (e.map_source hxe)]
  rfl

/-- **Composition Law (`(g ∘ φ)^* α = φ^*(g^* α)`)** for smooth `φ : U' → U`! -/
theorem pullbackAlongSmoothMap_comp {n j k d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    {U' : Set (Fin j → ℝ)} (hU' : IsOpen U') {φ : (Fin j → ℝ) → (Fin k → ℝ)}
    (hφ_cd : ContDiffOn ℝ ∞ φ U') (hφ_maps : Set.MapsTo φ U' U)
    (α : SmoothDifferentialForm n M d) {x : Fin j → ℝ} (hxU' : x ∈ U') :
    pullbackAlongSmoothMap n M j d U' (g ∘ φ) α x =
      (pullbackAlongSmoothMap n M k d U g α (φ x)).compContinuousLinearMap (fderiv ℝ φ x) := by
  have hgf_cont : ContinuousOn (g ∘ φ) U' := hg_cont.comp hφ_cd.continuousOn hφ_maps
  have hgf_cd : ∀ e ∈ atlas (Fin n → ℂ) M,
      ContDiffOn ℝ ∞ (e ∘ (g ∘ φ)) (U' ∩ (g ∘ φ) ⁻¹' e.source) :=
    fun e he ↦ (hg_cd e he).comp (hφ_cd.mono Set.inter_subset_left) fun y hy ↦ ⟨hφ_maps hy.1, hy.2⟩
  let e := chartAt (Fin n → ℂ) (g (φ x))
  have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
  have hxe : g (φ x) ∈ e.source := mem_chart_source _ _
  rw [pullbackAlongSmoothMap_chart_indep hU' hgf_cont hgf_cd α he hxU' hxe,
    pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd α he (hφ_maps hxU') hxe]
  have hopen_g : IsOpen (U ∩ g ⁻¹' e.source) :=
    hg_cont.isOpen_inter_preimage hU e.open_source
  have hdg : DifferentiableAt ℝ (e ∘ g) (φ x) :=
    ((hg_cd e he).contDiffAt (hopen_g.mem_nhds ⟨hφ_maps hxU', hxe⟩)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ x :=
    (hφ_cd.contDiffAt (hU'.mem_nhds hxU')).differentiableAt (by simp)
  have hchain : fderiv ℝ (e ∘ g ∘ φ) x = (fderiv ℝ (e ∘ g) (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x hdg hdφ
  rw [hchain]
  ext v
  rfl

/-- **Holomorphic Pullback Compatibility (`g^*(f^* α) = (f ∘ g)^* α`)**! -/
theorem pullbackAlongSmoothMap_pullbackForm {n₁ n₂ k d : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {g : (Fin k → ℝ) → M₁}
    (hg_cont : ContinuousOn g U)
    (hg_cd : ∀ e ∈ atlas (Fin n₁ → ℂ) M₁, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : SmoothDifferentialForm n₂ M₂ d) {x : Fin k → ℝ} (hxU : x ∈ U) :
    pullbackAlongSmoothMap n₁ M₁ k d U g (pullbackForm f d α) x =
      pullbackAlongSmoothMap n₂ M₂ k d U (f.toFun ∘ g) α x := by
  let e₁ := chartAt (Fin n₁ → ℂ) (g x)
  let e₂ := chartAt (Fin n₂ → ℂ) (f.toFun (g x))
  have he₁ : e₁ ∈ atlas (Fin n₁ → ℂ) M₁ := chart_mem_atlas _ _
  have he₂ : e₂ ∈ atlas (Fin n₂ → ℂ) M₂ := chart_mem_atlas _ _
  have hx1 : g x ∈ e₁.source := mem_chart_source _ _
  have hx2 : f.toFun (g x) ∈ e₂.source := mem_chart_source _ _
  have hfg_cont : ContinuousOn (f.toFun ∘ g) U := f.contMDiff.continuous.comp_continuousOn hg_cont
  have hfg_cd : ∀ e' ∈ atlas (Fin n₂ → ℂ) M₂,
      ContDiffOn ℝ ∞ (e' ∘ (f.toFun ∘ g)) (U ∩ (f.toFun ∘ g) ⁻¹' e'.source) := by
    intro e' he' y hy
    let c₁ := chartAt (Fin n₁ → ℂ) (g y)
    have hc₁ : c₁ ∈ atlas (Fin n₁ → ℂ) M₁ := chart_mem_atlas _ _
    have hy1 : g y ∈ c₁.source := mem_chart_source _ _
    have hopen1 : IsOpen (U ∩ g ⁻¹' c₁.source) :=
      hg_cont.isOpen_inter_preimage hU c₁.open_source
    have hopen_mid : IsOpen (c₁.target ∩ c₁.symm ⁻¹' (f.toFun ⁻¹' e'.source)) :=
      c₁.isOpen_inter_preimage_symm (e'.open_source.preimage f.contMDiff.continuous)
    have hcd_f : ContDiffAt ℝ ∞ (e' ∘ f.toFun ∘ c₁.symm) (c₁ (g y)) :=
      (((f.contDiffOn_inCharts hc₁ he').restrict_scalars ℝ).of_le (by simp)).contDiffAt
        (hopen_mid.mem_nhds ⟨c₁.map_source hy1, by simpa [c₁.left_inv hy1] using hy.2⟩)
    have hcd_g : ContDiffAt ℝ ∞ (c₁ ∘ g) y :=
      (hg_cd c₁ hc₁).contDiffAt (hopen1.mem_nhds ⟨hy.1, hy1⟩)
    have hev : (e' ∘ f.toFun ∘ g) =ᶠ[𝓝 y] ((e' ∘ f.toFun ∘ c₁.symm) ∘ (c₁ ∘ g)) := by
      filter_upwards [hopen1.mem_nhds ⟨hy.1, hy1⟩] with z hz
      change e' (f.toFun (g z)) = e' (f.toFun (c₁.symm (c₁ (g z))))
      rw [c₁.left_inv hz.2]
    exact ((hcd_f.comp y hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt
  rw [pullbackAlongSmoothMap_chart_indep hU hg_cont hg_cd (pullbackForm f d α) he₁ hxU hx1,
    pullbackAlongSmoothMap_chart_indep hU hfg_cont hfg_cd α he₂ hxU hx2]
  have hf_mem : f.toFun (e₁.symm (e₁ (g x))) ∈ e₂.source := by rwa [e₁.left_inv hx1]
  rw [pullbackForm_inChart_of_mem f α he₁ he₂ (e₁.map_source hx1) hf_mem, e₁.left_inv hx1]
  have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) :=
    hg_cont.isOpen_inter_preimage hU e₁.open_source
  have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
    e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
  have hdf : DifferentiableAt ℝ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
    (((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).contDiffAt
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
  rw [hfd]
  ext v
  rfl

/-- **Extension Independence of Simplex Integration (`euclideanSimplexIntegral_pullback_eq`)**:
ANY two smooth extensions `(U₁, g₁)` and `(U₂, g₂)` of the same smooth `k`-simplex `σ` yield the
EXACT same integral `∫_{Δ^k} g₁^* α = ∫_{Δ^k} g₂^* α`! -/
theorem euclideanSimplexIntegral_pullback_eq {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    {U₁ U₂ : Set (Fin k → ℝ)} {g₁ g₂ : (Fin k → ℝ) → M}
    (hU₁ : IsOpen U₁) (hsub₁ : stdEuclideanSimplex k ⊆ U₁)
    (hg₁_cont : ContinuousOn g₁ U₁)
    (hagree₁ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₁ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₁_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g₁) (U₁ ∩ g₁ ⁻¹' e.source))
    (hU₂ : IsOpen U₂) (hsub₂ : stdEuclideanSimplex k ⊆ U₂)
    (hg₂_cont : ContinuousOn g₂ U₂)
    (hagree₂ : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g₂ x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) σ) (simplexEmbedToStd k ⟨x, hx⟩))
    (hg₂_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g₂) (U₂ ∩ g₂ ⁻¹' e.source))
    (α : SmoothDifferentialForm n M k) :
    euclideanSimplexIntegral k (pullbackAlongSmoothMap n M k k U₁ g₁ α) =
      euclideanSimplexIntegral k (pullbackAlongSmoothMap n M k k U₂ g₂ α) := by
  cases k with
  | zero =>
    have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
    have hg0 : g₁ 0 = g₂ 0 := (hagree₁ 0 h0).trans (hagree₂ 0 h0).symm
    let e := chartAt (Fin n → ℂ) (g₁ 0)
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hxe1 : g₁ 0 ∈ e.source := mem_chart_source _ _
    have hxe2 : g₂ 0 ∈ e.source := hg0 ▸ hxe1
    dsimp only [euclideanSimplexIntegral]
    rw [pullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ h0) hxe1,
      pullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ h0) hxe2, hg0]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    exact Subsingleton.elim _ _
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    have hnull : volume (stdEuclideanSimplex (m + 1) \ stdEuclideanSimplexInterior (m + 1)) = 0 :=
      volume_stdEuclideanSimplex_diff_interior (Nat.succ_pos m)
    have h1 :
        (∫ x in stdEuclideanSimplex (m + 1),
            pullbackAlongSmoothMap n M (m + 1) (m + 1) U₁ g₁ α x (fun j ↦ Pi.single j (1 : ℝ))) =
          ∫ x in stdEuclideanSimplexInterior (m + 1),
            pullbackAlongSmoothMap n M (m + 1) (m + 1) U₁ g₁ α x (fun j ↦ Pi.single j (1 : ℝ)) :=
      (setIntegral_congr_set (ae_eq_set.mpr ⟨by
        rw [Set.sdiff_eq_empty.mpr (stdEuclideanSimplexInterior_subset (m + 1)),
          measure_empty], hnull⟩)).symm
    have h2 :
        (∫ x in stdEuclideanSimplex (m + 1),
            pullbackAlongSmoothMap n M (m + 1) (m + 1) U₂ g₂ α x (fun j ↦ Pi.single j (1 : ℝ))) =
          ∫ x in stdEuclideanSimplexInterior (m + 1),
            pullbackAlongSmoothMap n M (m + 1) (m + 1) U₂ g₂ α x (fun j ↦ Pi.single j (1 : ℝ)) :=
      (setIntegral_congr_set (ae_eq_set.mpr ⟨by
        rw [Set.sdiff_eq_empty.mpr (stdEuclideanSimplexInterior_subset (m + 1)),
          measure_empty], hnull⟩)).symm
    rw [h1, h2]
    refine setIntegral_congr_fun (isOpen_stdEuclideanSimplexInterior (m + 1)).measurableSet
      fun x hx ↦ ?_
    have hxΔ : x ∈ stdEuclideanSimplex (m + 1) := stdEuclideanSimplexInterior_subset (m + 1) hx
    have hgx : g₁ x = g₂ x := (hagree₁ x hxΔ).trans (hagree₂ x hxΔ).symm
    let e := chartAt (Fin n → ℂ) (g₁ x)
    have he : e ∈ atlas (Fin n → ℂ) M := chart_mem_atlas _ _
    have hxe1 : g₁ x ∈ e.source := mem_chart_source _ _
    have hxe2 : g₂ x ∈ e.source := hgx ▸ hxe1
    rw [pullbackAlongSmoothMap_chart_indep hU₁ hg₁_cont hg₁_cd α he (hsub₁ hxΔ) hxe1,
      pullbackAlongSmoothMap_chart_indep hU₂ hg₂_cont hg₂_cd α he (hsub₂ hxΔ) hxe2, hgx]
    have hev : (e ∘ g₁) =ᶠ[𝓝 x] (e ∘ g₂) := by
      filter_upwards [(isOpen_stdEuclideanSimplexInterior (m + 1)).mem_nhds hx] with y hy
      have hyΔ : y ∈ stdEuclideanSimplex (m + 1) := stdEuclideanSimplexInterior_subset (m + 1) hy
      exact congrArg e ((hagree₁ y hyΔ).trans (hagree₂ y hyΔ).symm)
    rw [hev.fderiv_eq]

/-- **Canonical Integration of a Global Smooth `k`-Form Over a Smooth Singular `k`-Simplex
(`∫_σ α`)**: `ℂ`-linear in `α` and proved 100% independent of the smooth extension of `σ`! -/
def simplexIntegral (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) (σ : (SmoothSingularSet n M) _⦋k⦌) :
    SmoothDifferentialForm n M k →ₗ[ℂ] ℂ where
  toFun α :=
    let U := Classical.choose (Subtype.property σ)
    let g := Classical.choose (Classical.choose_spec (Subtype.property σ))
    euclideanSimplexIntegral k (pullbackAlongSmoothMap n M k k U g α)
  map_add' α β := by
    let U := Classical.choose (Subtype.property σ)
    have hU_spec := Classical.choose_spec (Subtype.property σ)
    let g := Classical.choose hU_spec
    have hg_spec := Classical.choose_spec hU_spec
    cases k with
    | zero =>
      dsimp only [euclideanSimplexIntegral]
      rw [pullbackAlongSmoothMap_add]
      rfl
    | succ m =>
      dsimp only [euclideanSimplexIntegral]
      have hα_int : IntegrableOn
          (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g α x (fun j ↦ Pi.single j (1 : ℝ)))
          (stdEuclideanSimplex (m + 1)) volume :=
        (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
          (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (contDiffOn_pullbackAlongSmoothMap hg_spec.1 hg_spec.2.2.1 hg_spec.2.2.2.2
            α)).continuousOn.mono hg_spec.2.1).integrableOn_compact
          (isCompact_stdEuclideanSimplex (m + 1))
      have hβ_int : IntegrableOn
          (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g β x (fun j ↦ Pi.single j (1 : ℝ)))
          (stdEuclideanSimplex (m + 1)) volume :=
        (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
          (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (contDiffOn_pullbackAlongSmoothMap hg_spec.1 hg_spec.2.2.1 hg_spec.2.2.2.2
            β)).continuousOn.mono hg_spec.2.1).integrableOn_compact
          (isCompact_stdEuclideanSimplex (m + 1))
      have hfun : (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g (α + β) x
            (fun j ↦ Pi.single j (1 : ℝ))) =
          fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g α x (fun j ↦ Pi.single j (1 : ℝ)) +
            pullbackAlongSmoothMap n M (m + 1) (m + 1) U g β x (fun j ↦ Pi.single j (1 : ℝ)) := by
        funext x; rw [pullbackAlongSmoothMap_add]; rfl
      rw [hfun, MeasureTheory.integral_add hα_int hβ_int]
  map_smul' c α := by
    let U := Classical.choose (Subtype.property σ)
    have hU_spec := Classical.choose_spec (Subtype.property σ)
    let g := Classical.choose hU_spec
    cases k with
    | zero =>
      dsimp only [euclideanSimplexIntegral, RingHom.id_apply]
      rw [pullbackAlongSmoothMap_smul]
      rfl
    | succ m =>
      dsimp only [euclideanSimplexIntegral, RingHom.id_apply]
      have hfun : (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g (c • α) x
            (fun j ↦ Pi.single j (1 : ℝ))) =
          fun x ↦ c • pullbackAlongSmoothMap n M (m + 1) (m + 1) U g α x
            (fun j ↦ Pi.single j (1 : ℝ)) := by
        funext x; rw [pullbackAlongSmoothMap_smul]; rfl
      rw [hfun, MeasureTheory.integral_smul]

/-- `simplexIntegral` may be computed using ANY smooth extension `(U, g)` of `σ`! -/
theorem simplexIntegral_eq_of_ext {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ : (SmoothSingularSet n M) _⦋k⦌)
    {U : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → M}
    (hU : IsOpen U) (hsub : stdEuclideanSimplex k ⊆ U)
    (hg_cont : ContinuousOn g U)
    (hagree : ∀ (x : Fin k → ℝ) (hx : x ∈ stdEuclideanSimplex k),
      g x = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌) (Subtype.val σ))
        (simplexEmbedToStd k ⟨x, hx⟩))
    (hg_cd : ∀ e ∈ atlas (Fin n → ℂ) M, ContDiffOn ℝ ∞ (e ∘ g) (U ∩ g ⁻¹' e.source))
    (α : SmoothDifferentialForm n M k) :
    simplexIntegral n M k σ α =
      euclideanSimplexIntegral k (pullbackAlongSmoothMap n M k k U g α) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Subtype.property σ))
  exact euclideanSimplexIntegral_pullback_eq (Subtype.val σ) hspec.1 hspec.2.1 hspec.2.2.1
    hspec.2.2.2.1 hspec.2.2.2.2 hU hsub hg_cont hagree hg_cd α

/-- **GLOBAL MANIFOLD SIMPLICIAL STOKES' THEOREM (`simplexIntegral_extDeriv`)**:
For EVERY complex analytic manifold `M`, EVERY smooth `(k + 1)`-simplex `σ`, and EVERY global
smooth `k`-form `α`:
`∑ i : Fin (k + 2), (-1)^i * ∫_{δ_i σ} α = ∫_σ dα`! -/
theorem simplexIntegral_extDeriv {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ : (SmoothSingularSet n M) _⦋k + 1⦌) (α : SmoothDifferentialForm n M k) :
    ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) *
        simplexIntegral n M k ((SmoothSingularSet n M).δ i σ) α =
      simplexIntegral n M (k + 1) σ (globalExtDeriv n M k α) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
  let η : (Fin (k + 1) → ℝ) → ((Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℂ) :=
    pullbackAlongSmoothMap n M (k + 1) k U g α
  have hη_cd : ContDiffOn ℝ ∞ η U := contDiffOn_pullbackAlongSmoothMap hU hg_cont hg_cd α
  have hLHS_term : ∀ i : Fin (k + 2),
      simplexIntegral n M k ((SmoothSingularSet n M).δ i σ) α =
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
            (Subtype.val ((SmoothSingularSet n M).δ i σ))) (simplexEmbedToStd k ⟨x, hx⟩) := by
      intro x hx
      change g (faceEmbed k i x) =
        (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k + 1⦌) (Subtype.val σ))
          (StdSimplex.map (SimplexCategory.δ i).toOrderHom (simplexEmbedToStd k ⟨x, hx⟩))
      rw [← simplexEmbed_simplexAffineMap (SimplexCategory.δ i) x hx]
      exact hagree (faceEmbed k i x) (faceEmbed_mapsTo k i hx)
    have hgi_cd : ∀ e ∈ atlas (Fin n → ℂ) M,
        ContDiffOn ℝ ∞ (e ∘ (g ∘ faceEmbed k i)) (Ui ∩ (g ∘ faceEmbed k i) ⁻¹' e.source) :=
      fun e he ↦ (hg_cd e he).comp (contDiff_faceEmbed k i).contDiffOn fun x hx ↦ ⟨hx.1, hx.2⟩
    rw [simplexIntegral_eq_of_ext ((SmoothSingularSet n M).δ i σ) hUi_open hUi_sub hgi_cont
      hgi_agree hgi_cd α]
    cases k with
    | zero =>
      dsimp only [euclideanSimplexIntegral]
      have h0 : (0 : Fin 0 → ℝ) ∈ Ui := hUi_sub ⟨fun j ↦ j.elim0, by simp⟩
      rw [pullbackAlongSmoothMap_comp hU hg_cont hg_cd hUi_open
        (contDiff_faceEmbed 0 i).contDiffOn (Set.mapsTo_preimage _ U) α h0]
    | succ m =>
      dsimp only [euclideanSimplexIntegral]
      refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x hx ↦ ?_
      rw [pullbackAlongSmoothMap_comp hU hg_cont hg_cd hUi_open
        (contDiff_faceEmbed (m + 1) i).contDiffOn (Set.mapsTo_preimage _ U) α (hUi_sub hx)]
  have hRHS_eq :
      simplexIntegral n M (k + 1) σ (globalExtDeriv n M k α) =
        euclideanSimplexIntegral (k + 1) (extDeriv η) := by
    rw [simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd (globalExtDeriv n M k α)]
    dsimp only [euclideanSimplexIntegral]
    refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (k + 1)) fun x hx ↦ ?_
    rw [extDeriv_pullbackAlongSmoothMap hU hg_cont hg_cd α (hsub hx)]
  simp_rw [hLHS_term]
  rw [hRHS_eq]
  exact euclidean_simplex_stokes hU hsub hη_cd

/-- **Holomorphic Functoriality of Simplex Integration**:
`∫_σ f^* α = ∫_{f_* σ} α` for EVERY holomorphic map `f : M₁ → M₂`! -/
theorem simplexIntegral_pullbackForm {n₁ n₂ k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    (σ : (SmoothSingularSet n₁ M₁) _⦋k⦌) (α : SmoothDifferentialForm n₂ M₂ k) :
    simplexIntegral n₁ M₁ k σ (pullbackForm f k α) =
      simplexIntegral n₂ M₂ k ((smoothSingularSetMap f).app (op ⦋k⦌) σ) α := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
  have hfg_cont : ContinuousOn (f.toFun ∘ g) U := f.contMDiff.continuous.comp_continuousOn hg_cont
  have hfg_cd : ∀ e₂ ∈ atlas (Fin n₂ → ℂ) M₂,
      ContDiffOn ℝ ∞ (e₂ ∘ (f.toFun ∘ g)) (U ∩ (f.toFun ∘ g) ⁻¹' e₂.source) := by
    intro e₂ he₂ x hx
    let e₁ := chartAt (Fin n₁ → ℂ) (g x)
    have he₁ : e₁ ∈ atlas (Fin n₁ → ℂ) M₁ := chart_mem_atlas _ _
    have hx1 : g x ∈ e₁.source := mem_chart_source _ _
    have hopen1 : IsOpen (U ∩ g ⁻¹' e₁.source) :=
      hg_cont.isOpen_inter_preimage hU e₁.open_source
    have hopen_mid : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)) :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.contMDiff.continuous)
    have hcd_f : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e₁.symm) (e₁ (g x)) :=
      (((f.contDiffOn_inCharts he₁ he₂).restrict_scalars ℝ).of_le (by simp)).contDiffAt
        (hopen_mid.mem_nhds ⟨e₁.map_source hx1, by simpa [e₁.left_inv hx1] using hx.2⟩)
    have hcd_g : ContDiffAt ℝ ∞ (e₁ ∘ g) x :=
      (hg_cd e₁ he₁).contDiffAt (hopen1.mem_nhds ⟨hx.1, hx1⟩)
    have hev : (e₂ ∘ f.toFun ∘ g) =ᶠ[𝓝 x] ((e₂ ∘ f.toFun ∘ e₁.symm) ∘ (e₁ ∘ g)) := by
      filter_upwards [hopen1.mem_nhds ⟨hx.1, hx1⟩] with y hy
      change e₂ (f.toFun (g y)) = e₂ (f.toFun (e₁.symm (e₁ (g y))))
      rw [e₁.left_inv hy.2]
    exact ((hcd_f.comp x hcd_g).congr_of_eventuallyEq hev).contDiffWithinAt
  rw [simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd (pullbackForm f k α),
    simplexIntegral_eq_of_ext ((smoothSingularSetMap f).app (op ⦋k⦌) σ) hU hsub hfg_cont
      (fun x hx ↦ congrArg f.toFun (hagree x hx)) hfg_cd α]
  cases k with
  | zero =>
    dsimp only [euclideanSimplexIntegral]
    have h0 : (0 : Fin 0 → ℝ) ∈ U := hsub ⟨fun j ↦ j.elim0, by simp⟩
    rw [pullbackAlongSmoothMap_pullbackForm f hU hg_cont hg_cd α h0]
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    refine setIntegral_congr_fun (measurableSet_stdEuclideanSimplex (m + 1)) fun x hx ↦ ?_
    rw [pullbackAlongSmoothMap_pullbackForm f hU hg_cont hg_cd α (hsub hx)]

/-- **Complex Conjugation Compatibility of Simplex Integration**: `∫_σ conj α = star (∫_σ α)`! -/
theorem simplexIntegral_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ : (SmoothSingularSet n M) _⦋k⦌) (α : SmoothDifferentialForm n M k) :
    simplexIntegral n M k σ (conjForm n M k α) = star (simplexIntegral n M k σ α) := by
  obtain ⟨U, g, hU, hsub, hg_cont, hagree, hg_cd⟩ := Subtype.property σ
  rw [simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd (conjForm n M k α),
    simplexIntegral_eq_of_ext σ hU hsub hg_cont hagree hg_cd α]
  cases k with
  | zero =>
    dsimp only [euclideanSimplexIntegral]
    exact pullbackAlongSmoothMap_conj U g α 0 Fin.elim0
  | succ m =>
    dsimp only [euclideanSimplexIntegral]
    have hint : IntegrableOn
        (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g α x (fun j ↦ Pi.single j (1 : ℝ)))
        (stdEuclideanSimplex (m + 1)) volume :=
      (((ContinuousAlternatingMap.apply ℝ (Fin (m + 1) → ℝ) ℂ
        (fun j ↦ Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
        (contDiffOn_pullbackAlongSmoothMap hU hg_cont hg_cd α)).continuousOn.mono
        hsub).integrableOn_compact (isCompact_stdEuclideanSimplex (m + 1))
    have hfun :
        (fun x ↦ pullbackAlongSmoothMap n M (m + 1) (m + 1) U g (conjForm n M (m + 1) α) x
          (fun j ↦ Pi.single j (1 : ℝ))) =
        fun x ↦ Complex.conjCLE.toContinuousLinearMap
          (pullbackAlongSmoothMap n M (m + 1) (m + 1) U g α x (fun j ↦ Pi.single j (1 : ℝ))) :=
      funext fun x ↦ pullbackAlongSmoothMap_conj U g α x _
    rw [hfun, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
    rfl

-- === BÖLÜM 4: Pürüzsüz Tekil Kohomoloji & Kanonik de Rham–Tekil Karşılaştırma Köprüsü ===

/-- Complex-valued smooth singular `k`-cochains on a complex manifold `M`. -/
abbrev SmoothSingularCochain (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Type u :=
  (SmoothSingularSet n M) _⦋k⦌ → ℂ

/-- Coboundary operator `d^k : C^k_{sm}(M, ℂ) →ₗ[ℂ] C^{k+1}_{sm}(M, ℂ)`:
`(d φ)(σ) = ∑ i : Fin (k + 2), (-1)^i * φ (δ_i σ)`. -/
def smoothSingularCoboundary (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    SmoothSingularCochain n M k →ₗ[ℂ] SmoothSingularCochain n M (k + 1) where
  toFun φ σ := ∑ i : Fin (k + 2), ((-1 : ℂ) ^ i.val) * φ ((SmoothSingularSet n M).δ i σ)
  map_add' φ ψ := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Nilpotency of the Smooth Singular Coboundary (`d^{k+1} ∘ d^k = 0`)**:
proved directly from the simplicial face identity `SimplexCategory.δ_comp_δ`! -/
theorem smoothSingularCoboundary_sq (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) (φ : SmoothSingularCochain n M k) :
    smoothSingularCoboundary n M (k + 1) (smoothSingularCoboundary n M k φ) = 0 := by
  funext τ
  dsimp [smoothSingularCoboundary]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p ↦ p.2.val < p.1.val)
  let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val)
  have hpart : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S₁ ∪ S₂ := by
    ext p; simp [S₁, S₂]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  rw [hpart, Finset.sum_union hdisj]
  -- Bijection `S₁ ↔ S₂` pairing `(j'.succ, i)` with `(i.castSucc, j')` (`i ≤ j'`):
  have hneg :
      ∑ p ∈ S₁, ((-1 : ℂ) ^ p.1.val) * (((-1 : ℂ) ^ p.2.val) *
          φ ((SmoothSingularSet n M).δ p.2 ((SmoothSingularSet n M).δ p.1 τ))) =
      -∑ q ∈ S₂, ((-1 : ℂ) ^ q.1.val) * (((-1 : ℂ) ^ q.2.val) *
          φ ((SmoothSingularSet n M).δ q.2 ((SmoothSingularSet n M).δ q.1 τ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S₁) ↦
        (p.2.castSucc, ⟨p.1.val - 1, by
          have h1 := (Finset.mem_filter.mp hp).2
          have h2 := p.1.isLt
          omega⟩))
      (fun p hp ↦ by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
        omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hv1 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg Fin.val h.2
        have hv2 : p₁.2 = p₂.2 := Fin.castSucc_injective _ h.1
        exact Prod.ext (Fin.ext (by omega)) hv2)
      (fun q hq ↦ by
        have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
        have hlt1 : q.1.val < k + 2 := lt_of_le_of_lt hle q.2.isLt
        refine ⟨(q.2.succ, ⟨q.1.val, hlt1⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
          omega
        · ext <;> simp)
      (fun p hp ↦ ?_)
    have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
    let j' : Fin (k + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
    have hp1 : p.1 = j'.succ := Fin.ext (by dsimp [j']; omega)
    have hle : p.2 ≤ j' := by change p.2.val ≤ p.1.val - 1; omega
    have hδ_id :
        (SmoothSingularSet n M).δ p.2 ((SmoothSingularSet n M).δ p.1 τ) =
          (SmoothSingularSet n M).δ j' ((SmoothSingularSet n M).δ p.2.castSucc τ) := by
      rw [hp1]
      change (SmoothSingularSet n M).map (SimplexCategory.δ p.2).op
          ((SmoothSingularSet n M).map (SimplexCategory.δ j'.succ).op τ) =
        (SmoothSingularSet n M).map (SimplexCategory.δ j').op
          ((SmoothSingularSet n M).map (SimplexCategory.δ p.2.castSucc).op τ)
      have h1 : (SmoothSingularSet n M).map (SimplexCategory.δ p.2).op
            ((SmoothSingularSet n M).map (SimplexCategory.δ j'.succ).op τ) =
          (SmoothSingularSet n M).map (SimplexCategory.δ p.2 ≫ SimplexCategory.δ j'.succ).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      have h2 : (SmoothSingularSet n M).map (SimplexCategory.δ j').op
            ((SmoothSingularSet n M).map (SimplexCategory.δ p.2.castSucc).op τ) =
          (SmoothSingularSet n M).map
            (SimplexCategory.δ j' ≫ SimplexCategory.δ p.2.castSucc).op τ := by
        simp [CategoryTheory.Functor.map_comp]
      rw [h1, h2, SimplexCategory.δ_comp_δ hle]
    rw [hδ_id]
    have hval : p.1.val = j'.val + 1 := by simp [hp1]
    change ((-1 : ℂ) ^ p.1.val) * (((-1 : ℂ) ^ p.2.val) *
        φ ((SmoothSingularSet n M).δ j' ((SmoothSingularSet n M).δ p.2.castSucc τ))) =
      -(((-1 : ℂ) ^ p.2.castSucc.val) * (((-1 : ℂ) ^ j'.val) *
        φ ((SmoothSingularSet n M).δ j' ((SmoothSingularSet n M).δ p.2.castSucc τ))))
    rw [hval, Fin.val_castSucc, pow_succ]
    ring
  rw [hneg, neg_add_cancel]

/-- Smooth singular `k`-cocycles `Z^k_{sm}(M, ℂ) = ker(d^k)`. -/
def SmoothSingularCocycles (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Submodule ℂ (SmoothSingularCochain n M k) :=
  LinearMap.ker (smoothSingularCoboundary n M k)

/-- Smooth singular `k`-coboundaries `B^k_{sm}(M, ℂ) ≤ Z^k_{sm}(M, ℂ)`. -/
def SmoothSingularCoboundaries (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Submodule ℂ (SmoothSingularCocycles n M k) :=
  match k with
  | 0 => ⊥
  | k + 1 =>
      (LinearMap.range (smoothSingularCoboundary n M k)).comap
        (SmoothSingularCocycles n M (k + 1)).subtype

/-- **Smooth Singular Cohomology `H^k_{sm}(M, ℂ) = Z^k_{sm}(M, ℂ) ⧸ B^k_{sm}(M, ℂ)`** of any
complex analytic manifold `M`! -/
abbrev SmoothSingularCohomology (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : Type u :=
  SmoothSingularCocycles n M k ⧸ SmoothSingularCoboundaries n M k

/-- Pullback of smooth singular cochains along a holomorphic map `f : M₁ → M₂`. -/
def smoothSingularCochainPullback {n₁ n₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) (k : ℕ) :
    SmoothSingularCochain n₂ M₂ k →ₗ[ℂ] SmoothSingularCochain n₁ M₁ k where
  toFun φ σ := φ ((smoothSingularSetMap f).app (op ⦋k⦌) σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smoothSingularCoboundary_pullback {n₁ n₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) (k : ℕ) (φ : SmoothSingularCochain n₂ M₂ k) :
    smoothSingularCoboundary n₁ M₁ k (smoothSingularCochainPullback f k φ) =
      smoothSingularCochainPullback f (k + 1) (smoothSingularCoboundary n₂ M₂ k φ) := by
  funext σ
  dsimp [smoothSingularCoboundary, smoothSingularCochainPullback]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : (smoothSingularSetMap f).app (op ⦋k⦌) ((SmoothSingularSet n₁ M₁).δ i σ) =
      (SmoothSingularSet n₂ M₂).δ i ((smoothSingularSetMap f).app (op ⦋k + 1⦌) σ) :=
    ConcreteCategory.congr_hom
      ((smoothSingularSetMap f).naturality (SimplexCategory.δ i).op).symm σ
  rw [hnat]

/-- Contravariant holomorphic pullback on smooth singular cohomology:
`f^* : H^k_{sm}(M₂, ℂ) →ₗ[ℂ] H^k_{sm}(M₁, ℂ)`. -/
def smoothSingularCohomologyPullback {n₁ n₂ : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) (k : ℕ) :
    SmoothSingularCohomology n₂ M₂ k →ₗ[ℂ] SmoothSingularCohomology n₁ M₁ k :=
  let onCyc : SmoothSingularCocycles n₂ M₂ k →ₗ[ℂ] SmoothSingularCohomology n₁ M₁ k :=
    { toFun := fun φ ↦ Submodule.Quotient.mk ⟨smoothSingularCochainPullback f k φ.val, by
        rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_pullback,
          show smoothSingularCoboundary n₂ M₂ k φ.val = 0 from φ.prop, map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ (SmoothSingularCoboundaries n₂ M₂ k) onCyc (by
    intro φ hφ
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [SmoothSingularCoboundaries, Submodule.mem_bot] at hφ
      subst hφ
      exact map_zero onCyc
    | succ k =>
      rcases hφ with ⟨ψ, hψ⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨smoothSingularCochainPullback f k ψ, by
        rw [smoothSingularCoboundary_pullback, hψ]; rfl⟩)

/-- Contravariant holomorphic pullback on de Rham cohomology:
`f^* : H^k_{dR}(M₂, ℂ) →ₗ[ℂ] H^k_{dR}(M₁, ℂ)`. -/
def deRhamCohomologyPullback {n₁ n₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) (k : ℕ) :
    DeRhamCohomology n₂ M₂ k →ₗ[ℂ] DeRhamCohomology n₁ M₁ k :=
  let onClosed : ClosedSmoothForms n₂ M₂ k →ₗ[ℂ] DeRhamCohomology n₁ M₁ k :=
    { toFun := fun α ↦ deRhamClass (pullbackForm f k α.val) (by
        rw [globalExtDeriv_pullbackForm, show globalExtDeriv n₂ M₂ k α.val = 0 from α.prop,
          map_zero])
      map_add' := fun _ _ ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (pullbackForm f k) _ _
      map_smul' := fun c _ ↦ by
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (pullbackForm f k) c _ }
  Submodule.liftQ (ExactSmoothForms n₂ M₂ k) onClosed (by
    intro α hα
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [ExactSmoothForms, Submodule.mem_bot] at hα
      subst hα
      exact map_zero onClosed
    | succ k =>
      rcases hα with ⟨η, hη⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨pullbackForm f k η, by rw [globalExtDeriv_pullbackForm, hη]; rfl⟩)

/-- Cochain-level de Rham integration morphism `Ω^k(M) →ₗ[ℂ] C^k_{sm}(M, ℂ)`. -/
def deRhamCochainMap (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    SmoothDifferentialForm n M k →ₗ[ℂ] SmoothSingularCochain n M k where
  toFun α σ := simplexIntegral n M k σ α
  map_add' α β := funext fun σ ↦ map_add (simplexIntegral n M k σ) α β
  map_smul' c α := funext fun σ ↦ map_smul (simplexIntegral n M k σ) c α

/-- Cochain-level Stokes identity: `d_{sm} (∫ α) = ∫ (d α)`. -/
theorem smoothSingularCoboundary_deRhamCochainMap {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) :
    smoothSingularCoboundary n M k (deRhamCochainMap n M k α) =
      deRhamCochainMap n M (k + 1) (globalExtDeriv n M k α) :=
  funext fun σ ↦ simplexIntegral_extDeriv σ α

/-- **THE CANONICAL DE RHAM–SMOOTH-SINGULAR COMPARISON MAP**:
`deRhamToSmoothSingular n M k : H^k_{dR}(M, ℂ) →ₗ[ℂ] H^k_{sm}(M, ℂ)`,
sending `[α]` to the smooth singular cocycle class `[σ ↦ ∫_σ α]` (well-defined by Global Manifold
Simplicial Stokes `simplexIntegral_extDeriv`)! -/
def deRhamToSmoothSingular (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    DeRhamCohomology n M k →ₗ[ℂ] SmoothSingularCohomology n M k :=
  let onClosed : ClosedSmoothForms n M k →ₗ[ℂ] SmoothSingularCohomology n M k :=
    { toFun := fun α ↦ Submodule.Quotient.mk ⟨deRhamCochainMap n M k α.val, by
        rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_deRhamCochainMap,
          show globalExtDeriv n M k α.val = 0 from α.prop, map_zero]⟩
      map_add' := fun α β ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (deRhamCochainMap n M k) α.val β.val
      map_smul' := fun c α ↦ by
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (deRhamCochainMap n M k) c α.val }
  Submodule.liftQ (ExactSmoothForms n M k) onClosed (by
    intro α hα
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [ExactSmoothForms, Submodule.mem_bot] at hα
      subst hα
      exact map_zero onClosed
    | succ k =>
      rcases hα with ⟨η, hη⟩
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨deRhamCochainMap n M k η, by
        rw [smoothSingularCoboundary_deRhamCochainMap, hη]; rfl⟩)

@[simp]
lemma deRhamToSmoothSingular_deRhamClass {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) (hα : globalExtDeriv n M k α = 0) :
    deRhamToSmoothSingular n M k (deRhamClass α hα) =
      Submodule.Quotient.mk ⟨deRhamCochainMap n M k α, by
        rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_deRhamCochainMap,
          hα, map_zero]⟩ :=
  rfl

/-- **Holomorphic Naturality of `deRhamToSmoothSingular`**:
`deRhamToSmoothSingular (f^* [α]) = f^* (deRhamToSmoothSingular [α])`! -/
theorem deRhamToSmoothSingular_pullback {n₁ n₂ k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂) (x : DeRhamCohomology n₂ M₂ k) :
    deRhamToSmoothSingular n₁ M₁ k (deRhamCohomologyPullback f k x) =
      smoothSingularCohomologyPullback f k (deRhamToSmoothSingular n₂ M₂ k x) := by
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective (ExactSmoothForms n₂ M₂ k) x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  funext σ
  exact simplexIntegral_pullbackForm f σ α

/-- Restriction of a rational singular cochain `C^k(M, ℚ)` to a complex smooth singular cochain
`C^k_{sm}(M, ℂ)` along `smoothToContSSet n M`. -/
def restrictCochainToSmooth (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) (φ : SingularCochain (TopCat.of M) k) : SmoothSingularCochain n M k :=
  fun σ ↦ ((φ ((smoothToContSSet n M).app (op ⦋k⦌) σ) : ℚ) : ℂ)

lemma restrictCochainToSmooth_add {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (φ ψ : SingularCochain (TopCat.of M) k) :
    restrictCochainToSmooth n M k (φ + ψ) =
      restrictCochainToSmooth n M k φ + restrictCochainToSmooth n M k ψ := by
  funext σ; simp [restrictCochainToSmooth]

lemma restrictCochainToSmooth_smul {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (q : ℚ) (φ : SingularCochain (TopCat.of M) k) :
    restrictCochainToSmooth n M k (q • φ) =
      (q : ℂ) • restrictCochainToSmooth n M k φ := by
  funext σ; simp [restrictCochainToSmooth]

lemma smoothSingularCoboundary_restrict {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (φ : SingularCochain (TopCat.of M) k) :
    smoothSingularCoboundary n M k (restrictCochainToSmooth n M k φ) =
      restrictCochainToSmooth n M (k + 1) (singularCoboundary (TopCat.of M) k φ) := by
  funext σ
  dsimp [smoothSingularCoboundary, restrictCochainToSmooth, singularCoboundary]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : (smoothToContSSet n M).app (op ⦋k⦌) ((SmoothSingularSet n M).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of M)).δ i ((smoothToContSSet n M).app (op ⦋k + 1⦌) σ) :=
    ConcreteCategory.congr_hom ((smoothToContSSet n M).naturality (SimplexCategory.δ i).op).symm σ
  rw [hnat]

/-- Restriction of a rational singular cohomology class `H^k_AW(M, ℚ)` to smooth singular
cohomology `H^k_{sm}(M, ℂ)`. -/
def singularGroupToSmoothSingularFun (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) (x : SingularCohomologyGroup (TopCat.of M) k) : SmoothSingularCohomology n M k :=
  Quotient.liftOn x
    (fun φ ↦ Submodule.Quotient.mk ⟨restrictCochainToSmooth n M k φ.val, by
      rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_restrict,
        show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
      funext σ; simp [restrictCochainToSmooth]⟩)
    (fun φ₁ φ₂ hrel ↦ by
      have hsub : φ₁ - φ₂ ∈ singularCoboundaries (TopCat.of M) k :=
        (Submodule.quotientRel_def (singularCoboundaries (TopCat.of M) k)).mp hrel
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      cases k with
      | zero =>
        rw [singularCoboundaries, Submodule.mem_bot] at hsub
        have hEq : φ₁ = φ₂ := sub_eq_zero.mp hsub
        subst hEq
        simp
      | succ k =>
        rcases hsub with ⟨ψ, hψ⟩
        refine ⟨restrictCochainToSmooth n M k ψ, ?_⟩
        rw [smoothSingularCoboundary_restrict, hψ]
        funext σ
        change (((φ₁.val - φ₂.val) _ : ℚ) : ℂ) = _
        simp [restrictCochainToSmooth])

lemma singularGroupToSmoothSingularFun_mk {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (φ : singularCocycles (TopCat.of M) k) :
    singularGroupToSmoothSingularFun n M k (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨restrictCochainToSmooth n M k φ.val, by
        rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_restrict,
          show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
        funext σ; simp [restrictCochainToSmooth]⟩ :=
  rfl

lemma singularGroupToSmoothSingularFun_add {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x y : SingularCohomologyGroup (TopCat.of M) k) :
    singularGroupToSmoothSingularFun n M k (x + y) =
      singularGroupToSmoothSingularFun n M k x + singularGroupToSmoothSingularFun n M k y := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) y
  rw [← Submodule.Quotient.mk_add, singularGroupToSmoothSingularFun_mk,
    singularGroupToSmoothSingularFun_mk, singularGroupToSmoothSingularFun_mk,
    ← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  exact restrictCochainToSmooth_add φ.val ψ.val

lemma singularGroupToSmoothSingularFun_smul {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (q : ℚ) (x : SingularCohomologyGroup (TopCat.of M) k) :
    singularGroupToSmoothSingularFun n M k (q • x) =
      (q : ℂ) • singularGroupToSmoothSingularFun n M k x := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) x
  rw [← Submodule.Quotient.mk_smul, singularGroupToSmoothSingularFun_mk,
    singularGroupToSmoothSingularFun_mk, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  exact restrictCochainToSmooth_smul q φ.val

/-- **THE CANONICAL SINGULAR-TO-SMOOTH-SINGULAR COMPARISON MAP**:
`singularToSmoothSingular n M k : ℂ ⊗_ℚ H^k_{sing}(M, ℚ) →ₗ[ℂ] H^k_{sm}(M, ℂ)`,
constructed via `TensorProduct.lift` from `singularCohomologyEquivRational` and
`smoothToContSSet`! -/
def singularToSmoothSingular (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    Complexification (RationalSingularCohomology (TopCat.of M) k) →ₗ[ℂ]
      SmoothSingularCohomology n M k :=
  letI modQ : Module ℚ (SmoothSingularCohomology n M k) :=
    { smul := fun q x ↦ (q : ℂ) • x
      one_smul := fun x ↦ by
        change ((1 : ℚ) : ℂ) • x = x
        rw [Rat.cast_one, one_smul]
      mul_smul := fun q₁ q₂ x ↦ by
        change ((q₁ * q₂ : ℚ) : ℂ) • x = (q₁ : ℂ) • (q₂ : ℂ) • x
        rw [Rat.cast_mul, mul_smul]
      smul_zero := fun q ↦ smul_zero (q : ℂ)
      smul_add := fun q x y ↦ smul_add (q : ℂ) x y
      add_smul := fun q₁ q₂ x ↦ by
        change ((q₁ + q₂ : ℚ) : ℂ) • x = (q₁ : ℂ) • x + (q₂ : ℂ) • x
        rw [Rat.cast_add, add_smul]
      zero_smul := fun x ↦ by
        change ((0 : ℚ) : ℂ) • x = 0
        rw [Rat.cast_zero, zero_smul] }
  let φQ : RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ] SmoothSingularCohomology n M k :=
    { toFun := fun α ↦
        singularGroupToSmoothSingularFun n M k
          ((singularCohomologyEquivRational (TopCat.of M) k).symm α)
      map_add' := fun α β ↦ by
        rw [map_add, singularGroupToSmoothSingularFun_add]
      map_smul' := fun q α ↦ by
        rw [map_smul, singularGroupToSmoothSingularFun_smul]
        rfl }
  let bilin : ℂ →ₗ[ℚ] RationalSingularCohomology (TopCat.of M) k →ₗ[ℚ]
      SmoothSingularCohomology n M k :=
    { toFun := fun c ↦
        { toFun := fun α ↦ c • φQ α
          map_add' := fun α β ↦ by rw [map_add, smul_add]
          map_smul' := fun q α ↦ by
            have hq : φQ (q • α) = (q : ℂ) • φQ α := φQ.map_smul' q α
            rw [hq]
            exact smul_comm c (q : ℂ) (φQ α) }
      map_add' := fun c₁ c₂ ↦ by
        apply LinearMap.ext
        intro α
        exact add_smul c₁ c₂ (φQ α)
      map_smul' := fun q c ↦ by
        apply LinearMap.ext
        intro α
        change (q • c) • φQ α = (q : ℂ) • (c • φQ α)
        rw [Algebra.smul_def, mul_smul]
        rfl }
  let lifted : Complexification (RationalSingularCohomology (TopCat.of M) k) →ₗ[ℚ]
      SmoothSingularCohomology n M k :=
    TensorProduct.lift bilin
  { toFun := lifted
    map_add' := fun x y ↦ map_add lifted x y
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      induction x using TensorProduct.inductionOn with
      | tmul a α =>
        have hsm : c • (a ⊗ₜ[ℚ] α) = (c * a) ⊗ₜ[ℚ] α := rfl
        rw [hsm]
        simp [lifted, bilin, mul_smul]
      | add x y hx hy =>
        rw [smul_add, map_add, map_add, smul_add, hx, hy] }

lemma singularToSmoothSingular_tmul {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (c : ℂ) (α : RationalSingularCohomology (TopCat.of M) k) :
    singularToSmoothSingular n M k (c ⊗ₜ[ℚ] α) =
      c • singularGroupToSmoothSingularFun n M k
        ((singularCohomologyEquivRational (TopCat.of M) k).symm α) := by
  simp [singularToSmoothSingular]

lemma singularToSmoothSingular_mk {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (c : ℂ) (φ : singularCocycles (TopCat.of M) k) :
    singularToSmoothSingular n M k
        (c ⊗ₜ[ℚ] singularCohomologyEquivRational (TopCat.of M) k (Submodule.Quotient.mk φ)) =
      c • Submodule.Quotient.mk ⟨restrictCochainToSmooth n M k φ.val, by
        rw [SmoothSingularCocycles, LinearMap.mem_ker, smoothSingularCoboundary_restrict,
          show singularCoboundary (TopCat.of M) k φ.val = 0 from φ.prop]
        funext σ; simp [restrictCochainToSmooth]⟩ := by
  rw [singularToSmoothSingular_tmul,
    (singularCohomologyEquivRational (TopCat.of M) k).symm_apply_apply,
    singularGroupToSmoothSingularFun_mk]

/-- **Holomorphic Naturality of `singularToSmoothSingular`**:
`singularToSmoothSingular (f^* x) = f^* (singularToSmoothSingular x)`! -/
theorem singularToSmoothSingular_pullback {n₁ n₂ k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin n₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n₂ → ℂ)) ω M₂]
    (f : HolomorphicMap n₁ n₂ M₁ M₂)
    (x : Complexification (RationalSingularCohomology (TopCat.of M₂) k)) :
    singularToSmoothSingular n₁ M₁ k
        (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
          (singularCohomologyPullback
            (TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩) k) x) =
      smoothSingularCohomologyPullback f k (singularToSmoothSingular n₂ M₂ k x) := by
  let fTop : TopCat.of M₁ ⟶ TopCat.of M₂ := TopCat.ofHom ⟨f.toFun, f.contMDiff.continuous⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c α =>
    obtain ⟨g, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M₂) k).surjective α
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M₂) k) g
    change singularToSmoothSingular n₁ M₁ k
        (c ⊗ₜ[ℚ] singularCohomologyPullback fTop k
          (singularCohomologyEquivRational (TopCat.of M₂) k (Submodule.Quotient.mk φ))) = _
    rw [← singularCohomologyEquivRational_pullback fTop k (Submodule.Quotient.mk φ),
      singularCohomologyGroupPullback_mk, singularToSmoothSingular_mk, singularToSmoothSingular_mk,
      map_smul]
    congr 1

/-- **Canonical Harmonic-to-Smooth-Singular Map**
`ℋ^k(M, g) →ₗ[ℂ] H^k_{sm}(M, ℂ)` (`deRhamToSmoothSingular ∘ harmonicToDeRham`)! -/
def harmonicToSmoothSingular {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) :
    HarmonicDeRhamForms g k →ₗ[ℂ] SmoothSingularCohomology n M k :=
  (deRhamToSmoothSingular n M k).comp (harmonicToDeRham g k)

-- === BÖLÜM 5A: Eşlenik Uyumu & Harmoniklerden Kanonik hodgePiece Köprüsü ===

/-- Pointwise complex conjugation on smooth singular `k`-cochains `C^k_{sm}(M, ℂ)`. -/
def smoothSingularCochainConj (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) : SmoothSingularCochain n M k →ₛₗ[starRingEnd ℂ] SmoothSingularCochain n M k where
  toFun φ σ := star (φ σ)
  map_add' φ ψ := funext fun σ ↦ star_add (φ σ) (ψ σ)
  map_smul' c φ := funext fun σ ↦ by
    change star (c * φ σ) = (starRingEnd ℂ c) * star (φ σ)
    exact star_mul' c (φ σ)

lemma smoothSingularCoboundary_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (φ : SmoothSingularCochain n M k) :
    smoothSingularCoboundary n M k (smoothSingularCochainConj n M k φ) =
      smoothSingularCochainConj n M (k + 1) (smoothSingularCoboundary n M k φ) := by
  funext σ
  dsimp [smoothSingularCoboundary, smoothSingularCochainConj]
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one]

/-- Antilinear complex conjugation on smooth singular cohomology
`H^k_{sm}(M, ℂ) →ₛₗ[starRingEnd ℂ] H^k_{sm}(M, ℂ)`. -/
def smoothSingularCohomologyConj (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (k : ℕ) :
    SmoothSingularCohomology n M k →ₛₗ[starRingEnd ℂ] SmoothSingularCohomology n M k :=
  let onCyc : SmoothSingularCocycles n M k →ₛₗ[starRingEnd ℂ] SmoothSingularCohomology n M k :=
    { toFun := fun φ ↦ Submodule.Quotient.mk ⟨smoothSingularCochainConj n M k φ.val, by
        change smoothSingularCoboundary n M k (smoothSingularCochainConj n M k φ.val) = 0
        rw [smoothSingularCoboundary_conj,
          show smoothSingularCoboundary n M k φ.val = 0 from φ.prop, map_zero]⟩
      map_add' := fun φ ψ ↦ by
        change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M k) =
          Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (smoothSingularCochainConj n M k) φ.val ψ.val
      map_smul' := fun c φ ↦ by
        change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M k) =
          (starRingEnd ℂ c) • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smulₛₗ (smoothSingularCochainConj n M k) c φ.val }
  Submodule.liftQ (SmoothSingularCoboundaries n M k) onCyc (by
    intro φ hφ
    rw [LinearMap.mem_ker]
    cases k with
    | zero =>
      rw [SmoothSingularCoboundaries, Submodule.mem_bot] at hφ
      subst hφ
      exact map_zero onCyc
    | succ k =>
      rcases hφ with ⟨ψ, hψ⟩
      change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M (k + 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨smoothSingularCochainConj n M k ψ, by
        rw [smoothSingularCoboundary_conj, hψ]; rfl⟩)

/-- **Conjugation Compatibility of `deRhamToSmoothSingular`**:
`deRhamToSmoothSingular [conjForm α] = conj (deRhamToSmoothSingular [α])`! -/
theorem deRhamToSmoothSingular_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (α : SmoothDifferentialForm n M k) (hα : globalExtDeriv n M k α = 0) :
    deRhamToSmoothSingular n M k
        (deRhamClass (conjForm n M k α) (by rw [globalExtDeriv_conjForm, hα, map_zero])) =
      smoothSingularCohomologyConj n M k (deRhamToSmoothSingular n M k (deRhamClass α hα)) := by
  change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M k) = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  funext σ
  exact simplexIntegral_conj σ α

/-- **Conjugation Compatibility of `singularToSmoothSingular`**:
`singularToSmoothSingular (complexificationConj x) = conj (singularToSmoothSingular x)`! -/
theorem singularToSmoothSingular_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (x : Complexification (RationalSingularCohomology (TopCat.of M) k)) :
    singularToSmoothSingular n M k (complexificationConj _ x) =
      smoothSingularCohomologyConj n M k (singularToSmoothSingular n M k x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c α =>
    obtain ⟨g, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) k).surjective α
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) k) g
    rw [complexificationConj_tmul, singularToSmoothSingular_mk, singularToSmoothSingular_mk,
      map_smulₛₗ]
    congr 1
    change (Submodule.Quotient.mk _ : SmoothSingularCohomology n M k) = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    funext σ
    change ((φ.val _ : ℚ) : ℂ) = star ((φ.val _ : ℚ) : ℂ)
    simp

/-- **Conjugation Compatibility of `harmonicToSmoothSingular`**! -/
theorem harmonicToSmoothSingular_conj {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (α : HarmonicDeRhamForms g k) :
    harmonicToSmoothSingular g k ⟨conjForm n M k α.val, conjForm_mem_harmonicDeRham g α.prop⟩ =
      smoothSingularCohomologyConj n M k (harmonicToSmoothSingular g k α) := by
  dsimp [harmonicToSmoothSingular, harmonicToDeRham]
  exact deRhamToSmoothSingular_conj α.val (harmonicDeRham_closed g α.prop)

/-- **Pure-`Prop` Harmonic–Singular Comparison Isomorphism Hypothesis**:
asserts ONLY that the two **100%-canonical `def`s** `harmonicToSmoothSingular g k` and
`singularToSmoothSingular n M k` are bijective (ZERO free linear maps!). -/
structure HarmonicSingularComparisonIso {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) : Prop where
  /-- `ℋ^k(M, g) →ₗ[ℂ] H^k_{sm}(M, ℂ)` is bijective (elliptic Hodge + smooth de Rham). -/
  harmonic_bijective : Function.Bijective (harmonicToSmoothSingular g k)
  /-- `ℂ ⊗_ℚ H^k_{sing}(M, ℚ) →ₗ[ℂ] H^k_{sm}(M, ℂ)` is bijective (Whitney smooth approx). -/
  singular_bijective : Function.Bijective (singularToSmoothSingular n M k)

/-- Canonical `ℂ`-linear isomorphism `ℋ^k(M, g) ≃ₗ[ℂ] ℂ ⊗_ℚ H^k_{sing}(M, ℚ)` obtained by
inverting `singularToSmoothSingular` along the comparison span! -/
def harmonicToComplexSingularEquiv {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k) :
    HarmonicDeRhamForms g k ≃ₗ[ℂ]
      Complexification (RationalSingularCohomology (TopCat.of M) k) :=
  (LinearEquiv.ofBijective (harmonicToSmoothSingular g k) h.harmonic_bijective).trans
    (LinearEquiv.ofBijective (singularToSmoothSingular n M k) h.singular_bijective).symm

/-- **Canonical `(r, k - r)` Hodge Piece from Harmonic `(r, k - r)`-Forms**:
transports `HarmonicBidegreeSubmodule g k` along `harmonicToComplexSingularEquiv g k h` into
`ℂ ⊗_ℚ H^k_{sing}(M, ℚ)`. -/
def canonicalHodgePieceOfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k) (r : ℤ) :
    Submodule ℂ (Complexification (RationalSingularCohomology (TopCat.of M) k)) :=
  if hr : 0 ≤ r ∧ r ≤ (k : ℤ) then
    (HarmonicBidegreeSubmodule g k ⟨r.toNat, by omega⟩).map
      (harmonicToComplexSingularEquiv g k h).toLinearMap
  else ⊥

/-- **Canonical Hodge Decomposition (`DirectSum.IsInternal`) from Harmonics**:
derived directly from Sub-phase 3D-1's `isInternal_harmonicBidegree`! -/
theorem canonicalHodgePieceOfHarmonics_isInternal {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k) :
    DirectSum.IsInternal (canonicalHodgePieceOfHarmonics g k h) := by
  let e := harmonicToComplexSingularEquiv g k h
  have hint := isInternal_harmonicBidegree g k
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
  constructor
  · intro r
    by_cases hr : 0 ≤ r ∧ r ≤ (k : ℤ)
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      dsimp only [canonicalHodgePieceOfHarmonics] at hx1
      rw [dite_eq_left_of_eq_true (eq_true hr), Submodule.mem_map] at hx1
      obtain ⟨α, hα, rfl⟩ := hx1
      have hsub : (⨆ (q : ℤ) (_ : q ≠ r), canonicalHodgePieceOfHarmonics g k h q) ≤
          (⨆ (j : Fin (k + 1)) (_ : j ≠ ⟨r.toNat, by omega⟩),
            HarmonicBidegreeSubmodule g k j).map e.toLinearMap := by
        refine iSup₂_le fun q hqr ↦ ?_
        by_cases hq : 0 ≤ q ∧ q ≤ (k : ℤ)
        · dsimp only [canonicalHodgePieceOfHarmonics]
          rw [dite_eq_left_of_eq_true (eq_true hq)]
          have hne : (⟨q.toNat, by omega⟩ : Fin (k + 1)) ≠ ⟨r.toNat, by omega⟩ := by
            intro hEq
            have hv := congrArg Fin.val hEq
            dsimp only at hv
            exact hqr (by omega)
          exact Submodule.map_mono (le_iSup₂_of_le ⟨q.toNat, by omega⟩ hne le_rfl)
        · dsimp only [canonicalHodgePieceOfHarmonics]
          rw [dite_eq_right_of_eq_false (eq_false hq)]
          exact bot_le
      have hx2' := hsub hx2
      rw [Submodule.mem_map] at hx2'
      obtain ⟨β, hβ, hβe⟩ := hx2'
      have hαβ : α = β := e.injective hβe.symm
      subst hαβ
      have hdisj := hint.1 ⟨r.toNat, by omega⟩
      rw [Submodule.disjoint_def] at hdisj
      have hα0 : α = 0 := hdisj α hα hβ
      rw [hα0, map_zero]
    · dsimp only [canonicalHodgePieceOfHarmonics]
      rw [dite_eq_right_of_eq_false (eq_false hr)]
      exact disjoint_bot_left
  · rw [eq_top_iff]
    intro x _
    have hmem : e.symm x ∈ (⨆ j : Fin (k + 1), HarmonicBidegreeSubmodule g k j) := by
      rw [hint.2]; trivial
    have hle : (⨆ j : Fin (k + 1), HarmonicBidegreeSubmodule g k j).map e.toLinearMap ≤
        ⨆ r : ℤ, canonicalHodgePieceOfHarmonics g k h r := by
      rw [Submodule.map_iSup]
      refine iSup_le fun j ↦ ?_
      have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ (k : ℤ) := by omega
      refine le_iSup_of_le (j.val : ℤ) ?_
      dsimp only [canonicalHodgePieceOfHarmonics]
      rw [dite_eq_left_of_eq_true (eq_true hj)]
      have hfin : (⟨(j.val : ℤ).toNat, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp)
      rw [hfin]
    have hx_map : x ∈ (⨆ j : Fin (k + 1), HarmonicBidegreeSubmodule g k j).map e.toLinearMap :=
      ⟨e.symm x, hmem, e.apply_symm_apply x⟩
    exact hle hx_map

/-- **Canonical Hodge Conjugation Symmetry (`conj(H^{r, k-r}) ⊆ H^{k-r, r}`) from Harmonics**:
derived directly from `conjForm_mem_harmonicBidegree`, `harmonicToSmoothSingular_conj`, and
`singularToSmoothSingular_conj`! -/
theorem canonicalHodgePieceOfHarmonics_symmetry {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k)
    (r : ℤ) (x : Complexification (RationalSingularCohomology (TopCat.of M) k))
    (hx : x ∈ canonicalHodgePieceOfHarmonics g k h r) :
    complexificationConj _ x ∈ canonicalHodgePieceOfHarmonics g k h ((k : ℤ) - r) := by
  by_cases hr : 0 ≤ r ∧ r ≤ (k : ℤ)
  · have hkr : 0 ≤ (k : ℤ) - r ∧ (k : ℤ) - r ≤ (k : ℤ) := by omega
    dsimp only [canonicalHodgePieceOfHarmonics] at hx ⊢
    rw [dite_eq_left_of_eq_true (eq_true hr), Submodule.mem_map] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    rw [dite_eq_left_of_eq_true (eq_true hkr), Submodule.mem_map]
    let αbar : HarmonicDeRhamForms g k :=
      ⟨conjForm n M k α.val, conjForm_mem_harmonicDeRham g α.prop⟩
    have hαbar_mem : αbar ∈ HarmonicBidegreeSubmodule g k ⟨((k : ℤ) - r).toNat, by omega⟩ := by
      have hEq : ((k : ℤ) - r).toNat = k - r.toNat := by omega
      change conjForm n M k α.val ∈ BidegreeForms n M k ((k : ℤ) - r).toNat
      rw [hEq]
      exact conjForm_mem_bidegreeForms (by omega : r.toNat ≤ k) hα
    refine ⟨αbar, hαbar_mem, ?_⟩
    apply h.singular_bijective.1
    rw [singularToSmoothSingular_conj]
    have h1 : singularToSmoothSingular n M k
        ((harmonicToComplexSingularEquiv g k h).toLinearMap αbar) =
        harmonicToSmoothSingular g k αbar := by
      dsimp [harmonicToComplexSingularEquiv]
      exact (LinearEquiv.ofBijective (singularToSmoothSingular n M k)
        h.singular_bijective).apply_symm_apply _
    have h2 : singularToSmoothSingular n M k
        ((harmonicToComplexSingularEquiv g k h).toLinearMap α) =
        harmonicToSmoothSingular g k α := by
      dsimp [harmonicToComplexSingularEquiv]
      exact (LinearEquiv.ofBijective (singularToSmoothSingular n M k)
        h.singular_bijective).apply_symm_apply _
    rw [h1, h2]
    exact harmonicToSmoothSingular_conj g α
  · dsimp only [canonicalHodgePieceOfHarmonics] at hx
    rw [dite_eq_right_of_eq_false (eq_false hr), Submodule.mem_bot] at hx
    subst hx
    simp

/-- **Canonical Complex-Singular-to-de-Rham Comparison Map from Harmonics**:
given `HarmonicSingularComparisonIso g k`, composes `harmonicToDeRham g k` with
`(harmonicToComplexSingularEquiv g k h).symm` to map
`ℂ ⊗_ℚ H^k_{sing}(M, ℚ) →ₗ[ℂ] H^k_{dR}(M, ℂ)` with ZERO free maps! -/
def complexSingularToDeRhamOfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k) :
    Complexification (RationalSingularCohomology (TopCat.of M) k) →ₗ[ℂ]
      DeRhamCohomology n M k :=
  (harmonicToDeRham g k).comp (harmonicToComplexSingularEquiv g k h).symm.toLinearMap

/-- Compatibility of `complexSingularToDeRhamOfHarmonics` with the comparison span:
`deRhamToSmoothSingular ∘ complexSingularToDeRhamOfHarmonics = singularToSmoothSingular`. -/
theorem deRhamToSmoothSingular_complexSingularToDeRhamOfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k)
    (x : Complexification (RationalSingularCohomology (TopCat.of M) k)) :
    deRhamToSmoothSingular n M k (complexSingularToDeRhamOfHarmonics g k h x) =
      singularToSmoothSingular n M k x := by
  change harmonicToSmoothSingular g k ((harmonicToComplexSingularEquiv g k h).symm x) =
    singularToSmoothSingular n M k x
  dsimp only [harmonicToComplexSingularEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply]
  exact (LinearEquiv.ofBijective (harmonicToSmoothSingular g k)
    h.harmonic_bijective).apply_symm_apply _

/-- Injectivity of `complexSingularToDeRhamOfHarmonics` (directly from `harmonicToDeRham_injective`
of Sub-phase 3C-2)! -/
theorem complexSingularToDeRhamOfHarmonics_injective {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ) (h : HarmonicSingularComparisonIso g k) :
    Function.Injective (complexSingularToDeRhamOfHarmonics g k h) :=
  (harmonicToDeRham_injective g).comp (harmonicToComplexSingularEquiv g k h).symm.injective

/-- **Canonical Pure `ℚ`-Hodge Structure Instantiation (`PureHodgeStructure k`)**:
given `HarmonicSingularComparisonIso g k` and finite-dimensionality of `H^k_{sing}(M, ℚ)`, the
analytic harmonic bidegree decomposition directly instantiates `HodgeConjecture.PureHodgeStructure`
of weight `k` on `RationalSingularCohomology (TopCat.of M) k`! -/
def canonicalPureHodgeStructureOfHarmonics {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (k : ℕ)
    [Module.Finite ℚ (RationalSingularCohomology (TopCat.of M) k)]
    (h : HarmonicSingularComparisonIso g k) :
    PureHodgeStructure (k : ℤ) where
  carrier := RationalSingularCohomology (TopCat.of M) k
  hodgePiece := canonicalHodgePieceOfHarmonics g k h
  isInternal := canonicalHodgePieceOfHarmonics_isInternal g k h
  hodgeSymmetry := canonicalHodgePieceOfHarmonics_symmetry g k h

/-- Every harmonic `(p, k - p)`-form maps into the canonical Hodge piece `H^{p, k - p}`! -/
theorem harmonicBidegree_mem_canonicalHodgePiece {n k p : ℕ} (hp : p ≤ k) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    [CompactSpace M] [T2Space M]
    (g : KahlerManifoldMetric n M) (h : HarmonicSingularComparisonIso g k)
    {α : SmoothDifferentialForm n M k} (hα : α ∈ HarmonicBidegreeForms g k p) :
    harmonicToComplexSingularEquiv g k h ⟨α, hα.1⟩ ∈
      canonicalHodgePieceOfHarmonics g k h (p : ℤ) := by
  have hpz : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ (k : ℤ) := by omega
  dsimp only [canonicalHodgePieceOfHarmonics]
  rw [dite_eq_left_of_eq_true (eq_true hpz), Submodule.mem_map]
  exact ⟨⟨α, hα.1⟩, hα.2, rfl⟩

/-- Every Fubini–Study power `ω_FS^m` (`m ≤ N`) on `ℙ^N_ℂ(ℂ)` maps into the canonical `(m, m)`
Hodge piece `canonicalHodgePieceOfHarmonics ... (2 * m) m`! -/
theorem fubiniStudyPower_mem_canonicalHodgePiece {N m : ℕ} (hm : m ≤ N)
    (h : HarmonicSingularComparisonIso (fubiniStudyKahlerMetric.{u} N) (2 * m)) :
    harmonicToComplexSingularEquiv (fubiniStudyKahlerMetric.{u} N) (2 * m) h
        ⟨fubiniStudyPower.{u} N m, fubiniStudyPower_harmonic.{u} hm⟩ ∈
      canonicalHodgePieceOfHarmonics (fubiniStudyKahlerMetric.{u} N) (2 * m) h (m : ℤ) :=
  harmonicBidegree_mem_canonicalHodgePiece (by omega) (fubiniStudyKahlerMetric.{u} N) h
    (harmonicBidegree_fubiniStudyPower.{u} hm)

-- === BÖLÜM 5B: Spec ℂ ≅ ℙ⁰_ℂ Üzerinde Tam İzomorfizma & DeRhamSingularTopBridge ===

/-- `ComplexPoints (projSpaceToSpecC.{u} 0)` has a unique point (`ℙ⁰_ℂ(ℂ) ≅ {*}`). -/
@[instance_reducible]
def projSpaceZeroUnique : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) where
  default := cpnToProjComplexPoints.{u} 0
    (Projectivization.mk ℂ (fun _ : Fin 1 ↦ (1 : ℂ)) (fun h ↦ one_ne_zero (congrFun h 0)))
  uniq x := by
    apply (projSpaceCanonicalHomeomorph.{u} 0).injective
    let y := projSpaceCanonicalHomeomorph.{u} 0 x
    change y = _
    have hy : y = Projectivization.mk ℂ (fun _ : Fin 1 ↦ (1 : ℂ))
        (fun h ↦ one_ne_zero (congrFun h 0)) := by
      induction y using Projectivization.ind with
      | _ v hv =>
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨v 0, funext fun j ↦ ?_⟩
        fin_cases j
        simp
    rw [hy]
    exact ((projSpaceCanonicalHomeomorph.{u} 0).apply_symm_apply _).symm

private lemma sum_neg_one_pow_fin (n : ℕ) :
    ∑ i : Fin n, ((-1 : ℂ) ^ i.val) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · have hnot : ¬ Even (m + 1) := by
        rcases hm with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
      simp [hm, hnot, hm.neg_one_pow]
    · have hev : Even (m + 1) := by
        rw [Nat.not_even_iff_odd] at hm; exact hm.add_one
      have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      simp [hm, hev, hodd.neg_one_pow]

open Classical in
/-- Constant `0`-form with value `c : ℂ` on a `0`-dimensional complex manifold `M`. -/
def constZeroForm0 (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    (c : ℂ) : SmoothDifferentialForm 0 M 0 where
  inChart e _ w :=
    if w ∈ e.target then ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℂ) (Fin 0) c else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e _ := by
    refine (contDiffOn_const (c :=
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℂ) (Fin 0) c)).congr fun w hw ↦ ?_
    simp [hw]
  pullback_compat e₁ _ e₂ _ w hw := by
    have hw1 : w ∈ e₁.target := hw.1
    have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
    simp only [hw1, hw2, ↓reduceIte]
    ext v
    rfl

lemma smoothDifferentialForm_zero_subsingleton_succ (M : Type*)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    (k : ℕ) : Subsingleton (SmoothDifferentialForm 0 M (k + 1)) := by
  constructor
  intro α β
  ext e he w v
  have hv0 : v 0 = 0 := Subsingleton.elim (v 0) 0
  have hα : α.inChart e he w v = 0 :=
    (α.inChart e he w).toAlternatingMap.map_coord_zero (0 : Fin (k + 1)) hv0
  have hβ : β.inChart e he w v = 0 :=
    (β.inChart e he w).toAlternatingMap.map_coord_zero (0 : Fin (k + 1)) hv0
  exact hα.trans hβ.symm

lemma smoothDifferentialForm_zero_eq_const {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [Unique M] (α : SmoothDifferentialForm 0 M 0) :
    α = constZeroForm0 M
      (α.inChart (chartAt (Fin 0 → ℂ) default) (chart_mem_atlas _ _) 0 Fin.elim0) := by
  let e₀ := chartAt (Fin 0 → ℂ) (default : M)
  have he₀ : e₀ ∈ atlas (Fin 0 → ℂ) M := chart_mem_atlas _ _
  ext e he w v
  by_cases hw : w ∈ e.target
  · have hdef : (default : M) ∈ e.source := by
      have hmem := e.map_target hw
      rwa [Subsingleton.elim (e.symm w) (default : M)] at hmem
    have htr : (0 : Fin 0 → ℂ) ∈ (e₀.symm.trans e).source := by
      refine ⟨?_, ?_⟩
      · have h0 : e₀ default = 0 := Subsingleton.elim _ _
        rw [← h0]; exact e₀.map_source (mem_chart_source _ _)
      · change e₀.symm 0 ∈ e.source
        rwa [Subsingleton.elim (e₀.symm 0) (default : M)]
    have hcompat := α.pullback_compat e₀ he₀ e he 0 htr
    have hval := congrArg (fun η ↦ η v) hcompat
    have hw0 : w = (e₀.symm.trans e) 0 := Subsingleton.elim _ _
    have hv0 : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hw0]
    simp only [constZeroForm0, hw0 ▸ hw, ↓reduceIte,
      ContinuousAlternatingMap.constOfIsEmpty_apply]
    have hcomp :
        ((α.inChart e he ((e₀.symm.trans e) 0)).compContinuousLinearMap
            (fderiv ℝ (e₀.symm.trans e) 0)) v =
          α.inChart e he ((e₀.symm.trans e) 0) v := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; exact Subsingleton.elim _ _
    rw [← hcomp, hval, hv0]
  · rw [α.zero_outside e he w hw]
    simp [constZeroForm0, hw]

lemma unique_smoothSingularSet_of_unique (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [Unique M] (k : ℕ) :
    Nonempty (Unique ((SmoothSingularSet 0 M) _⦋k⦌)) := by
  let σ₀ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).symm ⟨fun _ ↦ default, continuous_const⟩
  have hsm : IsSmoothSimplex 0 M k σ₀ := by
    refine ⟨Set.univ, fun _ ↦ default, isOpen_univ, Set.subset_univ _, continuousOn_const,
      fun x hx ↦ ?_, fun e _ ↦ contDiffOn_const⟩
    exact Subsingleton.elim _ _
  refine ⟨⟨⟨⟨σ₀, hsm⟩⟩, fun τ ↦ ?_⟩⟩
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).injective
  ext x
  exact Subsingleton.elim _ _

lemma smoothSingularCohomology_subsingleton_succ_of_unique (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [Unique M] (m : ℕ) :
    Subsingleton (SmoothSingularCohomology 0 M (m + 1)) := by
  have : Unique ((SmoothSingularSet 0 M) _⦋m⦌) :=
    (unique_smoothSingularSet_of_unique M m).some
  have : Unique ((SmoothSingularSet 0 M) _⦋m + 1⦌) :=
    (unique_smoothSingularSet_of_unique M (m + 1)).some
  have : Unique ((SmoothSingularSet 0 M) _⦋m + 2⦌) :=
    (unique_smoothSingularSet_of_unique M (m + 2)).some
  constructor
  intro x y
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (SmoothSingularCoboundaries 0 M (m + 1)) x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (SmoothSingularCoboundaries 0 M (m + 1)) y
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  by_cases hm : Even m
  · -- `m` even ⟹ `m + 1` odd ⟹ `d^{m+1}` is multiplication by `1`, so every cocycle is `0`!
    have hker : ∀ χ : SmoothSingularCocycles 0 M (m + 1), χ.val = 0 := by
      intro χ
      funext σ
      have h0 := congrFun (show smoothSingularCoboundary 0 M (m + 1) χ.val = 0 from χ.prop) default
      dsimp [smoothSingularCoboundary] at h0
      have hconst : ∀ i : Fin (m + 3),
          χ.val ((SmoothSingularSet 0 M).δ i default) = χ.val σ := fun i ↦
        congrArg χ.val (Subsingleton.elim _ _)
      simp_rw [hconst, ← Finset.sum_mul, sum_neg_one_pow_fin] at h0
      have hnot : ¬ Even (m + 3) := by rcases hm with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
      simpa [hnot] using h0
    have hEq : φ - ψ = 0 := Subtype.ext (by rw [hker (φ - ψ)]; rfl)
    rw [hEq]
    exact Submodule.zero_mem _
  · -- `m` odd ⟹ `m + 2` odd ⟹ `d^m` is multiplication by `1`, so every cocycle is a coboundary!
    refine ⟨fun _ ↦ (φ.val - ψ.val) default, ?_⟩
    funext σ
    dsimp [smoothSingularCoboundary]
    rw [← Finset.sum_mul, sum_neg_one_pow_fin]
    have hnot : ¬ Even (m + 2) := by
      rw [Nat.not_even_iff_odd] at hm
      rcases hm with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
    simp only [hnot, ↓reduceIte, one_mul]
    exact congrArg (φ.val - ψ.val) (Subsingleton.elim default σ)

/-- **Full de Rham–Smooth-Singular Isomorphism on `0`-Dimensional Point Manifolds
(`Spec ℂ ≅ ℙ⁰_ℂ`)**: `deRhamToSmoothSingular 0 M k` is **bijective for EVERY degree `k : ℕ`**! -/
theorem deRhamToSmoothSingular_bijective_of_unique (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [Unique M] (k : ℕ) :
    Function.Bijective (deRhamToSmoothSingular 0 M k) := by
  cases k with
  | zero =>
    have : Unique ((SmoothSingularSet 0 M) _⦋0⦌) :=
      (unique_smoothSingularSet_of_unique M 0).some
    have : Unique ((SmoothSingularSet 0 M) _⦋1⦌) :=
      (unique_smoothSingularSet_of_unique M 1).some
    have : Subsingleton (SmoothDifferentialForm 0 M 1) :=
      smoothDifferentialForm_zero_subsingleton_succ M 0
    have heval_const : ∀ c : ℂ,
        simplexIntegral 0 M 0 default (constZeroForm0 M c) = c := by
      intro c
      have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
      have hagree : ∀ (x : Fin 0 → ℝ) (hx : x ∈ stdEuclideanSimplex 0),
          (default : M) = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)
            (Subtype.val (default : (SmoothSingularSet 0 M) _⦋0⦌)))
            (simplexEmbedToStd 0 ⟨x, hx⟩) :=
        fun _ _ ↦ Subsingleton.elim _ _
      rw [simplexIntegral_eq_of_ext default isOpen_univ (Set.subset_univ _) continuousOn_const
        hagree (fun _ _ ↦ contDiffOn_const)]
      dsimp only [euclideanSimplexIntegral]
      let e₀ := chartAt (Fin 0 → ℂ) (default : M)
      have he₀ : e₀ ∈ atlas (Fin 0 → ℂ) M := chart_mem_atlas _ _
      have hmem : (default : M) ∈ e₀.source := mem_chart_source _ _
      rw [pullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
        (fun _ _ ↦ contDiffOn_const) (constZeroForm0 M c) he₀ (Set.mem_univ 0) hmem]
      simp [constZeroForm0, e₀.map_source hmem]
    constructor
    · intro x y hxy
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective (ExactSmoothForms 0 M 0) x
      obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective (ExactSmoothForms 0 M 0) y
      have hα' : globalExtDeriv 0 M 0 α = 0 := hα
      have hβ' : globalExtDeriv 0 M 0 β = 0 := hβ
      change deRhamToSmoothSingular 0 M 0 (deRhamClass α hα') =
        deRhamToSmoothSingular 0 M 0 (deRhamClass β hβ') at hxy
      rw [deRhamToSmoothSingular_deRhamClass, deRhamToSmoothSingular_deRhamClass,
        Submodule.Quotient.eq] at hxy
      rw [SmoothSingularCoboundaries, Submodule.mem_bot, sub_eq_zero] at hxy
      have hσ := congrFun (congrArg Subtype.val hxy) (default : (SmoothSingularSet 0 M) _⦋0⦌)
      have hαc := smoothDifferentialForm_zero_eq_const α
      have hβc := smoothDifferentialForm_zero_eq_const β
      change simplexIntegral 0 M 0 default α = simplexIntegral 0 M 0 default β at hσ
      rw [hαc, hβc, heval_const, heval_const] at hσ
      have hαβ : α = β := by rw [hαc, hβc, hσ]
      congr 1; exact Subtype.ext hαβ
    · intro y
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (SmoothSingularCoboundaries 0 M 0) y
      let c : ℂ := φ.val default
      refine ⟨deRhamClass (constZeroForm0 M c) (Subsingleton.elim _ _), ?_⟩
      rw [deRhamToSmoothSingular_deRhamClass]
      congr 1
      apply Subtype.ext
      funext σ
      have hσ : σ = default := Subsingleton.elim σ default
      subst hσ
      exact heval_const c
  | succ m =>
    have : Subsingleton (SmoothDifferentialForm 0 M (m + 1)) :=
      smoothDifferentialForm_zero_subsingleton_succ M m
    have : Subsingleton (DeRhamCohomology 0 M (m + 1)) :=
      ⟨fun x y ↦ by
        obtain ⟨⟨α, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨⟨β, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        congr 1; exact Subtype.ext (Subsingleton.elim α β)⟩
    have : Subsingleton (SmoothSingularCohomology 0 M (m + 1)) :=
      smoothSingularCohomology_subsingleton_succ_of_unique M m
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Full Singular–Smooth-Singular Isomorphism on `0`-Dimensional Point Manifolds
(`Spec ℂ ≅ ℙ⁰_ℂ`)**: `singularToSmoothSingular 0 M k` is **bijective for EVERY degree `k : ℕ`**! -/
theorem singularToSmoothSingular_bijective_of_unique (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [Unique M] (k : ℕ) :
    Function.Bijective (singularToSmoothSingular 0 M k) := by
  cases k with
  | zero =>
    have : Unique ((SmoothSingularSet 0 M) _⦋0⦌) :=
      (unique_smoothSingularSet_of_unique M 0).some
    let σ₀ : (SmoothSingularSet 0 M) _⦋0⦌ := default
    let φ1 : singularCocycles (TopCat.of M) 0 :=
      ⟨singularCochainOne (TopCat.of M), by
        rw [singularCocycles, LinearMap.mem_ker]; exact singularCoboundary_one (TopCat.of M)⟩
    let u₀ : RationalSingularCohomology (TopCat.of M) 0 :=
      singularCohomologyEquivRational (TopCat.of M) 0 (Submodule.Quotient.mk φ1)
    have hbasis : ∀ α : RationalSingularCohomology (TopCat.of M) 0,
        ∃ q : ℚ, α = q • u₀ := by
      intro α
      obtain ⟨g, rfl⟩ := (singularCohomologyEquivRational (TopCat.of M) 0).surjective α
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective (singularCoboundaries (TopCat.of M) 0) g
      refine ⟨ψ.val ((smoothToContSSet 0 M).app (op ⦋0⦌) σ₀), ?_⟩
      rw [← map_smul]
      congr 1
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      funext τ
      have hτ : τ = (smoothToContSSet 0 M).app (op ⦋0⦌) σ₀ := by
        apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)).injective
        ext x; exact Subsingleton.elim _ _
      rw [hτ]
      simp [φ1, singularCochainOne]
    have h_img_u0 :
        singularToSmoothSingular 0 M 0 ((1 : ℂ) ⊗ₜ[ℚ] u₀) =
          Submodule.Quotient.mk ⟨fun _ ↦ (1 : ℂ), by
            rw [SmoothSingularCocycles, LinearMap.mem_ker]
            have : Unique ((SmoothSingularSet 0 M) _⦋1⦌) :=
              (unique_smoothSingularSet_of_unique M 1).some
            funext τ
            dsimp [smoothSingularCoboundary]
            rw [Fin.sum_univ_two]; norm_num⟩ := by
      rw [singularToSmoothSingular_mk, one_smul]
      congr 1; apply Subtype.ext; funext σ; simp [restrictCochainToSmooth, φ1, singularCochainOne]
    have h_every : ∀ x : Complexification (RationalSingularCohomology (TopCat.of M) 0),
        ∃ c : ℂ, x = c ⊗ₜ[ℚ] u₀ := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a α =>
        obtain ⟨q, rfl⟩ := hbasis α
        refine ⟨a * (q : ℂ), ?_⟩
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        rfl
      | add x y hx hy =>
        obtain ⟨cx, rfl⟩ := hx
        obtain ⟨cy, rfl⟩ := hy
        exact ⟨cx + cy, (TensorProduct.add_tmul cx cy u₀).symm⟩
    constructor
    · intro x y hxy
      obtain ⟨cx, rfl⟩ := h_every x
      obtain ⟨cy, rfl⟩ := h_every y
      have hcx : singularToSmoothSingular 0 M 0 (cx ⊗ₜ[ℚ] u₀) =
          cx • singularToSmoothSingular 0 M 0 ((1 : ℂ) ⊗ₜ[ℚ] u₀) := by
        rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']
      have hcy : singularToSmoothSingular 0 M 0 (cy ⊗ₜ[ℚ] u₀) =
          cy • singularToSmoothSingular 0 M 0 ((1 : ℂ) ⊗ₜ[ℚ] u₀) := by
        rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']
      rw [hcx, hcy, h_img_u0, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq, SmoothSingularCoboundaries, Submodule.mem_bot, sub_eq_zero] at hxy
      have hval := congrFun (congrArg Subtype.val hxy) σ₀
      have hcxcy : cx = cy := by
        simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_one] using hval
      rw [hcxcy]
    · intro y
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective (SmoothSingularCoboundaries 0 M 0) y
      refine ⟨(φ.val σ₀) ⊗ₜ[ℚ] u₀, ?_⟩
      have hsc : (φ.val σ₀) ⊗ₜ[ℚ] u₀ = (φ.val σ₀) • ((1 : ℂ) ⊗ₜ[ℚ] u₀) := by
        simp [TensorProduct.smul_tmul']
      rw [hsc, map_smul, h_img_u0, ← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext; funext σ
      have hσ : σ = σ₀ := Subsingleton.elim σ σ₀
      subst hσ; simp
  | succ m =>
    have : Subsingleton (SmoothSingularCohomology 0 M (m + 1)) :=
      smoothSingularCohomology_subsingleton_succ_of_unique M m
    have hhom : TopCat.of M ≅ pointTop.{u} :=
      { hom := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
        inv := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
        hom_inv_id := by
          apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _
        inv_hom_id := by
          apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _ }
    have hsub_pt : Subsingleton (RationalSingularCohomology pointTop.{u} (m + 1)) :=
      pointCohom_subsingleton_of_ne_zero.{u} (Nat.succ_ne_zero m)
    have hsub_M : Subsingleton (RationalSingularCohomology (TopCat.of M) (m + 1)) := by
      constructor
      intro a b
      have h1 : singularCohomologyPullback hhom.inv (m + 1) a =
          singularCohomologyPullback hhom.inv (m + 1) b := Subsingleton.elim _ _
      have h2 := congrArg (singularCohomologyPullback hhom.hom (m + 1)) h1
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyPullback_comp,
        hhom.hom_inv_id, singularCohomologyPullback_id, LinearMap.id_apply,
        LinearMap.id_apply] at h2
      exact h2
    have : Subsingleton (Complexification (RationalSingularCohomology (TopCat.of M) (m + 1))) := by
      constructor
      intro x y
      have hx : x = 0 := by
        induction x using TensorProduct.inductionOn with
        | tmul c α => rw [Subsingleton.elim α 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      have hy : y = 0 := by
        induction y using TensorProduct.inductionOn with
        | tmul c α => rw [Subsingleton.elim α 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact hx.trans hy.symm
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Unconditional `HarmonicSingularComparisonIso` on `Spec ℂ ≅ ℙ⁰_ℂ` for ALL Degrees `k : ℕ`**! -/
theorem specComplexHarmonicSingularComparisonIso (k : ℕ) :
    HarmonicSingularComparisonIso (fubiniStudyKahlerMetric.{u} 0) k := by
  let _ : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) := projSpaceZeroUnique.{u}
  refine ⟨?_, singularToSmoothSingular_bijective_of_unique _ k⟩
  have hbij_dR := deRhamToSmoothSingular_bijective_of_unique
    (ComplexPoints (projSpaceToSpecC.{u} 0)) k
  have hbij_h : Function.Bijective (harmonicToDeRham (fubiniStudyKahlerMetric.{u} 0) k) := by
    refine ⟨harmonicToDeRham_injective (fubiniStudyKahlerMetric.{u} 0), ?_⟩
    cases k with
    | zero =>
      intro x
      obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have : Subsingleton (SmoothDifferentialForm 0 (ComplexPoints (projSpaceToSpecC.{u} 0)) 1) :=
        smoothDifferentialForm_zero_subsingleton_succ _ 0
      have hharm : α ∈ HarmonicDeRhamForms (fubiniStudyKahlerMetric.{u} 0) 0 := by
        rw [HarmonicDeRhamForms, LinearMap.mem_ker, harmonicDeRham_zero_iff]
        exact Subsingleton.elim _ _
      exact ⟨⟨α, hharm⟩, rfl⟩
    | succ m =>
      intro x
      have : Subsingleton (SmoothDifferentialForm 0
          (ComplexPoints (projSpaceToSpecC.{u} 0)) (m + 1)) :=
        smoothDifferentialForm_zero_subsingleton_succ _ m
      refine ⟨0, ?_⟩
      obtain ⟨⟨α, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; exact Subtype.ext (Subsingleton.elim _ _)
  exact hbij_dR.comp hbij_h

/-- On a `0`-dimensional unique compact manifold `M`, `smoothManifoldIntegral 0 M α` equals the
exact evaluation `α(pt)`! -/
theorem smoothManifoldIntegral_zero_eq_eval {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M] [IsManifold (𝓘(ℂ, Fin 0 → ℂ)) ω M]
    [CompactSpace M] [T2Space M] [Unique M] (α : SmoothDifferentialForm 0 M 0) :
    smoothManifoldIntegral 0 M α =
      α.inChart (chartAt (Fin 0 → ℂ) default) (chart_mem_atlas _ _) 0 Fin.elim0 := by
  let c : ℂ := α.inChart (chartAt (Fin 0 → ℂ) default) (chart_mem_atlas _ _) 0 Fin.elim0
  have hα : α = constZeroForm0 M c := smoothDifferentialForm_zero_eq_const α
  rw [hα]
  have hrhs : (constZeroForm0 M c).inChart (chartAt (Fin 0 → ℂ) default)
      (chart_mem_atlas _ _) 0 Fin.elim0 = c := by
    have h0 : (0 : Fin 0 → ℂ) ∈ (chartAt (Fin 0 → ℂ) (default : M)).target := by
      have hm := (chartAt (Fin 0 → ℂ) (default : M)).map_source (mem_chart_source _ _)
      rwa [Subsingleton.elim (chartAt (Fin 0 → ℂ) (default : M) default) (0 : Fin 0 → ℂ)] at hm
    simp only [constZeroForm0, h0, ↓reduceIte, ContinuousAlternatingMap.constOfIsEmpty_apply]
  rw [hrhs]
  let P := (exists_finiteChartPartitionOfUnity 0 M).some
  change ∑ i : Fin P.count, chartIntegral (P.chart i) (P.chart_mem i)
      (cinfSmulFun (P.func i) (P.contDiffOn_chart i) ((constZeroForm0 M c).toCInf 0)) = c
  have hterm : ∀ i : Fin P.count,
      chartIntegral (P.chart i) (P.chart_mem i)
        (cinfSmulFun (P.func i) (P.contDiffOn_chart i) ((constZeroForm0 M c).toCInf 0)) =
        ((P.func i default : ℝ) : ℂ) * c := by
    intro i
    dsimp only [chartIntegral]
    by_cases h0 : (0 : Fin 0 → ℂ) ∈ (P.chart i).target
    · have huniv : (P.chart i).target = Set.univ := by
        ext w
        constructor
        · intro _; trivial
        · intro _; rwa [Subsingleton.elim w (0 : Fin 0 → ℂ)]
      rw [huniv]
      have hfn : (fun w : Fin 0 → ℂ ↦
          (cinfSmulFun (P.func i) (P.contDiffOn_chart i) ((constZeroForm0 M c).toCInf 0)).inChart
            (P.chart i) (P.chart_mem i) w (stdRealBasis 0)) =
          fun _ ↦ ((P.func i default : ℝ) : ℂ) * c := by
        funext w
        have hw0 : w ∈ (P.chart i).target := by rw [huniv]; trivial
        rw [cinfSmulFun_inChart_of_mem _ _ _ (P.chart_mem i) hw0]
        have hpt : (P.chart i).symm w = default := Subsingleton.elim _ _
        rw [hpt]
        simp only [constZeroForm0, SmoothDifferentialForm.toCInf, LinearMap.coe_mk, AddHom.coe_mk,
          hw0, ↓reduceIte, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul]
      rw [hfn, MeasureTheory.setIntegral_const]
      have hvol : (volume (Set.univ : Set (Fin 0 → ℂ))).toReal = 1 := by
        have hv : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
          change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℂ)) Set.univ = 1
          rw [Measure.pi_univ]
          simp
        rw [hv, ENNReal.toReal_one]
      rw [Measure.real_def, hvol, one_smul]
    · have hemp : (P.chart i).target = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false]
        rwa [Subsingleton.elim w (0 : Fin 0 → ℂ)]
      have hsrc : (default : M) ∉ (P.chart i).source := fun hs ↦ by
        have ht := (P.chart i).map_source hs
        rw [hemp] at ht; exact ht
      have hfi0 : P.func i default = 0 := by
        by_contra hne
        exact hsrc (P.tsupport_subset i (subset_tsupport (P.func i) hne))
      rw [hemp, MeasureTheory.setIntegral_empty, hfi0, Complex.ofReal_zero, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hsum : ∑ i : Fin P.count, ((P.func i default : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, P.sum_eq_one default, Complex.ofReal_one]
  rw [hsum, one_mul]

/-- Calibration identity on `pointTop`:
`pointCohom0LinearEquiv (rationalSingularCupUnit pointTop) = 1`. -/
lemma pointCohom0LinearEquiv_cupUnit :
    pointCohom0LinearEquiv.{u} (rationalSingularCupUnit pointTop.{u}) = 1 := by
  let σ₀ : (TopCat.toSSet.obj pointTop.{u}) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv pointTop.{u} (op ⦋0⦌)).symm ⟨fun _ ↦ default, continuous_const⟩
  let C0 := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    RatCoeffObj.{u}).obj pointTop.{u}
  let SC := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) 0).obj C0
  let x₀ : (SC.X₂ : Type u) :=
    ((TopCat.toSSet.obj pointTop.{u}).ιChainComplex (R := RatCoeffObj.{u}) σ₀).hom (ULift.up 1)
  have hx₀_ker : x₀ ∈ LinearMap.ker SC.g.hom := by
    rw [LinearMap.mem_ker]
    have hg0 : SC.g = 0 :=
      C0.shape 0 ((ComplexShape.down ℕ).next 0) (by simp [ComplexShape.down_Rel])
    rw [hg0]; rfl
  let h₀ : (singularHomologyObj.{u} pointTop.{u} 0 : Type u) :=
    (singularHomologyConcreteIso pointTop.{u} 0).inv.hom (Submodule.Quotient.mk ⟨x₀, hx₀_ker⟩)
  have hcup_eval : rationalSingularCupUnit pointTop.{u} h₀ = 1 := by
    have hunit : rationalSingularCupUnit pointTop.{u} =
        cocycleToRationalCohomology pointTop.{u} 0 ⟨singularCochainOne pointTop.{u}, by
          rw [singularCocycles, LinearMap.mem_ker]; exact singularCoboundary_one pointTop.{u}⟩ :=
      rfl
    rw [hunit]
    dsimp only [cocycleToRationalCohomology, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    have hcancel :
        (singularHomologyConcreteIso pointTop.{u} 0).hom.hom h₀ =
          Submodule.Quotient.mk ⟨x₀, hx₀_ker⟩ := by
      dsimp only [h₀]; simp
    rw [hcancel]
    change ((cochainToChainHom pointTop.{u} 0 (singularCochainOne pointTop.{u})).hom x₀).down = 1
    have hcomp :=
      ιChainComplex_cochainToChainHom pointTop.{u} 0 (singularCochainOne pointTop.{u}) σ₀
    have h1 := congrArg ULift.down (ConcreteCategory.congr_hom hcomp (ULift.up 1))
    simpa only [x₀, singularCochainOne, ModuleCat.hom_comp, LinearMap.comp_apply,
      one_smul, ModuleCat.hom_id, LinearMap.id_apply] using h1
  have hH0_eval : pointH0LinearEquiv.{u} h₀ = 1 := by
    let e := AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      (ModuleCat.{u} ℚ) RatCoeffObj.{u} pointTop.{u}
    let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 0).map e.hom
    let SC_alt := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ)
      (ComplexShape.down ℕ) 0).obj
      (ChainComplex.alternatingConst.obj (∐ fun _ : pointTop.{u} ↦ RatCoeffObj.{u}))
    have hπ : SC.moduleCatCyclesIso.inv ≫ SC.homologyπ =
        SC.moduleCatLeftHomologyData.π ≫ (singularHomologyConcreteIso pointTop.{u} 0).inv :=
      ShortComplex.moduleCatCyclesIso_inv_π SC
    have hnat_π : SC.homologyπ ≫ ShortComplex.homologyMap φ =
        ShortComplex.cyclesMap φ ≫ SC_alt.homologyπ :=
      ShortComplex.homologyπ_naturality φ
    have h2 : SC_alt.homologyπ ≫ (ChainComplex.alternatingConstHomologyZero _).hom =
        SC_alt.iCycles := by
      let hL := (ChainComplex.alternatingConstHomologyDataZero
        (∐ fun _ : pointTop.{u} ↦ RatCoeffObj.{u}) 0 rfl).left
      exact hL.homologyπ_comp_homologyIso_hom.trans hL.cyclesIso_hom_comp_i
    have hcomm :
        SC.moduleCatCyclesIso.inv ≫ SC.homologyπ ≫ ShortComplex.homologyMap φ ≫
            (ChainComplex.alternatingConstHomologyZero _).hom =
          SC.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
      calc SC.moduleCatCyclesIso.inv ≫ SC.homologyπ ≫ ShortComplex.homologyMap φ ≫
              (ChainComplex.alternatingConstHomologyZero _).hom
          = SC.moduleCatCyclesIso.inv ≫ (SC.homologyπ ≫ ShortComplex.homologyMap φ) ≫
              (ChainComplex.alternatingConstHomologyZero _).hom := by
                simp only [SC, C0, Category.assoc]
        _ = SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
              SC_alt.homologyπ ≫ (ChainComplex.alternatingConstHomologyZero _).hom := by
                rw [hnat_π]; simp only [SC, C0, Category.assoc]
        _ = SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ SC_alt.iCycles := by
              rw [h2]
        _ = (SC.moduleCatCyclesIso.inv ≫ SC.iCycles) ≫ φ.τ₂ := by
              rw [ShortComplex.cyclesMap_i]; simp only [SC, C0, Category.assoc]
        _ = SC.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
              rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
    have hnat_mor :
        SC.moduleCatLeftHomologyData.π ≫ (singularHomologyConcreteIso pointTop.{u} 0).inv ≫
            (pointH0Iso.{u}).hom =
          SC.moduleCatLeftHomologyData.i ≫ φ.τ₂ ≫
            (pointCoprodIso.{u} RatCoeffObj.{u}).hom := by
      calc SC.moduleCatLeftHomologyData.π ≫ (singularHomologyConcreteIso pointTop.{u} 0).inv ≫
              (pointH0Iso.{u}).hom
          = (SC.moduleCatLeftHomologyData.π ≫ (singularHomologyConcreteIso pointTop.{u} 0).inv) ≫
              (ShortComplex.homologyMap φ ≫ (ChainComplex.alternatingConstHomologyZero _).hom) ≫
              (pointCoprodIso.{u} RatCoeffObj.{u}).hom := by
                simp only [pointH0Iso,
                  AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace,
                  Iso.trans_hom]
                rfl
        _ = (SC.moduleCatCyclesIso.inv ≫ SC.homologyπ ≫ ShortComplex.homologyMap φ ≫
              (ChainComplex.alternatingConstHomologyZero _).hom) ≫
              (pointCoprodIso.{u} RatCoeffObj.{u}).hom := by
                rw [← hπ]; ext x; rfl
        _ = SC.moduleCatLeftHomologyData.i ≫ φ.τ₂ ≫
              (pointCoprodIso.{u} RatCoeffObj.{u}).hom := by
                rw [hcomm]; simp only [SC, C0, Category.assoc]
    have hnat : (pointH0Iso.{u}).hom.hom h₀ =
        (φ.τ₂ ≫ (pointCoprodIso.{u} RatCoeffObj.{u}).hom).hom x₀ := by
      exact ConcreteCategory.congr_hom hnat_mor ⟨x₀, hx₀_ker⟩
    have he0 : (φ.τ₂ ≫ (pointCoprodIso.{u} RatCoeffObj.{u}).hom).hom x₀ = ULift.up 1 := by
      have hι : (TopCat.toSSet.obj pointTop.{u}).ιChainComplex (R := RatCoeffObj.{u}) σ₀ ≫
          φ.τ₂ ≫ (pointCoprodIso.{u} RatCoeffObj.{u}).hom = 𝟙 RatCoeffObj.{u} := by
        change Limits.Sigma.ι (fun _ ↦ RatCoeffObj.{u}) σ₀ ≫
            (Limits.Sigma.map' (fun σ ↦ ((pointTop.{u}).toSSetIsoConst.hom.app (op ⦋0⦌)) σ)
              (fun _ ↦ 𝟙 RatCoeffObj.{u}) ≫ 𝟙 _ ≫ 𝟙 _) ≫
            Limits.Sigma.desc (fun _ : pointTop.{u} ↦ 𝟙 RatCoeffObj.{u}) = 𝟙 RatCoeffObj.{u}
        simp only [Category.comp_id]
        rw [← Category.assoc, Limits.Sigma.ι_comp_map', Category.id_comp,
          Limits.Sigma.ι_comp_desc]
      exact ConcreteCategory.congr_hom hι (ULift.up 1)
    change ((pointH0Iso.{u}).hom.hom h₀).down = 1
    rw [hnat, he0]
  have hh0_eq : h₀ = pointH0LinearEquiv.{u}.symm 1 := by
    apply pointH0LinearEquiv.{u}.injective
    rw [hH0_eval, pointH0LinearEquiv.{u}.apply_symm_apply]
  change (rationalSingularCupUnit pointTop.{u}) (pointH0LinearEquiv.{u}.symm 1) = 1
  rw [← hh0_eq]
  exact hcup_eval

/-- **CONCRETE `DeRhamSingularTopBridge` FOR `Spec ℂ ≅ ℙ⁰_ℂ`**:
`specComplexDeRhamSingularTopBridge` instantiates `DeRhamSingularTopBridge specComplexHodgePackage`
on `ComplexPoints (projSpaceToSpecC.{u} 0)` directly from our canonical
de Rham–smooth-singular–singular comparison span with ZERO free maps and ZERO axioms! -/
def specComplexDeRhamSingularTopBridge :
    @DeRhamSingularTopBridge specComplexHodgePackage.{u}
      (ComplexPoints (projSpaceToSpecC.{u} 0))
      inferInstance
      (instChartedSpaceProjSpaceComplexPoints.{u} 0)
      (instIsManifoldProjSpaceComplexPoints.{u} 0)
      inferInstance inferInstance :=
  letI : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) := projSpaceZeroUnique.{u}
  let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
  let pToPt : TopCat.of M₀ ⟶ pointTop.{u} := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  let dREq : DeRhamCohomology 0 M₀ 0 ≃ₗ[ℂ] SmoothSingularCohomology 0 M₀ 0 :=
    LinearEquiv.ofBijective (deRhamToSmoothSingular 0 M₀ 0)
      (deRhamToSmoothSingular_bijective_of_unique M₀ 0)
  let comp : Complexification (RationalSingularCohomology pointTop.{u} 0) →ₗ[ℂ]
      DeRhamCohomology 0 M₀ 0 :=
    dREq.symm.toLinearMap.comp
      ((singularToSmoothSingular 0 M₀ 0).comp
        (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt 0)))
  @DeRhamSingularTopBridge.mk specComplexHodgePackage.{u} M₀ inferInstance
    (instChartedSpaceProjSpaceComplexPoints.{u} 0)
    (instIsManifoldProjSpaceComplexPoints.{u} 0)
    inferInstance inferInstance comp (fun α ↦ by
      have : Subsingleton (SmoothDifferentialForm 0 M₀ 1) :=
        smoothDifferentialForm_zero_subsingleton_succ M₀ 0
      let u_pt : RationalSingularCohomology pointTop.{u} 0 := rationalSingularCupUnit pointTop.{u}
      have hα_eq : α = (pointCohom0LinearEquiv.{u} α) • u_pt := by
        apply pointCohom0LinearEquiv.{u}.injective
        rw [map_smul, smul_eq_mul, pointCohom0LinearEquiv_cupUnit, mul_one]
      have hpull_u : singularCohomologyPullback pToPt 0 u_pt =
          rationalSingularCupUnit (TopCat.of M₀) := by
        dsimp only [u_pt, rationalSingularCupUnit]
        rw [← singularCohomologyEquivRational_pullback pToPt 0, singularCohomologyGroupPullback_mk]
        congr 1
      have hcomp_u : comp (complexificationMap _ u_pt) =
          deRhamClass (constZeroForm0 M₀ 1) (Subsingleton.elim _ _) := by
        apply dREq.injective
        dsimp only [comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, complexificationMap]
        rw [dREq.apply_symm_apply, TensorProduct.mk_apply, LinearMap.baseChange_tmul, hpull_u]
        dsimp only [dREq, LinearEquiv.ofBijective_apply, rationalSingularCupUnit]
        rw [singularToSmoothSingular_mk, one_smul, deRhamToSmoothSingular_deRhamClass]
        congr 1
        apply Subtype.ext
        funext σ
        have h0 : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
        have hagree : ∀ (x : Fin 0 → ℝ) (hx : x ∈ stdEuclideanSimplex 0),
            (default : M₀) = (TopCat.toSSetObjEquiv (TopCat.of M₀) (op ⦋0⦌) (Subtype.val σ))
              (simplexEmbedToStd 0 ⟨x, hx⟩) :=
          fun _ _ ↦ Subsingleton.elim _ _
        change ((singularCochainOne (TopCat.of M₀) (Subtype.val σ) : ℚ) : ℂ) =
          simplexIntegral 0 M₀ 0 σ (constZeroForm0 M₀ 1)
        rw [simplexIntegral_eq_of_ext σ isOpen_univ (Set.subset_univ _) continuousOn_const
          hagree (fun _ _ ↦ contDiffOn_const)]
        dsimp only [euclideanSimplexIntegral, singularCochainOne]
        let e₀ := chartAt (Fin 0 → ℂ) (default : M₀)
        rw [pullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
          (fun _ _ ↦ contDiffOn_const) (constZeroForm0 M₀ 1) (chart_mem_atlas _ _)
          (Set.mem_univ 0) (mem_chart_source _ _)]
        simp [constZeroForm0]
      have htr_u : deRhamTraceTop 0 M₀ (comp (complexificationMap _ u_pt)) = 1 := by
        rw [hcomp_u, deRhamTraceTop_deRhamClass, smoothManifoldIntegral_zero_eq_eval]
        have h0 : (0 : Fin 0 → ℂ) ∈ (chartAt (Fin 0 → ℂ) (default : M₀)).target := by
          have hm := (chartAt (Fin 0 → ℂ) (default : M₀)).map_source (mem_chart_source _ _)
          rwa [Subsingleton.elim (chartAt (Fin 0 → ℂ) (default : M₀) default)
            (0 : Fin 0 → ℂ)] at hm
        simp only [constZeroForm0, h0, ↓reduceIte, ContinuousAlternatingMap.constOfIsEmpty_apply]
      change ((pointCohom0LinearEquiv.{u} α : ℚ) : ℂ) =
        deRhamTraceTop 0 M₀ (comp (complexificationMap _ α))
      conv_rhs => rw [hα_eq]
      have hsm : complexificationMap _ ((pointCohom0LinearEquiv.{u} α) • u_pt) =
          ((pointCohom0LinearEquiv.{u} α : ℚ) : ℂ) • complexificationMap _ u_pt := by
        change (1 : ℂ) ⊗ₜ[ℚ] ((pointCohom0LinearEquiv.{u} α) • u_pt) =
          ((pointCohom0LinearEquiv.{u} α : ℚ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] u_pt)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Algebra.smul_def, smul_eq_mul, mul_one, mul_one]
        rfl
      rw [hsm, map_smul, map_smul, htr_u, smul_eq_mul, mul_one])

/-- `specComplexDeRhamSingularTopBridge.comparison` coincides identically with the canonical
harmonic-derived comparison `complexSingularToDeRhamOfHarmonics`! -/
theorem specComplexDeRhamSingularTopBridge_comparison_eq :
    let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
    let pToPt : TopCat.of M₀ ⟶ pointTop.{u} := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
    @DeRhamSingularTopBridge.comparison specComplexHodgePackage.{u} M₀ inferInstance
        (instChartedSpaceProjSpaceComplexPoints.{u} 0)
        (instIsManifoldProjSpaceComplexPoints.{u} 0)
        inferInstance inferInstance specComplexDeRhamSingularTopBridge.{u} =
      (complexSingularToDeRhamOfHarmonics (fubiniStudyKahlerMetric.{u} 0) 0
          (specComplexHarmonicSingularComparisonIso.{u} 0)).comp
        (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt 0)) := by
  let _ : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) := projSpaceZeroUnique.{u}
  let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
  let pToPt : TopCat.of M₀ ⟶ pointTop.{u} := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  apply LinearMap.ext
  intro x
  have hL : deRhamToSmoothSingular 0 M₀ 0
      (@DeRhamSingularTopBridge.comparison specComplexHodgePackage.{u} M₀ inferInstance
        (instChartedSpaceProjSpaceComplexPoints.{u} 0)
        (instIsManifoldProjSpaceComplexPoints.{u} 0)
        inferInstance inferInstance specComplexDeRhamSingularTopBridge.{u} x) =
      singularToSmoothSingular 0 M₀ 0
        (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt 0) x) :=
    (LinearEquiv.ofBijective (deRhamToSmoothSingular 0 M₀ 0)
      (deRhamToSmoothSingular_bijective_of_unique M₀ 0)).apply_symm_apply _
  have hR := deRhamToSmoothSingular_complexSingularToDeRhamOfHarmonics
    (fubiniStudyKahlerMetric.{u} 0) 0 (specComplexHarmonicSingularComparisonIso.{u} 0)
    (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt 0) x)
  exact (deRhamToSmoothSingular_bijective_of_unique M₀ 0).1 (hL.trans hR.symm)

/-- **Agreement of `canonicalHodgePieceOfHarmonics` with `specComplexHodgePackage.hodgePiece`**:
for EVERY codimension `p : ℕ` and index `r : ℤ`, transporting `specComplexHodgePackage.hodgePiece`
(`pointHodgePiece p r`) along `ℙ⁰_ℂ(ℂ) → Spec ℂ(ℂ)` coincides **identically** with
`canonicalHodgePieceOfHarmonics`! -/
theorem specComplex_canonicalHodgePiece_eq_pointHodgePiece (p : ℕ) (r : ℤ) :
    let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
    let pToPt : TopCat.of M₀ ⟶ pointTop.{u} := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
    canonicalHodgePieceOfHarmonics (fubiniStudyKahlerMetric.{u} 0) (2 * p)
        (specComplexHarmonicSingularComparisonIso.{u} (2 * p)) r =
      (specComplexHodgePackage.{u}.hodgePiece p r).map
        (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt (2 * p))) := by
  let _ : Unique (ComplexPoints (projSpaceToSpecC.{u} 0)) := projSpaceZeroUnique.{u}
  let M₀ := ComplexPoints (projSpaceToSpecC.{u} 0)
  let pToPt : TopCat.of M₀ ⟶ pointTop.{u} := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  have hpToPt_iso : IsIso pToPt := by
    let invM : pointTop.{u} ⟶ TopCat.of M₀ := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
    refine ⟨invM, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _
    · apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _
  have hpull_surj :
      Function.Surjective (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt (2 * p))) := by
    have hsurjQ : Function.Surjective (singularCohomologyPullback pToPt (2 * p)) := by
      intro y
      refine ⟨singularCohomologyPullback (inv pToPt) (2 * p) y, ?_⟩
      rw [← LinearMap.comp_apply, ← singularCohomologyPullback_comp, IsIso.hom_inv_id,
        singularCohomologyPullback_id, LinearMap.id_apply]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c α =>
      obtain ⟨β, rfl⟩ := hsurjQ α
      exact ⟨c ⊗ₜ[ℚ] β, by simp⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ x' y'⟩
  rcases p with _ | p
  · change canonicalHodgePieceOfHarmonics (fubiniStudyKahlerMetric.{u} 0) 0
        (specComplexHarmonicSingularComparisonIso.{u} 0) r =
      (pointHodgePiece.{u} 0 r).map
        (LinearMap.baseChange ℂ (singularCohomologyPullback pToPt 0))
    by_cases hr : r = 0
    · subst hr
      have h0 : 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) := by omega
      dsimp only [canonicalHodgePieceOfHarmonics, pointHodgePiece]
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      simp only [and_self, ↓reduceIte]
      have hsub_top : HarmonicBidegreeSubmodule (fubiniStudyKahlerMetric.{u} 0) 0
          ⟨(0 : ℤ).toNat, by omega⟩ = ⊤ := by
        rw [eq_top_iff]
        intro α _
        change α.val ∈ BidegreeForms 0 M₀ 0 0
        rw [mem_bidegreeForms_iff_z_smul le_rfl]
        intro e he w z v
        simp only [Nat.sub_self, pow_zero, one_mul]
        congr 1; exact Subsingleton.elim _ _
      rw [hsub_top, Submodule.map_top, LinearEquiv.range, Submodule.map_top,
        LinearMap.range_eq_top.mpr hpull_surj]
    · have hnot : ¬ (0 ≤ r ∧ r ≤ ((0 : ℕ) : ℤ)) := by omega
      dsimp only [canonicalHodgePieceOfHarmonics, pointHodgePiece]
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp [hr]
  · have hk : 2 * (p + 1) ≠ 0 := by omega
    have hsub_pt : Subsingleton (RationalSingularCohomology pointTop.{u} (2 * (p + 1))) :=
      pointCohom_subsingleton_of_ne_zero.{u} hk
    have hsub_M0 : Subsingleton (RationalSingularCohomology (TopCat.of M₀) (2 * (p + 1))) := by
      constructor; intro a b
      have h1 : singularCohomologyPullback (inv pToPt) (2 * (p + 1)) a =
          singularCohomologyPullback (inv pToPt) (2 * (p + 1)) b := Subsingleton.elim _ _
      have h2 := congrArg (singularCohomologyPullback pToPt (2 * (p + 1))) h1
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyPullback_comp,
        IsIso.hom_inv_id, singularCohomologyPullback_id, LinearMap.id_apply,
        LinearMap.id_apply] at h2
      exact h2
    have hsub_C : Subsingleton
        (Complexification (RationalSingularCohomology (TopCat.of M₀) (2 * (p + 1)))) := by
      constructor; intro x y
      have h0 : ∀ z : Complexification (RationalSingularCohomology (TopCat.of M₀) (2 * (p + 1))),
          z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c α => rw [Subsingleton.elim α 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact (h0 x).trans (h0 y).symm
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp

-- === BÖLÜM 5C: ℙ^N_ℂ(ℂ) (N ≥ 1) Üzerinde Açık Pürüzsüz ℙ¹ 2-Döngüsü ve Sıfırsızlık ===

/-- Local-chart criterion for `IsSmoothSimplex`: a continuous map `g : ℝ^k → M` that is locally
`C^∞` in at least one atlas chart near every point defines a genuine smooth singular `k`-simplex
via `stdToEuclideanSimplex k`. -/
lemma isSmoothSimplex_of_local_chart {n k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    {g : (Fin k → ℝ) → M} (hg_cont : Continuous g)
    (hlocal : ∀ x : Fin k → ℝ, ∃ e' ∈ atlas (Fin n → ℂ) M, g x ∈ e'.source ∧
      ContDiffAt ℝ ∞ (e' ∘ g) x) :
    IsSmoothSimplex n M k
      ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋k⦌)).symm
        ⟨fun t ↦ g (stdToEuclideanSimplex k t),
          hg_cont.comp (continuous_stdToEuclideanSimplex k)⟩) := by
  refine ⟨Set.univ, g, isOpen_univ, Set.subset_univ _, hg_cont.continuousOn, fun x hx ↦ ?_,
    fun e he x hx ↦ ?_⟩
  · rw [Equiv.apply_symm_apply]
    rfl
  · obtain ⟨e', he', hx', hcd'⟩ := hlocal x
    have htr_open : IsOpen (e'.symm.trans e).source := (e'.symm.trans e).open_source
    have htr_mem : e' (g x) ∈ (e'.symm.trans e).source :=
      ⟨e'.map_source hx', by simpa [e'.left_inv hx'] using hx.2⟩
    have htr_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (g x)) :=
      ((chartTransition_contDiffOn_real he' he).of_le (by simp)).contDiffAt
        (htr_open.mem_nhds htr_mem)
    have hcomp : ContDiffAt ℝ ∞ ((e ∘ e'.symm) ∘ (e' ∘ g)) x := htr_cd.comp x hcd'
    have hev : (e ∘ g) =ᶠ[𝓝 x] ((e ∘ e'.symm) ∘ (e' ∘ g)) := by
      have hnbhd : g ⁻¹' e'.source ∈ 𝓝 x := (e'.open_source.preimage hg_cont).mem_nhds hx'
      filter_upwards [hnbhd] with y hy
      change e (g y) = e (e'.symm (e' (g y)))
      rw [e'.left_inv hy]
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Evaluation functional on `SmoothSingularCohomology n M 2` induced by ANY pair of smooth
2-simplices `(σ, τ)` with identical boundary faces `δ_i σ = δ_i τ` (`i = 0, 1, 2`):
sends `[c] ↦ c(σ) - c(τ)` and vanishes identically on all smooth coboundaries! -/
def smoothTwoCycleEval {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ τ : (SmoothSingularSet n M) _⦋2⦌)
    (hfaces : ∀ i : Fin 3, (SmoothSingularSet n M).δ i σ = (SmoothSingularSet n M).δ i τ) :
    SmoothSingularCohomology n M 2 →ₗ[ℂ] ℂ :=
  Submodule.liftQ (SmoothSingularCoboundaries n M 2)
    { toFun := fun c ↦ c.val σ - c.val τ
      map_add' := fun c₁ c₂ ↦ by dsimp; ring
      map_smul' := fun a c ↦ by dsimp; ring }
    (by
      intro c hc
      rw [LinearMap.mem_ker]
      rcases hc with ⟨b, hb⟩
      have hb' : c.val = smoothSingularCoboundary n M 1 b := hb.symm
      change c.val σ - c.val τ = 0
      rw [hb']
      change (∑ i : Fin 3, ((-1 : ℂ) ^ i.val) * b ((SmoothSingularSet n M).δ i σ)) -
        (∑ i : Fin 3, ((-1 : ℂ) ^ i.val) * b ((SmoothSingularSet n M).δ i τ)) = 0
      have hsum : (∑ i : Fin 3, ((-1 : ℂ) ^ i.val) * b ((SmoothSingularSet n M).δ i σ)) =
          ∑ i : Fin 3, ((-1 : ℂ) ^ i.val) * b ((SmoothSingularSet n M).δ i τ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hfaces i]
      rw [hsum, sub_self])

lemma smoothTwoCycleEval_mk {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ τ : (SmoothSingularSet n M) _⦋2⦌)
    (hfaces : ∀ i : Fin 3, (SmoothSingularSet n M).δ i σ = (SmoothSingularSet n M).δ i τ)
    (c : SmoothSingularCocycles n M 2) :
    smoothTwoCycleEval σ τ hfaces
        (Submodule.Quotient.mk (p := SmoothSingularCoboundaries n M 2) c) =
      c.val σ - c.val τ :=
  rfl

lemma smoothTwoCycleEval_deRham {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (σ τ : (SmoothSingularSet n M) _⦋2⦌)
    (hfaces : ∀ i : Fin 3, (SmoothSingularSet n M).δ i σ = (SmoothSingularSet n M).δ i τ)
    (α : SmoothDifferentialForm n M 2) (hα : globalExtDeriv n M 2 α = 0) :
    smoothTwoCycleEval σ τ hfaces (deRhamToSmoothSingular n M 2 (deRhamClass α hα)) =
      simplexIntegral n M 2 σ α - simplexIntegral n M 2 τ α := by
  rw [deRhamToSmoothSingular_deRhamClass, smoothTwoCycleEval_mk]
  rfl

/-- Real-smoothness of complex division `f / g` for `C^∞` maps `f, g : (Fin 2 → ℝ) → ℂ` at a point
where `g x ≠ 0`. -/
lemma contDiffAt_complex_div {f g : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hne : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ f y / g y) x := by
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z⁻¹) (g x) :=
    ((contDiffAt_id (𝕜 := ℂ) (n := ∞)).inv hne).restrict_scalars ℝ
  have hmul : ContDiffAt ℝ ∞ (fun y ↦ f y * (g y)⁻¹) x := hf.mul (hinv.comp x hg)
  simpa only [div_eq_mul_inv] using hmul

/-- Real horizontal coordinate `u(x) = 8 x₀ - 2` for the smooth `ℙ¹` 2-cycle on `Δ²`. -/
def cp1U (x : Fin 2 → ℝ) : ℝ := 8 * x 0 - 2

/-- Real vertical coordinate `v(x) = 8 x₁ - 2` for the smooth `ℙ¹` 2-cycle on `Δ²`. -/
def cp1V (x : Fin 2 → ℝ) : ℝ := 8 * x 1 - 2

/-- Squared radius `ρ²(x) = u(x)² + v(x)²`. -/
def cp1RhoSq (x : Fin 2 → ℝ) : ℝ := (cp1U x) ^ 2 + (cp1V x) ^ 2

/-- Smooth radial cutoff `φ(x) = Real.smoothTransition (1 - ρ²(x))`, identically `0` for `ρ² ≥ 1`
and strictly positive on the open unit disk `ρ² < 1`. -/
def cp1Phi (x : Fin 2 → ℝ) : ℝ := Real.smoothTransition (1 - cp1RhoSq x)

/-- Complex planar coordinate `z(x) = u(x) + i v(x)`. -/
def cp1ZCoord (x : Fin 2 → ℝ) : ℂ := (cp1U x : ℂ) + (cp1V x : ℂ) * Complex.I

/-- Smooth homogeneous lift `Z(x) = φ(x) e₀ + (u(x) + i v(x)) e₁ ∈ ℂ^{N+1} \ {0}` (`N ≥ 1`). -/
def cp1Vec (N : ℕ) (hN : 1 ≤ N) (x : Fin 2 → ℝ) : Fin (N + 1) → ℂ :=
  Pi.single (0 : Fin (N + 1)) (cp1Phi x : ℂ) + Pi.single ⟨1, by omega⟩ (cp1ZCoord x)

lemma cp1ZCoord_ne_zero_of_pos {x : Fin 2 → ℝ} (hx : 0 < cp1RhoSq x) :
    cp1ZCoord x ≠ 0 := by
  intro h0
  have hre : cp1U x = 0 := by
    have := congrArg Complex.re h0
    simpa [cp1ZCoord] using this
  have him : cp1V x = 0 := by
    have := congrArg Complex.im h0
    simpa [cp1ZCoord] using this
  dsimp [cp1RhoSq] at hx
  rw [hre, him] at hx
  norm_num at hx

lemma cp1Phi_pos_of_lt_one {x : Fin 2 → ℝ} (hx : cp1RhoSq x < 1) :
    0 < cp1Phi x :=
  Real.smoothTransition.pos_of_pos (by linarith)

lemma cp1Phi_eq_zero_of_one_le {x : Fin 2 → ℝ} (hx : 1 ≤ cp1RhoSq x) :
    cp1Phi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cp1Vec_ne_zero (N : ℕ) (hN : 1 ≤ N) (x : Fin 2 → ℝ) :
    cp1Vec N hN x ≠ 0 := by
  have h01 : (0 : Fin (N + 1)) ≠ ⟨1, by omega⟩ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  by_cases hρ : cp1RhoSq x < 1
  · intro h0
    have hcoord := congrFun h0 (0 : Fin (N + 1))
    simp only [cp1Vec, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h01, add_zero, Complex.ofReal_eq_zero] at hcoord
    exact (cp1Phi_pos_of_lt_one hρ).ne' hcoord
  · intro h0
    have hcoord := congrFun h0 ⟨1, by omega⟩
    simp only [cp1Vec, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h01.symm, zero_add] at hcoord
    exact cp1ZCoord_ne_zero_of_pos (by linarith) hcoord

/-- Global smooth map `ℝ² → ℙ^N_ℂ(ℂ)` collapsing the complement of the open disk `ρ² < 1` to the
north pole `p_∞ = [0 : 1 : 0 : ... : 0]` while wrapping the disk diffeomorphically over `ℙ¹`. -/
def smoothCP1Fun (N : ℕ) (hN : 1 ≤ N) (x : Fin 2 → ℝ) :
    ComplexPoints (projSpaceToSpecC.{u} N) :=
  cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (cp1Vec N hN x) (cp1Vec_ne_zero N hN x))

/-- The north pole `p_∞ = [0 : 1 : 0 : ... : 0] ∈ ℙ^N_ℂ(ℂ)` (`N ≥ 1`). -/
def projInfPoint (N : ℕ) (hN : 1 ≤ N) : ComplexPoints (projSpaceToSpecC.{u} N) :=
  (projSpaceOpenChart.{u} N ⟨1, by omega⟩).symm 0

/-- Exact chart-`0` expression of `smoothCP1Fun` on the open disk `ρ² < 1`. -/
lemma smoothCP1Fun_eq_chart0 {N : ℕ} (hN : 1 ≤ N) {x : Fin 2 → ℝ} (hx : cp1RhoSq x < 1) :
    smoothCP1Fun.{u} N hN x =
      (projSpaceOpenChart.{u} N (0 : Fin (N + 1))).symm
        (Pi.single ⟨0, hN⟩ (cp1ZCoord x / (cp1Phi x : ℂ))) := by
  have hφ_ne : (cp1Phi x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cp1Phi_pos_of_lt_one hx).ne'
  rw [smoothCP1Fun, projSpaceOpenChart_symm_apply]
  congr 1
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(cp1Phi x : ℂ), ?_⟩
  ext m
  have h01 : (0 : Fin (N + 1)) ≠ ⟨1, by omega⟩ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  change (cp1Phi x : ℂ) *
      (Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin (N + 1)) (1 : ℂ)
        (Pi.single ⟨0, hN⟩ (cp1ZCoord x / (cp1Phi x : ℂ))) m) = cp1Vec N hN x m
  refine Fin.cases ?_ ?_ m
  · rw [Fin.insertNth_apply_same, mul_one]
    simp [cp1Vec, Pi.single_eq_same]
  · intro j
    have hsucc : (0 : Fin (N + 1)).succAbove j = j.succ := rfl
    rw [← hsucc, Fin.insertNth_apply_succAbove]
    by_cases hj : j = ⟨0, hN⟩
    · subst hj
      have hj1 : (⟨0, hN⟩ : Fin N).succ = ⟨1, by omega⟩ := by ext; rfl
      rw [Pi.single_eq_same, hsucc, hj1, mul_div_cancel₀ _ hφ_ne]
      simp [cp1Vec, Pi.single_eq_same]
    · have hjne1 : j.succ ≠ ⟨1, by omega⟩ := by
        intro h
        apply hj
        ext
        have := congrArg Fin.val h
        simpa using this
      rw [Pi.single_eq_of_ne hj, mul_zero, hsucc]
      simp [cp1Vec, Pi.single_eq_of_ne hjne1]

/-- Exact chart-`1` expression of `smoothCP1Fun` on the punctured plane `0 < ρ²`. -/
lemma smoothCP1Fun_eq_chart1 {N : ℕ} (hN : 1 ≤ N) {x : Fin 2 → ℝ} (hx : 0 < cp1RhoSq x) :
    smoothCP1Fun.{u} N hN x =
      (projSpaceOpenChart.{u} N ⟨1, by omega⟩).symm
        (Pi.single ⟨0, hN⟩ ((cp1Phi x : ℂ) / cp1ZCoord x)) := by
  have hz_ne : cp1ZCoord x ≠ 0 := cp1ZCoord_ne_zero_of_pos hx
  rw [smoothCP1Fun, projSpaceOpenChart_symm_apply]
  congr 1
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨cp1ZCoord x, ?_⟩
  ext m
  have hsucc0 : (⟨1, by omega⟩ : Fin (N + 1)).succAbove ⟨0, hN⟩ = (0 : Fin (N + 1)) := by
    ext; simp [Fin.succAbove]
  change cp1ZCoord x *
      (Fin.insertNth (α := fun _ ↦ ℂ) ⟨1, by omega⟩ (1 : ℂ)
        (Pi.single ⟨0, hN⟩ ((cp1Phi x : ℂ) / cp1ZCoord x)) m) = cp1Vec N hN x m
  refine Fin.succAboveCases (⟨1, by omega⟩ : Fin (N + 1)) ?_ ?_ m
  · rw [Fin.insertNth_apply_same, mul_one]
    simp [cp1Vec, Pi.single_eq_same]
  · intro j
    rw [Fin.insertNth_apply_succAbove]
    by_cases hj : j = ⟨0, hN⟩
    · subst hj
      rw [Pi.single_eq_same, hsucc0, mul_div_cancel₀ _ hz_ne]
      simp [cp1Vec, Pi.single_eq_same]
    · have hne0 : (⟨1, by omega⟩ : Fin (N + 1)).succAbove j ≠ (0 : Fin (N + 1)) := fun h ↦
        hj (Fin.succAbove_right_injective (h.trans hsucc0.symm))
      rw [Pi.single_eq_of_ne hj, mul_zero]
      simp [cp1Vec, Pi.single_eq_of_ne hne0]

/-- Outside the open unit disk (`1 ≤ ρ²(x)`), `smoothCP1Fun` is identically equal to `p_∞`. -/
lemma smoothCP1Fun_eq_inf_of_one_le {N : ℕ} (hN : 1 ≤ N) {x : Fin 2 → ℝ} (hx : 1 ≤ cp1RhoSq x) :
    smoothCP1Fun.{u} N hN x = projInfPoint.{u} N hN := by
  rw [smoothCP1Fun_eq_chart1 hN (by linarith), cp1Phi_eq_zero_of_one_le hx]
  simp [projInfPoint]

lemma contDiff_cp1U : ContDiff ℝ ∞ cp1U :=
  (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).sub contDiff_const

lemma contDiff_cp1V : ContDiff ℝ ∞ cp1V :=
  (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).sub contDiff_const

lemma contDiff_cp1RhoSq : ContDiff ℝ ∞ cp1RhoSq :=
  (contDiff_cp1U.pow 2).add (contDiff_cp1V.pow 2)

lemma contDiff_cp1Phi : ContDiff ℝ ∞ cp1Phi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_cp1RhoSq)

lemma contDiff_cp1ZCoord : ContDiff ℝ ∞ cp1ZCoord :=
  (Complex.ofRealCLM.contDiff.comp contDiff_cp1U).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_cp1V).mul contDiff_const)

lemma continuous_smoothCP1Fun (N : ℕ) (hN : 1 ≤ N) :
    Continuous (smoothCP1Fun.{u} N hN) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : cp1RhoSq x < 1
  · let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ cp1RhoSq y < 1)
    have hD_open : IsOpen D := isOpen_lt contDiff_cp1RhoSq.continuous continuous_const
    have hxD : x ∈ D := hx
    let g0 : (Fin 2 → ℝ) → Fin N → ℂ := fun y ↦ Pi.single ⟨0, hN⟩ (cp1ZCoord y / (cp1Phi y : ℂ))
    have hg0_cont : ContinuousAt g0 x := by
      have hdiv : ContinuousAt (fun y ↦ cp1ZCoord y / (cp1Phi y : ℂ)) x :=
        contDiff_cp1ZCoord.continuous.continuousAt.div
          (Complex.continuous_ofReal.comp contDiff_cp1Phi.continuous).continuousAt
          (Complex.ofReal_ne_zero.mpr (cp1Phi_pos_of_lt_one hx).ne')
      exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
        ⟨0, hN⟩).continuous.continuousAt.comp hdiv
    have hsymm_cont : ContinuousAt (projSpaceOpenChart.{u} N ⟨0, by omega⟩).symm (g0 x) :=
      (projSpaceOpenChart.{u} N ⟨0, by omega⟩).symm.continuousAt (Set.mem_univ _)
    have hev : smoothCP1Fun.{u} N hN =ᶠ[𝓝 x]
        (projSpaceOpenChart.{u} N ⟨0, by omega⟩).symm ∘ g0 := by
      filter_upwards [hD_open.mem_nhds hxD] with y hy
      exact smoothCP1Fun_eq_chart0 hN hy
    exact (hsymm_cont.comp hg0_cont).congr hev.symm
  · have hpos : 0 < cp1RhoSq x := by linarith
    let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ (0 : ℝ) < cp1RhoSq y)
    have hD_open : IsOpen D := isOpen_lt continuous_const contDiff_cp1RhoSq.continuous
    have hxD : x ∈ D := hpos
    let g1 : (Fin 2 → ℝ) → Fin N → ℂ := fun y ↦ Pi.single ⟨0, hN⟩ ((cp1Phi y : ℂ) / cp1ZCoord y)
    have hg1_cont : ContinuousAt g1 x := by
      have hdiv : ContinuousAt (fun y ↦ (cp1Phi y : ℂ) / cp1ZCoord y) x :=
        (Complex.continuous_ofReal.comp contDiff_cp1Phi.continuous).continuousAt.div
          contDiff_cp1ZCoord.continuous.continuousAt (cp1ZCoord_ne_zero_of_pos hpos)
      exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
        ⟨0, hN⟩).continuous.continuousAt.comp hdiv
    have hsymm_cont : ContinuousAt (projSpaceOpenChart.{u} N ⟨1, by omega⟩).symm (g1 x) :=
      (projSpaceOpenChart.{u} N ⟨1, by omega⟩).symm.continuousAt (Set.mem_univ _)
    have hev : smoothCP1Fun.{u} N hN =ᶠ[𝓝 x]
        (projSpaceOpenChart.{u} N ⟨1, by omega⟩).symm ∘ g1 := by
      filter_upwards [hD_open.mem_nhds hxD] with y hy
      exact smoothCP1Fun_eq_chart1 hN hy
    exact (hsymm_cont.comp hg1_cont).congr hev.symm

/-- Smooth singular 2-simplex `σ_CP1 : Δ² → ℙ^N_ℂ(ℂ)` wrapping the disk `ρ² < 1` over `ℙ¹` and
collapsing `∂Δ²` to `p_∞`. -/
def smoothCP1Simplex (N : ℕ) (hN : 1 ≤ N) :
    (SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))) _⦋2⦌ :=
  ⟨(TopCat.toSSetObjEquiv (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (op ⦋2⦌)).symm
      ⟨fun t ↦ smoothCP1Fun.{u} N hN (stdToEuclideanSimplex 2 t),
        (continuous_smoothCP1Fun.{u} N hN).comp (continuous_stdToEuclideanSimplex 2)⟩,
    isSmoothSimplex_of_local_chart (continuous_smoothCP1Fun.{u} N hN) fun x ↦ by
      by_cases hx : cp1RhoSq x < 1
      · let e0 := projSpaceOpenChart.{u} N (0 : Fin (N + 1))
        refine ⟨e0, ⟨0, rfl⟩, ?_, ?_⟩
        · rw [smoothCP1Fun_eq_chart0 hN hx]
          exact e0.map_target (Set.mem_univ _)
        · let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ cp1RhoSq y < 1)
          have hD_open : IsOpen D := isOpen_lt contDiff_cp1RhoSq.continuous continuous_const
          let g0 : (Fin 2 → ℝ) → Fin N → ℂ :=
            fun y ↦ Pi.single ⟨0, hN⟩ (cp1ZCoord y / (cp1Phi y : ℂ))
          have hg0_cd : ContDiffAt ℝ ∞ g0 x := by
            have hdiv : ContDiffAt ℝ ∞ (fun y ↦ cp1ZCoord y / (cp1Phi y : ℂ)) x :=
              contDiffAt_complex_div contDiff_cp1ZCoord.contDiffAt
                (Complex.ofRealCLM.contDiff.comp contDiff_cp1Phi).contDiffAt
                (Complex.ofReal_ne_zero.mpr (cp1Phi_pos_of_lt_one hx).ne')
            exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
              ⟨0, hN⟩).contDiff.contDiffAt.comp x hdiv
          have hev : (e0 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x] g0 := by
            filter_upwards [hD_open.mem_nhds hx] with y hy
            change e0 (smoothCP1Fun.{u} N hN y) = g0 y
            rw [smoothCP1Fun_eq_chart0 hN hy, e0.right_inv (Set.mem_univ _)]
          exact hg0_cd.congr_of_eventuallyEq hev
      · have hpos : 0 < cp1RhoSq x := by linarith
        let e1 := projSpaceOpenChart.{u} N ⟨1, by omega⟩
        refine ⟨e1, ⟨⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
        · rw [smoothCP1Fun_eq_chart1 hN hpos]
          exact e1.map_target (Set.mem_univ _)
        · let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ (0 : ℝ) < cp1RhoSq y)
          have hD_open : IsOpen D := isOpen_lt continuous_const contDiff_cp1RhoSq.continuous
          let g1 : (Fin 2 → ℝ) → Fin N → ℂ :=
            fun y ↦ Pi.single ⟨0, hN⟩ ((cp1Phi y : ℂ) / cp1ZCoord y)
          have hg1_cd : ContDiffAt ℝ ∞ g1 x := by
            have hdiv : ContDiffAt ℝ ∞ (fun y ↦ (cp1Phi y : ℂ) / cp1ZCoord y) x :=
              contDiffAt_complex_div (Complex.ofRealCLM.contDiff.comp contDiff_cp1Phi).contDiffAt
                contDiff_cp1ZCoord.contDiffAt (cp1ZCoord_ne_zero_of_pos hpos)
            exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
              ⟨0, hN⟩).contDiff.contDiffAt.comp x hdiv
          have hev : (e1 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x] g1 := by
            filter_upwards [hD_open.mem_nhds hpos] with y hy
            change e1 (smoothCP1Fun.{u} N hN y) = g1 y
            rw [smoothCP1Fun_eq_chart1 hN hy, e1.right_inv (Set.mem_univ _)]
          exact hg1_cd.congr_of_eventuallyEq hev⟩

/-- Constant smooth singular 2-simplex `τ_∞ : Δ² → ℙ^N_ℂ(ℂ)` at the north pole `p_∞`. -/
def constInfSimplex (N : ℕ) (hN : 1 ≤ N) :
    (SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))) _⦋2⦌ :=
  ⟨(TopCat.toSSetObjEquiv (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} N))) (op ⦋2⦌)).symm
      ⟨fun _ ↦ projInfPoint.{u} N hN, continuous_const⟩,
    isSmoothSimplex_of_local_chart continuous_const fun _ ↦
      ⟨projSpaceOpenChart.{u} N ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩,
        (projSpaceOpenChart.{u} N ⟨1, by omega⟩).map_target (Set.mem_univ _),
        contDiffAt_const⟩⟩

lemma one_le_cp1RhoSq_δ (i : Fin 3) (t : StdSimplex ℝ (Fin 2)) :
    1 ≤ cp1RhoSq (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ i) t)) := by
  fin_cases i
  · let p := StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t
    change 1 ≤ cp1RhoSq (stdToEuclideanSimplex 2 p)
    have hsum : p.weights 0 + p.weights 1 + p.weights 2 = 1 := by
      have htot := p.total_of_fintype; rw [Fin.sum_univ_three] at htot; exact htot
    have hw0 : p.weights 0 = 0 := by
      dsimp [p, StdSimplex.map]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩
      fin_cases j <;> exact absurd hj (by decide)
    have h01 : stdToEuclideanSimplex 2 p 0 + stdToEuclideanSimplex 2 p 1 = 1 := by
      dsimp [stdToEuclideanSimplex]; linarith
    dsimp [cp1RhoSq, cp1U, cp1V]
    nlinarith [sq_nonneg (8 * stdToEuclideanSimplex 2 p 0 - 8 * stdToEuclideanSimplex 2 p 1)]
  · let p := StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t
    change 1 ≤ cp1RhoSq (stdToEuclideanSimplex 2 p)
    have hw1 : p.weights 1 = 0 := by
      dsimp [p, StdSimplex.map]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩
      fin_cases j <;> exact absurd hj (by decide)
    have hx0 : stdToEuclideanSimplex 2 p 0 = 0 := hw1
    dsimp [cp1RhoSq, cp1U, cp1V]
    rw [hx0]
    nlinarith [sq_nonneg (8 * stdToEuclideanSimplex 2 p 1 - 2)]
  · let p := StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t
    change 1 ≤ cp1RhoSq (stdToEuclideanSimplex 2 p)
    have hw2 : p.weights 2 = 0 := by
      dsimp [p, StdSimplex.map]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩
      fin_cases j <;> exact absurd hj (by decide)
    have hx1 : stdToEuclideanSimplex 2 p 1 = 0 := hw2
    dsimp [cp1RhoSq, cp1U, cp1V]
    rw [hx1]
    nlinarith [sq_nonneg (8 * stdToEuclideanSimplex 2 p 0 - 2)]

/-- Exact boundary cancellation: `δ_i (smoothCP1Simplex N hN) = δ_i (constInfSimplex N hN)` for
all `i : Fin 3`, so `smoothCP1Simplex - constInfSimplex` is a genuine smooth 2-cycle on
`ℙ^N_ℂ(ℂ)`! -/
theorem smoothCP1Simplex_δ_eq_constInf {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) :
    (SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))).δ i
        (smoothCP1Simplex.{u} N hN) =
      (SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))).δ i
        (constInfSimplex.{u} N hN) := by
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋1⦌)).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN)))
      (StdSimplex.map (SimplexCategory.δ i) t) =
    (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN)))
      (StdSimplex.map (SimplexCategory.δ i) t)
  dsimp only [smoothCP1Simplex, constInfSimplex]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact smoothCP1Fun_eq_inf_of_one_le hN (one_le_cp1RhoSq_δ i t)

/-- Single-coordinate reduction of `fubiniStudyKahlerForm`: along a 1-dimensional complex coordinate
slice `e₀`, `ω_FS(w e₀)(a e₀, b e₀) = (Re(a) Im(b) - Im(a) Re(b)) / (1 + |w|²)²`! -/
lemma fubiniStudyKahlerForm_single {N : ℕ} (j₀ : Fin N) (w a b : ℂ) :
    fubiniStudyKahlerForm (Pi.single j₀ w) (Pi.single j₀ a) (Pi.single j₀ b) =
      (((a.re * b.im - a.im * b.re) / (1 + Complex.normSq w) ^ 2 : ℝ) : ℂ) := by
  have hinner : ∀ x y : ℂ,
      stdHermitianInner (Pi.single j₀ x) (Pi.single j₀ y) = star x * y := fun x y ↦ by
    dsimp [stdHermitianInner]
    rw [Finset.sum_eq_single j₀]
    · simp [Pi.single_eq_same]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  dsimp only [fubiniStudyKahlerForm, fubiniStudyForm]
  rw [hinner w w, hinner a b, hinner b a, hinner a w, hinner w b, hinner b w, hinner w a]
  have hww : star w * w = (Complex.normSq w : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hnum : (1 + star w * w) * (star a * b) - star a * w * (star w * b) = star a * b := by ring
  have hnum' : (1 + star w * w) * (star b * a) - star b * w * (star w * a) = star b * a := by ring
  rw [hnum, hnum', hww]
  have hdiff : -(Complex.I / 2) * (star a * b - star b * a) =
      ((a.re * b.im - a.im * b.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp; ring
  have hcalc : -(Complex.I / 2) *
      (star a * b / (1 + (Complex.normSq w : ℂ)) ^ 2 -
        star b * a / (1 + (Complex.normSq w : ℂ)) ^ 2) =
      (-(Complex.I / 2) * (star a * b - star b * a)) / (1 + (Complex.normSq w : ℂ)) ^ 2 := by
    ring
  rw [hcalc, hdiff]
  push_cast
  rfl

/-- Exact integral of `fubiniStudyGlobalForm N` over the constant 2-simplex `constInfSimplex` is
`0`. -/
lemma simplexIntegral_constInfSimplex_fubiniStudy {N : ℕ} (hN : 1 ≤ N) :
    simplexIntegral N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (constInfSimplex.{u} N hN) (fubiniStudyGlobalForm.{u} N) = 0 := by
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  have hagree : ∀ (x : Fin 2 → ℝ) (hx : x ∈ stdEuclideanSimplex 2),
      projInfPoint.{u} N hN =
        (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN)))
          (simplexEmbedToStd 2 ⟨x, hx⟩) := fun _ _ ↦ by
    dsimp only [constInfSimplex]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [simplexIntegral_eq_of_ext (constInfSimplex.{u} N hN) isOpen_univ (Set.subset_univ _)
    continuousOn_const hagree (fun _ _ ↦ contDiffOn_const)]
  dsimp only [euclideanSimplexIntegral]
  have hzero : ∀ x ∈ stdEuclideanSimplex 2,
      pullbackAlongSmoothMap N M 2 2 Set.univ (fun _ ↦ projInfPoint.{u} N hN)
          (fubiniStudyGlobalForm.{u} N) x (fun j ↦ Pi.single j (1 : ℝ)) = 0 := fun x _ ↦ by
    let e1 := projSpaceOpenChart.{u} N ⟨1, by omega⟩
    have hinf_mem : projInfPoint.{u} N hN ∈ e1.source := e1.map_target (Set.mem_univ _)
    rw [pullbackAlongSmoothMap_chart_indep isOpen_univ continuousOn_const
      (fun _ _ ↦ contDiffOn_const) (fubiniStudyGlobalForm.{u} N) ⟨⟨1, by omega⟩, rfl⟩
      (Set.mem_univ x) hinf_mem]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hfd : fderiv ℝ (e1 ∘ fun _ : Fin 2 → ℝ ↦ projInfPoint.{u} N hN) x = 0 :=
      fderiv_const_apply _
    rw [hfd]
    exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl
  rw [setIntegral_congr_fun (measurableSet_stdEuclideanSimplex 2) hzero, integral_zero]

/-- Radial Fubini–Study pullback density `g(s) = φ(1-s) (φ(1-s) + 2 s φ'(1-s)) / (φ(1-s)² + s)²`
for the smooth `ℙ¹` 2-simplex on `ℙ^N_ℂ(ℂ)`. -/
private def cp1RadialDensity (s : ℝ) : ℝ :=
  Real.smoothTransition (1 - s) *
    (Real.smoothTransition (1 - s) + 2 * s * deriv Real.smoothTransition (1 - s)) /
    (Real.smoothTransition (1 - s) ^ 2 + s) ^ 2

private lemma cp1RadialDenom_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < Real.smoothTransition (1 - s) ^ 2 + s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [sub_zero, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
  · positivity

private lemma continuous_cp1RadialDensity_prod :
    Continuous (fun p : ℝ × ℝ ↦ cp1RadialDensity (p.1 ^ 2 + p.2 ^ 2)) := by
  have hcd_st : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    hcd_st.continuous_deriv (by norm_num)
  have hs_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2))) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub hs_cont)
  have hd_comp : Continuous
      (fun p : ℝ × ℝ ↦ deriv Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2))) :=
    hd_cont.comp (continuous_const.sub hs_cont)
  refine (hφ_cont.mul (hφ_cont.add ((continuous_const.mul hs_cont).mul hd_comp))).div
    (((hφ_cont.pow 2).add hs_cont).pow 2) fun p ↦ ?_
  exact pow_ne_zero 2 (cp1RadialDenom_pos (by positivity)).ne'

private lemma integral_cp1RadialDensity_eq_pi :
    (∫ p : ℝ × ℝ, cp1RadialDensity (p.1 ^ 2 + p.2 ^ 2)) = Real.pi := by
  rw [← integral_comp_polarCoord_symm]
  have hpolar_eq :
      (∫ p in polarCoord.target,
          p.1 • cp1RadialDensity ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 * cp1RadialDensity (p.1 ^ 2)) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    have hr2 : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      have hcs := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [hcs]
        _ = p.1 ^ 2 := mul_one _
    rw [hr2, smul_eq_mul, mul_one]
  rw [hpolar_eq]
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (fun r : ℝ ↦ r * cp1RadialDensity (r ^ 2)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2
      ∂(volume.prod volume)) = Real.pi
  rw [MeasureTheory.setIntegral_prod_mul
    (f := fun r : ℝ ↦ r * cp1RadialDensity (r ^ 2)) (g := fun _ : ℝ ↦ (1 : ℝ))]
  have htheta : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le
      (by linarith [Real.pi_pos])]
    ring
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r * cp1RadialDensity (r ^ 2)) = 1 / 2 := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hr
        by_cases h1 : r ≤ 1
        · exact Or.inl ⟨hr, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro r h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2]
    have hrg_cont : Continuous (fun r : ℝ ↦ r * cp1RadialDensity (r ^ 2)) := by
      have h1 : Continuous (fun r : ℝ ↦ cp1RadialDensity (r ^ 2)) := by
        simpa [Function.comp_def] using continuous_cp1RadialDensity_prod.comp
          (Continuous.prodMk continuous_id (continuous_const (y := (0 : ℝ))))
      exact continuous_id.mul h1
    have hint_ioc :
        IntegrableOn (fun r : ℝ ↦ r * cp1RadialDensity (r ^ 2)) (Set.Ioc (0 : ℝ) 1) volume :=
      (hrg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hzero_ioi : ∀ r ∈ Set.Ioi (1 : ℝ), r * cp1RadialDensity (r ^ 2) = 0 := fun r hr ↦ by
      have h1 : 1 < r := hr
      dsimp only [cp1RadialDensity]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)]
      simp
    have hint_ioi :
        IntegrableOn (fun r : ℝ ↦ r * cp1RadialDensity (r ^ 2)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun
        (fun r hr ↦ (hzero_ioi r hr).symm) measurableSet_Ioi
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
      setIntegral_congr_fun measurableSet_Ioi hzero_ioi, integral_zero, add_zero,
      ← intervalIntegral.integral_of_le zero_le_one]
    let H : ℝ → ℝ := fun r ↦
      -(Real.smoothTransition (1 - r ^ 2) ^ 2) /
        (2 * (Real.smoothTransition (1 - r ^ 2) ^ 2 + r ^ 2))
    have hH_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (r * cp1RadialDensity (r ^ 2)) r := by
      intro r _
      let φ := Real.smoothTransition (1 - r ^ 2)
      let dφ := deriv Real.smoothTransition (1 - r ^ 2)
      have hst : HasDerivAt Real.smoothTransition dφ (1 - r ^ 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have h1mr2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r)
        have hsub := (hasDerivAt_const r (1 : ℝ)).fun_sub hsq
        have heq : (0 : ℝ) - 2 * r = -2 * r := by ring
        rwa [heq] at hsub
      have hφ_d : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (1 - s ^ 2)) (dφ * (-2 * r)) r :=
        by simpa only [Function.comp_def] using hst.comp r h1mr2
      have ha_d : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (1 - s ^ 2) ^ 2)
          (2 * φ * (dφ * (-2 * r))) r := by
        have hp := hφ_d.fun_pow 2
        have heq : ((2 : ℕ) : ℝ) * φ ^ (2 - 1) * (dφ * (-2 * r)) = 2 * φ * (dφ * (-2 * r)) := by
          norm_num
        rwa [heq] at hp
      have hnum_d : HasDerivAt (fun s : ℝ ↦ -(Real.smoothTransition (1 - s ^ 2) ^ 2))
          (-(2 * φ * (dφ * (-2 * r)))) r := ha_d.fun_neg
      have hb_d : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (1 - s ^ 2) ^ 2 + s ^ 2)
          (2 * φ * (dφ * (-2 * r)) + 2 * r) r :=
        ha_d.fun_add (by simpa using hasDerivAt_pow 2 r)
      have hden_d : HasDerivAt (fun s : ℝ ↦ 2 * (Real.smoothTransition (1 - s ^ 2) ^ 2 + s ^ 2))
          (2 * (2 * φ * (dφ * (-2 * r)) + 2 * r)) r := hb_d.const_mul 2
      have hb_ne : φ ^ 2 + r ^ 2 ≠ 0 := (cp1RadialDenom_pos (sq_nonneg r)).ne'
      have hden_ne : 2 * (φ ^ 2 + r ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hb_ne
      have hdiv := hnum_d.fun_div hden_d hden_ne
      have hsimp :
          (-(2 * φ * (dφ * (-2 * r))) * (2 * (φ ^ 2 + r ^ 2)) -
            -(φ ^ 2) * (2 * (2 * φ * (dφ * (-2 * r)) + 2 * r))) /
            (2 * (φ ^ 2 + r ^ 2)) ^ 2 = r * cp1RadialDensity (r ^ 2) := by
        dsimp only [cp1RadialDensity, φ, dφ]
        field_simp [hb_ne]
        ring
      rwa [hsimp] at hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (hrg_cont.intervalIntegrable 0 1)]
    dsimp only [H]
    norm_num [Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl]
  rw [hrad, htheta]
  ring

private lemma integral_cp1RadialDensity_affine_eq_pi :
    (∫ p : ℝ × ℝ, 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)) = Real.pi := by
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ cp1RadialDensity (p.1 ^ 2 + p.2 ^ 2)) volume := by
    refine continuous_cp1RadialDensity_prod.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 1) ?_)
    intro p hp
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hsum : 1 < p.1 ^ 2 + p.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hgt
      rcases hgt with h1 | h2
      · have h1sq : 1 < p.1 ^ 2 := by nlinarith [abs_nonneg p.1, sq_abs p.1]
        nlinarith [sq_nonneg p.2]
      · have h2sq : 1 < p.2 ^ 2 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
        nlinarith [sq_nonneg p.1]
    apply hp
    dsimp only [cp1RadialDensity]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have haff_int :
      Integrable (fun p : ℝ × ℝ ↦
        64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)) volume := by
    have hψ_cont : Continuous (fun p : ℝ × ℝ ↦ (8 * p.1 - 2, 8 * p.2 - 2)) := by fun_prop
    have hcomp : Continuous
        (fun p : ℝ × ℝ ↦ cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)) := by
      simpa only [Function.comp_def] using continuous_cp1RadialDensity_prod.comp hψ_cont
    have hcont : Continuous
        (fun p : ℝ × ℝ ↦ 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)) :=
      continuous_const.mul hcomp
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 1) ?_)
    intro p hp
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hge1 : 1 ≤ (8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hgt
      rcases hgt with h1 | h2
      · rw [lt_abs] at h1
        rcases h1 with h1 | h1 <;> nlinarith [sq_nonneg (8 * p.2 - 2)]
      · rw [lt_abs] at h2
        rcases h2 with h2 | h2 <;> nlinarith [sq_nonneg (8 * p.1 - 2)]
    apply hp
    dsimp only [cp1RadialDensity]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have hstep_aff :
      (∫ p : ℝ × ℝ, 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)) =
        ∫ p : ℝ × ℝ, cp1RadialDensity (p.1 ^ 2 + p.2 ^ 2) := by
    change (∫ p : ℝ × ℝ, 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2)
        ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, cp1RadialDensity (p.1 ^ 2 + p.2 ^ 2) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ haff_int, MeasureTheory.integral_prod _ hg_int]
    have hinner : ∀ a : ℝ,
        (∫ b : ℝ, 64 * cp1RadialDensity ((8 * a - 2) ^ 2 + (8 * b - 2) ^ 2)) =
          8 * ∫ v : ℝ, cp1RadialDensity ((8 * a - 2) ^ 2 + v ^ 2) := fun a ↦ by
      rw [MeasureTheory.integral_const_mul]
      have hch := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ cp1RadialDensity ((8 * a - 2) ^ 2 + (t - 2) ^ 2)) (8 : ℝ)
      rw [hch, MeasureTheory.integral_sub_right_eq_self
        (fun v : ℝ ↦ cp1RadialDensity ((8 * a - 2) ^ 2 + v ^ 2)) (2 : ℝ)]
      norm_num
      ring
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul]
    have hch := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ ∫ v : ℝ, cp1RadialDensity ((t - 2) ^ 2 + v ^ 2)) (8 : ℝ)
    rw [hch, MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ ∫ v : ℝ, cp1RadialDensity (u ^ 2 + v ^ 2)) (2 : ℝ)]
    norm_num
    ring
  exact hstep_aff.trans integral_cp1RadialDensity_eq_pi

/-- **Exact Evaluation `∫_{σ_CP1} ω_FS = π` on `ℙ^N_ℂ(ℂ)` (`N ≥ 1`)**:
the Fubini–Study integral over the smooth `ℙ¹` 2-simplex equals `Real.pi` (purely real, zero
imaginary part), proved via polar coordinates (`integral_comp_polarCoord_symm`) and 1D FTC on the
globally smooth primitive `H(r) = -φ(1 - r²)² / (2 (φ(1 - r²)² + r²))`! -/
theorem simplexIntegral_smoothCP1Simplex_fubiniStudy_eq_pi {N : ℕ} (hN : 1 ≤ N) :
    simplexIntegral N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
      (smoothCP1Simplex.{u} N hN) (fubiniStudyGlobalForm.{u} N) = (Real.pi : ℂ) := by
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  have hconj_fs : conjForm N M 2 (fubiniStudyGlobalForm.{u} N) = fubiniStudyGlobalForm.{u} N := by
    ext e he w v
    rw [conjForm_inChart]
    exact congrArg (fun η ↦ η v)
      (conjAltForm_eq_self_of_real _ ((fubiniStudyKahlerMetric.{u} N).real e he w))
  have him : (simplexIntegral N M 2 (smoothCP1Simplex.{u} N hN)
      (fubiniStudyGlobalForm.{u} N)).im = 0 := by
    have hstar := simplexIntegral_conj (smoothCP1Simplex.{u} N hN) (fubiniStudyGlobalForm.{u} N)
    rw [hconj_fs] at hstar
    have him' := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have hcd_all : ∀ e ∈ atlas (Fin N → ℂ) M,
        ContDiffOn ℝ ∞ (e ∘ smoothCP1Fun.{u} N hN)
          (Set.univ ∩ smoothCP1Fun.{u} N hN ⁻¹' e.source) := by
      intro e he x hx
      by_cases hρ : cp1RhoSq x < 1
      · let e0 := projSpaceOpenChart.{u} N (0 : Fin (N + 1))
        have he0 : e0 ∈ atlas (Fin N → ℂ) M := ⟨0, rfl⟩
        have hx0 : smoothCP1Fun.{u} N hN x ∈ e0.source := by
          rw [smoothCP1Fun_eq_chart0 hN hρ]; exact e0.map_target (Set.mem_univ _)
        let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ cp1RhoSq y < 1)
        have hD_open : IsOpen D := isOpen_lt contDiff_cp1RhoSq.continuous continuous_const
        let g0 : (Fin 2 → ℝ) → Fin N → ℂ :=
          fun y ↦ Pi.single ⟨0, hN⟩ (cp1ZCoord y / (cp1Phi y : ℂ))
        have hg0_cd : ContDiffAt ℝ ∞ g0 x :=
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
            ⟨0, hN⟩).contDiff.contDiffAt.comp x
            (contDiffAt_complex_div contDiff_cp1ZCoord.contDiffAt
              (Complex.ofRealCLM.contDiff.comp contDiff_cp1Phi).contDiffAt
              (Complex.ofReal_ne_zero.mpr (cp1Phi_pos_of_lt_one hρ).ne'))
        have hev0 : (e0 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x] g0 := by
          filter_upwards [hD_open.mem_nhds hρ] with y hy
          change e0 (smoothCP1Fun.{u} N hN y) = g0 y
          rw [smoothCP1Fun_eq_chart0 hN hy, e0.right_inv (Set.mem_univ _)]
        have hcd0 : ContDiffAt ℝ ∞ (e0 ∘ smoothCP1Fun.{u} N hN) x :=
          hg0_cd.congr_of_eventuallyEq hev0
        have htr_cd : ContDiffAt ℝ ∞ (e ∘ e0.symm) (e0 (smoothCP1Fun.{u} N hN x)) :=
          ((chartTransition_contDiffOn_real he0 he).of_le (by simp)).contDiffAt
            ((e0.symm.trans e).open_source.mem_nhds
              ⟨e0.map_source hx0, by simpa [e0.left_inv hx0] using hx.2⟩)
        have hev : (e ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x]
            ((e ∘ e0.symm) ∘ (e0 ∘ smoothCP1Fun.{u} N hN)) := by
          filter_upwards [(e0.open_source.preimage (continuous_smoothCP1Fun.{u} N hN)).mem_nhds hx0]
            with y hy
          change e (smoothCP1Fun.{u} N hN y) = e (e0.symm (e0 (smoothCP1Fun.{u} N hN y)))
          rw [e0.left_inv hy]
        exact ((htr_cd.comp x hcd0).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hpos : 0 < cp1RhoSq x := by linarith
        let e1 := projSpaceOpenChart.{u} N ⟨1, by omega⟩
        have he1 : e1 ∈ atlas (Fin N → ℂ) M := ⟨⟨1, by omega⟩, rfl⟩
        have hx1 : smoothCP1Fun.{u} N hN x ∈ e1.source := by
          rw [smoothCP1Fun_eq_chart1 hN hpos]; exact e1.map_target (Set.mem_univ _)
        let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ (0 : ℝ) < cp1RhoSq y)
        have hD_open : IsOpen D := isOpen_lt continuous_const contDiff_cp1RhoSq.continuous
        let g1 : (Fin 2 → ℝ) → Fin N → ℂ :=
          fun y ↦ Pi.single ⟨0, hN⟩ ((cp1Phi y : ℂ) / cp1ZCoord y)
        have hg1_cd : ContDiffAt ℝ ∞ g1 x :=
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ)
            ⟨0, hN⟩).contDiff.contDiffAt.comp x
            (contDiffAt_complex_div (Complex.ofRealCLM.contDiff.comp contDiff_cp1Phi).contDiffAt
              contDiff_cp1ZCoord.contDiffAt (cp1ZCoord_ne_zero_of_pos hpos))
        have hev1 : (e1 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x] g1 := by
          filter_upwards [hD_open.mem_nhds hpos] with y hy
          change e1 (smoothCP1Fun.{u} N hN y) = g1 y
          rw [smoothCP1Fun_eq_chart1 hN hy, e1.right_inv (Set.mem_univ _)]
        have hcd1 : ContDiffAt ℝ ∞ (e1 ∘ smoothCP1Fun.{u} N hN) x :=
          hg1_cd.congr_of_eventuallyEq hev1
        have htr_cd : ContDiffAt ℝ ∞ (e ∘ e1.symm) (e1 (smoothCP1Fun.{u} N hN x)) :=
          ((chartTransition_contDiffOn_real he1 he).of_le (by simp)).contDiffAt
            ((e1.symm.trans e).open_source.mem_nhds
              ⟨e1.map_source hx1, by simpa [e1.left_inv hx1] using hx.2⟩)
        have hev : (e ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x]
            ((e ∘ e1.symm) ∘ (e1 ∘ smoothCP1Fun.{u} N hN)) := by
          filter_upwards [(e1.open_source.preimage (continuous_smoothCP1Fun.{u} N hN)).mem_nhds hx1]
            with y hy
          change e (smoothCP1Fun.{u} N hN y) = e (e1.symm (e1 (smoothCP1Fun.{u} N hN y)))
          rw [e1.left_inv hy]
        exact ((htr_cd.comp x hcd1).congr_of_eventuallyEq hev).contDiffWithinAt
    have hagree : ∀ (x : Fin 2 → ℝ) (hx : x ∈ stdEuclideanSimplex 2),
        smoothCP1Fun.{u} N hN x =
          (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN)))
            (simplexEmbedToStd 2 ⟨x, hx⟩) := fun _ _ ↦ by
      dsimp only [smoothCP1Simplex]
      rw [Equiv.apply_symm_apply]
      rfl
    rw [simplexIntegral_eq_of_ext (smoothCP1Simplex.{u} N hN) isOpen_univ (Set.subset_univ _)
      (continuous_smoothCP1Fun.{u} N hN).continuousOn hagree hcd_all]
    let G : (Fin 2 → ℝ) → ℂ := fun x ↦
      pullbackAlongSmoothMap N M 2 2 Set.univ (smoothCP1Fun.{u} N hN)
        (fubiniStudyGlobalForm.{u} N) x (fun j ↦ Pi.single j (1 : ℝ))
    let F : (Fin 2 → ℝ) → ℝ := fun x ↦ (G x).re
    have hG_cont : Continuous G := by
      have hpb := (contDiffOn_pullbackAlongSmoothMap isOpen_univ
        (continuous_smoothCP1Fun.{u} N hN).continuousOn hcd_all
        (fubiniStudyGlobalForm.{u} N)).continuousOn
      rw [continuousOn_univ] at hpb
      exact (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℂ
        (fun j ↦ Pi.single j (1 : ℝ))).continuous.comp hpb
    have hF_cont : Continuous F := Complex.continuous_re.comp hG_cont
    have hG_int : IntegrableOn G (stdEuclideanSimplex 2) volume :=
      hG_cont.continuousOn.integrableOn_compact (isCompact_stdEuclideanSimplex 2)
    have hre_eq : (euclideanSimplexIntegral 2
        (pullbackAlongSmoothMap N M 2 2 Set.univ (smoothCP1Fun.{u} N hN)
          (fubiniStudyGlobalForm.{u} N))).re = ∫ x in stdEuclideanSimplex 2, F x := by
      change Complex.reCLM (∫ x in stdEuclideanSimplex 2, G x) = _
      rw [← Complex.reCLM.integral_comp_comm hG_int]
      rfl
    rw [hre_eq]
    -- Exact evaluation of `F x` on the open unit disk `cp1RhoSq x < 1`:
    have hF_disk : ∀ x : Fin 2 → ℝ, cp1RhoSq x < 1 →
        F x = 64 * (cp1Phi x)⁻¹ *
          ((cp1Phi x)⁻¹ + 2 * cp1RhoSq x *
            (deriv Real.smoothTransition (1 - cp1RhoSq x) / (cp1Phi x) ^ 2)) /
          (1 + Complex.normSq (cp1ZCoord x / (cp1Phi x : ℂ))) ^ 2 := by
      intro x hx
      let e0 := projSpaceOpenChart.{u} N (0 : Fin (N + 1))
      have hx0 : smoothCP1Fun.{u} N hN x ∈ e0.source := by
        rw [smoothCP1Fun_eq_chart0 hN hx]; exact e0.map_target (Set.mem_univ _)
      have hpb : G x = (fubiniStudyAltForm (e0 (smoothCP1Fun.{u} N hN x)))
          ![fderiv ℝ (e0 ∘ smoothCP1Fun.{u} N hN) x (Pi.single 0 (1 : ℝ)),
            fderiv ℝ (e0 ∘ smoothCP1Fun.{u} N hN) x (Pi.single 1 (1 : ℝ))] := by
        dsimp only [G]
        rw [pullbackAlongSmoothMap_chart_indep isOpen_univ
          (continuous_smoothCP1Fun.{u} N hN).continuousOn hcd_all
          (fubiniStudyGlobalForm.{u} N) ⟨0, rfl⟩ (Set.mem_univ x) hx0]
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        change (fubiniStudyAltForm (e0 (smoothCP1Fun.{u} N hN x))) _ = _
        congr 1
        ext j
        fin_cases j <;> rfl
      let D : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ cp1RhoSq y < 1)
      have hD_open : IsOpen D := isOpen_lt contDiff_cp1RhoSq.continuous continuous_const
      let wfun : (Fin 2 → ℝ) → ℂ := fun y ↦ ((cp1Phi y)⁻¹ : ℝ) • cp1ZCoord y
      have hw_eq_div : ∀ y, wfun y = cp1ZCoord y / (cp1Phi y : ℂ) := fun y ↦ by
        simp [wfun, Complex.real_smul, div_eq_inv_mul]
      have hev : (e0 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x]
          fun y ↦ Pi.single ⟨0, hN⟩ (wfun y) := by
        filter_upwards [hD_open.mem_nhds hx] with y hy
        change e0 (smoothCP1Fun.{u} N hN y) = Pi.single ⟨0, hN⟩ (wfun y)
        rw [smoothCP1Fun_eq_chart0 hN hy, e0.right_inv (Set.mem_univ _), hw_eq_div]
      have he0_at : e0 (smoothCP1Fun.{u} N hN x) =
          Pi.single ⟨0, hN⟩ (cp1ZCoord x / (cp1Phi x : ℂ)) := by
        rw [smoothCP1Fun_eq_chart0 hN hx, e0.right_inv (Set.mem_univ _)]
      have hφ_pos : 0 < cp1Phi x := cp1Phi_pos_of_lt_one hx
      let r₀ : ℝ := (cp1Phi x)⁻¹
      let dφ : ℝ := deriv Real.smoothTransition (1 - cp1RhoSq x)
      let dr : ℝ := dφ / (cp1Phi x) ^ 2
      let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
      let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
      have hU_fd : HasFDerivAt cp1U ((8 : ℝ) • p0) x :=
        ((p0.hasFDerivAt (x := x)).const_mul 8).sub_const 2
      have hV_fd : HasFDerivAt cp1V ((8 : ℝ) • p1) x :=
        ((p1.hasFDerivAt (x := x)).const_mul 8).sub_const 2
      have hρ_fd : HasFDerivAt cp1RhoSq
          ((16 * cp1U x) • p0 + (16 * cp1V x) • p1) x := by
        have hadd := (hU_fd.pow 2).fun_add (hV_fd.pow 2)
        have hL : (2 • cp1U x ^ (2 - 1)) • (8 : ℝ) • p0 + (2 • cp1V x ^ (2 - 1)) • (8 : ℝ) • p1 =
            (16 * cp1U x) • p0 + (16 * cp1V x) • p1 := by
          ext v; simp [p0, p1]; ring
        rwa [hL] at hadd
      have h1mρ_fd : HasFDerivAt (fun y ↦ 1 - cp1RhoSq y)
          (-((16 * cp1U x) • p0 + (16 * cp1V x) • p1)) x := by
        have hsub := (hasFDerivAt_const (1 : ℝ) x).fun_sub hρ_fd
        rwa [zero_sub] at hsub
      have hinv_d : HasDerivAt (fun s : ℝ ↦ (Real.smoothTransition s)⁻¹) (-dr) (1 - cp1RhoSq x) :=
        by
          have hst : HasDerivAt Real.smoothTransition dφ (1 - cp1RhoSq x) :=
            ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
          have hcomp := (hasDerivAt_inv hφ_pos.ne').comp (1 - cp1RhoSq x) hst
          have heq : -(cp1Phi x ^ 2)⁻¹ * dφ = -dr := by dsimp [dr]; ring
          rwa [heq] at hcomp
      have hr_fd : HasFDerivAt (fun y ↦ (cp1Phi y)⁻¹)
          (dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1)) x := by
        have hcomp := hinv_d.comp_hasFDerivAt x h1mρ_fd
        have hL : (-dr) • -((16 * cp1U x) • p0 + (16 * cp1V x) • p1) =
            dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1) := by
          ext v; simp; ring
        rwa [hL] at hcomp
      let Lz : (Fin 2 → ℝ) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((8 : ℝ) • p0) +
          (Complex.I • Complex.ofRealCLM).comp ((8 : ℝ) • p1)
      have hz_fd : HasFDerivAt cp1ZCoord Lz x := by
        have h1 := Complex.ofRealCLM.hasFDerivAt.comp x hU_fd
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x hV_fd).mul_const Complex.I
        have hadd := h1.fun_add h2
        have hL : Complex.ofRealCLM.comp ((8 : ℝ) • p0) +
            Complex.I • Complex.ofRealCLM.comp ((8 : ℝ) • p1) = Lz := by
          ext v; simp [Lz]; ring
        rwa [hL] at hadd
      have hw_fd : HasFDerivAt wfun
          ((dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1)).smulRight (cp1ZCoord x) +
            r₀ • Lz) x := by
        have hsm := hr_fd.fun_smul hz_fd
        have hL : r₀ • Lz +
            (dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1)).smulRight (cp1ZCoord x) =
            (dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1)).smulRight (cp1ZCoord x) +
            r₀ • Lz := add_comm _ _
        rwa [hL] at hsm
      let inc0 : ℂ →L[ℝ] (Fin N → ℂ) :=
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) ⟨0, hN⟩
      have hcomp_fd : HasFDerivAt (e0 ∘ smoothCP1Fun.{u} N hN)
          (inc0.comp
            ((dr • ((16 * cp1U x) • p0 + (16 * cp1V x) • p1)).smulRight (cp1ZCoord x) +
              r₀ • Lz)) x :=
        (inc0.hasFDerivAt.comp x hw_fd).congr_of_eventuallyEq hev
      let a : ℂ := ((16 * cp1U x * dr : ℝ) : ℂ) * cp1ZCoord x + ((8 * r₀ : ℝ) : ℂ)
      let b : ℂ := ((16 * cp1V x * dr : ℝ) : ℂ) * cp1ZCoord x + ((8 * r₀ : ℝ) : ℂ) * Complex.I
      have hfd0 : fderiv ℝ (e0 ∘ smoothCP1Fun.{u} N hN) x (Pi.single 0 (1 : ℝ)) =
          Pi.single ⟨0, hN⟩ a := by
        rw [hcomp_fd.fderiv]
        change (Pi.single ⟨0, hN⟩ _ : Fin N → ℂ) = Pi.single ⟨0, hN⟩ a
        congr 1; simp [a, Lz, p0, p1, Complex.real_smul]; ring
      have hfd1 : fderiv ℝ (e0 ∘ smoothCP1Fun.{u} N hN) x (Pi.single 1 (1 : ℝ)) =
          Pi.single ⟨0, hN⟩ b := by
        rw [hcomp_fd.fderiv]
        change (Pi.single ⟨0, hN⟩ _ : Fin N → ℂ) = Pi.single ⟨0, hN⟩ b
        congr 1; simp [b, Lz, p0, p1, Complex.real_smul]; ring
      dsimp only [F]
      rw [hpb, he0_at, hfd0, hfd1, fubiniStudyAltForm_apply, fubiniStudyKahlerForm_single,
        Complex.ofReal_re]
      congr 1
      have hdet : a.re * b.im - a.im * b.re = 64 * r₀ * (r₀ + 2 * cp1RhoSq x * dr) := by
        simp [a, b, cp1ZCoord, cp1RhoSq]; ring
      exact hdet
    -- `F x = 0` on the open exterior `{1 < cp1RhoSq x}`:
    have hF_ext : ∀ x : Fin 2 → ℝ, 1 < cp1RhoSq x → F x = 0 := by
      intro x hx
      let e1 := projSpaceOpenChart.{u} N ⟨1, by omega⟩
      have hx1 : smoothCP1Fun.{u} N hN x ∈ e1.source := by
        rw [smoothCP1Fun_eq_inf_of_one_le hN (le_of_lt hx)]
        exact e1.map_target (Set.mem_univ _)
      have hpb : G x = (fubiniStudyAltForm (e1 (smoothCP1Fun.{u} N hN x))).compContinuousLinearMap
          (fderiv ℝ (e1 ∘ smoothCP1Fun.{u} N hN) x) (fun j ↦ Pi.single j (1 : ℝ)) := by
        dsimp only [G]
        rw [pullbackAlongSmoothMap_chart_indep isOpen_univ
          (continuous_smoothCP1Fun.{u} N hN).continuousOn hcd_all
          (fubiniStudyGlobalForm.{u} N) ⟨⟨1, by omega⟩, rfl⟩ (Set.mem_univ x) hx1]
        rfl
      let E : Set (Fin 2 → ℝ) := Set.ofPred (fun y : Fin 2 → ℝ ↦ (1 : ℝ) < cp1RhoSq y)
      have hE_open : IsOpen E := isOpen_lt continuous_const contDiff_cp1RhoSq.continuous
      have hev : (e1 ∘ smoothCP1Fun.{u} N hN) =ᶠ[𝓝 x] (fun _ ↦ (0 : Fin N → ℂ)) := by
        filter_upwards [hE_open.mem_nhds hx] with y hy
        change e1 (smoothCP1Fun.{u} N hN y) = 0
        rw [smoothCP1Fun_eq_inf_of_one_le hN (le_of_lt hy), projInfPoint,
          e1.right_inv (Set.mem_univ _)]
      have hfd0 : fderiv ℝ (e1 ∘ smoothCP1Fun.{u} N hN) x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      dsimp only [F]
      rw [hpb, hfd0, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have h0 : (fubiniStudyAltForm (e1 (smoothCP1Fun.{u} N hN x)))
          ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin N → ℂ)) ∘ fun j ↦ Pi.single j (1 : ℝ)) = 0 :=
        ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl
      rw [h0, Complex.zero_re]
    -- `F x = 0` on the boundary circle `{cp1RhoSq x = 1}` as well, by continuity from outside:
    have hF_one_le : ∀ x : Fin 2 → ℝ, 1 ≤ cp1RhoSq x → F x = 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx with heq | hgt
      · let c : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
        let seq : ℕ → Fin 2 → ℝ := fun k ↦ c + (1 + ((k : ℝ) + 1)⁻¹) • (x - c)
        have hseq_gt : ∀ k : ℕ, 1 < cp1RhoSq (seq k) := fun k ↦ by
          have ht : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
          have hu : cp1U (seq k) = (1 + ((k : ℝ) + 1)⁻¹) * cp1U x := by dsimp [seq, cp1U, c]; ring
          have hv : cp1V (seq k) = (1 + ((k : ℝ) + 1)⁻¹) * cp1V x := by dsimp [seq, cp1V, c]; ring
          have hρ : cp1RhoSq (seq k) = (1 + ((k : ℝ) + 1)⁻¹) ^ 2 * cp1RhoSq x := by
            dsimp [cp1RhoSq]; rw [hu, hv]; ring
          rw [hρ, ← heq, mul_one]; nlinarith
        have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 x) := by
          have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
            simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add hinv
          have h2 := (tendsto_const_nhds (x := c)).add (h1.smul (tendsto_const_nhds (x := x - c)))
          simpa [seq, one_smul, add_sub_cancel] using h2
        have hF_tendsto : Filter.Tendsto (fun k ↦ F (seq k)) Filter.atTop (𝓝 (F x)) :=
          (hF_cont.tendsto x).comp hseq_tendsto
        have hF_zero : (fun k ↦ F (seq k)) = fun _ ↦ (0 : ℝ) := funext fun k ↦ hF_ext _ (hseq_gt k)
        rw [hF_zero] at hF_tendsto
        exact tendsto_nhds_unique hF_tendsto tendsto_const_nhds
      · exact hF_ext x hgt
    have hF_eq : ∀ x : Fin 2 → ℝ, F x = 64 * cp1RadialDensity (cp1RhoSq x) := fun x ↦ by
      by_cases hlt : cp1RhoSq x < 1
      · rw [hF_disk x hlt]
        have hφ_pos : 0 < cp1Phi x := cp1Phi_pos_of_lt_one hlt
        have hφ_ne : cp1Phi x ≠ 0 := hφ_pos.ne'
        have hns : Complex.normSq (cp1ZCoord x / (cp1Phi x : ℂ)) = cp1RhoSq x / (cp1Phi x) ^ 2 := by
          rw [map_div₀, Complex.normSq_ofReal]
          have hz : Complex.normSq (cp1ZCoord x) = cp1RhoSq x := by
            dsimp [cp1ZCoord, cp1RhoSq]; simp [Complex.normSq_apply]; ring
          rw [hz, sq]
        have hden : Real.smoothTransition (1 - cp1RhoSq x) ^ 2 + cp1RhoSq x ≠ 0 :=
          (cp1RadialDenom_pos (by dsimp [cp1RhoSq]; positivity)).ne'
        rw [hns]
        dsimp only [cp1RadialDensity, cp1Phi] at hφ_ne hden ⊢
        field_simp [hφ_ne, hden]
      · have hge : 1 ≤ cp1RhoSq x := le_of_not_gt hlt
        rw [hF_one_le x hge]
        dsimp only [cp1RadialDensity]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
    have hF_compl : ∀ x : Fin 2 → ℝ, x ∉ stdEuclideanSimplex 2 → F x = 0 := fun x hx ↦ by
      apply hF_one_le x
      by_contra hlt
      push Not at hlt
      apply hx
      have hu2 : (8 * x 0 - 2) ^ 2 < 1 := by
        dsimp [cp1RhoSq, cp1U, cp1V] at hlt; nlinarith [sq_nonneg (8 * x 1 - 2)]
      have hv2 : (8 * x 1 - 2) ^ 2 < 1 := by
        dsimp [cp1RhoSq, cp1U, cp1V] at hlt; nlinarith [sq_nonneg (8 * x 0 - 2)]
      have hx0_lt : x 0 < 3 / 8 := by nlinarith
      have hx1_lt : x 1 < 3 / 8 := by nlinarith
      refine ⟨fun j ↦ ?_, ?_⟩
      · fin_cases j
        · change 0 ≤ x 0; nlinarith
        · change 0 ≤ x 1; nlinarith
      · rw [Fin.sum_univ_two]; linarith
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hF_compl]
    let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hmp2 : MeasurePreserving e2 volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hstep_prod :
        (∫ x : Fin 2 → ℝ, F x) =
          ∫ p : ℝ × ℝ, 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2) := by
      have hcomp := hmp2.integral_comp e2.measurableEmbedding
        (fun p : ℝ × ℝ ↦ 64 * cp1RadialDensity ((8 * p.1 - 2) ^ 2 + (8 * p.2 - 2) ^ 2))
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [hF_eq x]
      rfl
    rw [hstep_prod]
    exact integral_cp1RadialDensity_affine_eq_pi
  · rw [Complex.ofReal_im]
    exact him

/-- **Strict Positivity of `∫_{σ_CP1} ω_FS` on `ℙ^N_ℂ(ℂ)` (`N ≥ 1`)**:
immediate corollary of the exact period evaluation `∫_{σ_CP1} ω_FS = π`! -/
theorem simplexIntegral_smoothCP1Simplex_fubiniStudy_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (simplexIntegral N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
      (smoothCP1Simplex.{u} N hN) (fubiniStudyGlobalForm.{u} N)).re := by
  rw [simplexIntegral_smoothCP1Simplex_fubiniStudy_eq_pi.{u} hN, Complex.ofReal_re]
  exact Real.pi_pos

/-- **Sub-phase 3D-2 Concrete Non-Vanishing Theorem 1**:
`deRhamToSmoothSingular_fubiniStudy_ne_zero` proves that for EVERY `N ≥ 1`, the canonical
de Rham–to–smooth-singular comparison map sends `[ω_FS] ∈ H²_{dR}(ℙ^N_ℂ(ℂ), ℂ)` to a
**PROVABLY NON-ZERO** class in `H²_{sm}(ℙ^N_ℂ(ℂ), ℂ)`! -/
theorem deRhamToSmoothSingular_fubiniStudy_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    deRhamToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (deRhamClass (fubiniStudyGlobalForm.{u} N) (globalExtDeriv_fubiniStudyGlobalForm.{u} N)) ≠
      0 := by
  intro hzero
  have hev := congrArg
    (smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
      (smoothCP1Simplex_δ_eq_constInf.{u} hN)) hzero
  rw [smoothTwoCycleEval_deRham, simplexIntegral_constInfSimplex_fubiniStudy hN, sub_zero,
    map_zero] at hev
  have hpos := simplexIntegral_smoothCP1Simplex_fubiniStudy_pos.{u} hN
  rw [hev, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

lemma cp1UnitZ_eq_exp_mul_I {u v α : ℝ} (hpos : 0 < u ^ 2 + v ^ 2)
    (hre : Real.cos α = u / Real.sqrt (u ^ 2 + v ^ 2))
    (him : Real.sin α = v / Real.sqrt (u ^ 2 + v ^ 2)) :
    circleExp (α / (2 * Real.pi)) =
      ((u : ℂ) + (v : ℂ) * Complex.I) /
        (Real.sqrt (u ^ 2 + v ^ 2) : ℂ) := by
  dsimp only [circleExp]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hre, him]
  have hsq_ne : (Real.sqrt (u ^ 2 + v ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  push_cast
  field_simp [hsq_ne]

/-- Exact winding evaluation of `hopfChernCocycle N` on the smooth `ℙ¹` 2-cycle pushed to
`CPNTop N`: `(hopfChernCocycle N σ_cpn - hopfChernCocycle N τ_cpn : ℝ) = 1`! -/
theorem hopfChernCocycle_smoothCP1_sub_const {N : ℕ} (hN : 1 ≤ N) :
    let fIso := (projSpaceToCPNTopIso.{u} N).hom
    let σ_cpn := (TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))
    let τ_cpn := (TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))
    ((hopfChernCocycle.{u} N σ_cpn - hopfChernCocycle.{u} N τ_cpn : ℚ) : ℝ) = 1 := by
  intro fIso σ_cpn τ_cpn
  let i1 : Fin (N + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (N + 1)) ≠ i1 := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  let v_σ : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ :=
    fun t ↦ cp1Vec N hN (stdToEuclideanSimplex 2 t)
  have hv_σ_ne : ∀ t, v_σ t ≠ 0 := fun t ↦ cp1Vec_ne_zero N hN _
  have hv_σ_cont : Continuous v_σ := by
    rw [continuous_pi_iff]
    intro k
    dsimp [v_σ, cp1Vec]
    have h1 : Continuous (fun t : StdSimplex ℝ (Fin 3) ↦
        (Pi.single (0 : Fin (N + 1)) (cp1Phi (stdToEuclideanSimplex 2 t) : ℂ) :
          Fin (N + 1) → ℂ) k) := by
      by_cases hk : k = 0
      · subst hk
        simp only [Pi.single_eq_same]
        exact Complex.continuous_ofReal.comp
          (contDiff_cp1Phi.continuous.comp (continuous_stdToEuclideanSimplex 2))
      · simp only [Pi.single_eq_of_ne hk]; exact continuous_const
    have h2 : Continuous (fun t : StdSimplex ℝ (Fin 3) ↦
        (Pi.single i1 (cp1ZCoord (stdToEuclideanSimplex 2 t)) : Fin (N + 1) → ℂ) k) := by
      by_cases hk : k = i1
      · subst hk
        simp only [Pi.single_eq_same]
        exact contDiff_cp1ZCoord.continuous.comp (continuous_stdToEuclideanSimplex 2)
      · simp only [Pi.single_eq_of_ne hk]; exact continuous_const
    exact h1.add h2
  let u_σ : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ := fun t ↦ normalizeVec (v_σ t)
  let u_τ : StdSimplex ℝ (Fin 3) → Fin (N + 1) → ℂ := fun _ ↦ Pi.single i1 (1 : ℂ)
  have hu_σ_cont : Continuous u_σ := continuous_normalizeVec hv_σ_cont hv_σ_ne
  have hu_τ_cont : Continuous u_τ := continuous_const
  have hu_σ_unit : ∀ t, euclideanNormSq (u_σ t) = 1 :=
    fun t ↦ euclideanNormSq_normalizeVec (hv_σ_ne t)
  have hu_τ_unit : ∀ t, euclideanNormSq (u_τ t) = 1 := fun _ ↦ by
    dsimp [u_τ, euclideanNormSq]
    rw [Finset.sum_eq_single i1]
    · simp [Pi.single_eq_same]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ i1) h
  have hσ_map : ∀ t (hne : u_σ t ≠ 0),
      Projectivization.mk ℂ (u_σ t) hne = simplexMap σ_cpn t := fun t hne ↦ by
    have hsm : Projectivization.mk ℂ (u_σ t) hne =
        Projectivization.mk ℂ (v_σ t) (hv_σ_ne t) := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨((Real.sqrt (euclideanNormSq (v_σ t)) : ℂ)⁻¹), rfl⟩
    rw [hsm]
    change Projectivization.mk ℂ (v_σ t) (hv_σ_ne t) =
      projSpaceCanonicalHomeomorph.{u} N (smoothCP1Fun.{u} N hN (stdToEuclideanSimplex 2 t))
    dsimp only [smoothCP1Fun]
    rw [← projComplexPointsEquiv_symm_apply]
    exact ((projComplexPointsEquiv.{u} N).apply_symm_apply _).symm
  have hτ_map : ∀ t (hne : u_τ t ≠ 0),
      Projectivization.mk ℂ (u_τ t) hne = simplexMap τ_cpn t := fun t hne ↦ by
    have hinf : projInfPoint.{u} N hN =
        cpnToProjComplexPoints.{u} N (Projectivization.mk ℂ (u_τ t) hne) := by
      rw [projInfPoint, projSpaceOpenChart_symm_apply]
      congr 1
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(1 : ℂ), ?_⟩
      ext m
      rw [one_smul]
      refine Fin.succAboveCases i1 ?_ ?_ m
      · rw [Fin.insertNth_apply_same]; simp [u_τ, Pi.single_eq_same]
      · intro j
        rw [Fin.insertNth_apply_succAbove]
        simp [u_τ]
    change Projectivization.mk ℂ (u_τ t) hne =
      projSpaceCanonicalHomeomorph.{u} N (projInfPoint.{u} N hN)
    rw [hinf, ← projComplexPointsEquiv_symm_apply]
    exact ((projComplexPointsEquiv.{u} N).apply_symm_apply _).symm
  have hfaces_cpn : ∀ i : Fin 3,
      (TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ_cpn =
        (TopCat.toSSet.obj (CPNTop.{u} N)).δ i τ_cpn := fun i ↦ by
    have hnat := ConcreteCategory.congr_hom
      ((TopCat.toSSet.map fIso).naturality (SimplexCategory.δ i).op)
    have h1 : (TopCat.toSSet.obj (CPNTop.{u} N)).δ i σ_cpn =
        (TopCat.toSSet.map fIso).app (op ⦋1⦌)
          (Subtype.val ((SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))).δ i
            (smoothCP1Simplex.{u} N hN))) := (hnat _).symm
    have h2 : (TopCat.toSSet.obj (CPNTop.{u} N)).δ i τ_cpn =
        (TopCat.toSSet.map fIso).app (op ⦋1⦌)
          (Subtype.val ((SmoothSingularSet N (ComplexPoints (projSpaceToSpecC.{u} N))).δ i
            (constInfSimplex.{u} N hN))) := (hnat _).symm
    rw [h1, h2, smoothCP1Simplex_δ_eq_constInf.{u} hN i]
  let gFace : Fin 3 → StdSimplex ℝ (Fin 2) → ℂ := fun i t ↦
    let x := stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ i) t)
    cp1ZCoord x / (Real.sqrt (cp1RhoSq x) : ℂ)
  have hgFace_cont : ∀ i : Fin 3, Continuous (gFace i) := fun i ↦ by
    let xmap : StdSimplex ℝ (Fin 2) → Fin 2 → ℝ :=
      fun t ↦ stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ i) t)
    have hx_cont : Continuous xmap :=
      (continuous_stdToEuclideanSimplex 2).comp (StdSimplex.continuous_map ℝ _)
    exact (contDiff_cp1ZCoord.continuous.comp hx_cont).div
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (contDiff_cp1RhoSq.continuous.comp hx_cont)))
      (fun t ↦ Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (by linarith [one_le_cp1RhoSq_δ i t])).ne')
  have hgFace_unit : ∀ (i : Fin 3) (t : StdSimplex ℝ (Fin 2)), ‖gFace i t‖ = 1 := fun i t ↦ by
    let x := stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ i) t)
    have hpos : 0 < cp1RhoSq x := by linarith [one_le_cp1RhoSq_δ i t]
    have hnorm : ‖cp1ZCoord x‖ = Real.sqrt (cp1RhoSq x) := by
      rw [Complex.norm_def]
      congr 1
      dsimp [cp1ZCoord, cp1RhoSq]
      simp [Complex.normSq_apply]
      ring
    change ‖cp1ZCoord x / (Real.sqrt (cp1RhoSq x) : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm,
      div_self (Real.sqrt_pos.mpr hpos).ne']
  have hbd_rel : ∀ (i : Fin 3) (t : StdSimplex ℝ (Fin 2)),
      u_σ (StdSimplex.map (SimplexCategory.δ i) t) =
        gFace i t • u_τ (StdSimplex.map (SimplexCategory.δ i) t) := by
    intro i t
    let p := StdSimplex.map (SimplexCategory.δ i) t
    let x := stdToEuclideanSimplex 2 p
    have h1 : 1 ≤ cp1RhoSq x := one_le_cp1RhoSq_δ i t
    have hv_eq : v_σ p = Pi.single i1 (cp1ZCoord x) := by
      dsimp [v_σ, cp1Vec]
      rw [cp1Phi_eq_zero_of_one_le h1]
      simp [i1, x]
    have hns : euclideanNormSq (v_σ p) = cp1RhoSq x := by
      rw [hv_eq]
      dsimp [euclideanNormSq]
      rw [Finset.sum_eq_single i1]
      · simp [Pi.single_eq_same, cp1ZCoord, cp1RhoSq, Complex.normSq_apply]; ring
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i1) h
    ext k
    change ((Real.sqrt (euclideanNormSq (v_σ p)) : ℂ)⁻¹) * v_σ p k =
      gFace i t * u_τ p k
    rw [hns, hv_eq]
    by_cases hk : k = i1
    · subst hk
      simp [u_τ, gFace, x, p, Pi.single_eq_same, div_eq_inv_mul]
    · simp [u_τ, Pi.single_eq_of_ne hk]
  -- Reduce `hopfChernCocycle σ_cpn - hopfChernCocycle τ_cpn` to the alternating edge-winding sum:
  rw [Rat.cast_sub,
    hopfChernCocycle_eq_of_lift σ_cpn hu_σ_cont hu_σ_unit hσ_map,
    hopfChernCocycle_eq_of_lift τ_cpn hu_τ_cont hu_τ_unit hτ_map]
  dsimp only [hopfCofaceSum]
  have hface_diff : ∀ i : Fin 3,
      edgeWinding (hopfFaceRatio σ_cpn u_σ i) (continuous_hopfFaceRatio σ_cpn hu_σ_cont i)
          (norm_hopfFaceRatio σ_cpn hu_σ_unit hσ_map i) -
        edgeWinding (hopfFaceRatio τ_cpn u_τ i) (continuous_hopfFaceRatio τ_cpn hu_τ_cont i)
          (norm_hopfFaceRatio τ_cpn hu_τ_unit hτ_map i) =
        edgeWinding (gFace i) (hgFace_cont i) (hgFace_unit i) := by
    intro i
    have hfac : ∀ t, hopfFaceRatio σ_cpn u_σ i t =
        gFace i t * hopfFaceRatio τ_cpn u_τ i t := fun t ↦ by
      dsimp [hopfFaceRatio]
      rw [hfaces_cpn i, hbd_rel i t, hermInner_smul_right]
    have hpc : Continuous (fun t ↦ gFace i t * hopfFaceRatio τ_cpn u_τ i t) :=
      (hgFace_cont i).mul (continuous_hopfFaceRatio τ_cpn hu_τ_cont i)
    have hpu : ∀ t, ‖gFace i t * hopfFaceRatio τ_cpn u_τ i t‖ = 1 := fun t ↦ by
      rw [norm_mul, hgFace_unit i t,
        norm_hopfFaceRatio τ_cpn hu_τ_unit hτ_map i t, mul_one]
    have hsum := edgeWinding_congr
      (continuous_hopfFaceRatio σ_cpn hu_σ_cont i)
      (norm_hopfFaceRatio σ_cpn hu_σ_unit hσ_map i) hpc hpu hfac
    have hmul := edgeWinding_mul (hgFace_cont i) (hgFace_unit i)
      (continuous_hopfFaceRatio τ_cpn hu_τ_cont i)
      (norm_hopfFaceRatio τ_cpn hu_τ_unit hτ_map i)
    rw [hsum, hmul]
    ring
  -- Explicit continuous `arctan` lifts for the 3 boundary edges `gFace 0`, `gFace 1`, `gFace 2`:
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hw0 : edgeWinding (gFace 0) (hgFace_cont 0) (hgFace_unit 0) =
      (2 * Real.arctan 2) / (2 * Real.pi) := by
    let θ₀ : StdSimplex ℝ (Fin 2) → ℝ :=
      fun t ↦ (Real.pi / 4 + Real.arctan (4 * t.weights 1 - 2)) / (2 * Real.pi)
    have hθ₀_cont : Continuous θ₀ :=
      (continuous_const.add (Real.continuous_arctan.comp
        ((continuous_const.mul (StdSimplex.continuous_weights_apply (R := ℝ) 1)).sub
          continuous_const))).div_const _
    have hθ₀_eq : ∀ t, circleExp (θ₀ t) = gFace 0 t := fun t ↦ by
      set s := t.weights 1
      have htot : t.weights 0 + s = 1 := by
        have h := t.total_of_fintype; rw [Fin.sum_univ_two] at h; exact h
      have hinj0 : Function.Injective (ConcreteCategory.hom (SimplexCategory.δ (0 : Fin 3))) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
      have hx0 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t) 0 =
          1 - s := by
        have hδ1 : (SimplexCategory.δ (0 : Fin 3)) (0 : Fin 2) = (1 : Fin 3) := by decide
        have hw : (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t).weights 1 = t.weights 0 := by
          dsimp [StdSimplex.map]
          rw [← hδ1, Finsupp.mapDomain_apply_of_injective hinj0]
        change (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t).weights 1 = 1 - s
        rw [hw]; linarith
      have hx1 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t) 1 =
          s := by
        have hδ2 : (SimplexCategory.δ (0 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
        have hw : (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t).weights 2 = s := by
          dsimp [StdSimplex.map]
          rw [← hδ2, Finsupp.mapDomain_apply_of_injective hinj0]
        exact hw
      have hu : cp1U (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t)) =
          6 - 8 * s := by dsimp [cp1U]; rw [hx0]; ring
      have hv : cp1V (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t)) =
          8 * s - 2 := by dsimp [cp1V]; rw [hx1]
      have hρ_uv : cp1RhoSq (stdToEuclideanSimplex 2
          (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) t)) =
          (6 - 8 * s) ^ 2 + (8 * s - 2) ^ 2 := by dsimp [cp1RhoSq]; rw [hu, hv]
      have hρ : (6 - 8 * s) ^ 2 + (8 * s - 2) ^ 2 = 8 * (1 + (4 * s - 2) ^ 2) := by ring
      have hsqrt : Real.sqrt (8 * (1 + (4 * s - 2) ^ 2)) =
          2 * Real.sqrt 2 * Real.sqrt (1 + (4 * s - 2) ^ 2) := by
        have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), h8]
      have hsq_pos : 0 < Real.sqrt (1 + (4 * s - 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      dsimp only [θ₀, gFace, cp1ZCoord]
      rw [hu, hv, hρ_uv]
      refine cp1UnitZ_eq_exp_mul_I (by rw [hρ]; positivity) ?_ ?_
      · rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
          Real.sin_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne', hsq2_pos.ne']
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [h2]; ring
      · rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cos_arctan,
          Real.sin_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne', hsq2_pos.ne']
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [h2]; ring
    rw [edgeWinding_eq_of_lift _ _ hθ₀_cont hθ₀_eq]
    dsimp [θ₀]
    have h1 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1 := by simp
    have h0 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 := by simp
    rw [h1, h0]
    norm_num
    ring
  have hw1 : edgeWinding (gFace 1) (hgFace_cont 1) (hgFace_unit 1) =
      (-Real.arctan 3 - Real.pi / 4) / (2 * Real.pi) := by
    let θ₁ : StdSimplex ℝ (Fin 2) → ℝ :=
      fun t ↦ (Real.pi - Real.arctan (4 * t.weights 1 - 1)) / (2 * Real.pi)
    have hθ₁_cont : Continuous θ₁ :=
      (continuous_const.sub (Real.continuous_arctan.comp
        ((continuous_const.mul (StdSimplex.continuous_weights_apply (R := ℝ) 1)).sub
          continuous_const))).div_const _
    have hθ₁_eq : ∀ t, circleExp (θ₁ t) = gFace 1 t := fun t ↦ by
      set s := t.weights 1
      have hinj1 : Function.Injective (ConcreteCategory.hom (SimplexCategory.δ (1 : Fin 3))) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
      have hx0 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t) 0 =
          0 := by
        dsimp [stdToEuclideanSimplex, StdSimplex.map]
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        fin_cases j <;> exact absurd hj (by decide)
      have hx1 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t) 1 =
          s := by
        have hδ2 : (SimplexCategory.δ (1 : Fin 3)) (1 : Fin 2) = (2 : Fin 3) := by decide
        dsimp [stdToEuclideanSimplex, StdSimplex.map]
        rw [← hδ2, Finsupp.mapDomain_apply_of_injective hinj1]
      have hu : cp1U (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t)) =
          -2 := by dsimp [cp1U]; rw [hx0]; ring
      have hv : cp1V (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t)) =
          8 * s - 2 := by dsimp [cp1V]; rw [hx1]
      have hρ_uv : cp1RhoSq (stdToEuclideanSimplex 2
          (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) t)) =
          (-2) ^ 2 + (8 * s - 2) ^ 2 := by dsimp [cp1RhoSq]; rw [hu, hv]
      have hρ : (-2 : ℝ) ^ 2 + (8 * s - 2) ^ 2 = 4 * (1 + (4 * s - 1) ^ 2) := by ring
      have hsqrt : Real.sqrt (4 * (1 + (4 * s - 1) ^ 2)) =
          2 * Real.sqrt (1 + (4 * s - 1) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hsq_pos : 0 < Real.sqrt (1 + (4 * s - 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [θ₁, gFace, cp1ZCoord]
      rw [hu, hv, hρ_uv]
      refine cp1UnitZ_eq_exp_mul_I (by rw [hρ]; positivity) ?_ ?_
      · rw [Real.cos_pi_sub, Real.cos_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne']
        ring
      · rw [Real.sin_pi_sub, Real.sin_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne']
        ring
    rw [edgeWinding_eq_of_lift _ _ hθ₁_cont hθ₁_eq]
    dsimp [θ₁]
    have h1 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1 := by simp
    have h0 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 := by simp
    rw [h1, h0]
    norm_num
    ring
  have hw2 : edgeWinding (gFace 2) (hgFace_cont 2) (hgFace_unit 2) =
      (Real.arctan 3 + Real.pi / 4) / (2 * Real.pi) := by
    let θ₂ : StdSimplex ℝ (Fin 2) → ℝ :=
      fun t ↦ (-(Real.pi / 2) + Real.arctan (4 * t.weights 1 - 1)) / (2 * Real.pi)
    have hθ₂_cont : Continuous θ₂ :=
      (continuous_const.add (Real.continuous_arctan.comp
        ((continuous_const.mul (StdSimplex.continuous_weights_apply (R := ℝ) 1)).sub
          continuous_const))).div_const _
    have hθ₂_eq : ∀ t, circleExp (θ₂ t) = gFace 2 t := fun t ↦ by
      set s := t.weights 1
      have hinj2 : Function.Injective (ConcreteCategory.hom (SimplexCategory.δ (2 : Fin 3))) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
      have hx0 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t) 0 =
          s := by
        have hδ1 : (SimplexCategory.δ (2 : Fin 3)) (1 : Fin 2) = (1 : Fin 3) := by decide
        dsimp [stdToEuclideanSimplex, StdSimplex.map]
        rw [← hδ1, Finsupp.mapDomain_apply_of_injective hinj2]
      have hx1 : stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t) 1 =
          0 := by
        dsimp [stdToEuclideanSimplex, StdSimplex.map]
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        fin_cases j <;> exact absurd hj (by decide)
      have hu : cp1U (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t)) =
          8 * s - 2 := by dsimp [cp1U]; rw [hx0]
      have hv : cp1V (stdToEuclideanSimplex 2 (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t)) =
          -2 := by dsimp [cp1V]; rw [hx1]; ring
      have hρ_uv : cp1RhoSq (stdToEuclideanSimplex 2
          (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) t)) =
          (8 * s - 2) ^ 2 + (-2) ^ 2 := by dsimp [cp1RhoSq]; rw [hu, hv]
      have hρ : (8 * s - 2) ^ 2 + (-2 : ℝ) ^ 2 = 4 * (1 + (4 * s - 1) ^ 2) := by ring
      have hsqrt : Real.sqrt (4 * (1 + (4 * s - 1) ^ 2)) =
          2 * Real.sqrt (1 + (4 * s - 1) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hsq_pos : 0 < Real.sqrt (1 + (4 * s - 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [θ₂, gFace, cp1ZCoord]
      rw [hu, hv, hρ_uv]
      refine cp1UnitZ_eq_exp_mul_I (by rw [hρ]; positivity) ?_ ?_
      · rw [Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.sin_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne']
        ring
      · rw [Real.sin_add, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
          Real.cos_arctan, hρ, hsqrt]
        field_simp [hsq_pos.ne']
        ring
    rw [edgeWinding_eq_of_lift _ _ hθ₂_cont hθ₂_eq]
    dsimp [θ₂]
    have h1 : (StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 = 1 := by simp
    have h0 : (StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 = 0 := by simp
    rw [h1, h0]
    norm_num
    ring
  have harctan23 : Real.arctan 2 + Real.arctan 3 = 3 * Real.pi / 4 := by
    have h2 : Real.arctan 2⁻¹ = Real.pi / 2 - Real.arctan 2 :=
      Real.arctan_inv_of_pos (by norm_num)
    have h3 : Real.arctan 3⁻¹ = Real.pi / 2 - Real.arctan 3 :=
      Real.arctan_inv_of_pos (by norm_num)
    linarith [Real.arctan_inv_2_add_arctan_inv_3]
  have hcomb : edgeWinding (gFace 0) (hgFace_cont 0) (hgFace_unit 0) -
      edgeWinding (gFace 1) (hgFace_cont 1) (hgFace_unit 1) +
      edgeWinding (gFace 2) (hgFace_cont 2) (hgFace_unit 2) = 1 := by
    rw [hw0, hw1, hw2]
    field_simp [h2pi_ne]
    linarith [harctan23]
  linarith [hface_diff 0, hface_diff 1, hface_diff 2, hcomb]

/-- **Sub-phase 3D-2 Concrete Non-Vanishing Theorem 2
(`singularToSmoothSingular_hyperplaneClass_ne_zero`)**:
For EVERY `N ≥ 1`, the canonical singular–to–smooth-singular comparison map sends the complexified
hyperplane class `1 ⊗ c₁(𝒪_{ℙ^N}(1)) ∈ ℂ ⊗_ℚ H²_sing(ℙ^N_ℂ(ℂ), ℚ)` to a **PROVABLY NON-ZERO**
class in `H²_{sm}(ℙ^N_ℂ(ℂ), ℂ)`! -/
theorem singularToSmoothSingular_hyperplaneClass_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    singularToSmoothSingular N (ComplexPoints (projSpaceToSpecC.{u} N)) 2
        (complexificationMap _ (projHyperplaneClass.{u} N)) ≠ 0 := by
  let M := ComplexPoints (projSpaceToSpecC.{u} N)
  let fIso := (projSpaceToCPNTopIso.{u} N).hom
  have hpull_eq : projHyperplaneClass.{u} N =
      cocycleToRationalCohomology (TopCat.of M) 2
        ⟨singularCochainPullback fIso 2 (hopfChernCocycle.{u} N), by
          rw [singularCocycles, LinearMap.mem_ker]
          rw [singularCoboundary_pullback fIso 2 (hopfChernCocycle.{u} N),
            singularCoboundary_hopfChernCocycle.{u} N, map_zero]⟩ := by
    dsimp only [projHyperplaneClass, cpnHyperplaneClass]
    rw [← singularCohomologyEquivRational_mk (CPNTop.{u} N) 2,
      ← singularCohomologyEquivRational_pullback fIso 2,
      singularCohomologyGroupPullback_mk, singularCohomologyEquivRational_mk]
  intro hzero
  have hev := congrArg
    (smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
      (smoothCP1Simplex_δ_eq_constInf.{u} hN)) hzero
  have hev0 : smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
      (smoothCP1Simplex_δ_eq_constInf.{u} hN) 0 = 0 := map_zero _
  rw [hpull_eq, hev0] at hev
  change smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
      (smoothCP1Simplex_δ_eq_constInf.{u} hN)
      (singularToSmoothSingular N M 2
        ((1 : ℂ) ⊗ₜ[ℚ] cocycleToRationalCohomology (TopCat.of M) 2 _)) = 0 at hev
  rw [← singularCohomologyEquivRational_mk (TopCat.of M) 2, singularToSmoothSingular_mk,
    one_smul, smoothTwoCycleEval_mk] at hev
  have hval : ((hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))) -
      hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))) : ℚ) :
      ℂ) = 0 := by
    rw [Rat.cast_sub]
    exact hev
  have hvalR : ((hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))) -
      hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))) : ℚ) :
      ℝ) = 0 := by
    have hre := congrArg Complex.re hval
    simpa using hre
  have hone := hopfChernCocycle_smoothCP1_sub_const.{u} hN
  exact zero_ne_one (hvalR.symm.trans hone)

/-- **Exact Fubini–Study vs. Chern Period Proportionality (`∫_{ℙ¹} ω_FS = π · ⟨c₁(𝒪(1)), ℙ¹⟩`)**:
On the smooth `ℙ¹` 2-cycle `smoothCP1Simplex - constInfSimplex` inside `ℙ^N_ℂ(ℂ)` (`N ≥ 1`), the
de Rham class `[ω_FS]` and the complexified Hopf–Chern hyperplane class `1 ⊗ c₁(𝒪_{ℙ^N}(1))`
satisfy the exact classical proportionality ratio `π`! -/
theorem deRhamToSmoothSingular_fubiniStudy_period_eq_pi_mul_chern {N : ℕ} (hN : 1 ≤ N) :
    let M := ComplexPoints (projSpaceToSpecC.{u} N)
    let ev := smoothTwoCycleEval (smoothCP1Simplex.{u} N hN) (constInfSimplex.{u} N hN)
      (smoothCP1Simplex_δ_eq_constInf.{u} hN)
    ev (deRhamToSmoothSingular N M 2
        (deRhamClass (fubiniStudyGlobalForm.{u} N) (globalExtDeriv_fubiniStudyGlobalForm.{u} N))) =
      (Real.pi : ℂ) * ev (singularToSmoothSingular N M 2
        (complexificationMap _ (projHyperplaneClass.{u} N))) := by
  intro M ev
  have hLHS : ev (deRhamToSmoothSingular N M 2
      (deRhamClass (fubiniStudyGlobalForm.{u} N) (globalExtDeriv_fubiniStudyGlobalForm.{u} N))) =
      (Real.pi : ℂ) := by
    dsimp only [ev]
    rw [smoothTwoCycleEval_deRham, simplexIntegral_smoothCP1Simplex_fubiniStudy_eq_pi.{u} hN,
      simplexIntegral_constInfSimplex_fubiniStudy.{u} hN, sub_zero]
  have hRHS : ev (singularToSmoothSingular N M 2
      (complexificationMap _ (projHyperplaneClass.{u} N))) = 1 := by
    let fIso := (projSpaceToCPNTopIso.{u} N).hom
    have hpull_eq : projHyperplaneClass.{u} N =
        cocycleToRationalCohomology (TopCat.of M) 2
          ⟨singularCochainPullback fIso 2 (hopfChernCocycle.{u} N), by
            rw [singularCocycles, LinearMap.mem_ker]
            rw [singularCoboundary_pullback fIso 2 (hopfChernCocycle.{u} N),
              singularCoboundary_hopfChernCocycle.{u} N, map_zero]⟩ := by
      dsimp only [projHyperplaneClass, cpnHyperplaneClass]
      rw [← singularCohomologyEquivRational_mk (CPNTop.{u} N) 2,
        ← singularCohomologyEquivRational_pullback fIso 2,
        singularCohomologyGroupPullback_mk, singularCohomologyEquivRational_mk]
    rw [hpull_eq]
    change ev (singularToSmoothSingular N M 2
      ((1 : ℂ) ⊗ₜ[ℚ] cocycleToRationalCohomology (TopCat.of M) 2 _)) = 1
    rw [← singularCohomologyEquivRational_mk (TopCat.of M) 2, singularToSmoothSingular_mk,
      one_smul]
    dsimp only [ev]
    rw [smoothTwoCycleEval_mk]
    change (((hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))) : ℚ) :
        ℂ) -
      ((hopfChernCocycle.{u} N
        ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))) : ℚ) :
        ℂ)) = 1
    rw [← Rat.cast_sub]
    have hone := hopfChernCocycle_smoothCP1_sub_const.{u} hN
    have hcast : ((hopfChernCocycle.{u} N
          ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))) -
        hopfChernCocycle.{u} N
          ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))) : ℚ) :
        ℂ) =
      ((((hopfChernCocycle.{u} N
          ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (smoothCP1Simplex.{u} N hN))) -
        hopfChernCocycle.{u} N
          ((TopCat.toSSet.map fIso).app (op ⦋2⦌) (Subtype.val (constInfSimplex.{u} N hN))) : ℚ) :
        ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, hone, Complex.ofReal_one]
  rw [hLHS, hRHS, mul_one]

/-- **Nontriviality of Smooth Singular Cohomology `H²_{sm}(ℙ^N_ℂ(ℂ), ℂ)` (`N ≥ 1`)**. -/
theorem nontrivial_smoothSingularCohomology_two_projSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (SmoothSingularCohomology N (ComplexPoints (projSpaceToSpecC.{u} N)) 2) :=
  ⟨⟨_, 0, deRhamToSmoothSingular_fubiniStudy_ne_zero.{u} hN⟩⟩

end HodgeConjecture.Cohomology
