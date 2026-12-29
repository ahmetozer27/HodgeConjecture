/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.ProjectiveProductSegre
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Phase 27B-1b: Product Complex Biholomorphism, Fubini Orientation Trace & Point Pushforward

This module establishes the complex-analytic and cohomological product calculus for smooth complex
projective fiber products `X ×_{Spec ℂ} Y` over `Spec ℂ`, with ZERO free fields and ZERO custom
axioms:

1. **Complex Product Manifold Atlas & Biholomorphism `(X × Y)(ℂ) ≃ X(ℂ) × Y(ℂ)` (`SECTION 1`)**:
   - Constructs the canonical `ℂ`-linear equivalence
     `finAppendCLE d₁ d₂ : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) ≃L[ℂ] (Fin (d₁ + d₂) → ℂ)` and proves it
     is measure-preserving (`measurePreserving_finAppendCLE`).
   - Endows `M₁ × M₂` with the product complex manifold atlas `prodComplexChartedSpace` /
     `prodComplexIsManifold`.
   - Proves that `complexPointsFiberProdEquiv : (X ×_{Spec ℂ} Y)(ℂ) ≃ X(ℂ) × Y(ℂ)` is a genuine
     **biholomorphism** using constant scheme slices `fiberProdSliceRight` / `fiberProdSliceLeft`
     and the holomorphic inverse function theorem (`ContDiffAt.to_localInverse`).
2. **Product Wedge Basis Formula & Manifold Fubini Theorem (`SECTION 2`)**:
   - Proves `altWedge_prod_stdRealBasis`:
     `(a ∘ proj₁ ∧ b ∘ proj₂)(stdRealBasis (d₁ + d₂)) = a(stdRealBasis d₁) * b(stdRealBasis d₂)`
     with exact sign `+1` via `altWedge_eq_perm_sum`.
   - Proves `manifoldIntegral_prod_wedge`:
     `∫_{M₁ × M₂} π₁^* ω₁ ∧ π₂^* ω₂ = (∫_{M₁} ω₁) * (∫_{M₂} ω₂)` via product partitions of unity
     and `MeasureTheory.setIntegral_prod_mul`.
3. **Universal Product Fubini Trace & Projection Gysin Pushforward (`SECTION 3`)**:
   - Proves **`smoothProjective_traceTop_prod_cup`**:
     `Tr_{X × Y}(π₁^* α ⌣ π₂^* β) = Tr_X(α) * Tr_Y(β)` for ALL smooth projective `X, Y`.
   - Derives **`smoothProjective_prodFst_gysinPushforward_snd`** (`(π₁)_*(π₂^* τ) = Tr_Y(τ) • 1_X`),
     **`smoothProjective_prodFst_gysinPushforward_cup_snd`**
     (`(π₁)_*(π₁^* α ⌣ π₂^* τ) = Tr_Y(τ) • α`),
     **`smoothProjective_prodSnd_gysinPushforward_fst_cup`**
     (`(π₂)_*(π₁^* τ ⌣ π₂^* β) = Tr_X(τ) • β`), and
     **`projSpace_exists_unitTrace_algebraicPointClass`** (`∃ τ ∈ Alg^r(ℙ^r), Tr_{ℙ^r}(τ) = 1`).
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles HodgeConjecture.Statement CategoryTheory Limits AlgebraicGeometry
open Topology Set Filter Function MeasureTheory TopologicalSpace Opposite
open scoped Manifold ContDiff BigOperators Matrix TensorProduct Simplicial

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Product Complex Manifold Atlas and Biholomorphism (X × Y)(ℂ) ≃ X(ℂ) × Y(ℂ) ===

section ProductComplexManifoldAndBiholomorphism

/-- Canonical `ℂ`-linear equivalence `(Fin d₁ → ℂ) × (Fin d₂ → ℂ) ≃L[ℂ] (Fin (d₁ + d₂) → ℂ)`
concatenating coordinate vectors. -/
def finAppendCLE (d₁ d₂ : ℕ) : ((Fin d₁ → ℂ) × (Fin d₂ → ℂ)) ≃L[ℂ] (Fin (d₁ + d₂) → ℂ) :=
  let e : ((Fin d₁ → ℂ) × (Fin d₂ → ℂ)) ≃ₗ[ℂ] (Fin (d₁ + d₂) → ℂ) :=
    { toFun := fun p i ↦
        if h : i.val < d₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - d₁, by omega⟩
      invFun := fun v ↦
        (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
      map_add' := fun p q ↦ by
        funext i; split_ifs with h <;> simp [h]
      map_smul' := fun c p ↦ by
        funext i; split_ifs with h <;> simp [h]
      left_inv := fun p ↦ by
        rcases p with ⟨u, v⟩
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · simp [Fin.castAdd]
        · have hnot : ¬ (d₁ + j.val < d₁) := by omega
          simp [Fin.natAdd, hnot]
      right_inv := fun v ↦ by
        funext i
        dsimp only
        split_ifs with h
        · congr 1
        · congr 1; ext; dsimp only [Fin.natAdd]; omega }
  e.toContinuousLinearEquiv

/-- First coordinate projection `(Fin (d₁ + d₂) → ℂ) →L[ℝ] (Fin d₁ → ℂ)`. -/
def finSplitProj₁ (d₁ d₂ : ℕ) : (Fin (d₁ + d₂) → ℂ) →L[ℝ] (Fin d₁ → ℂ) :=
  (ContinuousLinearMap.fst ℝ (Fin d₁ → ℂ) (Fin d₂ → ℂ)).comp
    ((finAppendCLE d₁ d₂).symm.toContinuousLinearMap.restrictScalars ℝ)

/-- Second coordinate projection `(Fin (d₁ + d₂) → ℂ) →L[ℝ] (Fin d₂ → ℂ)`. -/
def finSplitProj₂ (d₁ d₂ : ℕ) : (Fin (d₁ + d₂) → ℂ) →L[ℝ] (Fin d₂ → ℂ) :=
  (ContinuousLinearMap.snd ℝ (Fin d₁ → ℂ) (Fin d₂ → ℂ)).comp
    ((finAppendCLE d₁ d₂).symm.toContinuousLinearMap.restrictScalars ℝ)

@[simp]
lemma finSplitProj₁_apply (d₁ d₂ : ℕ) (v : Fin (d₁ + d₂) → ℂ) (i : Fin d₁) :
    finSplitProj₁ d₁ d₂ v i = v (Fin.castAdd d₂ i) :=
  rfl

@[simp]
lemma finSplitProj₂_apply (d₁ d₂ : ℕ) (v : Fin (d₁ + d₂) → ℂ) (j : Fin d₂) :
    finSplitProj₂ d₁ d₂ v j = v (Fin.natAdd d₁ j) :=
  rfl

lemma finAppendCLE_apply_castAdd (d₁ d₂ : ℕ) (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) (i : Fin d₁) :
    finAppendCLE d₁ d₂ (u, v) (Fin.castAdd d₂ i) = u i := by
  simp [finAppendCLE, Fin.castAdd]

lemma finAppendCLE_apply_natAdd (d₁ d₂ : ℕ) (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) (j : Fin d₂) :
    finAppendCLE d₁ d₂ (u, v) (Fin.natAdd d₁ j) = v j := by
  have hnot : ¬ (d₁ + j.val < d₁) := by omega
  simp [finAppendCLE, Fin.natAdd, hnot]

/-- `finAppendCLE d₁ d₂` preserves product Lebesgue measure (`volume.prod volume → volume`)! -/
theorem measurePreserving_finAppendCLE (d₁ d₂ : ℕ) :
    MeasurePreserving (finAppendCLE d₁ d₂) (volume.prod volume) volume := by
  refine ⟨(finAppendCLE d₁ d₂).continuous.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (finAppendCLE d₁ d₂).continuous.measurable (MeasurableSet.univ_pi hs)]
  have hpre :
      finAppendCLE d₁ d₂ ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : Fin d₁ ↦ s (Fin.castAdd d₂ i)) ×ˢ
          (Set.univ.pi fun j : Fin d₂ ↦ s (Fin.natAdd d₁ j)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa [finAppendCLE_apply_castAdd] using h (Fin.castAdd d₂ i),
        fun j ↦ by simpa [finAppendCLE_apply_natAdd] using h (Fin.natAdd d₁ j)⟩
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k.val < d₁
      · have hEq : k = Fin.castAdd d₂ ⟨k.val, hk⟩ := by ext; rfl
        rw [hEq, finAppendCLE_apply_castAdd]; exact h1 ⟨k.val, hk⟩
      · have hEq : k = Fin.natAdd d₁ ⟨k.val - d₁, by omega⟩ := by
          ext; dsimp [Fin.natAdd]; omega
        rw [hEq, finAppendCLE_apply_natAdd]; exact h2 ⟨k.val - d₁, by omega⟩
  rw [hpre, Measure.prod_prod, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
  exact (Fin.prod_univ_add (fun k : Fin (d₁ + d₂) ↦ volume (s k))).symm

/-- Product complex chart `(e₁ × e₂) ≫ finAppendCLE d₁ d₂` on `M₁ × M₂`. -/
def prodComplexChart {d₁ d₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
    (e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)) :
    OpenPartialHomeomorph (M₁ × M₂) (Fin (d₁ + d₂) → ℂ) :=
  (e₁.prod e₂).trans (finAppendCLE d₁ d₂).toHomeomorph.toOpenPartialHomeomorph

@[simp]
lemma prodComplexChart_source {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
    (e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)) :
    (prodComplexChart e₁ e₂).source = e₁.source ×ˢ e₂.source := by
  ext p; simp [prodComplexChart]

@[simp]
lemma prodComplexChart_target {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
    (e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)) :
    (prodComplexChart e₁ e₂).target = (finAppendCLE d₁ d₂).symm ⁻¹' (e₁.target ×ˢ e₂.target) := by
  ext w; simp [prodComplexChart]

lemma prodComplexChart_apply {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
    (e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)) (p : M₁ × M₂) :
    prodComplexChart e₁ e₂ p = finAppendCLE d₁ d₂ (e₁ p.1, e₂ p.2) :=
  rfl

lemma prodComplexChart_symm_apply {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
    (e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)) (w : Fin (d₁ + d₂) → ℂ) :
    (prodComplexChart e₁ e₂).symm w =
      (e₁.symm ((finAppendCLE d₁ d₂).symm w).1, e₂.symm ((finAppendCLE d₁ d₂).symm w).2) :=
  rfl

/-- Canonical complex `ChartedSpace (Fin (d₁ + d₂) → ℂ)` structure on the product `M₁ × M₂` of two
complex manifolds (defined as `def`, not a global instance, to prevent typeclass diamonds). -/
@[instance_reducible]
def prodComplexChartedSpace (d₁ d₂ : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] :
    ChartedSpace (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) where
  atlas := { e | ∃ e₁ ∈ atlas (Fin d₁ → ℂ) M₁, ∃ e₂ ∈ atlas (Fin d₂ → ℂ) M₂,
    e = prodComplexChart e₁ e₂ }
  chartAt p := prodComplexChart (chartAt (Fin d₁ → ℂ) p.1) (chartAt (Fin d₂ → ℂ) p.2)
  mem_chart_source p := by
    rw [prodComplexChart_source]
    exact ⟨mem_chart_source _ p.1, mem_chart_source _ p.2⟩
  chart_mem_atlas p :=
    ⟨chartAt (Fin d₁ → ℂ) p.1, chart_mem_atlas _ p.1,
     chartAt (Fin d₂ → ℂ) p.2, chart_mem_atlas _ p.2, rfl⟩

lemma prodComplexChart_mem_atlas {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂]
    {e₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ)} (he₁ : e₁ ∈ atlas (Fin d₁ → ℂ) M₁)
    {e₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)} (he₂ : e₂ ∈ atlas (Fin d₂ → ℂ) M₂) :
    letI := prodComplexChartedSpace d₁ d₂ M₁ M₂
    prodComplexChart e₁ e₂ ∈ atlas (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) :=
  ⟨e₁, he₁, e₂, he₂, rfl⟩

/-- `prodComplexChartedSpace d₁ d₂ M₁ M₂` is a holomorphic `C^ω` complex `(d₁ + d₂)`-manifold! -/
theorem prodComplexIsManifold (d₁ d₂ : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂] :
    letI := prodComplexChartedSpace d₁ d₂ M₁ M₂
    IsManifold (𝓘(ℂ, Fin (d₁ + d₂) → ℂ)) ω (M₁ × M₂) := by
  let _ := prodComplexChartedSpace d₁ d₂ M₁ M₂
  have : HasGroupoid (M₁ × M₂) (contDiffGroupoid ω (𝓘(ℂ, Fin (d₁ + d₂) → ℂ))) := by
    refine ⟨fun {e e'} he he' ↦ ?_⟩
    rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rcases he' with ⟨e₁', he₁', e₂', he₂', rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    have hdir : ∀ (a₁ b₁ : OpenPartialHomeomorph M₁ (Fin d₁ → ℂ))
        (a₂ b₂ : OpenPartialHomeomorph M₂ (Fin d₂ → ℂ)),
        a₁ ∈ atlas (Fin d₁ → ℂ) M₁ → b₁ ∈ atlas (Fin d₁ → ℂ) M₁ →
        a₂ ∈ atlas (Fin d₂ → ℂ) M₂ → b₂ ∈ atlas (Fin d₂ → ℂ) M₂ →
        ContDiffOn ℂ ω ((prodComplexChart a₁ a₂).symm.trans (prodComplexChart b₁ b₂))
          ((prodComplexChart a₁ a₂).symm.trans (prodComplexChart b₁ b₂)).source := by
      intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
      have h1 : ContDiffOn ℂ ω (a₁.symm.trans b₁) (a₁.symm.trans b₁).source := by
        have hmem := (contDiffGroupoid ω (𝓘(ℂ, Fin d₁ → ℂ))).compatible ha₁ hb₁
        simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
          Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hmem.1
      have h2 : ContDiffOn ℂ ω (a₂.symm.trans b₂) (a₂.symm.trans b₂).source := by
        have hmem := (contDiffGroupoid ω (𝓘(ℂ, Fin d₂ → ℂ))).compatible ha₂ hb₂
        simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
          Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hmem.1
      have hfun : (fun w : Fin (d₁ + d₂) → ℂ ↦
          ((prodComplexChart a₁ a₂).symm.trans (prodComplexChart b₁ b₂)) w) =
          fun w ↦ finAppendCLE d₁ d₂
            ((a₁.symm.trans b₁) ((finAppendCLE d₁ d₂).symm w).1,
             (a₂.symm.trans b₂) ((finAppendCLE d₁ d₂).symm w).2) := by
        funext w; rfl
      change ContDiffOn ℂ ω (fun w ↦
        ((prodComplexChart a₁ a₂).symm.trans (prodComplexChart b₁ b₂)) w) _
      rw [hfun]
      refine (finAppendCLE d₁ d₂).contDiff.comp_contDiffOn ?_
      refine ContDiffOn.prodMk ?_ ?_
      · refine h1.comp ((contDiff_fst.comp (finAppendCLE d₁ d₂).symm.contDiff).contDiffOn) ?_
        intro w hw
        have hw1 : w ∈ (prodComplexChart a₁ a₂).target := hw.1
        have hw2 : (prodComplexChart a₁ a₂).symm w ∈ (prodComplexChart b₁ b₂).source := hw.2
        rw [prodComplexChart_target] at hw1
        rw [prodComplexChart_source] at hw2
        exact ⟨hw1.1, hw2.1⟩
      · refine h2.comp ((contDiff_snd.comp (finAppendCLE d₁ d₂).symm.contDiff).contDiffOn) ?_
        intro w hw
        have hw1 : w ∈ (prodComplexChart a₁ a₂).target := hw.1
        have hw2 : (prodComplexChart a₁ a₂).symm w ∈ (prodComplexChart b₁ b₂).source := hw.2
        rw [prodComplexChart_target] at hw1
        rw [prodComplexChart_source] at hw2
        exact ⟨hw1.2, hw2.2⟩
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using
      ⟨hdir e₁ e₁' e₂ e₂' he₁ he₁' he₂ he₂', hdir e₁' e₁ e₂' e₂ he₁' he₁ he₂' he₂⟩
  exact ⟨⟩

/-- **Canonical Homeomorphism `(X ×_{Spec ℂ} Y)(ℂ) ≃ₜ X(ℂ) × Y(ℂ)`** between complex points of a
fiber product of smooth projective varieties and the topological product of their complex points! -/
def complexPointsFiberProdHomeo {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] :
    ComplexPoints (fiberProdToSpecC toSpecX toSpecY) ≃ₜ
      ComplexPoints toSpecX × ComplexPoints toSpecY := by
  have hcont : Continuous (complexPointsFiberProdEquiv toSpecX toSpecY) := by
    refine Continuous.prodMk ?_ ?_
    · exact (complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)).contMDiff.continuous
    · exact (complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)).contMDiff.continuous
  exact hcont.homeoOfEquivCompactToT2

/-- **FORWARD HOLOMORPHICITY OF `(X × Y)(ℂ) → X(ℂ) × Y(ℂ)`**:
in charts, `complexPointsFiberProdHomeo` is `C^ω` (`ContDiffOn ℂ ω`)! -/
theorem complexPointsFiberProdHomeo_contDiffOn {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    letI := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    letI := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    letI := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
    letI := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
    ∀ (eZ : OpenPartialHomeomorph (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
        (Fin (d₁ + d₂) → ℂ)),
      eZ ∈ atlas (Fin (d₁ + d₂) → ℂ) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)) →
      ∀ (eP : OpenPartialHomeomorph (ComplexPoints toSpecX × ComplexPoints toSpecY)
        (Fin (d₁ + d₂) → ℂ)),
      eP ∈ atlas (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecX × ComplexPoints toSpecY) →
      ContDiffOn ℂ ω
        (eP ∘ (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY)) ∘ eZ.symm)
        (eZ.target ∩ eZ.symm ⁻¹'
          (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY) ⁻¹' eP.source)) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  intro eZ heZ eP heP
  rcases heP with ⟨e₁, he₁, e₂, he₂, rfl⟩
  let hπ₁ := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
  let hπ₂ := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
  have h1 := hπ₁.contDiffOn_inCharts heZ he₁
  have h2 := hπ₂.contDiffOn_inCharts heZ he₂
  have hfun : (prodComplexChart e₁ e₂ ∘
      (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY)) ∘ eZ.symm) =
      fun w ↦ finAppendCLE d₁ d₂
        ((e₁ ∘ hπ₁.toFun ∘ eZ.symm) w, (e₂ ∘ hπ₂.toFun ∘ eZ.symm) w) := by
    funext w; rfl
  rw [hfun]
  refine (finAppendCLE d₁ d₂).contDiff.comp_contDiffOn ?_
  refine ContDiffOn.prodMk ?_ ?_
  · refine h1.mono fun w hw ↦ ⟨hw.1, ?_⟩
    have hw2 : (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY)) (eZ.symm w) ∈
        (prodComplexChart e₁ e₂).source := hw.2
    rw [prodComplexChart_source] at hw2
    exact hw2.1
  · refine h2.mono fun w hw ↦ ⟨hw.1, ?_⟩
    have hw2 : (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY)) (eZ.symm w) ∈
        (prodComplexChart e₁ e₂).source := hw.2
    rw [prodComplexChart_source] at hw2
    exact hw2.2

/-- **INVERSE HOLOMORPHICITY OF `X(ℂ) × Y(ℂ) → (X × Y)(ℂ)`**:
proved cleanly using the two holomorphic constant slices `fiberProdSliceRight` (`x ↦ (x, y₀)`) and
`fiberProdSliceLeft` (`y ↦ (x₀, y)`) to show surjectivity (hence invertibility) of `dΦ_{z₀}`,
followed by Mathlib's holomorphic inverse function theorem `ContDiffAt.to_localInverse`! -/
theorem complexPointsFiberProdHomeo_symm_contDiffOn {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY] :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    letI := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    letI := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
    letI := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
    letI := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
    ∀ (eP : OpenPartialHomeomorph (ComplexPoints toSpecX × ComplexPoints toSpecY)
        (Fin (d₁ + d₂) → ℂ)),
      eP ∈ atlas (Fin (d₁ + d₂) → ℂ) (ComplexPoints toSpecX × ComplexPoints toSpecY) →
      ∀ (eZ : OpenPartialHomeomorph (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
        (Fin (d₁ + d₂) → ℂ)),
      eZ ∈ atlas (Fin (d₁ + d₂) → ℂ) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)) →
      ContDiffOn ℂ ω
        (eZ ∘ (complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY)).symm ∘ eP.symm)
        (eP.target ∩ eP.symm ⁻¹'
          ((complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
            (toSpecX := toSpecX) (toSpecY := toSpecY)).symm ⁻¹' eZ.source)) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  intro eP heP eZ heZ
  rcases heP with ⟨e₁, he₁, e₂, he₂, rfl⟩
  let Φ := complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
  let U_P : Set (Fin (d₁ + d₂) → ℂ) :=
    (prodComplexChart e₁ e₂).target ∩ (prodComplexChart e₁ e₂).symm ⁻¹' (Φ.symm ⁻¹' eZ.source)
  have hUP_open : IsOpen U_P :=
    (prodComplexChart e₁ e₂).isOpen_inter_preimage_symm (eZ.open_source.preimage Φ.symm.continuous)
  intro t₀ ht₀
  refine ContDiffAt.contDiffWithinAt ?_
  let p₀ := (prodComplexChart e₁ e₂).symm t₀
  let x₀ : ComplexPoints toSpecX := p₀.1
  let y₀ : ComplexPoints toSpecY := p₀.2
  let z₀ := Φ.symm p₀
  have hz₀_src : z₀ ∈ eZ.source := ht₀.2
  let w₀ := eZ z₀
  have hw₀_tgt : w₀ ∈ eZ.target := eZ.map_source hz₀_src
  have hΦ_z₀ : Φ z₀ = p₀ := Φ.apply_symm_apply p₀
  have hp₀_src : p₀ ∈ (prodComplexChart e₁ e₂).source :=
    (prodComplexChart e₁ e₂).map_target ht₀.1
  have hf_on := complexPointsFiberProdHomeo_contDiffOn (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY) eZ heZ (prodComplexChart e₁ e₂)
    (prodComplexChart_mem_atlas he₁ he₂)
  let f : (Fin (d₁ + d₂) → ℂ) → (Fin (d₁ + d₂) → ℂ) := (prodComplexChart e₁ e₂) ∘ Φ ∘ eZ.symm
  let U_Z : Set (Fin (d₁ + d₂) → ℂ) :=
    eZ.target ∩ eZ.symm ⁻¹' (Φ ⁻¹' (prodComplexChart e₁ e₂).source)
  have hUZ_open : IsOpen U_Z :=
    eZ.isOpen_inter_preimage_symm ((prodComplexChart e₁ e₂).open_source.preimage Φ.continuous)
  have hw₀_UZ : w₀ ∈ U_Z := ⟨hw₀_tgt, by
    change Φ (eZ.symm (eZ z₀)) ∈ (prodComplexChart e₁ e₂).source
    rw [eZ.left_inv hz₀_src, hΦ_z₀]; exact hp₀_src⟩
  have hf_at : ContDiffAt ℂ ω f w₀ := hf_on.contDiffAt (hUZ_open.mem_nhds hw₀_UZ)
  have hf_w₀ : f w₀ = t₀ := by
    change (prodComplexChart e₁ e₂) (Φ (eZ.symm (eZ z₀))) = t₀
    rw [eZ.left_inv hz₀_src, hΦ_z₀, (prodComplexChart e₁ e₂).right_inv ht₀.1]
  have hf_diff : DifferentiableAt ℂ f w₀ := hf_at.differentiableAt (by simp)
  -- Show `fderiv ℂ f w₀` is surjective using the two holomorphic constant slices `s₁, s₂`!
  let s₁ := complexPoints_holomorphicMap_of_hom (d₁ := d₁) (d₂ := d₁ + d₂)
    (fiberProdSliceRight toSpecX toSpecY y₀) (fiberProdSliceRight_comm toSpecX toSpecY y₀)
  let s₂ := complexPoints_holomorphicMap_of_hom (d₁ := d₂) (d₂ := d₁ + d₂)
    (fiberProdSliceLeft toSpecX toSpecY x₀) (fiberProdSliceLeft_comm toSpecX toSpecY x₀)
  have hs₁_map : ∀ x : ComplexPoints toSpecX, Φ (s₁.toFun x) = (x, y₀) := fun x ↦ by
    apply Prod.ext
    · ext
      change (x.val ≫ fiberProdSliceRight toSpecX toSpecY y₀) ≫
        fiberProdFst toSpecX toSpecY = x.val
      rw [Category.assoc, fiberProdSliceRight_fst, Category.comp_id]
    · ext
      change (x.val ≫ fiberProdSliceRight toSpecX toSpecY y₀) ≫
        fiberProdSnd toSpecX toSpecY = y₀.val
      rw [Category.assoc, fiberProdSliceRight_snd, ← Category.assoc, x.property, Category.id_comp]
  have hs₂_map : ∀ y : ComplexPoints toSpecY, Φ (s₂.toFun y) = (x₀, y) := fun y ↦ by
    apply Prod.ext
    · ext
      change (y.val ≫ fiberProdSliceLeft toSpecX toSpecY x₀) ≫
        fiberProdFst toSpecX toSpecY = x₀.val
      rw [Category.assoc, fiberProdSliceLeft_fst, ← Category.assoc, y.property, Category.id_comp]
    · ext
      change (y.val ≫ fiberProdSliceLeft toSpecX toSpecY x₀) ≫
        fiberProdSnd toSpecX toSpecY = y.val
      rw [Category.assoc, fiberProdSliceLeft_snd, Category.comp_id]
  have hs₁_x₀ : s₁.toFun x₀ = z₀ := Φ.injective ((hs₁_map x₀).trans hΦ_z₀.symm)
  have hs₂_y₀ : s₂.toFun y₀ = z₀ := Φ.injective ((hs₂_map y₀).trans hΦ_z₀.symm)
  let u₀ := e₁ x₀
  let v₀ := e₂ y₀
  have hp₀_src' := hp₀_src
  rw [prodComplexChart_source] at hp₀_src'
  have hx₀_src : x₀ ∈ e₁.source := hp₀_src'.1
  have hy₀_src : y₀ ∈ e₂.source := hp₀_src'.2
  let g₁ : (Fin d₁ → ℂ) → (Fin (d₁ + d₂) → ℂ) := eZ ∘ s₁.toFun ∘ e₁.symm
  let g₂ : (Fin d₂ → ℂ) → (Fin (d₁ + d₂) → ℂ) := eZ ∘ s₂.toFun ∘ e₂.symm
  have hg₁_open : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (s₁.toFun ⁻¹' eZ.source)) :=
    e₁.isOpen_inter_preimage_symm (eZ.open_source.preimage s₁.contMDiff.continuous)
  have hg₂_open : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (s₂.toFun ⁻¹' eZ.source)) :=
    e₂.isOpen_inter_preimage_symm (eZ.open_source.preimage s₂.contMDiff.continuous)
  have hu₀_mem : u₀ ∈ e₁.target ∩ e₁.symm ⁻¹' (s₁.toFun ⁻¹' eZ.source) :=
    ⟨e₁.map_source hx₀_src, by
      change s₁.toFun (e₁.symm (e₁ x₀)) ∈ eZ.source
      rw [e₁.left_inv hx₀_src, hs₁_x₀]; exact hz₀_src⟩
  have hv₀_mem : v₀ ∈ e₂.target ∩ e₂.symm ⁻¹' (s₂.toFun ⁻¹' eZ.source) :=
    ⟨e₂.map_source hy₀_src, by
      change s₂.toFun (e₂.symm (e₂ y₀)) ∈ eZ.source
      rw [e₂.left_inv hy₀_src, hs₂_y₀]; exact hz₀_src⟩
  have hg₁_diff : DifferentiableAt ℂ g₁ u₀ :=
    ((s₁.contDiffOn_inCharts he₁ heZ).contDiffAt (hg₁_open.mem_nhds hu₀_mem)).differentiableAt
      (by simp)
  have hg₂_diff : DifferentiableAt ℂ g₂ v₀ :=
    ((s₂.contDiffOn_inCharts he₂ heZ).contDiffAt (hg₂_open.mem_nhds hv₀_mem)).differentiableAt
      (by simp)
  have hg₁_u₀ : g₁ u₀ = w₀ := by
    change eZ (s₁.toFun (e₁.symm (e₁ x₀))) = eZ z₀
    rw [e₁.left_inv hx₀_src, hs₁_x₀]
  have hg₂_v₀ : g₂ v₀ = w₀ := by
    change eZ (s₂.toFun (e₂.symm (e₂ y₀))) = eZ z₀
    rw [e₂.left_inv hy₀_src, hs₂_y₀]
  have hcomp₁ : (f ∘ g₁) =ᶠ[𝓝 u₀] (fun u ↦ finAppendCLE d₁ d₂ (u, v₀)) := by
    filter_upwards [hg₁_open.mem_nhds hu₀_mem] with u hu
    change (prodComplexChart e₁ e₂) (Φ (eZ.symm (eZ (s₁.toFun (e₁.symm u))))) = _
    rw [eZ.left_inv hu.2, hs₁_map, prodComplexChart_apply, e₁.right_inv hu.1]
  have hcomp₂ : (f ∘ g₂) =ᶠ[𝓝 v₀] (fun v ↦ finAppendCLE d₁ d₂ (u₀, v)) := by
    filter_upwards [hg₂_open.mem_nhds hv₀_mem] with v hv
    change (prodComplexChart e₁ e₂) (Φ (eZ.symm (eZ (s₂.toFun (e₂.symm v))))) = _
    rw [eZ.left_inv hv.2, hs₂_map, prodComplexChart_apply, e₂.right_inv hv.1]
  have hsurj : Function.Surjective (fderiv ℂ f w₀) := by
    intro y
    let p := (finAppendCLE d₁ d₂).symm y
    have hfd₁ : fderiv ℂ (f ∘ g₁) u₀ =
        (finAppendCLE d₁ d₂).toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ)) := by
      rw [hcomp₁.fderiv_eq]
      have h1 : HasFDerivAt (fun u : Fin d₁ → ℂ ↦ (u, v₀))
          (ContinuousLinearMap.inl ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ)) u₀ :=
        (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const v₀ u₀)
      exact ((finAppendCLE d₁ d₂).hasFDerivAt.comp u₀ h1).fderiv
    have hfd₂ : fderiv ℂ (f ∘ g₂) v₀ =
        (finAppendCLE d₁ d₂).toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ)) := by
      rw [hcomp₂.fderiv_eq]
      have h2 : HasFDerivAt (fun v : Fin d₂ → ℂ ↦ (u₀, v))
          (ContinuousLinearMap.inr ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ)) v₀ :=
        (hasFDerivAt_const u₀ v₀).prodMk (hasFDerivAt_id v₀)
      exact ((finAppendCLE d₁ d₂).hasFDerivAt.comp v₀ h2).fderiv
    have hch₁ : fderiv ℂ (f ∘ g₁) u₀ = (fderiv ℂ f w₀).comp (fderiv ℂ g₁ u₀) := by
      rw [← hg₁_u₀]
      exact fderiv_comp u₀ (hg₁_u₀.symm ▸ hf_diff) hg₁_diff
    have hch₂ : fderiv ℂ (f ∘ g₂) v₀ = (fderiv ℂ f w₀).comp (fderiv ℂ g₂ v₀) := by
      rw [← hg₂_v₀]
      exact fderiv_comp v₀ (hg₂_v₀.symm ▸ hf_diff) hg₂_diff
    refine ⟨fderiv ℂ g₁ u₀ p.1 + fderiv ℂ g₂ v₀ p.2, ?_⟩
    rw [map_add]
    have h1 := congrArg (fun L ↦ L p.1) (hch₁.symm.trans hfd₁)
    have h2 := congrArg (fun L ↦ L p.2) (hch₂.symm.trans hfd₂)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe] at h1 h2
    rw [h1, h2, ← map_add]
    have hp : (p.1, (0 : Fin d₂ → ℂ)) + ((0 : Fin d₁ → ℂ), p.2) = p := by
      ext <;> simp
    rw [hp, (finAppendCLE d₁ d₂).apply_symm_apply]
  have hbij : Function.Bijective (fderiv ℂ f w₀).toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  let f' : (Fin (d₁ + d₂) → ℂ) ≃L[ℂ] (Fin (d₁ + d₂) → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ f w₀).toLinearMap hbij).toContinuousLinearEquiv
  have hf' : HasFDerivAt f (f' : (Fin (d₁ + d₂) → ℂ) →L[ℂ] (Fin (d₁ + d₂) → ℂ)) w₀ := by
    have hEq : (f' : (Fin (d₁ + d₂) → ℂ) →L[ℂ] (Fin (d₁ + d₂) → ℂ)) = fderiv ℂ f w₀ := by
      ext v; rfl
    rw [hEq]
    exact hf_diff.hasFDerivAt
  have hloc := hf_at.to_localInverse hf' (by simp : (ω : WithTop ℕ∞) ≠ 0)
  rw [hf_w₀] at hloc
  -- On a neighborhood of `t₀`, `eZ ∘ Φ.symm ∘ eP.symm` equals `hf_at.localInverse hf' _`!
  have hev : (eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) =ᶠ[𝓝 t₀]
      hf_at.localInverse hf' (by simp : (ω : WithTop ℕ∞) ≠ 0) := by
    have hloc_open := (hf_at.hasStrictFDerivAt hf' (by simp)).eventually_left_inverse
    have hg_cont : ContinuousAt (eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) t₀ := by
      have h1 := ((prodComplexChart e₁ e₂).continuousOn_symm.continuousAt
        ((prodComplexChart e₁ e₂).open_target.mem_nhds ht₀.1))
      have h2 := Φ.symm.continuous.continuousAt.comp h1
      exact (eZ.continuousOn.continuousAt (eZ.open_source.mem_nhds hz₀_src)).comp h2
    have hg_t₀ : (eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) t₀ = w₀ := rfl
    have hpre_loc : ∀ᶠ t in 𝓝 t₀,
        hf_at.localInverse hf' (by simp) (f ((eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) t)) =
          (eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) t :=
      hg_cont.eventually hloc_open
    filter_upwards [hUP_open.mem_nhds ht₀, hpre_loc] with t ht hleft
    have hft : f ((eZ ∘ Φ.symm ∘ (prodComplexChart e₁ e₂).symm) t) = t := by
      change (prodComplexChart e₁ e₂)
        (Φ (eZ.symm (eZ (Φ.symm ((prodComplexChart e₁ e₂).symm t))))) = t
      rw [eZ.left_inv ht.2, Φ.apply_symm_apply, (prodComplexChart e₁ e₂).right_inv ht.1]
    rw [hft] at hleft
    exact hleft.symm
  exact hloc.congr_of_eventuallyEq hev

end ProductComplexManifoldAndBiholomorphism

-- === SECTION 2: Exterior Product on the Standard Basis and Product Manifold Fubini's Theorem ===

section ProductManifoldFubini

lemma stdRealBasis_prod_castAdd (d₁ d₂ : ℕ) (k : Fin (2 * d₁)) :
    finSplitProj₁ d₁ d₂
        (stdRealBasis (d₁ + d₂) (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (Fin.castAdd (2 * d₂) k))) =
      stdRealBasis d₁ k := by
  funext i
  rw [finSplitProj₁_apply]
  have hpar := Nat.mod_two_eq_zero_or_one k.val
  rcases hpar with h0 | h1
  · let j₀ : Fin d₁ := ⟨k.val / 2, by omega⟩
    have hk : k = ⟨2 * j₀.val, by omega⟩ := by ext; dsimp [j₀]; omega
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.castAdd (2 * d₂) k)) =
        ⟨2 * (Fin.castAdd d₂ j₀ : Fin (d₁ + d₂)).val, by omega⟩ := by
      ext; dsimp [finCongr, Fin.castAdd, j₀]; omega
    rw [hbig, stdRealBasis_even (d₁ + d₂) (Fin.castAdd d₂ j₀)]
    conv_rhs => rw [hk, stdRealBasis_even d₁ j₀]
    by_cases hi : i = j₀
    · subst hi; simp [Pi.single_eq_same]
    · have hne : Fin.castAdd d₂ i ≠ Fin.castAdd d₂ j₀ := fun h ↦ hi (by
        have hv : (Fin.castAdd d₂ i).val = (Fin.castAdd d₂ j₀).val := congrArg Fin.val h
        exact Fin.ext hv)
      simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
  · let j₀ : Fin d₁ := ⟨k.val / 2, by omega⟩
    have hk : k = ⟨2 * j₀.val + 1, by omega⟩ := by ext; dsimp [j₀]; omega
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.castAdd (2 * d₂) k)) =
        ⟨2 * (Fin.castAdd d₂ j₀ : Fin (d₁ + d₂)).val + 1, by omega⟩ := by
      ext; dsimp [finCongr, Fin.castAdd, j₀]; omega
    rw [hbig, stdRealBasis_odd (d₁ + d₂) (Fin.castAdd d₂ j₀)]
    conv_rhs => rw [hk, stdRealBasis_odd d₁ j₀]
    by_cases hi : i = j₀
    · subst hi; simp [Pi.single_eq_same]
    · have hne : Fin.castAdd d₂ i ≠ Fin.castAdd d₂ j₀ := fun h ↦ hi (by
        have hv : (Fin.castAdd d₂ i).val = (Fin.castAdd d₂ j₀).val := congrArg Fin.val h
        exact Fin.ext hv)
      simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]

lemma stdRealBasis_prod_natAdd_proj₁ (d₁ d₂ : ℕ) (l : Fin (2 * d₂)) :
    finSplitProj₁ d₁ d₂
        (stdRealBasis (d₁ + d₂) (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (Fin.natAdd (2 * d₁) l))) = 0 := by
  funext i
  rw [finSplitProj₁_apply, Pi.zero_apply]
  have hpar := Nat.mod_two_eq_zero_or_one l.val
  rcases hpar with h0 | h1
  · let j₀ : Fin d₂ := ⟨l.val / 2, by omega⟩
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.natAdd (2 * d₁) l)) =
        ⟨2 * (Fin.natAdd d₁ j₀ : Fin (d₁ + d₂)).val, by omega⟩ := by
      ext; dsimp [finCongr, Fin.natAdd, j₀]; omega
    rw [hbig, stdRealBasis_even (d₁ + d₂) (Fin.natAdd d₁ j₀)]
    have hne : Fin.castAdd d₂ i ≠ Fin.natAdd d₁ j₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hne (1 : ℂ)
  · let j₀ : Fin d₂ := ⟨l.val / 2, by omega⟩
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.natAdd (2 * d₁) l)) =
        ⟨2 * (Fin.natAdd d₁ j₀ : Fin (d₁ + d₂)).val + 1, by omega⟩ := by
      ext; dsimp [finCongr, Fin.natAdd, j₀]; omega
    rw [hbig, stdRealBasis_odd (d₁ + d₂) (Fin.natAdd d₁ j₀)]
    have hne : Fin.castAdd d₂ i ≠ Fin.natAdd d₁ j₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hne Complex.I

lemma stdRealBasis_prod_natAdd (d₁ d₂ : ℕ) (l : Fin (2 * d₂)) :
    finSplitProj₂ d₁ d₂
        (stdRealBasis (d₁ + d₂) (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (Fin.natAdd (2 * d₁) l))) =
      stdRealBasis d₂ l := by
  funext j
  rw [finSplitProj₂_apply]
  have hpar := Nat.mod_two_eq_zero_or_one l.val
  rcases hpar with h0 | h1
  · let j₀ : Fin d₂ := ⟨l.val / 2, by omega⟩
    have hl : l = ⟨2 * j₀.val, by omega⟩ := by ext; dsimp [j₀]; omega
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.natAdd (2 * d₁) l)) =
        ⟨2 * (Fin.natAdd d₁ j₀ : Fin (d₁ + d₂)).val, by omega⟩ := by
      ext; dsimp [finCongr, Fin.natAdd, j₀]; omega
    rw [hbig, stdRealBasis_even (d₁ + d₂) (Fin.natAdd d₁ j₀)]
    conv_rhs => rw [hl, stdRealBasis_even d₂ j₀]
    by_cases hj : j = j₀
    · subst hj; simp [Pi.single_eq_same]
    · have hne : Fin.natAdd d₁ j ≠ Fin.natAdd d₁ j₀ := fun h ↦ hj (by
        ext; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega)
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]
  · let j₀ : Fin d₂ := ⟨l.val / 2, by omega⟩
    have hl : l = ⟨2 * j₀.val + 1, by omega⟩ := by ext; dsimp [j₀]; omega
    have hbig : (finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (Fin.natAdd (2 * d₁) l)) =
        ⟨2 * (Fin.natAdd d₁ j₀ : Fin (d₁ + d₂)).val + 1, by omega⟩ := by
      ext; dsimp [finCongr, Fin.natAdd, j₀]; omega
    rw [hbig, stdRealBasis_odd (d₁ + d₂) (Fin.natAdd d₁ j₀)]
    conv_rhs => rw [hl, stdRealBasis_odd d₂ j₀]
    by_cases hj : j = j₀
    · subst hj; simp [Pi.single_eq_same]
    · have hne : Fin.natAdd d₁ j ≠ Fin.natAdd d₁ j₀ := fun h ↦ hj (by
        ext; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega)
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]

/-- **EXACT PRODUCT WEDGE FORMULA ON `stdRealBasis (d₁ + d₂)` (`altWedge_prod_stdRealBasis`)**:
For any top alternating forms `a` on `ℂ^{d₁}` and `b` on `ℂ^{d₂}`,
`(a ∘ proj₁ ∧ b ∘ proj₂)(stdRealBasis (d₁ + d₂)) = a(stdRealBasis d₁) * b(stdRealBasis d₂)`
with exact sign `+1` and zero factorial factor! -/
theorem altWedge_prod_stdRealBasis {d₁ d₂ : ℕ}
    (a : (Fin d₁ → ℂ) [⋀^Fin (2 * d₁)]→L[ℝ] ℂ)
    (b : (Fin d₂ → ℂ) [⋀^Fin (2 * d₂)]→L[ℝ] ℂ) :
    altWedge (a.compContinuousLinearMap (finSplitProj₁ d₁ d₂))
        (b.compContinuousLinearMap (finSplitProj₂ d₁ d₂))
        (stdRealBasis (d₁ + d₂) ∘ finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))) =
      a (stdRealBasis d₁) * b (stdRealBasis d₂) := by
  classical
  have hfac_ne : (((2 * d₁).factorial * (2 * d₂).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  apply mul_left_cancel₀ hfac_ne
  rw [altWedge_eq_perm_sum]
  let v : Fin (2 * d₁ + 2 * d₂) → Fin (d₁ + d₂) → ℂ :=
    stdRealBasis (d₁ + d₂) ∘ finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
  let S : Finset (Equiv.Perm (Fin (2 * d₁ + 2 * d₂))) :=
    Finset.univ.filter fun τ ↦ ∀ i : Fin (2 * d₁), (τ (Fin.castAdd (2 * d₂) i)).val < 2 * d₁
  have hzero : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * d₁ + 2 * d₂)))),
      τ ∉ S →
      (Equiv.Perm.sign τ : ℤ) •
        (a.compContinuousLinearMap (finSplitProj₁ d₁ d₂)
          (fun i : Fin (2 * d₁) ↦ v (τ (Fin.castAdd (2 * d₂) i))) *
         b.compContinuousLinearMap (finSplitProj₂ d₁ d₂)
          (fun j : Fin (2 * d₂) ↦ v (τ (Fin.natAdd (2 * d₁) j)))) = 0 := by
    intro τ _ hnot
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hcoord0 : finSplitProj₁ d₁ d₂ (v (τ (Fin.castAdd (2 * d₂) i₀))) = 0 := by
      let l₀ : Fin (2 * d₂) := ⟨(τ (Fin.castAdd (2 * d₂) i₀)).val - 2 * d₁, by omega⟩
      have hEq : τ (Fin.castAdd (2 * d₂) i₀) = Fin.natAdd (2 * d₁) l₀ := by
        ext; dsimp [Fin.natAdd, l₀]; omega
      rw [hEq]
      exact stdRealBasis_prod_natAdd_proj₁ d₁ d₂ l₀
    have ha0 : a (fun i ↦ finSplitProj₁ d₁ d₂ (v (τ (Fin.castAdd (2 * d₂) i)))) = 0 :=
      a.map_coord_zero i₀ hcoord0
    change (Equiv.Perm.sign τ : ℤ) •
      (a (fun i ↦ finSplitProj₁ d₁ d₂ (v (τ (Fin.castAdd (2 * d₂) i)))) * _) = 0
    rw [ha0, zero_mul, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  -- Parameterize `S` bijectively by `Perm (Fin (2 * d₁)) × Perm (Fin (2 * d₂))`!
  let emb : Equiv.Perm (Fin (2 * d₁)) × Equiv.Perm (Fin (2 * d₂)) →
      Equiv.Perm (Fin (2 * d₁ + 2 * d₂)) :=
    fun σ ↦ Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ.1 σ.2)
  have hemb_mem : ∀ σ, emb σ ∈ S := fun ⟨σ₁, σ₂⟩ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, emb, Equiv.permCongr_apply]
    intro i
    have h1 : finSumFinEquiv.symm (Fin.castAdd (2 * d₂) i) = Sum.inl i := by
      apply finSumFinEquiv.injective; simp
    rw [h1]
    simp
  have hemb_inj : Function.Injective emb := by
    intro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
    have h1 := (Equiv.permCongr finSumFinEquiv).injective h
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
    · have := congrArg (fun f ↦ f (Sum.inl i)) h1
      simpa using this
    · have := congrArg (fun f ↦ f (Sum.inr j)) h1
      simpa using this
  have hemb_surj : ∀ τ ∈ S, ∃ σ, emb σ = τ := by
    intro τ hτ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hτ_right : ∀ j : Fin (2 * d₂), 2 * d₁ ≤ (τ (Fin.natAdd (2 * d₁) j)).val := by
      intro j
      by_contra hlt; push Not at hlt
      let k : Fin (2 * d₁) := ⟨(τ (Fin.natAdd (2 * d₁) j)).val, hlt⟩
      -- By pigeonhole on `Fin (2 * d₁)`, the injection `i ↦ ⟨(τ (castAdd i)).val, hτ i⟩` is surj!
      let f1 : Fin (2 * d₁) → Fin (2 * d₁) := fun i ↦ ⟨(τ (Fin.castAdd (2 * d₂) i)).val, hτ i⟩
      have hf1_inj : Function.Injective f1 := fun a b hab ↦ by
        have hval : (f1 a).val = (f1 b).val := congrArg Fin.val hab
        have hEq : τ (Fin.castAdd (2 * d₂) a) = τ (Fin.castAdd (2 * d₂) b) := Fin.ext hval
        exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val (τ.injective hEq))
      obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hf1_inj k
      have hval : (f1 i).val = k.val := congrArg Fin.val hi
      have hEq : τ (Fin.castAdd (2 * d₂) i) = τ (Fin.natAdd (2 * d₁) j) := Fin.ext hval
      have hbad := congrArg Fin.val (τ.injective hEq)
      dsimp [Fin.castAdd, Fin.natAdd] at hbad; omega
    let f1 : Fin (2 * d₁) → Fin (2 * d₁) := fun i ↦ ⟨(τ (Fin.castAdd (2 * d₂) i)).val, hτ i⟩
    let f2 : Fin (2 * d₂) → Fin (2 * d₂) := fun j ↦
      ⟨(τ (Fin.natAdd (2 * d₁) j)).val - 2 * d₁, by have hj := hτ_right j; omega⟩
    have hf1_inj : Function.Injective f1 := fun a b hab ↦ by
      have hval : (f1 a).val = (f1 b).val := congrArg Fin.val hab
      have hEq : τ (Fin.castAdd (2 * d₂) a) = τ (Fin.castAdd (2 * d₂) b) := Fin.ext hval
      exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val (τ.injective hEq))
    have hf2_inj : Function.Injective f2 := fun a b hab ↦ by
      have hval : (f2 a).val = (f2 b).val := congrArg Fin.val hab
      have ha := hτ_right a; have hb := hτ_right b
      have hEq : τ (Fin.natAdd (2 * d₁) a) = τ (Fin.natAdd (2 * d₁) b) :=
        Fin.ext (by dsimp [f2] at hval; omega)
      exact Fin.ext (by
        have := congrArg Fin.val (τ.injective hEq); dsimp [Fin.natAdd] at this; omega)
    have hf1_bij : Function.Bijective f1 := ⟨hf1_inj, Finite.injective_iff_surjective.mp hf1_inj⟩
    have hf2_bij : Function.Bijective f2 := ⟨hf2_inj, Finite.injective_iff_surjective.mp hf2_inj⟩
    let σ₁ : Equiv.Perm (Fin (2 * d₁)) := Equiv.ofBijective f1 hf1_bij
    let σ₂ : Equiv.Perm (Fin (2 * d₂)) := Equiv.ofBijective f2 hf2_bij
    refine ⟨(σ₁, σ₂), Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x.val < 2 * d₁
    · let i : Fin (2 * d₁) := ⟨x.val, hx⟩
      have hx_eq : x = Fin.castAdd (2 * d₂) i := by ext; rfl
      rw [hx_eq]
      have h1 : finSumFinEquiv.symm (Fin.castAdd (2 * d₂) i) = Sum.inl i := by
        apply finSumFinEquiv.injective; simp
      ext
      simp only [emb, Equiv.permCongr_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact congrArg Fin.val (Equiv.ofBijective_apply f1 hf1_bij i)
    · let j : Fin (2 * d₂) := ⟨x.val - 2 * d₁, by omega⟩
      have hx_eq : x = Fin.natAdd (2 * d₁) j := by ext; dsimp [Fin.natAdd, j]; omega
      rw [hx_eq]
      have h2 : finSumFinEquiv.symm (Fin.natAdd (2 * d₁) j) = Sum.inr j := by
        apply finSumFinEquiv.injective; simp
      have hj := hτ_right j
      ext
      simp only [emb, Equiv.permCongr_apply, h2, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, Fin.val_natAdd]
      have hv : (σ₂ j).val = (f2 j).val := congrArg Fin.val (Equiv.ofBijective_apply f2 hf2_bij j)
      rw [hv]; dsimp [f2]; omega
  have hS_eq : S = Finset.univ.image emb := by
    ext τ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hemb_surj τ, fun ⟨σ, hσ⟩ ↦ hσ ▸ hemb_mem σ⟩
  rw [hS_eq, Finset.sum_image (fun x _ y _ h ↦ hemb_inj h)]
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * d₁)) × Equiv.Perm (Fin (2 * d₂)),
      (Equiv.Perm.sign (emb σ) : ℤ) •
        (a.compContinuousLinearMap (finSplitProj₁ d₁ d₂)
          (fun i : Fin (2 * d₁) ↦ v (emb σ (Fin.castAdd (2 * d₂) i))) *
         b.compContinuousLinearMap (finSplitProj₂ d₁ d₂)
          (fun j : Fin (2 * d₂) ↦ v (emb σ (Fin.natAdd (2 * d₁) j)))) =
      a (stdRealBasis d₁) * b (stdRealBasis d₂) := by
    rintro ⟨σ₁, σ₂⟩
    have hsign : Equiv.Perm.sign (emb (σ₁, σ₂)) =
        Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
      dsimp only [emb]
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have ha_eq : a.compContinuousLinearMap (finSplitProj₁ d₁ d₂)
        (fun i : Fin (2 * d₁) ↦ v (emb (σ₁, σ₂) (Fin.castAdd (2 * d₂) i))) =
        (Equiv.Perm.sign σ₁ : ℤ) • a (stdRealBasis d₁) := by
      have hvec : (fun i : Fin (2 * d₁) ↦
          finSplitProj₁ d₁ d₂ (v (emb (σ₁, σ₂) (Fin.castAdd (2 * d₂) i)))) =
          stdRealBasis d₁ ∘ σ₁ := by
        funext i
        have h1 : emb (σ₁, σ₂) (Fin.castAdd (2 * d₂) i) = Fin.castAdd (2 * d₂) (σ₁ i) := by
          have hs : finSumFinEquiv.symm (Fin.castAdd (2 * d₂) i) = Sum.inl i := by
            apply finSumFinEquiv.injective; simp
          simp [emb, Equiv.permCongr_apply, hs]
        rw [h1]
        exact stdRealBasis_prod_castAdd d₁ d₂ (σ₁ i)
      change a (fun i ↦ finSplitProj₁ d₁ d₂ (v (emb (σ₁, σ₂) (Fin.castAdd (2 * d₂) i)))) = _
      rw [hvec]; exact a.toAlternatingMap.map_perm (stdRealBasis d₁) σ₁
    have hb_eq : b.compContinuousLinearMap (finSplitProj₂ d₁ d₂)
        (fun j : Fin (2 * d₂) ↦ v (emb (σ₁, σ₂) (Fin.natAdd (2 * d₁) j))) =
        (Equiv.Perm.sign σ₂ : ℤ) • b (stdRealBasis d₂) := by
      have hvec : (fun j : Fin (2 * d₂) ↦
          finSplitProj₂ d₁ d₂ (v (emb (σ₁, σ₂) (Fin.natAdd (2 * d₁) j)))) =
          stdRealBasis d₂ ∘ σ₂ := by
        funext j
        have h2 : emb (σ₁, σ₂) (Fin.natAdd (2 * d₁) j) = Fin.natAdd (2 * d₁) (σ₂ j) := by
          have hs : finSumFinEquiv.symm (Fin.natAdd (2 * d₁) j) = Sum.inr j := by
            apply finSumFinEquiv.injective; simp
          simp [emb, Equiv.permCongr_apply, hs]
        rw [h2]
        exact stdRealBasis_prod_natAdd d₁ d₂ (σ₂ j)
      change b (fun j ↦ finSplitProj₂ d₁ d₂ (v (emb (σ₁, σ₂) (Fin.natAdd (2 * d₁) j)))) = _
      rw [hvec]; exact b.toAlternatingMap.map_perm (stdRealBasis d₂) σ₂
    rw [hsign, ha_eq, hb_eq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]

/-- Holomorphic first projection `M₁ × M₂ → M₁` for `prodComplexChartedSpace d₁ d₂ M₁ M₂`. -/
def prodManifoldFstHolo (d₁ d₂ : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂] :
    letI := prodComplexChartedSpace d₁ d₂ M₁ M₂
    letI := prodComplexIsManifold d₁ d₂ M₁ M₂
    HolomorphicMap (d₁ + d₂) d₁ (M₁ × M₂) M₁ := by
  let _ := prodComplexChartedSpace d₁ d₂ M₁ M₂
  let _ := prodComplexIsManifold d₁ d₂ M₁ M₂
  refine ⟨Prod.fst, ?_⟩
  rw [contMDiff_iff]
  refine ⟨continuous_fst, fun p q ↦ ?_⟩
  have h1 : ContDiffOn ℂ ω ((chartAt (Fin d₁ → ℂ) p.1).symm.trans (chartAt (Fin d₁ → ℂ) q))
      ((chartAt (Fin d₁ → ℂ) p.1).symm.trans (chartAt (Fin d₁ → ℂ) q)).source := by
    have hmem := (contDiffGroupoid ω (𝓘(ℂ, Fin d₁ → ℂ))).compatible
      (chart_mem_atlas _ p.1) (chart_mem_atlas _ q)
    simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hmem.1
  have hfun : (extChartAt (𝓘(ℂ, Fin d₁ → ℂ)) q ∘ Prod.fst ∘
        (extChartAt (𝓘(ℂ, Fin (d₁ + d₂) → ℂ)) p).symm) =
      fun w ↦ ((chartAt (Fin d₁ → ℂ) p.1).symm.trans (chartAt (Fin d₁ → ℂ) q))
        ((finAppendCLE d₁ d₂).symm w).1 := by
    funext w; rfl
  rw [hfun]
  refine h1.comp (contDiff_fst.comp (finAppendCLE d₁ d₂).symm.contDiff).contDiffOn ?_
  intro w hw
  simp only [extChartAt_source, extChartAt_target, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ, Set.mem_inter_iff, Set.mem_preimage] at hw
  have hw1 : w ∈ (prodComplexChart (chartAt (Fin d₁ → ℂ) p.1)
      (chartAt (Fin d₂ → ℂ) p.2)).target := hw.1
  rw [prodComplexChart_target] at hw1
  exact ⟨hw1.1, hw.2⟩

/-- Holomorphic second projection `M₁ × M₂ → M₂` for `prodComplexChartedSpace d₁ d₂ M₁ M₂`. -/
def prodManifoldSndHolo (d₁ d₂ : ℕ) (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂] :
    letI := prodComplexChartedSpace d₁ d₂ M₁ M₂
    letI := prodComplexIsManifold d₁ d₂ M₁ M₂
    HolomorphicMap (d₁ + d₂) d₂ (M₁ × M₂) M₂ := by
  let _ := prodComplexChartedSpace d₁ d₂ M₁ M₂
  let _ := prodComplexIsManifold d₁ d₂ M₁ M₂
  refine ⟨Prod.snd, ?_⟩
  rw [contMDiff_iff]
  refine ⟨continuous_snd, fun p q ↦ ?_⟩
  have h2 : ContDiffOn ℂ ω ((chartAt (Fin d₂ → ℂ) p.2).symm.trans (chartAt (Fin d₂ → ℂ) q))
      ((chartAt (Fin d₂ → ℂ) p.2).symm.trans (chartAt (Fin d₂ → ℂ) q)).source := by
    have hmem := (contDiffGroupoid ω (𝓘(ℂ, Fin d₂ → ℂ))).compatible
      (chart_mem_atlas _ p.2) (chart_mem_atlas _ q)
    simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hmem.1
  have hfun : (extChartAt (𝓘(ℂ, Fin d₂ → ℂ)) q ∘ Prod.snd ∘
        (extChartAt (𝓘(ℂ, Fin (d₁ + d₂) → ℂ)) p).symm) =
      fun w ↦ ((chartAt (Fin d₂ → ℂ) p.2).symm.trans (chartAt (Fin d₂ → ℂ) q))
        ((finAppendCLE d₁ d₂).symm w).2 := by
    funext w; rfl
  rw [hfun]
  refine h2.comp (contDiff_snd.comp (finAppendCLE d₁ d₂).symm.contDiff).contDiffOn ?_
  intro w hw
  simp only [extChartAt_source, extChartAt_target, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ, Set.mem_inter_iff, Set.mem_preimage] at hw
  have hw1 : w ∈ (prodComplexChart (chartAt (Fin d₁ → ℂ) p.1)
      (chartAt (Fin d₂ → ℂ) p.2)).target := hw.1
  rw [prodComplexChart_target] at hw1
  exact ⟨hw1.2, hw.2⟩

/-- Pointwise chart evaluation of a finite sum of `C^∞` differential forms. -/
private lemma cinfForm_finset_sum_inChart {d k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    {ι : Type*} (s : Finset ι) (f : ι → CInfDifferentialForm d M k)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M) (w : Fin d → ℂ) :
    (∑ i ∈ s, f i).inChart e he w = ∑ i ∈ s, (f i).inChart e he w := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

/-- Degree cast on `CInfDifferentialForm` along an equality `h : k₁ = k₂`. -/
def cinfFormCastDeg {n k₁ k₂ : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M]
    (h : k₁ = k₂) : CInfDifferentialForm n M k₁ ≃ₗ[ℂ] CInfDifferentialForm n M k₂ := by
  subst h; exact LinearEquiv.refl ℂ _

/-- **PRODUCT MANIFOLD FUBINI THEOREM (`manifoldIntegral_prod_wedge`)**:
For compact Hausdorff complex manifolds `M₁` (`d₁`), `M₂` (`d₂`) and top `C^∞` forms `ω₁, ω₂`,
`∫_{M₁ × M₂} π₁^* ω₁ ∧ π₂^* ω₂ = (∫_{M₁} ω₁) * (∫_{M₂} ω₂)`! -/
theorem manifoldIntegral_prod_wedge {d₁ d₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin d₁ → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin d₁ → ℂ)) ω M₁]
    [CompactSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d₂ → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin d₂ → ℂ)) ω M₂]
    [CompactSpace M₂] [T2Space M₂]
    (ω₁ : CInfDifferentialForm d₁ M₁ (2 * d₁))
    (ω₂ : CInfDifferentialForm d₂ M₂ (2 * d₂)) :
    letI := prodComplexChartedSpace d₁ d₂ M₁ M₂
    letI := prodComplexIsManifold d₁ d₂ M₁ M₂
    manifoldIntegral (d₁ + d₂) (M₁ × M₂)
        (cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
            (holomorphic_cinfPullbackForm (prodManifoldFstHolo d₁ d₂ M₁ M₂) (2 * d₁) ω₁)
            (holomorphic_cinfPullbackForm (prodManifoldSndHolo d₁ d₂ M₁ M₂) (2 * d₂) ω₂))) =
      manifoldIntegral d₁ M₁ ω₁ * manifoldIntegral d₂ M₂ ω₂ := by
  let _ := prodComplexChartedSpace d₁ d₂ M₁ M₂
  let _ := prodComplexIsManifold d₁ d₂ M₁ M₂
  let _ := isManifold_real_infty d₁ M₁
  let _ := isManifold_real_infty d₂ M₂
  let _ := isManifold_real_infty (d₁ + d₂) (M₁ × M₂)
  obtain ⟨P₁⟩ := exists_finiteChartPartitionOfUnity d₁ M₁
  obtain ⟨P₂⟩ := exists_finiteChartPartitionOfUnity d₂ M₂
  rw [manifoldIntegral_eq_sum_of_partition P₁ ω₁, manifoldIntegral_eq_sum_of_partition P₂ ω₂]
  dsimp only [partitionIntegral]
  rw [Finset.sum_mul_sum]
  -- Expand `ω₁ = ∑ a, ρ_a ω₁` and `ω₂ = ∑ b, τ_b ω₂`!
  let piece₁ (a : Fin P₁.count) : CInfDifferentialForm d₁ M₁ (2 * d₁) :=
    cinfSmulFun (P₁.func a) (P₁.contDiffOn_chart a) ω₁
  let piece₂ (b : Fin P₂.count) : CInfDifferentialForm d₂ M₂ (2 * d₂) :=
    cinfSmulFun (P₂.func b) (P₂.contDiffOn_chart b) ω₂
  have hω₁_sum : ω₁ = ∑ a : Fin P₁.count, piece₁ a := by
    apply CInfDifferentialForm.ext; intro e he w
    rw [cinfForm_finset_sum_inChart]
    by_cases hw : w ∈ e.target
    · simp_rw [piece₁, cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      rw [← Finset.sum_smul]
      have h1 : (∑ a : Fin P₁.count, (P₁.func a (e.symm w) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, P₁.sum_eq_one, Complex.ofReal_one]
      rw [h1, one_smul]
    · rw [ω₁.zero_outside e he w hw]
      symm; refine Finset.sum_eq_zero fun a _ ↦ (piece₁ a).zero_outside e he w hw
  have hω₂_sum : ω₂ = ∑ b : Fin P₂.count, piece₂ b := by
    apply CInfDifferentialForm.ext; intro e he w
    rw [cinfForm_finset_sum_inChart]
    by_cases hw : w ∈ e.target
    · simp_rw [piece₂, cinfSmulFun_inChart_of_mem _ _ _ _ hw]
      rw [← Finset.sum_smul]
      have h1 : (∑ b : Fin P₂.count, (P₂.func b (e.symm w) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, P₂.sum_eq_one, Complex.ofReal_one]
      rw [h1, one_smul]
    · rw [ω₂.zero_outside e he w hw]
      symm; refine Finset.sum_eq_zero fun b _ ↦ (piece₂ b).zero_outside e he w hw
  let π₁ := prodManifoldFstHolo d₁ d₂ M₁ M₂
  let π₂ := prodManifoldSndHolo d₁ d₂ M₁ M₂
  have hsplit :
      cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
        (holomorphic_cinfPullbackForm π₁ (2 * d₁) ω₁)
        (holomorphic_cinfPullbackForm π₂ (2 * d₂) ω₂) =
      ∑ a : Fin P₁.count, ∑ b : Fin P₂.count,
        cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
          (holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a))
          (holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)) := by
    conv_lhs => rw [hω₁_sum, hω₂_sum]
    rw [map_sum, map_sum]
    apply CInfDifferentialForm.ext; intro e he w
    rw [cinfForm_finset_sum_inChart]
    change altWedge
      ((∑ a : Fin P₁.count, holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a)).inChart e he w)
      ((∑ b : Fin P₂.count, holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)).inChart e he w) =
      _
    rw [cinfForm_finset_sum_inChart, cinfForm_finset_sum_inChart]
    have hL : ∀ (s : Finset (Fin P₁.count))
        (F : Fin P₁.count → ((Fin (d₁ + d₂) → ℂ) [⋀^Fin (2 * d₁)]→L[ℝ] ℂ))
        (B : (Fin (d₁ + d₂) → ℂ) [⋀^Fin (2 * d₂)]→L[ℝ] ℂ),
        altWedge (∑ a ∈ s, F a) B = ∑ a ∈ s, altWedge (F a) B := by
      intro s F B
      induction s using Finset.cons_induction with
      | empty => simp [altWedge_zero_left_form]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, altWedge_add_left, ih]
    have hR : ∀ (s : Finset (Fin P₂.count))
        (A : (Fin (d₁ + d₂) → ℂ) [⋀^Fin (2 * d₁)]→L[ℝ] ℂ)
        (G : Fin P₂.count → ((Fin (d₁ + d₂) → ℂ) [⋀^Fin (2 * d₂)]→L[ℝ] ℂ)),
        altWedge A (∑ b ∈ s, G b) = ∑ b ∈ s, altWedge A (G b) := by
      intro s A G
      induction s using Finset.cons_induction with
      | empty => simp [altWedge_zero_right_form]
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, altWedge_add_right, ih]
    rw [hL]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [cinfForm_finset_sum_inChart]
    exact hR Finset.univ _ _
  rw [hsplit, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  -- Each `(a, b)` term is supported in the single product chart `e_{a,b} = prodComplexChart`!
  let e₁ := P₁.chart a
  let e₂ := P₂.chart b
  let eP := prodComplexChart e₁ e₂
  have heP : eP ∈ atlas (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) :=
    prodComplexChart_mem_atlas (P₁.chart_mem a) (P₂.chart_mem b)
  let K : Set (M₁ × M₂) := tsupport (P₁.func a) ×ˢ tsupport (P₂.func b)
  have hK_comp : IsCompact K :=
    (isClosed_tsupport _).isCompact.prod (isClosed_tsupport _).isCompact
  have hK_sub : K ⊆ eP.source := by
    rw [prodComplexChart_source]
    exact Set.prod_mono (P₁.tsupport_subset a) (P₂.tsupport_subset b)
  have hsupp : ∀ (e' : OpenPartialHomeomorph (M₁ × M₂) (Fin (d₁ + d₂) → ℂ))
      (he' : e' ∈ atlas (Fin (d₁ + d₂) → ℂ) (M₁ × M₂))
      (w : Fin (d₁ + d₂) → ℂ), w ∈ e'.target → e'.symm w ∉ K →
      (cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
          (holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a))
          (holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)))).inChart e' he' w = 0 := by
    intro e' he' w hwt hnotK
    have hnot : (e'.symm w).1 ∉ tsupport (P₁.func a) ∨ (e'.symm w).2 ∉ tsupport (P₂.func b) := by
      by_contra h; push Not at h; exact hnotK ⟨h.1, h.2⟩
    have hcast_eq : ∀ {m : ℕ} (hm : 2 * d₁ + 2 * d₂ = m)
        (η : CInfDifferentialForm (d₁ + d₂) (M₁ × M₂) (2 * d₁ + 2 * d₂)),
        η.inChart e' he' w = 0 →
        (cinfFormCastDeg hm η).inChart e' he' w = 0 := by
      rintro _ rfl η h0; exact h0
    refine hcast_eq (by omega) _ ?_
    change altWedge ((holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a)).inChart e' he' w)
      ((holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)).inChart e' he' w) = 0
    rcases hnot with h1 | h2
    · have hp0 : P₁.func a (e'.symm w).1 = 0 := image_eq_zero_of_notMem_tsupport h1
      let c₁ := chartAt (Fin d₁ → ℂ) (e'.symm w).1
      have hpb : (holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a)).inChart e' he' w =
          ((piece₁ a).inChart c₁ (chart_mem_atlas _ _) (c₁ (e'.symm w).1)).compContinuousLinearMap
            (fderiv ℝ (c₁ ∘ π₁.toFun ∘ e'.symm) w) := by
        change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₁) (2 * d₁)
          (cinfFormEquivReal d₁ M₁ (2 * d₁) (piece₁ a))).inChart e' he' w = _
        exact realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap π₁)
          (cinfFormEquivReal d₁ M₁ (2 * d₁) (piece₁ a)) he' (chart_mem_atlas _ _) hwt
          (mem_chart_source _ _)
      rw [hpb, cinfSmulFun_inChart_of_mem _ _ _ _ (c₁.map_source (mem_chart_source _ _)),
        c₁.left_inv (mem_chart_source _ _), hp0, Complex.ofReal_zero, zero_smul]
      have h0clm : (0 : (Fin d₁ → ℂ) [⋀^Fin (2 * d₁)]→L[ℝ] ℂ).compContinuousLinearMap
          (fderiv ℝ (c₁ ∘ π₁.toFun ∘ e'.symm) w) = 0 := by ext; rfl
      rw [h0clm, altWedge_zero_left_form]
    · have hp0 : P₂.func b (e'.symm w).2 = 0 := image_eq_zero_of_notMem_tsupport h2
      let c₂ := chartAt (Fin d₂ → ℂ) (e'.symm w).2
      have hpb : (holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)).inChart e' he' w =
          ((piece₂ b).inChart c₂ (chart_mem_atlas _ _) (c₂ (e'.symm w).2)).compContinuousLinearMap
            (fderiv ℝ (c₂ ∘ π₂.toFun ∘ e'.symm) w) := by
        change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₂) (2 * d₂)
          (cinfFormEquivReal d₂ M₂ (2 * d₂) (piece₂ b))).inChart e' he' w = _
        exact realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap π₂)
          (cinfFormEquivReal d₂ M₂ (2 * d₂) (piece₂ b)) he' (chart_mem_atlas _ _) hwt
          (mem_chart_source _ _)
      rw [hpb, cinfSmulFun_inChart_of_mem _ _ _ _ (c₂.map_source (mem_chart_source _ _)),
        c₂.left_inv (mem_chart_source _ _), hp0, Complex.ofReal_zero, zero_smul]
      have h0clm : (0 : (Fin d₂ → ℂ) [⋀^Fin (2 * d₂)]→L[ℝ] ℂ).compContinuousLinearMap
          (fderiv ℝ (c₂ ∘ π₂.toFun ∘ e'.symm) w) = 0 := by ext; rfl
      rw [h0clm, altWedge_zero_right_form]
  rw [manifoldIntegral_eq_chartIntegral_of_support_subset heP _ K hK_comp hK_sub hsupp]
  -- Evaluate the chart integral on `eP.target` via `altWedge_prod_stdRealBasis` + Fubini!
  dsimp only [chartIntegral]
  have hpt : ∀ w ∈ eP.target,
      (cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
          (holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a))
          (holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)))).inChart eP heP w
            (stdRealBasis (d₁ + d₂)) =
      (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE d₁ d₂).symm w).1 (stdRealBasis d₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b)
          ((finAppendCLE d₁ d₂).symm w).2 (stdRealBasis d₂) := by
    intro w hw
    have hw' := hw
    rw [prodComplexChart_target] at hw'
    have hw₁ : ((finAppendCLE d₁ d₂).symm w).1 ∈ e₁.target := hw'.1
    have hw₂ : ((finAppendCLE d₁ d₂).symm w).2 ∈ e₂.target := hw'.2
    have hpb₁ : (holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a)).inChart eP heP w =
        ((piece₁ a).inChart e₁ (P₁.chart_mem a)
          ((finAppendCLE d₁ d₂).symm w).1).compContinuousLinearMap (finSplitProj₁ d₁ d₂) := by
      have hmem₁ : (holomorphic_toRealSmoothMap π₁).toFun (eP.symm w) ∈ e₁.source := by
        change e₁.symm ((finAppendCLE d₁ d₂).symm w).1 ∈ e₁.source
        exact e₁.map_target hw₁
      have h := realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap π₁)
        (cinfFormEquivReal d₁ M₁ (2 * d₁) (piece₁ a)) heP (P₁.chart_mem a) hw hmem₁
      have hev : (e₁ ∘ (holomorphic_toRealSmoothMap π₁).toFun ∘ eP.symm) =ᶠ[𝓝 w]
          (finSplitProj₁ d₁ d₂) := by
        filter_upwards [eP.open_target.mem_nhds hw] with t ht
        rw [prodComplexChart_target] at ht
        change e₁ (e₁.symm ((finAppendCLE d₁ d₂).symm t).1) = ((finAppendCLE d₁ d₂).symm t).1
        exact e₁.right_inv ht.1
      have hfd : fderiv ℝ (e₁ ∘ (holomorphic_toRealSmoothMap π₁).toFun ∘ eP.symm) w =
          finSplitProj₁ d₁ d₂ := by
        rw [hev.fderiv_eq]; exact (finSplitProj₁ d₁ d₂).fderiv
      change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₁) (2 * d₁)
        (cinfFormEquivReal d₁ M₁ (2 * d₁) (piece₁ a))).inChart eP heP w = _
      rw [h, hfd]
      have he1_eq : e₁ ((holomorphic_toRealSmoothMap π₁).toFun (eP.symm w)) =
          ((finAppendCLE d₁ d₂).symm w).1 :=
        e₁.right_inv hw₁
      rw [he1_eq]; rfl
    have hpb₂ : (holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)).inChart eP heP w =
        ((piece₂ b).inChart e₂ (P₂.chart_mem b)
          ((finAppendCLE d₁ d₂).symm w).2).compContinuousLinearMap (finSplitProj₂ d₁ d₂) := by
      have hmem₂ : (holomorphic_toRealSmoothMap π₂).toFun (eP.symm w) ∈ e₂.source := by
        change e₂.symm ((finAppendCLE d₁ d₂).symm w).2 ∈ e₂.source
        exact e₂.map_target hw₂
      have h := realCInfPullbackForm_inChart_of_mem (holomorphic_toRealSmoothMap π₂)
        (cinfFormEquivReal d₂ M₂ (2 * d₂) (piece₂ b)) heP (P₂.chart_mem b) hw hmem₂
      have hev : (e₂ ∘ (holomorphic_toRealSmoothMap π₂).toFun ∘ eP.symm) =ᶠ[𝓝 w]
          (finSplitProj₂ d₁ d₂) := by
        filter_upwards [eP.open_target.mem_nhds hw] with t ht
        rw [prodComplexChart_target] at ht
        change e₂ (e₂.symm ((finAppendCLE d₁ d₂).symm t).2) = ((finAppendCLE d₁ d₂).symm t).2
        exact e₂.right_inv ht.2
      have hfd : fderiv ℝ (e₂ ∘ (holomorphic_toRealSmoothMap π₂).toFun ∘ eP.symm) w =
          finSplitProj₂ d₁ d₂ := by
        rw [hev.fderiv_eq]; exact (finSplitProj₂ d₁ d₂).fderiv
      change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₂) (2 * d₂)
        (cinfFormEquivReal d₂ M₂ (2 * d₂) (piece₂ b))).inChart eP heP w = _
      rw [h, hfd]
      have he2_eq : e₂ ((holomorphic_toRealSmoothMap π₂).toFun (eP.symm w)) =
          ((finAppendCLE d₁ d₂).symm w).2 :=
        e₂.right_inv hw₂
      rw [he2_eq]; rfl
    have hcast_ev : ∀ {m : ℕ} (hm : 2 * d₁ + 2 * d₂ = m)
        (η : CInfDifferentialForm (d₁ + d₂) (M₁ × M₂) (2 * d₁ + 2 * d₂))
        (u : Fin m → Fin (d₁ + d₂) → ℂ),
        (cinfFormCastDeg hm η).inChart eP heP w u =
          η.inChart eP heP w (u ∘ finCongr hm) := by
      rintro _ rfl η u; rfl
    rw [hcast_ev]
    change altWedge ((holomorphic_cinfPullbackForm π₁ (2 * d₁) (piece₁ a)).inChart eP heP w)
      ((holomorphic_cinfPullbackForm π₂ (2 * d₂) (piece₂ b)).inChart eP heP w)
      (stdRealBasis (d₁ + d₂) ∘ finCongr (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))) = _
    rw [hpb₁, hpb₂]
    exact altWedge_prod_stdRealBasis _ _
  rw [MeasureTheory.setIntegral_congr_fun eP.open_target.measurableSet hpt]
  have htgt : eP.target = (finAppendCLE d₁ d₂).symm ⁻¹' (e₁.target ×ˢ e₂.target) :=
    prodComplexChart_target e₁ e₂
  rw [htgt]
  have heq_img :
      (∫ w in (finAppendCLE d₁ d₂).symm ⁻¹' (e₁.target ×ˢ e₂.target),
        (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE d₁ d₂).symm w).1 (stdRealBasis d₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) ((finAppendCLE d₁ d₂).symm w).2 (stdRealBasis d₂)) =
      ∫ p in e₁.target ×ˢ e₂.target,
        (piece₁ a).inChart e₁ (P₁.chart_mem a) p.1 (stdRealBasis d₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) p.2 (stdRealBasis d₂) ∂(volume.prod volume) := by
    have hcomp := (measurePreserving_finAppendCLE d₁ d₂).setIntegral_preimage_emb
      (finAppendCLE d₁ d₂).toHomeomorph.measurableEmbedding
      (fun w ↦
        (piece₁ a).inChart e₁ (P₁.chart_mem a) ((finAppendCLE d₁ d₂).symm w).1 (stdRealBasis d₁) *
        (piece₂ b).inChart e₂ (P₂.chart_mem b) ((finAppendCLE d₁ d₂).symm w).2 (stdRealBasis d₂))
      ((finAppendCLE d₁ d₂).symm ⁻¹' (e₁.target ×ˢ e₂.target))
    have hpre_eq : finAppendCLE d₁ d₂ ⁻¹' ((finAppendCLE d₁ d₂).symm ⁻¹' (e₁.target ×ˢ e₂.target)) =
        e₁.target ×ˢ e₂.target := by
      ext p; simp
    rw [hpre_eq] at hcomp
    simpa using hcomp.symm
  rw [heq_img]
  exact MeasureTheory.setIntegral_prod_mul
    (fun x ↦ (piece₁ a).inChart e₁ (P₁.chart_mem a) x (stdRealBasis d₁))
    (fun y ↦ (piece₂ b).inChart e₂ (P₂.chart_mem b) y (stdRealBasis d₂))
    e₁.target e₂.target

end ProductManifoldFubini

-- === SECTION 3: Universal Product Fubini Trace and Projection Gysin Pushforward ===

section UniversalProductFubiniTrace

/-- **HELPER — Pullback compatibility of `smoothProjective_deRhamIso`**:
for any `Spec ℂ`-morphism `f : X ⟶ Y` between smooth projective varieties and any closed `C^∞`
form `ω` on `Y(ℂ)`, `f^*` on complexified singular cohomology matches `holomorphic_cinfPullbackForm`
under `smoothProjective_deRhamIso`! -/
theorem smoothProjective_deRhamIso_pullback {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (f : X ⟶ Y) (hf : f ≫ toSpecY = toSpecX) :
    letI := smoothProjectiveChartedSpace d₁ toSpecX
    letI := smoothProjectiveIsManifold d₁ toSpecX
    letI := smoothProjectiveChartedSpace d₂ toSpecY
    letI := smoothProjectiveIsManifold d₂ toSpecY
    ∀ (γ : CInfDifferentialForm d₂ (ComplexPoints toSpecY) k)
      (hγ : cinfExtDeriv d₂ (ComplexPoints toSpecY) k γ = 0),
      let fHol := complexPoints_holomorphicMap_of_hom (d₁ := d₁) (d₂ := d₂) f hf
      let hpb_cl : cinfExtDeriv d₁ (ComplexPoints toSpecX) k
          (holomorphic_cinfPullbackForm fHol k γ) = 0 := by
        rw [holomorphic_cinfPullbackForm_extDeriv, hγ, map_zero]
      LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k)
          (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k (cinfDeRhamClass γ hγ)) =
        smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) k
          (cinfDeRhamClass (holomorphic_cinfPullbackForm fHol k γ) hpb_cl) := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  intro γ hγ fHol hpb_cl
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let fReal := holomorphic_toRealSmoothMap fHol
  apply (smoothProjective_singularToSmoothSingular_bijective (d := d₁) (toSpecC := toSpecX) k).1
  have hiso : ∀ {Z : Scheme.{u}} {d : ℕ} {toSpecZ : Z ⟶ SpecComplex.{u}}
      [SmoothOfRelativeDimension d toSpecZ] [IsProjectiveOverSpecC toSpecZ]
      (u : letI := smoothProjectiveChartedSpace d toSpecZ
           letI := smoothProjectiveIsManifold d toSpecZ
           CInfDeRhamCohomology d (ComplexPoints toSpecZ) k),
      letI := smoothProjectiveChartedSpace d toSpecZ
      letI := smoothProjectiveIsManifold d toSpecZ
      singularToSmoothSingular d (ComplexPoints toSpecZ) k
          (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecZ) k u) =
        cinfDeRhamToSmoothSingular d (ComplexPoints toSpecZ) k u := by
    intro Z d toSpecZ _ _ u
    let _ := smoothProjectiveChartedSpace d toSpecZ
    let _ := smoothProjectiveIsManifold d toSpecZ
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover, LinearEquiv.trans_apply]
    let hgood :=
      (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecZ)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d (ComplexPoints toSpecZ) k)
      (singularToSmoothSingular_bijective_of_goodCover k hgood)).apply_symm_apply _
  have hpull_eq :
      singularToSmoothSingular d₁ (ComplexPoints toSpecX) k
          (LinearMap.baseChange ℂ (smoothProjective_pullback (d₁ := d₁) (d₂ := d₂) f hf k)
            (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k (cinfDeRhamClass γ hγ))) =
        realSmoothSingularCohomologyPullback fReal k
          (singularToSmoothSingular d₂ (ComplexPoints toSpecY) k
            (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k
              (cinfDeRhamClass γ hγ))) :=
    realSingularToSmoothSingular_pullback (M₁ := M₁) (M₂ := M₂) fReal
      (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) k (cinfDeRhamClass γ hγ))
  rw [hpull_eq, hiso, hiso]
  exact (realCInfDeRhamToSmoothSingular_pullback fReal
    (cinfDeRhamEquivReal d₂ M₂ k (cinfDeRhamClass γ hγ))).symm

/-- **UNIVERSAL PRODUCT FUBINI ORIENTATION TRACE (`smoothProjective_traceTop_prod_cup`)**:
For **EVERY** pair of smooth complex projective varieties `X^{d₁}, Y^{d₂}` over `Spec ℂ`, and
**EVERY** top rational cohomology classes `α ∈ H^{2 d₁}(X(ℂ), ℚ)`, `β ∈ H^{2 d₂}(Y(ℂ), ℚ)`:
$$\mathrm{Tr}_{X \times Y}(\pi_1^* \alpha \smile \pi_2^* \beta)
  = \mathrm{Tr}_X(\alpha) \cdot \mathrm{Tr}_Y(\beta) \in \mathbb{Q}!!$$ -/
theorem smoothProjective_traceTop_prod_cup {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁))
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂)) :
    smoothProjective_canonicalTraceTop (d := d₁ + d₂)
        (toSpecC := fiberProdToSpecC toSpecX toSpecY)
        (cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (rationalSingularCupProduct
            (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₁) (2 * d₂)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) β))) =
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) α *
        smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) β := by
  let _ := smoothProjectiveChartedSpace d₁ toSpecX
  let _ := smoothProjectiveIsManifold d₁ toSpecX
  let _ := smoothProjectiveChartedSpace d₂ toSpecY
  let _ := smoothProjectiveIsManifold d₂ toSpecY
  let _ := smoothProjectiveChartedSpace (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := smoothProjectiveIsManifold (d₁ + d₂) (fiberProdToSpecC toSpecX toSpecY)
  let _ := prodComplexChartedSpace d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := prodComplexIsManifold d₁ d₂ (ComplexPoints toSpecX) (ComplexPoints toSpecY)
  let _ := isManifold_real_infty d₁ (ComplexPoints toSpecX)
  let _ := isManifold_real_infty d₂ (ComplexPoints toSpecY)
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))
  let _ := isManifold_real_infty (d₁ + d₂) (ComplexPoints toSpecX × ComplexPoints toSpecY)
  let M₁ := ComplexPoints toSpecX
  let M₂ := ComplexPoints toSpecY
  let MZ := ComplexPoints (fiberProdToSpecC toSpecX toSpecY)
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_mul, smoothProjective_canonicalTraceTop_cast,
    smoothProjective_canonicalTraceTop_cast, smoothProjective_canonicalTraceTop_cast]
  -- Pick closed `C^∞` representatives `ω₁` of `1 ⊗ α` and `ω₂` of `1 ⊗ β`:
  obtain ⟨⟨ω₁, hω₁⟩, hω₁_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁)).symm
      (complexificationMap _ α))
  obtain ⟨⟨ω₂, hω₂⟩, hω₂_eq⟩ := Submodule.Quotient.mk_surjective _
    ((smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂)).symm
      (complexificationMap _ β))
  have hω₁' : cinfExtDeriv d₁ M₁ (2 * d₁) ω₁ = 0 := hω₁
  have hω₂' : cinfExtDeriv d₂ M₂ (2 * d₂) ω₂ = 0 := hω₂
  have hα_iso : complexificationMap _ α =
      smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁)
        (cinfDeRhamClass ω₁ hω₁') := by
    have h1 := congrArg (smoothProjective_deRhamIso (d := d₁) (toSpecC := toSpecX) (2 * d₁)) hω₁_eq
    simpa [cinfDeRhamClass] using h1.symm
  have hβ_iso : complexificationMap _ β =
      smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂)
        (cinfDeRhamClass ω₂ hω₂') := by
    have h2 := congrArg (smoothProjective_deRhamIso (d := d₂) (toSpecC := toSpecY) (2 * d₂)) hω₂_eq
    simpa [cinfDeRhamClass] using h2.symm
  have htr₁ : smoothProjective_canonicalTraceTopC (d := d₁) (toSpecC := toSpecX)
      (complexificationMap _ α) = manifoldIntegral d₁ M₁ ω₁ := by
    rw [hα_iso]
    dsimp only [smoothProjective_canonicalTraceTopC]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact cinfDeRhamTraceTop_cinfDeRhamClass ω₁ hω₁'
  have htr₂ : smoothProjective_canonicalTraceTopC (d := d₂) (toSpecC := toSpecY)
      (complexificationMap _ β) = manifoldIntegral d₂ M₂ ω₂ := by
    rw [hβ_iso]
    dsimp only [smoothProjective_canonicalTraceTopC]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact cinfDeRhamTraceTop_cinfDeRhamClass ω₂ hω₂'
  rw [htr₁, htr₂]
  -- Pull back `ω₁, ω₂` to `MZ` and compute `smoothProjective_canonicalTraceTopC` of their wedge!
  let π₁Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₁)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
  let π₂Hol := complexPoints_holomorphicMap_of_hom (d₁ := d₁ + d₂) (d₂ := d₂)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
  let η₁ := holomorphic_cinfPullbackForm π₁Hol (2 * d₁) ω₁
  let η₂ := holomorphic_cinfPullbackForm π₂Hol (2 * d₂) ω₂
  have hη₁ : cinfExtDeriv (d₁ + d₂) MZ (2 * d₁) η₁ = 0 := by
    dsimp only [η₁]; rw [holomorphic_cinfPullbackForm_extDeriv, hω₁', map_zero]
  have hη₂ : cinfExtDeriv (d₁ + d₂) MZ (2 * d₂) η₂ = 0 := by
    dsimp only [η₂]; rw [holomorphic_cinfPullbackForm_extDeriv, hω₂', map_zero]
  have hηW_cl : cinfExtDeriv (d₁ + d₂) MZ (2 * d₁ + 2 * d₂)
      (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂) η₁ η₂) = 0 := by
    rw [cinfExtDeriv_wedge, hη₁, hη₂, cinfWedge_zero_left, cinfWedge_zero_right, map_zero,
      smul_zero, add_zero]
  have hη_cast_cl : cinfExtDeriv (d₁ + d₂) MZ (2 * (d₁ + d₂))
      (cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂) η₁ η₂)) = 0 := by
    have haux : ∀ {m : ℕ} (hm : 2 * d₁ + 2 * d₂ = m)
        (γ : CInfDifferentialForm (d₁ + d₂) MZ (2 * d₁ + 2 * d₂)),
        cinfExtDeriv (d₁ + d₂) MZ (2 * d₁ + 2 * d₂) γ = 0 →
        cinfExtDeriv (d₁ + d₂) MZ m (cinfFormCastDeg hm γ) = 0 := by
      rintro _ rfl γ h0; exact h0
    exact haux (by omega) _ hηW_cl
  have hcup_iso :
      complexificationMap _ (cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (rationalSingularCupProduct (TopCat.of MZ) (2 * d₁) (2 * d₂)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) β))) =
      smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
        (2 * (d₁ + d₂))
        (cinfDeRhamClass (cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂) η₁ η₂)) hη_cast_cl) := by
    have hpb₁ := smoothProjective_deRhamIso_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) ω₁ hω₁'
    have hpb₂ := smoothProjective_deRhamIso_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) ω₂ hω₂'
    dsimp only at hpb₁ hpb₂
    rw [← hα_iso] at hpb₁
    rw [← hβ_iso] at hpb₂
    change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] α) = _ at hpb₁
    change LinearMap.baseChange ℂ _ ((1 : ℂ) ⊗ₜ[ℚ] β) = _ at hpb₂
    rw [LinearMap.baseChange_tmul] at hpb₁ hpb₂
    change complexificationMap _ _ = _ at hpb₁ hpb₂
    have hwedge := smoothProjective_deRhamIso_wedge_eq_cup (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY)
      (cinfDeRhamClass η₁ hη₁) (cinfDeRhamClass η₂ hη₂)
    rw [← hpb₁, ← hpb₂, complexSingularCupProduct_complexificationMap,
      cinfDeRhamWedge_cinfDeRhamClass] at hwedge
    have hcast_iso : ∀ {m : ℕ} (hm : 2 * d₁ + 2 * d₂ = m)
        (u : RationalSingularCohomology (TopCat.of MZ) (2 * d₁ + 2 * d₂))
        (γ : CInfDifferentialForm (d₁ + d₂) MZ (2 * d₁ + 2 * d₂))
        (hγ : cinfExtDeriv (d₁ + d₂) MZ (2 * d₁ + 2 * d₂) γ = 0)
        (hγ' : cinfExtDeriv (d₁ + d₂) MZ m (cinfFormCastDeg hm γ) = 0),
        smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
            (2 * d₁ + 2 * d₂) (cinfDeRhamClass γ hγ) = complexificationMap _ u →
        complexificationMap _ (cohomCast hm u) =
          smoothProjective_deRhamIso (d := d₁ + d₂) (toSpecC := fiberProdToSpecC toSpecX toSpecY)
            m (cinfDeRhamClass (cinfFormCastDeg hm γ) hγ') := by
      rintro _ rfl u γ hγ hγ' hEq; exact hEq.symm
    exact hcast_iso (by omega) _ _ hηW_cl hη_cast_cl hwedge
  rw [hcup_iso]
  dsimp only [smoothProjective_canonicalTraceTopC]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    cinfDeRhamTraceTop_cinfDeRhamClass]
  -- Now transport `manifoldIntegral (d₁ + d₂) MZ` to `manifoldIntegral (d₁ + d₂) (M₁ × M₂)` via
  -- `compactManifoldIntegral_pullback_eq_of_biholomorphism` and finish with
  -- `manifoldIntegral_prod_wedge`!
  let Φ := complexPointsFiberProdHomeo (d₁ := d₁) (d₂ := d₂)
    (toSpecX := toSpecX) (toSpecY := toSpecY)
  let fMap : RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin (d₁ + d₂) → ℂ) MZ (M₁ × M₂) :=
    { toFun := Φ
      continuous := Φ.continuous
      contDiffOn_inCharts := fun {eZ} heZ {eP} heP ↦
        ((complexPointsFiberProdHomeo_contDiffOn (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY)
          eZ heZ eP heP).of_le le_top).restrict_scalars ℝ }
  let fInv : RealSmoothMap (Fin (d₁ + d₂) → ℂ) (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) MZ :=
    { toFun := Φ.symm
      continuous := Φ.symm.continuous
      contDiffOn_inCharts := fun {eP} heP {eZ} heZ ↦
        ((complexPointsFiberProdHomeo_symm_contDiffOn (d₁ := d₁) (d₂ := d₂)
          (toSpecX := toSpecX) (toSpecY := toSpecY)
          eP heP eZ heZ).of_le le_top).restrict_scalars ℝ }
  let ωP : CInfDifferentialForm (d₁ + d₂) (M₁ × M₂) (2 * (d₁ + d₂)) :=
    cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
      (cinfWedge (d₁ + d₂) (M₁ × M₂) (2 * d₁) (2 * d₂)
        (holomorphic_cinfPullbackForm (prodManifoldFstHolo d₁ d₂ M₁ M₂) (2 * d₁) ω₁)
        (holomorphic_cinfPullbackForm (prodManifoldSndHolo d₁ d₂ M₁ M₂) (2 * d₂) ω₂))
  let αP : CompactCInfForm (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) (2 * (d₁ + d₂)) :=
    ⟨cinfFormEquivReal (d₁ + d₂) (M₁ × M₂) (2 * (d₁ + d₂)) ωP,
      ⟨Set.univ, isCompact_univ, fun _ hx _ _ _ ↦ (hx trivial).elim⟩⟩
  have hbiholo := compactManifoldIntegral_pullback_eq_of_biholomorphism fMap fInv
    (fun z ↦ Φ.symm_apply_apply z) (fun p ↦ Φ.apply_symm_apply p)
    (fun eZ heZ eP heP w hw hfw ↦ by
      have hopen := eZ.isOpen_inter_preimage_symm (eP.open_source.preimage Φ.continuous)
      exact ((complexPointsFiberProdHomeo_contDiffOn (d₁ := d₁) (d₂ := d₂)
        (toSpecX := toSpecX) (toSpecY := toSpecY) eZ heZ eP heP).contDiffAt
          (hopen.mem_nhds ⟨hw, hfw⟩)).differentiableAt (by simp))
    αP
  dsimp only at hbiholo
  rw [compactManifoldIntegral_eq_manifoldIntegral_of_compact,
    compactManifoldIntegral_eq_manifoldIntegral_of_compact] at hbiholo
  have hsymm_eq : (cinfFormEquivReal (d₁ + d₂) (M₁ × M₂) (2 * (d₁ + d₂))).symm αP.val = ωP :=
    (cinfFormEquivReal (d₁ + d₂) (M₁ × M₂) (2 * (d₁ + d₂))).symm_apply_apply ωP
  rw [hsymm_eq] at hbiholo
  have hform_eq :
      cinfFormCastDeg (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (cinfWedge (d₁ + d₂) MZ (2 * d₁) (2 * d₂) η₁ η₂) =
      (cinfFormEquivReal (d₁ + d₂) MZ (2 * (d₁ + d₂))).symm
        (realCInfPullbackForm fMap (2 * (d₁ + d₂)) αP.val) := by
    have haux : ∀ {m : ℕ} (hm : 2 * d₁ + 2 * d₂ = m)
        (ζ₁ : CInfDifferentialForm (d₁ + d₂) MZ (2 * d₁ + 2 * d₂))
        (ζ₂ : CInfDifferentialForm (d₁ + d₂) (M₁ × M₂) (2 * d₁ + 2 * d₂)),
        cinfFormEquivReal (d₁ + d₂) MZ (2 * d₁ + 2 * d₂) ζ₁ =
          realCInfPullbackForm fMap (2 * d₁ + 2 * d₂)
            (cinfFormEquivReal (d₁ + d₂) (M₁ × M₂) (2 * d₁ + 2 * d₂) ζ₂) →
        cinfFormCastDeg hm ζ₁ =
          (cinfFormEquivReal (d₁ + d₂) MZ m).symm
            (realCInfPullbackForm fMap m
              (cinfFormEquivReal (d₁ + d₂) (M₁ × M₂) m (cinfFormCastDeg hm ζ₂))) := by
      rintro _ rfl ζ₁ ζ₂ hEq
      exact ((cinfFormEquivReal (d₁ + d₂) MZ _).symm_apply_eq.mpr hEq.symm).symm
    refine haux (by omega) _ _ ?_
    apply RealCInfForm.ext; intro eZ heZ w
    by_cases hw : w ∈ eZ.target
    · let p := Φ (eZ.symm w)
      let eP := chartAt (Fin (d₁ + d₂) → ℂ) p
      have heP : eP ∈ atlas (Fin (d₁ + d₂) → ℂ) (M₁ × M₂) := chart_mem_atlas _ _
      rw [realCInfPullbackForm_inChart_of_mem fMap _ heZ heP hw (mem_chart_source _ _)]
      change altWedge (η₁.inChart eZ heZ w) (η₂.inChart eZ heZ w) =
        (altWedge
          ((holomorphic_cinfPullbackForm (prodManifoldFstHolo d₁ d₂ M₁ M₂) (2 * d₁) ω₁).inChart
            eP heP (eP p))
          ((holomorphic_cinfPullbackForm (prodManifoldSndHolo d₁ d₂ M₁ M₂) (2 * d₂) ω₂).inChart
            eP heP (eP p))).compContinuousLinearMap (fderiv ℝ (eP ∘ Φ ∘ eZ.symm) w)
      rw [altWedge_compContinuousLinearMap]
      have h1 : η₁.inChart eZ heZ w =
          ((holomorphic_cinfPullbackForm (prodManifoldFstHolo d₁ d₂ M₁ M₂) (2 * d₁) ω₁).inChart
            eP heP (eP p)).compContinuousLinearMap (fderiv ℝ (eP ∘ Φ ∘ eZ.symm) w) := by
        have hcomp : holomorphic_toRealSmoothMap π₁Hol =
            (holomorphic_toRealSmoothMap (prodManifoldFstHolo d₁ d₂ M₁ M₂)).comp fMap := by
          cases hA : holomorphic_toRealSmoothMap π₁Hol
          cases hB : (holomorphic_toRealSmoothMap (prodManifoldFstHolo d₁ d₂ M₁ M₂)).comp fMap
          have hfun : (holomorphic_toRealSmoothMap π₁Hol).toFun =
              ((holomorphic_toRealSmoothMap (prodManifoldFstHolo d₁ d₂ M₁ M₂)).comp fMap).toFun :=
            rfl
          rw [hA, hB] at hfun; dsimp at hfun; subst hfun; rfl
        have hpb := realCInfPullbackForm_comp
          (holomorphic_toRealSmoothMap (prodManifoldFstHolo d₁ d₂ M₁ M₂)) fMap (2 * d₁)
          (cinfFormEquivReal d₁ M₁ (2 * d₁) ω₁)
        change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₁Hol) (2 * d₁)
          (cinfFormEquivReal d₁ M₁ (2 * d₁) ω₁)).inChart eZ heZ w = _
        rw [hcomp, hpb]
        exact realCInfPullbackForm_inChart_of_mem fMap _ heZ heP hw (mem_chart_source _ _)
      have h2 : η₂.inChart eZ heZ w =
          ((holomorphic_cinfPullbackForm (prodManifoldSndHolo d₁ d₂ M₁ M₂) (2 * d₂) ω₂).inChart
            eP heP (eP p)).compContinuousLinearMap (fderiv ℝ (eP ∘ Φ ∘ eZ.symm) w) := by
        have hcomp : holomorphic_toRealSmoothMap π₂Hol =
            (holomorphic_toRealSmoothMap (prodManifoldSndHolo d₁ d₂ M₁ M₂)).comp fMap := by
          cases hA : holomorphic_toRealSmoothMap π₂Hol
          cases hB : (holomorphic_toRealSmoothMap (prodManifoldSndHolo d₁ d₂ M₁ M₂)).comp fMap
          have hfun : (holomorphic_toRealSmoothMap π₂Hol).toFun =
              ((holomorphic_toRealSmoothMap (prodManifoldSndHolo d₁ d₂ M₁ M₂)).comp fMap).toFun :=
            rfl
          rw [hA, hB] at hfun; dsimp at hfun; subst hfun; rfl
        have hpb := realCInfPullbackForm_comp
          (holomorphic_toRealSmoothMap (prodManifoldSndHolo d₁ d₂ M₁ M₂)) fMap (2 * d₂)
          (cinfFormEquivReal d₂ M₂ (2 * d₂) ω₂)
        change (realCInfPullbackForm (holomorphic_toRealSmoothMap π₂Hol) (2 * d₂)
          (cinfFormEquivReal d₂ M₂ (2 * d₂) ω₂)).inChart eZ heZ w = _
        rw [hcomp, hpb]
        exact realCInfPullbackForm_inChart_of_mem fMap _ heZ heP hw (mem_chart_source _ _)
      rw [h1, h2]
    · rw [(cinfFormEquivReal _ _ _ _).zero_outside eZ heZ w hw,
        (realCInfPullbackForm _ _ _).zero_outside eZ heZ w hw]
  rw [hform_eq]
  change manifoldIntegral (d₁ + d₂) MZ
      ((cinfFormEquivReal (d₁ + d₂) MZ (2 * (d₁ + d₂))).symm
        (realCInfPullbackForm fMap (2 * (d₁ + d₂)) αP.val)) = _
  rw [hbiholo]
  exact manifoldIntegral_prod_wedge ω₁ ω₂

/-- **PROJECTION GYSIN PUSHFORWARD OF A TOP CLASS ON THE SECOND FACTOR
(`smoothProjective_prodFst_gysinPushforward_snd`)**:
For ANY smooth projective `X^{d₁}, Y^{d₂}` over `Spec ℂ` and ANY `τ ∈ H^{2 d₂}(Y(ℂ), ℚ)`,
$$(\pi_1)_*(\pi_2^* \tau) = \mathrm{Tr}_Y(\tau) \cdot 1_X \in H^0(X(\mathbb{C}), \mathbb{Q})!!$$ -/
theorem smoothProjective_prodFst_gysinPushforward_snd {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂)) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
        (by omega : 2 * d₂ ≤ 2 * (d₁ + d₂)) (Nat.zero_le (2 * d₁)) (by omega)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ) =
      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ •
        rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX)) := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₁) (toSpecC := toSpecX)
    (Nat.zero_le (2 * d₁))
  apply LinearMap.ext; intro α
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
      (by omega : 2 * d₂ ≤ 2 * (d₁ + d₂)) (Nat.zero_le (2 * d₁)) (by omega)]
  rw [map_smul, LinearMap.smul_apply]
  have hRHS : smoothProjective_rationalPoincarePairing (d := d₁) (toSpecC := toSpecX)
      (Nat.zero_le (2 * d₁)) (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) α =
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
        (cohomCast (by omega : 2 * d₁ - 0 = 2 * d₁) α) := by
    change smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)
      (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * d₁)))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecX)) 0 (2 * d₁ - 0)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecX))) α)) = _
    have hone := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecX))
      (2 * d₁ - 0) α
    have h1 := congrArg (cohomCast (by omega : 2 * d₁ - 0 = 2 * d₁)) hone
    rw [cohomCast_comp] at h1
    exact congrArg (smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX)) h1
  rw [hRHS]
  -- Now compare LHS with `Tr_Y(τ) * Tr_X(α)` via even-degree cup commutativity + Fubini!
  let α' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁) :=
    cohomCast (by omega : 2 * d₁ - 0 = 2 * d₁) α
  have hpb_eq : cohomCast (by omega : 2 * d₁ - 0 = 2 * (d₁ + d₂) - 2 * d₂)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁ - 0) α) =
      cohomCast (by omega : 2 * d₁ = 2 * (d₁ + d₂) - 2 * d₂)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α') := by
    have haux : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * (d₁ + d₂) - 2 * d₂)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) a),
        cohomCast (hab.trans hb)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) a u) =
          cohomCast hb
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) b
              (cohomCast hab u)) := by
      rintro a _ rfl hb u; rfl
    exact haux (by omega : 2 * d₁ - 0 = 2 * d₁) (by omega) α
  rw [hpb_eq]
  change smoothProjective_canonicalTraceTop (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY)
      (cohomCast (Nat.add_sub_of_le (by omega : 2 * d₂ ≤ 2 * (d₁ + d₂)))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
          (2 * d₂) (2 * (d₁ + d₂) - 2 * d₂)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)
          (cohomCast (by omega : 2 * d₁ = 2 * (d₁ + d₂) - 2 * d₂)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α')))) =
    smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ *
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) α'
  have hcomm := smoothProjective_cup_comm (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α')
  have heven : (-1 : ℚ) ^ (2 * d₂ * (2 * d₁)) = 1 := by
    have h2 : 2 * d₂ * (2 * d₁) = 2 * (d₂ * (2 * d₁)) := by ring
    rw [h2, pow_mul]; norm_num
  rw [heven, one_smul] at hcomm
  have hcup_eq :
      cohomCast (Nat.add_sub_of_le (by omega : 2 * d₂ ≤ 2 * (d₁ + d₂)))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
          (2 * d₂) (2 * (d₁ + d₂) - 2 * d₂)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)
          (cohomCast (by omega : 2 * d₁ = 2 * (d₁ + d₂) - 2 * d₂)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
              (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α'))) =
      cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
          (2 * d₁) (2 * d₂)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) α')
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)) := by
    have haux : ∀ {b : ℕ} (hb : 2 * d₁ = b) (hsum : 2 * d₂ + b = 2 * (d₁ + d₂))
        (u : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₂))
        (v : RationalSingularCohomology
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₁)),
        cohomCast hsum (rationalSingularCupProduct _ (2 * d₂) b u (cohomCast hb v)) =
          cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂))
            (rationalSingularCupProduct _ (2 * d₂) (2 * d₁) u v) := by
      rintro _ rfl hsum u v; rfl
    rw [haux (by omega : 2 * d₁ = 2 * (d₁ + d₂) - 2 * d₂)]
    have h1 := congrArg (cohomCast (by omega : 2 * d₂ + 2 * d₁ = 2 * (d₁ + d₂))) hcomm
    rw [cohomCast_comp] at h1
    exact h1.symm
  rw [hcup_eq, smoothProjective_traceTop_prod_cup, mul_comm]

/-- **MASTER PROJECTION SPLITTING IDENTITY (`smoothProjective_prodFst_gysinPushforward_cup_snd`)**:
For ANY smooth projective `X^{d₁}, Y^{d₂}`, ANY `k ≤ 2 * d₁`, ANY `α ∈ H^k(X(ℂ), ℚ)`, and ANY
`τ ∈ H^{2 d₂}(Y(ℂ), ℚ)`:
$$(\pi_1)_*(\pi_1^* \alpha \smile \pi_2^* \tau) = \mathrm{Tr}_Y(\tau) \cdot \alpha!!$$ -/
theorem smoothProjective_prodFst_gysinPushforward_cup_snd {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hk : k ≤ 2 * d₁)
    (α : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) k)
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂)) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
        (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
        (by omega : k + 2 * d₂ ≤ 2 * (d₁ + d₂)) hk (by omega)
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) k (2 * d₂)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) k α)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)) =
      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) τ • α := by
  -- Swap `π₁^* α ⌣ π₂^* τ = π₂^* τ ⌣ π₁^* α` (since `2 * d₂` is even!), then apply projection!
  have hcomm := smoothProjective_cup_comm (d := d₁ + d₂)
    (toSpecC := fiberProdToSpecC toSpecX toSpecY)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) k α)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ)
  have heven : (-1 : ℚ) ^ (k * (2 * d₂)) = 1 := by
    have h2 : k * (2 * d₂) = 2 * (k * d₂) := by ring
    rw [h2, pow_mul]; norm_num
  rw [heven, one_smul] at hcomm
  rw [← hcomm]
  have hcast_push : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ 2 * (d₁ + d₂)) (hb : b ≤ 2 * (d₁ + d₂))
      (hda : 2 * (d₁ + d₂) - a = 2 * d₁ - k) (hdb : 2 * (d₁ + d₂) - b = 2 * d₁ - k)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) a),
      smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) hb hk hdb
          (cohomCast hab u) =
        smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) ha hk hda u := by
    rintro a _ rfl ha hb hda hdb u; rfl
  rw [hcast_push (by omega : 2 * d₂ + k = k + 2 * d₂) (by omega) (by omega) (by omega) (by omega)]
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d₁ + d₂) (d₂ := d₁)
    (k₁ := 2 * d₂) (k₂ := 0) (m := k)
    (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
    (by omega : 2 * d₂ + k ≤ 2 * (d₁ + d₂)) (by omega : 0 + k ≤ 2 * d₁) (by omega)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) τ) α
  have hcast_out : ∀ {b : ℕ} (hb : 0 + k = b) (h0 : 0 + k ≤ 2 * d₁) (hb_le : b ≤ 2 * d₁)
      (hd0 : 2 * (d₁ + d₂) - (2 * d₂ + k) = 2 * d₁ - (0 + k))
      (hdb : 2 * (d₁ + d₂) - (2 * d₂ + k) = 2 * d₁ - b)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₂ + k)),
      smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
          (by omega) hb_le hdb u =
        cohomCast hb (smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY)
          (by omega) h0 hd0 u) := by
    rintro _ rfl h0 hb_le hd0 hdb u; rfl
  rw [hcast_out (Nat.zero_add k) (by omega) hk (by omega) (by omega), hproj,
    smoothProjective_prodFst_gysinPushforward_snd, map_smul, LinearMap.smul_apply, map_smul,
    rationalSingularCupProduct_one_left]

/-- Symmetric second-projection Gysin pushforward of a top class on the first factor:
$$(\pi_2)_*(\pi_1^* \tau) = \mathrm{Tr}_X(\tau) \cdot 1_Y \in H^0(Y(\mathbb{C}), \mathbb{Q}).$$ -/
theorem smoothProjective_prodSnd_gysinPushforward_fst {X Y : Scheme.{u}} {d₁ d₂ : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁)) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
        (by omega : 2 * d₁ ≤ 2 * (d₁ + d₂)) (Nat.zero_le (2 * d₂)) (by omega)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
          (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) τ) =
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) τ •
        rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY)) := by
  apply smoothProjective_rationalPoincarePairing_nondegenerate (d := d₂) (toSpecC := toSpecY)
    (Nat.zero_le (2 * d₂))
  apply LinearMap.ext; intro β
  rw [smoothProjective_gysinPushforward_pairing (d₁ := d₁ + d₂) (d₂ := d₂)
      (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
      (by omega : 2 * d₁ ≤ 2 * (d₁ + d₂)) (Nat.zero_le (2 * d₂)) (by omega)]
  rw [map_smul, LinearMap.smul_apply]
  have hRHS : smoothProjective_rationalPoincarePairing (d := d₂) (toSpecC := toSpecY)
      (Nat.zero_le (2 * d₂)) (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) β =
      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
        (cohomCast (by omega : 2 * d₂ - 0 = 2 * d₂) β) := by
    change smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)
      (cohomCast (Nat.add_sub_of_le (Nat.zero_le (2 * d₂)))
        (rationalSingularCupProduct (TopCat.of (ComplexPoints toSpecY)) 0 (2 * d₂ - 0)
          (rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecY))) β)) = _
    have hone := rationalSingularCupProduct_one_left (TopCat.of (ComplexPoints toSpecY))
      (2 * d₂ - 0) β
    have h1 := congrArg (cohomCast (by omega : 2 * d₂ - 0 = 2 * d₂)) hone
    rw [cohomCast_comp] at h1
    exact congrArg (smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY)) h1
  rw [hRHS]
  let β' : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) (2 * d₂) :=
    cohomCast (by omega : 2 * d₂ - 0 = 2 * d₂) β
  have hpb_eq : cohomCast (by omega : 2 * d₂ - 0 = 2 * (d₁ + d₂) - 2 * d₁)
      (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂ - 0) β) =
      cohomCast (by omega : 2 * d₂ = 2 * (d₁ + d₂) - 2 * d₁)
        (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) β') := by
    have haux : ∀ {a b : ℕ} (hab : a = b) (hb : b = 2 * (d₁ + d₂) - 2 * d₁)
        (u : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) a),
        cohomCast (hab.trans hb)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) a u) =
          cohomCast hb
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) b
              (cohomCast hab u)) := by
      rintro a _ rfl hb u; rfl
    exact haux (by omega : 2 * d₂ - 0 = 2 * d₂) (by omega) β
  rw [hpb_eq]
  change smoothProjective_canonicalTraceTop (d := d₁ + d₂)
      (toSpecC := fiberProdToSpecC toSpecX toSpecY)
      (cohomCast (Nat.add_sub_of_le (by omega : 2 * d₁ ≤ 2 * (d₁ + d₂)))
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY)))
          (2 * d₁) (2 * (d₁ + d₂) - 2 * d₁)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) τ)
          (cohomCast (by omega : 2 * d₂ = 2 * (d₁ + d₂) - 2 * d₁)
            (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
              (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) (2 * d₂) β')))) =
    smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) τ *
      smoothProjective_canonicalTraceTop (d := d₂) (toSpecC := toSpecY) β'
  have haux : ∀ {b : ℕ} (hb : 2 * d₂ = b) (hsum : 2 * d₁ + b = 2 * (d₁ + d₂))
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₁))
      (v : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₂)),
      cohomCast hsum (rationalSingularCupProduct _ (2 * d₁) b u (cohomCast hb v)) =
        cohomCast (by omega : 2 * d₁ + 2 * d₂ = 2 * (d₁ + d₂))
          (rationalSingularCupProduct _ (2 * d₁) (2 * d₂) u v) := by
    rintro _ rfl hsum u v; rfl
  rw [haux (by omega : 2 * d₂ = 2 * (d₁ + d₂) - 2 * d₁), smoothProjective_traceTop_prod_cup]

/-- Symmetric second-projection splitting identity:
$$(\pi_2)_*(\pi_1^* \tau \smile \pi_2^* \beta) = \mathrm{Tr}_X(\tau) \cdot \beta.$$ -/
theorem smoothProjective_prodSnd_gysinPushforward_fst_cup {X Y : Scheme.{u}} {d₁ d₂ k : ℕ}
    {toSpecX : X ⟶ SpecComplex.{u}} {toSpecY : Y ⟶ SpecComplex.{u}}
    [SmoothOfRelativeDimension d₁ toSpecX] [SmoothOfRelativeDimension d₂ toSpecY]
    [IsProjectiveOverSpecC toSpecX] [IsProjectiveOverSpecC toSpecY]
    (hk : k ≤ 2 * d₂)
    (τ : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecX)) (2 * d₁))
    (β : RationalSingularCohomology (TopCat.of (ComplexPoints toSpecY)) k) :
    smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₂)
        (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
        (by omega : 2 * d₁ + k ≤ 2 * (d₁ + d₂)) hk (by omega)
        (rationalSingularCupProduct
          (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₁) k
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
            (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) τ)
          (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₂)
            (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY) k β)) =
      smoothProjective_canonicalTraceTop (d := d₁) (toSpecC := toSpecX) τ • β := by
  have hproj := smoothProjective_gysinPushforward_projection (d₁ := d₁ + d₂) (d₂ := d₂)
    (k₁ := 2 * d₁) (k₂ := 0) (m := k)
    (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
    (by omega : 2 * d₁ + k ≤ 2 * (d₁ + d₂)) (by omega : 0 + k ≤ 2 * d₂) (by omega)
    (smoothProjective_pullback (d₁ := d₁ + d₂) (d₂ := d₁)
      (fiberProdFst toSpecX toSpecY) (fiberProdFst_comm toSpecX toSpecY) (2 * d₁) τ) β
  have hcast_out : ∀ {b : ℕ} (hb : 0 + k = b) (h0 : 0 + k ≤ 2 * d₂) (hb_le : b ≤ 2 * d₂)
      (hd0 : 2 * (d₁ + d₂) - (2 * d₁ + k) = 2 * d₂ - (0 + k))
      (hdb : 2 * (d₁ + d₂) - (2 * d₁ + k) = 2 * d₂ - b)
      (u : RationalSingularCohomology
        (TopCat.of (ComplexPoints (fiberProdToSpecC toSpecX toSpecY))) (2 * d₁ + k)),
      smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
          (by omega) hb_le hdb u =
        cohomCast hb (smoothProjective_gysinPushforward (d₁ := d₁ + d₂) (d₂ := d₂)
          (fiberProdSnd toSpecX toSpecY) (fiberProdSnd_comm toSpecX toSpecY)
          (by omega) h0 hd0 u) := by
    rintro _ rfl h0 hb_le hd0 hdb u; rfl
  rw [hcast_out (Nat.zero_add k) (by omega) hk (by omega) (by omega), hproj,
    smoothProjective_prodSnd_gysinPushforward_fst, map_smul, LinearMap.smul_apply, map_smul,
    rationalSingularCupProduct_one_left]

/-- The cohomology unit `1_X ∈ H⁰(X(ℂ), ℚ)` is always a codimension-`0` algebraic class! -/
theorem rationalSingularCupUnit_mem_canonicalAlgebraicClasses {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] :
    rationalSingularCupUnit (TopCat.of (ComplexPoints toSpecC)) ∈
      canonicalAlgebraicClasses d toSpecC 0 := by
  classical
  rw [(satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq d toSpecC 0).mp
    (satisfiesClayHodgeConjectureAt_zero_unconditional d toSpecC)]
  obtain ⟨hM₀_fin, _, _, _⟩ := minimalPoints_partition_and_smooth (d := d) (toSpecC := toSpecC)
  rw [rationalSingularCupUnit_eq_sum_codimZero (d := d) (toSpecC := toSpecC)
    hM₀_fin.toFinset (fun η ↦ hM₀_fin.mem_toFinset)]
  exact Submodule.sum_mem _ fun η _ ↦
    irreducibleCycleClass_mem_hodgeClasses (d := d) (p := 0) (toSpecC := toSpecC)
      η.val ((hM₀_fin.mem_toFinset).mp η.prop)

/-- **EXISTENCE OF AN ALGEBRAIC UNIT-TRACE POINT CLASS ON EVERY `ℙ^r_ℂ`
(`projSpace_exists_unitTrace_algebraicPointClass`)**:
For every `r : ℕ`, there exists an algebraic class `τ ∈ canonicalAlgebraicClasses r (ℙ^r) r`
whose canonical orientation trace is identically `1` (`Tr_{ℙ^r}(τ) = 1`)! -/
theorem projSpace_exists_unitTrace_algebraicPointClass (r : ℕ) :
    ∃ τ : RationalSingularCohomology (TopCat.of (ComplexPoints (projSpaceToSpecC.{u} r))) (2 * r),
      τ ∈ canonicalAlgebraicClasses r (projSpaceToSpecC.{u} r) r ∧
      smoothProjective_canonicalTraceTop (d := r) (toSpecC := projSpaceToSpecC.{u} r) τ = 1 := by
  let toSpec := projSpaceToSpecC.{u} r
  let M := ComplexPoints toSpec
  let e := projSpaceProjEmbedding.{u} r
  have _ : Nonempty M :=
    ⟨(projComplexPointsEquiv.{u} r).symm
      (Projectivization.mk ℂ (Pi.single (0 : Fin (r + 1)) 1) (fun h ↦ by
        have := congrFun h 0; simp at this))⟩
  let u : RationalSingularCohomology (TopCat.of M) 0 := rationalSingularCupUnit (TopCat.of M)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply smoothProjective_canonicalTraceTop_ne_zero (d := r) (toSpecC := toSpec)
    apply LinearMap.ext; intro α
    have h1 := rationalSingularCupProduct_one_left (TopCat.of M) (2 * r) α
    change cohomCast (Nat.zero_add (2 * r))
      (rationalSingularCupProduct (TopCat.of M) 0 (2 * r) u α) = α at h1
    rw [hu0, map_zero, LinearMap.zero_apply, map_zero] at h1
    rw [← h1, map_zero, LinearMap.zero_apply]
  have hu_prim : u ∈ smoothProjective_rationalPrimitiveSubspace (d := r) e (Nat.zero_le r) := by
    change e.canonicalLefschetzPowGeneral 0 (r - 0 + 1) u = 0
    have _ : Subsingleton (RationalSingularCohomology (TopCat.of M) (0 + 2 * (r - 0 + 1))) :=
      smoothProjective_rationalSingularCohomology_subsingleton_of_gt
        (d := r) (toSpecC := toSpec) (by omega)
    exact Subsingleton.elim _ _
  have hu_hdg : u ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := r)
      (toSpecC := toSpec) 0).hodgeClasses :=
    canonicalAlgebraicClasses_le_hodgeClasses r toSpec 0
      (rationalSingularCupUnit_mem_canonicalAlgebraicClasses (d := r) (toSpecC := toSpec))
  let W := smoothProjective_rationalPrimitiveHodgeSubstructure (d := r) e (Nat.zero_le r)
  let Vp := W.toPureHodgeStructure
  let P_prim : Polarization Vp := smoothProjective_primitivePolarization (d := r) e (Nat.zero_le r)
  let x : Vp.carrier := ⟨u, hu_prim⟩
  let z : Complexification Vp.carrier := complexificationMap Vp.carrier x
  have hz_ne : z ≠ 0 := fun hz0 ↦ hu_ne (congrArg Subtype.val
    (complexificationMap_injective (V := Vp.carrier) (hz0.trans (map_zero _).symm)))
  have hz_mem : z ∈ Vp.hodgePiece (0 : ℤ) := by
    change LinearMap.baseChange ℂ W.toSubmodule.subtype ((1 : ℂ) ⊗ₜ[ℚ] x) ∈
      (smoothProjective_canonicalPureHodgeStructure (d := r) (toSpecC := toSpec) 0).hodgePiece 0
    rw [LinearMap.baseChange_tmul]; exact hu_hdg
  have hweil : Vp.weilOperator z = z := by
    rw [Vp.weilOperator_apply_of_mem hz_mem]; simp
  have hconj : complexificationConj Vp.carrier z = z := by
    change complexificationConj Vp.carrier ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] x
    simp [complexificationConj]
  have hpos_real := P_prim.hodgeRiemann_pos z hz_ne
  rw [hweil, hconj] at hpos_real
  have hcf_eq : complexifyBilinForm P_prim.form z z = ((P_prim.form x x : ℚ) : ℂ) := by
    change complexifyBilinForm P_prim.form ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [complexifyBilinForm_tmul]; simp
  rw [hcf_eq] at hpos_real
  have hre : (((P_prim.form x x : ℚ) : ℂ)).re = (P_prim.form x x : ℝ) := by simp
  rw [hre] at hpos_real
  have hpos_q : 0 < P_prim.form x x := Rat.cast_pos.mp hpos_real
  let α : RationalSingularCohomology (TopCat.of M) (2 * r) :=
    cohomCast (by omega : 2 * (0 + r) = 2 * r) (e.canonicalLefschetzPow 0 r u)
  have hform_eq : P_prim.form x x =
      smoothProjective_canonicalTraceTop (d := r) (toSpecC := toSpec) α := by
    change (-1 : ℚ) ^ (0 * (0 - 1) / 2) *
        smoothProjective_canonicalTraceTop (d := r) (toSpecC := toSpec)
          (cohomCast (by omega : 0 + (0 + 2 * (r - 0)) = 2 * r)
            (rationalSingularCupProduct (TopCat.of M) 0 (0 + 2 * (r - 0)) u
              (e.canonicalLefschetzPowGeneral 0 (r - 0) u))) = _
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_mul]
    congr 1
    have hone := rationalSingularCupProduct_one_left (TopCat.of M) (0 + 2 * (r - 0))
      (e.canonicalLefschetzPowGeneral 0 (r - 0) u)
    have h1 := congrArg (cohomCast (by omega : 0 + 2 * (r - 0) = 2 * r)) hone
    rw [cohomCast_comp] at h1
    rw [h1]
    have hgen : ∀ {s : ℕ} (hs : s = r),
        cohomCast (by omega : 0 + 2 * s = 2 * r) (e.canonicalLefschetzPowGeneral 0 s u) =
          cohomCast (by omega : 2 * (0 + r) = 2 * r) (e.canonicalLefschetzPow 0 r u) := by
      intro s hs; subst hs
      have heq := e.canonicalLefschetzPowGeneral_even 0 s u
      have h2 := congrArg (cohomCast (by omega : 2 * (0 + s) = 2 * s)) heq
      rw [cohomCast_comp] at h2
      exact h2
    exact hgen (Nat.sub_zero r)
  rw [hform_eq] at hpos_q
  have hα_hdg : α ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := r)
      (toSpecC := toSpec) r).hodgeClasses := by
    have h1 := smoothProjective_canonicalLefschetzPow_mem_hodgePiece (d := r) e 0 r hu_hdg
    have haux : ∀ {a : ℕ} (ha : a = r)
        (v : RationalSingularCohomology (TopCat.of M) (2 * a)),
        v ∈ (smoothProjective_canonicalPureHodgeStructureEven (d := r)
          (toSpecC := toSpec) a).hodgeClasses →
        cohomCast (by omega : 2 * a = 2 * r) v ∈
          (smoothProjective_canonicalPureHodgeStructureEven (d := r)
            (toSpecC := toSpec) r).hodgeClasses := by
      rintro _ rfl v hv; exact hv
    exact haux (Nat.zero_add r) _ h1
  have hα_alg : α ∈ canonicalAlgebraicClasses r toSpec r := by
    rw [(satisfiesClayHodgeConjectureAt_iff_algebraicClasses_eq r toSpec r).mp
      (satisfiesClayHodgeConjectureAt_dim r toSpec)]
    exact hα_hdg
  refine ⟨(smoothProjective_canonicalTraceTop (d := r) (toSpecC := toSpec) α)⁻¹ • α,
    Submodule.smul_mem _ _ hα_alg, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos_q.ne']

end UniversalProductFubiniTrace

end HodgeConjecture.Cohomology
