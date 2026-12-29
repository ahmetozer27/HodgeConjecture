/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Cohomology.FiniteUnionPoincareDuality

/-!
# Phase 24, Module 24B-3: Smooth Locus Complex Atlas & Compact-Support Thom Pairing

This module (Part 3 of the 3-module Phase 24B split) equips the smooth locus `Z_reg(ℂ)` of any
irreducible closed subvariety `Z = closure {η}` of codimension `p` in a smooth complex projective
variety `X / Spec ℂ` of dimension `d` with its canonical complex `(d - p)`-manifold atlas, defines
compactly supported form pullback `ι_{Z_reg}^*`, and proves the exact compact-support Thom pairing
identity `irreducibleCycleClass_pairing_compactSupport`:

1. **Complex `(d - p)`-Manifold Atlas on `Z_reg(ℂ)` & Compact Pullback**:
   - `subvarietySmoothTangentialChart`, `subvarietySmoothChartedSpace`,
     `subvarietySmoothIsManifold`, `subvarietySmoothInclusion`,
     `subvarietySmoothPullbackCompactForm`, and `subvarietySmoothPullbackCompactCohom`.
2. **Universal Cocycle Compatibility & Codimension-`0` Pairing**:
   - `irreducibleCycleClass_smoothSingular_restrict_eq` and
     `irreducibleCycleClass_pairing_compactSupport_zero`.
3. **Euclidean Distance Gauge, Inductive Gluing & Exact Compact-Support Pairing (`p ≥ 1`)**:
   - Bi-Lipschitz distance gauge via `smoothProjectiveEuclideanEmbed_fderiv_injective`,
     inductive `fiberBox_exact_of_integral_zero` gluing with smooth `complexSqNorm` sandwich
     excision, holomorphic Fubini orientation sign, and
     `irreducibleCycleClass_pairing_compactSupport`.
-/

@[expose] public section

noncomputable section

open HodgeConjecture.Cycles CategoryTheory Limits AlgebraicGeometry Topology Set Filter Function
open MeasureTheory TopologicalSpace Opposite Convexity
open scoped Manifold ContDiff BigOperators Matrix Simplicial TensorProduct

universe u

namespace HodgeConjecture.Cohomology

-- === SECTION 1: Complex (d - p)-Manifold Atlas of Z_reg(ℂ) and Compact Pullback ===

section SmoothLocusAtlasAndPullback

/-- Helper: every point of `Φ.toOpenPartialHomeomorph.source` avoids `Z_sing(ℂ)`. -/
lemma holomorphicSubmanifoldChart_notMem_sing {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z)
    {y : ComplexPoints toSpecC} (hy : y ∈ Φ.toOpenPartialHomeomorph.source) :
    y ∉ subvarietySingComplexPoints (toSpecC := toSpecC) η :=
  Set.disjoint_left.mp Φ.disjoint_sing hy

/-- Tangential complex `(d - p)`-chart on `Z_reg(ℂ)` extracted from a
`HolomorphicSubmanifoldChart d p toSpecC η z`: maps `y ↦ (Φ y).1` onto `Metric.ball 0 Φ.r₁`. -/
def subvarietySmoothTangentialChart {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z) :
    OpenPartialHomeomorph
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) (Fin (d - p) → ℂ) := by
  classical
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let e := Φ.toOpenPartialHomeomorph
  have hinv_mem : ∀ u ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁,
      e.symm (u, (0 : Fin p → ℂ)) ∈ Zreg := by
    intro u hu
    have htgt : (u, (0 : Fin p → ℂ)) ∈ e.target := by
      rw [Φ.target_eq]; exact ⟨hu, Metric.mem_ball_self Φ.hr₂⟩
    have hsrc : e.symm (u, (0 : Fin p → ℂ)) ∈ e.source := e.map_target htgt
    refine ⟨(Φ.mem_subvariety_iff _ hsrc).mpr ?_, holomorphicSubmanifoldChart_notMem_sing Φ hsrc⟩
    rw [e.right_inv htgt]
  exact
    { toFun := fun y ↦ (e y.val).1
      invFun := fun u ↦
        if hu : u ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ then
          ⟨e.symm (u, (0 : Fin p → ℂ)), hinv_mem u hu⟩
        else ⟨z, hz⟩
      source := Subtype.val ⁻¹' e.source
      target := Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁
      map_source' := fun y hy ↦ by
        have htgt : e y.val ∈ e.target := e.map_source hy
        rw [Φ.target_eq] at htgt
        exact htgt.1
      map_target' := fun u hu ↦ by
        simp only [hu, ↓reduceDIte, Set.mem_preimage]
        have htgt : (u, (0 : Fin p → ℂ)) ∈ e.target := by
          rw [Φ.target_eq]; exact ⟨hu, Metric.mem_ball_self Φ.hr₂⟩
        exact e.map_target htgt
      left_inv' := fun y hy ↦ by
        have htgt : e y.val ∈ e.target := e.map_source hy
        rw [Φ.target_eq] at htgt
        have h1 : (e y.val).1 ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ := htgt.1
        simp only [h1, ↓reduceDIte]
        apply Subtype.ext
        have h2 : (e y.val).2 = 0 := (Φ.mem_subvariety_iff y.val hy).mp y.prop.1
        have hpair : ((e y.val).1, (0 : Fin p → ℂ)) = e y.val := Prod.ext rfl h2.symm
        change e.symm ((e y.val).1, (0 : Fin p → ℂ)) = y.val
        rw [hpair, e.left_inv hy]
      right_inv' := fun u hu ↦ by
        simp only [hu, ↓reduceDIte]
        have htgt : (u, (0 : Fin p → ℂ)) ∈ e.target := by
          rw [Φ.target_eq]; exact ⟨hu, Metric.mem_ball_self Φ.hr₂⟩
        change (e (e.symm (u, (0 : Fin p → ℂ)))).1 = u
        rw [e.right_inv htgt]
      open_source := e.open_source.preimage continuous_subtypeVal
      open_target := Metric.isOpen_ball
      continuousOn_toFun :=
        continuous_fst.continuousOn.comp
          (e.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ hy ↦ hy))
          (fun _ _ ↦ Set.mem_univ _)
      continuousOn_invFun := by
        have hcont_raw : ContinuousOn
            (fun u : Fin (d - p) → ℂ ↦ e.symm (u, (0 : Fin p → ℂ)))
            (Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁) :=
          e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
            fun u hu ↦ by rw [Φ.target_eq]; exact ⟨hu, Metric.mem_ball_self Φ.hr₂⟩
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        refine (continuousOn_iff_continuous_domRestrict.mp hcont_raw).congr fun u ↦ ?_
        change e.symm (u.val, (0 : Fin p → ℂ)) =
          (if hu : u.val ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ then
            (⟨e.symm (u.val, (0 : Fin p → ℂ)), hinv_mem u.val hu⟩ : Zreg)
          else ⟨z, hz⟩).val
        simp only [u.prop, ↓reduceDIte] }

lemma subvarietySmoothTangentialChart_target {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z) :
    (subvarietySmoothTangentialChart hz Φ).target = Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ := rfl

lemma subvarietySmoothTangentialChart_source {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z) :
    (subvarietySmoothTangentialChart hz Φ).source =
      Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source := rfl

lemma subvarietySmoothTangentialChart_symm_val {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (hz : z ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    (Φ : HolomorphicSubmanifoldChart d p toSpecC η z)
    {u : Fin (d - p) → ℂ} (hu : u ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁) :
    ((subvarietySmoothTangentialChart hz Φ).symm u).val =
      Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin p → ℂ)) := by
  change ((subvarietySmoothTangentialChart hz Φ).invFun u).val = _
  dsimp only [subvarietySmoothTangentialChart]
  split_ifs
  rfl

/-- Canonical complex `(d - p)`-`ChartedSpace` on `Z_reg(ℂ) = subvarietySmoothComplexPoints η`. -/
@[instance_reducible]
def subvarietySmoothChartedSpace {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    ChartedSpace (Fin (d - p) → ℂ)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) where
  atlas :=
    {c | ∃ (z : subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (Φ : HolomorphicSubmanifoldChart d p toSpecC η z.val),
      c = subvarietySmoothTangentialChart z.prop Φ}
  chartAt z :=
    subvarietySmoothTangentialChart z.prop
      (Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη z.val z.prop))
  mem_chart_source z := by
    rw [subvarietySmoothTangentialChart_source]
    exact (Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη z.val
      z.prop)).mem_source
  chart_mem_atlas z :=
    ⟨z, Classical.choice (exists_holomorphicSubmanifoldChart_subvariety η hη z.val z.prop), rfl⟩

/-- Canonical complex-analytic (`C^ω`) manifold structure on `Z_reg(ℂ)` of dimension `d - p`! -/
theorem subvarietySmoothIsManifold {X : Scheme.{u}} (d p : ℕ)
    (toSpecC : X ⟶ SpecComplex.{u}) [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    IsManifold (𝓘(ℂ, Fin (d - p) → ℂ)) ω
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) := by
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  have htr : ∀ {z₁ z₂ : subvarietySmoothComplexPoints (toSpecC := toSpecC) η}
      (Φ₁ : HolomorphicSubmanifoldChart d p toSpecC η z₁.val)
      (Φ₂ : HolomorphicSubmanifoldChart d p toSpecC η z₂.val),
      ContDiffOn ℂ ω
        ((subvarietySmoothTangentialChart z₁.prop Φ₁).symm.trans
          (subvarietySmoothTangentialChart z₂.prop Φ₂))
        ((subvarietySmoothTangentialChart z₁.prop Φ₁).symm.trans
          (subvarietySmoothTangentialChart z₂.prop Φ₂)).source := by
    intro z₁ z₂ Φ₁ Φ₂ u hu
    have hu1 : u ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ₁.r₁ := hu.1
    have hq1 : (u, (0 : Fin p → ℂ)) ∈ Φ₁.toOpenPartialHomeomorph.target := by
      rw [Φ₁.target_eq]; exact ⟨hu1, Metric.mem_ball_self Φ₁.hr₂⟩
    have hq2 : Φ₁.toOpenPartialHomeomorph.symm (u, (0 : Fin p → ℂ)) ∈
        Φ₂.toOpenPartialHomeomorph.source := by
      have hmem : (subvarietySmoothTangentialChart z₁.prop Φ₁).symm u ∈
          (subvarietySmoothTangentialChart z₂.prop Φ₂).source := hu.2
      rw [subvarietySmoothTangentialChart_source] at hmem
      rwa [Set.mem_preimage, subvarietySmoothTangentialChart_symm_val z₁.prop Φ₁ hu1] at hmem
    have hcd_tr := submanifoldChart_transition_contDiffAt Φ₁ Φ₂ (u, (0 : Fin p → ℂ)) hq1 hq2
    let f_tr : (Fin (d - p) → ℂ) × (Fin p → ℂ) → (Fin (d - p) → ℂ) × (Fin p → ℂ) :=
      fun x ↦ Φ₂.toOpenPartialHomeomorph (Φ₁.toOpenPartialHomeomorph.symm x)
    have hcd_f : ContDiffAt ℂ ω f_tr (u, (0 : Fin p → ℂ)) := hcd_tr
    have hpair : ContDiffAt ℂ ω (fun w : Fin (d - p) → ℂ ↦ (w, (0 : Fin p → ℂ))) u :=
      contDiffAt_id.prodMk (contDiffAt_const (c := (0 : Fin p → ℂ)))
    have hcd_slice : ContDiffAt ℂ ω (fun w : Fin (d - p) → ℂ ↦ f_tr (w, (0 : Fin p → ℂ))) u :=
      ContDiffAt.comp (g := f_tr) (f := fun w : Fin (d - p) → ℂ ↦ (w, (0 : Fin p → ℂ)))
        u hcd_f hpair
    have hcd_comp : ContDiffAt ℂ ω
        (fun w : Fin (d - p) → ℂ ↦ (f_tr (w, (0 : Fin p → ℂ))).1) u :=
      contDiffAt_fst.comp u hcd_slice
    have hev : ((subvarietySmoothTangentialChart z₁.prop Φ₁).symm.trans
          (subvarietySmoothTangentialChart z₂.prop Φ₂)) =ᶠ[𝓝 u]
        (fun w ↦ (f_tr (w, (0 : Fin p → ℂ))).1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu1] with w hw
      change (Φ₂.toOpenPartialHomeomorph
        ((subvarietySmoothTangentialChart z₁.prop Φ₁).symm w).val).1 = _
      rw [subvarietySmoothTangentialChart_symm_val z₁.prop Φ₁ hw]
    exact (hcd_comp.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgrp : HasGroupoid (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (contDiffGroupoid ω (𝓘(ℂ, Fin (d - p) → ℂ))) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    rcases he₁ with ⟨z₁, Φ₁, rfl⟩
    rcases he₂ with ⟨z₂, Φ₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
        using htr Φ₁ Φ₂
    · have h2 := htr Φ₂ Φ₁
      have heq : ((subvarietySmoothTangentialChart z₁.prop Φ₁).symm.trans
            (subvarietySmoothTangentialChart z₂.prop Φ₂)).symm =
          (subvarietySmoothTangentialChart z₂.prop Φ₂).symm.trans
            (subvarietySmoothTangentialChart z₁.prop Φ₁) :=
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm _ _
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id,
        ← OpenPartialHomeomorph.symm_source, heq] using h2
  exact { compatible := hgrp.compatible }

/-- Canonical real `C^∞` inclusion `ι_{Z_reg} : Z_reg(ℂ) ↪ U₀ = X(ℂ) \ Z_sing(ℂ)`. -/
def subvarietySmoothInclusion {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    RealSmoothMap (Fin (d - p) → ℂ) (Fin d → ℂ)
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (subvarietySmoothAmbientOpen (d := d) toSpecC η) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let ιFun : subvarietySmoothComplexPoints (toSpecC := toSpecC) η → U₀ :=
    fun y ↦ ⟨y.val, y.prop.2⟩
  RealSmoothMap.ofLocalChart ιFun (Continuous.subtype_mk continuous_subtypeVal _) fun z ↦ by
    let Φ := Classical.choice
      (exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p) η hη z.val z.prop)
    let eZ := subvarietySmoothTangentialChart z.prop Φ
    let eM := chartAt (Fin d → ℂ) z.val
    let eU := eM.subtypeRestr ⟨ιFun z⟩
    have hz_src : z ∈ eZ.source := by
      rw [subvarietySmoothTangentialChart_source]; exact Φ.mem_source
    refine ⟨eZ, ⟨z, Φ, rfl⟩, eU, chart_mem_atlas (Fin d → ℂ) (ιFun z), hz_src,
      mem_chart_source (Fin d → ℂ) (ιFun z), ?_⟩
    have h0_tgt : ((0 : Fin (d - p) → ℂ), (0 : Fin p → ℂ)) ∈
        Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩
    have hz_eq : eZ z = 0 := by
      change (Φ.toOpenPartialHomeomorph z.val).1 = 0
      rw [Φ.map_base]
    have hsym0 : Φ.toOpenPartialHomeomorph.symm ((0 : Fin (d - p) → ℂ), (0 : Fin p → ℂ)) =
        z.val := by
      rw [← Φ.map_base, Φ.toOpenPartialHomeomorph.left_inv Φ.mem_source]
    have hmd_inv : ContMDiffAt (𝓘(ℂ, (Fin (d - p) → ℂ) × (Fin p → ℂ))) (𝓘(ℂ, Fin d → ℂ)) ω
        Φ.toOpenPartialHomeomorph.symm ((0 : Fin (d - p) → ℂ), (0 : Fin p → ℂ)) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds h0_tgt)
    have hcd_inv : ContDiffAt ℂ ω (eM ∘ Φ.toOpenPartialHomeomorph.symm)
        (eZ z, (0 : Fin p → ℂ)) := by
      rw [hz_eq]
      have h1 := (contMDiffAt_iff.mp hmd_inv).2
      rw [hsym0] at h1
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
        id_eq, contDiffWithinAt_univ] using h1
    have hcd_slice : ContDiffAt ℝ ∞
        (fun w : Fin (d - p) → ℂ ↦
          eM (Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin p → ℂ)))) (eZ z) :=
      ((ContDiffAt.comp (g := eM ∘ Φ.toOpenPartialHomeomorph.symm)
        (f := fun w : Fin (d - p) → ℂ ↦ (w, (0 : Fin p → ℂ))) (eZ z) hcd_inv
        (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : Fin p → ℂ))))
        ).restrict_scalars ℝ).of_le (by simp)
    have hez_ball : eZ z ∈ Metric.ball (0 : Fin (d - p) → ℂ) Φ.r₁ := by
      rw [hz_eq]; exact Metric.mem_ball_self Φ.hr₁
    have hev : (eU ∘ ιFun ∘ eZ.symm) =ᶠ[𝓝 (eZ z)]
        (fun w ↦ eM (Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin p → ℂ)))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hez_ball] with w hw
      change eM ((eZ.symm w).val) = _
      rw [subvarietySmoothTangentialChart_symm_val z.prop Φ hw]
    exact hcd_slice.congr_of_eventuallyEq hev

/-- Helper: the preimage of any compact set `K ⊆ U₀` in `Z_reg(ℂ)` is compact (`Z_reg` is closed
inside `U₀ = X(ℂ) \ Z_sing(ℂ)`). -/
lemma isCompact_preimage_subvarietySmoothInclusion {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X)
    {K : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)} (hK : IsCompact K) :
    IsCompact ((fun y : subvarietySmoothComplexPoints (toSpecC := toSpecC) η ↦
      (⟨y.val, y.prop.2⟩ : subvarietySmoothAmbientOpen (d := d) toSpecC η)) ⁻¹' K) := by
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let ιFun : subvarietySmoothComplexPoints (toSpecC := toSpecC) η → U₀ :=
    fun y ↦ ⟨y.val, y.prop.2⟩
  have hclosed_range : IsClosed (Set.range ιFun) := by
    have hr : Set.range ιFun = Subtype.val ⁻¹' subvarietyComplexPoints toSpecC η := by
      ext y; constructor
      · rintro ⟨w, rfl⟩; exact w.prop.1
      · intro hy; exact ⟨⟨y.val, hy, y.prop⟩, rfl⟩
    rw [hr]
    exact (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage continuous_subtypeVal
  have hind : IsInducing ιFun :=
    IsInducing.of_comp (Continuous.subtype_mk continuous_subtypeVal _) continuous_subtypeVal
      IsInducing.subtypeVal
  have hclosed_emb : IsClosedEmbedding ιFun :=
    ⟨⟨hind, fun y₁ y₂ h ↦ Subtype.ext (congrArg (fun x : U₀ ↦ x.val) h)⟩, hclosed_range⟩
  exact hclosed_emb.isCompact_preimage hK

/-- **Compactly Supported Form Pullback Along `Z_reg(ℂ) ↪ U₀`**:
`Ω^k_{c,C^∞}(U₀) →ₗ[ℂ] Ω^k_{c,C^∞}(Z_reg(ℂ))`. -/
def subvarietySmoothPullbackCompactForm {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    CompactCInfForm (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η) k →ₗ[ℂ]
      CompactCInfForm (Fin (d - p) → ℂ)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) k :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let ι := subvarietySmoothInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη
  { toFun := fun β ↦ ⟨realCInfPullbackForm ι k β.val, by
      obtain ⟨K, hK, hβ⟩ := β.prop
      refine ⟨ι.toFun ⁻¹' K, ?_, fun y hy eZ heZ hyZ ↦ ?_⟩
      · exact isCompact_preimage_subvarietySmoothInclusion (d := d) η hK
      · let eU := chartAt (Fin d → ℂ) (ι.toFun y)
        have heU : eU ∈ atlas (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η) :=
          chart_mem_atlas _ _
        have hsym : eZ.symm (eZ y) = y := eZ.left_inv hyZ
        rw [realCInfPullbackForm_inChart_of_mem ι β.val heZ heU (eZ.map_source hyZ)
          (by rw [hsym]; exact mem_chart_source _ _)]
        have h0 := hβ (ι.toFun y) hy eU heU (mem_chart_source _ _)
        change (β.val.inChart eU heU (eU (ι.toFun (eZ.symm (eZ y))))).compContinuousLinearMap _ = 0
        rw [hsym, h0]; ext _; rfl⟩
    map_add' := fun β₁ β₂ ↦ Subtype.ext (map_add (realCInfPullbackForm ι k) β₁.val β₂.val)
    map_smul' := fun c β ↦ Subtype.ext (map_smul (realCInfPullbackForm ι k) c β.val) }

lemma subvarietySmoothPullbackCompactForm_extDeriv {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (k : ℕ)
    (β : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η) k) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    compactCInfExtDeriv (Fin (d - p) → ℂ)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) k
        (subvarietySmoothPullbackCompactForm η hη k β) =
      subvarietySmoothPullbackCompactForm η hη (k + 1)
        (compactCInfExtDeriv (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η) k β) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d p toSpecC η hη
  let _ := subvarietySmoothIsManifold d p toSpecC η hη
  let _ := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  exact Subtype.ext (realCInfExtDeriv_pullbackForm
    (subvarietySmoothInclusion (d := d) (p := p) (toSpecC := toSpecC) η hη) k β.val)

/-- **Induced Pullback on Compactly Supported de Rham Cohomology**:
`H^k_{c,dR}(U₀, ℂ) →ₗ[ℂ] H^k_{c,dR}(Z_reg(ℂ), ℂ)`. -/
def subvarietySmoothPullbackCompactCohom {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞)) (k : ℕ) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    CompactCInfDeRhamCohomology (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η) k →ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin (d - p) → ℂ)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η) k :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := subvarietySmoothChartedSpace d p toSpecC η hη
  letI := subvarietySmoothIsManifold d p toSpecC η hη
  letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  let chHom : SimpleCochainHom
      (compactCInfDeRhamComplex (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η))
      (compactCInfDeRhamComplex (Fin (d - p) → ℂ)
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)) :=
    { f := fun m ↦ subvarietySmoothPullbackCompactForm η hη m
      comm := fun m β ↦ subvarietySmoothPullbackCompactForm_extDeriv η hη m β }
  chHom.cohom k

/-- **Biholomorphism Invariance of `compactManifoldIntegral`**:
for ANY biholomorphic diffeomorphism `(f, f_inv)` between Hausdorff complex `n`-manifolds
`M₁, M₂`, `∫_{M₁} f^* α = ∫_{M₂} α`! -/
theorem compactManifoldIntegral_pullback_eq_of_biholomorphism {n : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (Fin n → ℂ) M₁] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₁]
    [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin n → ℂ) M₂] [IsManifold (𝓘(ℂ, Fin n → ℂ)) ω M₂]
    [T2Space M₂] :
    letI := isManifold_real_infty n M₁
    letI := isManifold_real_infty n M₂
    ∀ (f : RealSmoothMap (Fin n → ℂ) (Fin n → ℂ) M₁ M₂)
      (f_inv : RealSmoothMap (Fin n → ℂ) (Fin n → ℂ) M₂ M₁)
      (hleft : ∀ x, f_inv.toFun (f.toFun x) = x)
      (hright : ∀ y, f.toFun (f_inv.toFun y) = y)
      (_hholo : ∀ (e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)) (_he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
        (e₂ : OpenPartialHomeomorph M₂ (Fin n → ℂ)) (_he₂ : e₂ ∈ atlas (Fin n → ℂ) M₂)
        (w : Fin n → ℂ), w ∈ e₁.target → f.toFun (e₁.symm w) ∈ e₂.source →
          DifferentiableAt ℂ (e₂ ∘ f.toFun ∘ e₁.symm) w)
      (α : CompactCInfForm (Fin n → ℂ) M₂ (2 * n)),
      let fα : CompactCInfForm (Fin n → ℂ) M₁ (2 * n) :=
        ⟨realCInfPullbackForm f (2 * n) α.val, by
          obtain ⟨K, hK, hα⟩ := α.prop
          have hcomp : IsCompact (f.toFun ⁻¹' K) := by
            have heq : f.toFun ⁻¹' K = f_inv.toFun '' K := by
              ext x; constructor
              · intro hx; exact ⟨f.toFun x, hx, hleft x⟩
              · rintro ⟨y, hy, rfl⟩; rwa [Set.mem_preimage, hright y]
            rw [heq]; exact hK.image f_inv.continuous
          refine ⟨f.toFun ⁻¹' K, hcomp, fun x hx e₁ he₁ hx₁ ↦ ?_⟩
          let e₂ := chartAt (Fin n → ℂ) (f.toFun x)
          have hsym : e₁.symm (e₁ x) = x := e₁.left_inv hx₁
          rw [realCInfPullbackForm_inChart_of_mem f α.val he₁ (chart_mem_atlas _ _)
            (e₁.map_source hx₁) (by rw [hsym]; exact mem_chart_source _ _)]
          have h0 := hα (f.toFun x) hx e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)
          change (α.val.inChart e₂ (chart_mem_atlas _ _)
            (e₂ (f.toFun (e₁.symm (e₁ x))))).compContinuousLinearMap _ = 0
          rw [hsym, h0]; ext _; rfl⟩
      compactManifoldIntegral n M₁ fα = compactManifoldIntegral n M₂ α := by
  let _ := isManifold_real_infty n M₁
  let _ := isManifold_real_infty n M₂
  intro f f_inv hleft hright hholo α fα
  obtain ⟨K₂, hK₂, hα₂⟩ := α.prop
  have hK₁_eq : f.toFun ⁻¹' K₂ = f_inv.toFun '' K₂ := by
    ext x; constructor
    · intro hx; exact ⟨f.toFun x, hx, hleft x⟩
    · rintro ⟨y, hy, rfl⟩; rwa [Set.mem_preimage, hright y]
  have hK₁ : IsCompact (f.toFun ⁻¹' K₂) := by
    rw [hK₁_eq]; exact hK₂.image f_inv.continuous
  obtain ⟨P₁⟩ := exists_compactChartPartitionOfUnity n M₁ hK₁
  obtain ⟨P₂⟩ := exists_compactChartPartitionOfUnity n M₂ hK₂
  have hfαK : ∀ (e₁ : OpenPartialHomeomorph M₁ (Fin n → ℂ)) (he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁)
      (w : Fin n → ℂ), w ∈ e₁.target → e₁.symm w ∉ f.toFun ⁻¹' K₂ →
      ((cinfFormEquivReal n M₁ (2 * n)).symm fα.val).inChart e₁ he₁ w = 0 := by
    intro e₁ he₁ w hw hnot
    let e₂ := chartAt (Fin n → ℂ) (f.toFun (e₁.symm w))
    rw [show ((cinfFormEquivReal n M₁ (2 * n)).symm fα.val).inChart e₁ he₁ w =
        (realCInfPullbackForm f (2 * n) α.val).inChart e₁ he₁ w from rfl,
      realCInfPullbackForm_inChart_of_mem f α.val he₁ (chart_mem_atlas _ _) hw
        (mem_chart_source _ _)]
    have h0 := hα₂ (f.toFun (e₁.symm w)) hnot e₂ (chart_mem_atlas _ _) (mem_chart_source _ _)
    rw [h0]; ext _; rfl
  have hαK : ∀ (e₂ : OpenPartialHomeomorph M₂ (Fin n → ℂ)) (he₂ : e₂ ∈ atlas (Fin n → ℂ) M₂)
      (w : Fin n → ℂ), w ∈ e₂.target → e₂.symm w ∉ K₂ →
      ((cinfFormEquivReal n M₂ (2 * n)).symm α.val).inChart e₂ he₂ w = 0 :=
    fun e₂ he₂ w hw hnot ↦ CompactCInfForm.vanish_inChart hα₂ e₂ he₂ hw hnot
  let U₁ : Set M₁ := P₁.openHood ∩ (f.toFun ⁻¹' P₂.openHood)
  let U₂ : Set M₂ := (f_inv.toFun ⁻¹' P₁.openHood) ∩ P₂.openHood
  have hU₁ : IsOpen U₁ := P₁.isOpen_hood.inter (P₂.isOpen_hood.preimage f.continuous)
  have hU₂ : IsOpen U₂ := (P₁.isOpen_hood.preimage f_inv.continuous).inter P₂.isOpen_hood
  have hK₁_U₁ : f.toFun ⁻¹' K₂ ⊆ U₁ := fun x hx ↦ ⟨P₁.subset_hood hx, P₂.subset_hood hx⟩
  have hK₂_U₂ : K₂ ⊆ U₂ := fun y hy ↦
    ⟨P₁.subset_hood (by change f.toFun (f_inv.toFun y) ∈ K₂; rwa [hright y]), P₂.subset_hood hy⟩
  have hcd_comp : ∀ (i : Fin P₁.count) (j : Fin P₂.count),
      (∀ e ∈ atlas (Fin n → ℂ) M₁,
        ContDiffOn ℝ ∞ ((fun x ↦ P₁.func i x * P₂.func j (f.toFun x)) ∘ e.symm)
          (e.target ∩ e.symm ⁻¹' U₁)) ∧
      (∀ e ∈ atlas (Fin n → ℂ) M₂,
        ContDiffOn ℝ ∞ ((fun y ↦ P₁.func i (f_inv.toFun y) * P₂.func j y) ∘ e.symm)
          (e.target ∩ e.symm ⁻¹' U₂)) := fun i j ↦ by
    constructor
    · intro e he
      have h1 : ContDiffOn ℝ ∞ (P₁.func i ∘ e.symm) (e.target ∩ e.symm ⁻¹' U₁) :=
        (P₁.contDiffOn_chart i e he).mono fun w hw ↦ ⟨hw.1, hw.2.1⟩
      have h2 : ContDiffOn ℝ ∞ (fun z ↦ P₂.func j (f.toFun (e.symm z)))
          (e.target ∩ e.symm ⁻¹' U₁) := by
        intro w hw
        let e₂ := chartAt (Fin n → ℂ) (f.toFun (e.symm w))
        have he₂ : e₂ ∈ atlas (Fin n → ℂ) M₂ := chart_mem_atlas _ _
        have hf_cd : ContDiffAt ℝ ∞ (e₂ ∘ f.toFun ∘ e.symm) w :=
          (f.contDiffOn_inCharts he he₂).contDiffAt
            ((e.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)).mem_nhds
              ⟨hw.1, mem_chart_source _ _⟩)
        have hP₂_cd : ContDiffAt ℝ ∞ (P₂.func j ∘ e₂.symm) (e₂ (f.toFun (e.symm w))) :=
          (P₂.contDiffOn_chart j e₂ he₂).contDiffAt
            ((e₂.isOpen_inter_preimage_symm P₂.isOpen_hood).mem_nhds
              ⟨e₂.map_source (mem_chart_source _ _), by
                change e₂.symm (e₂ (f.toFun (e.symm w))) ∈ P₂.openHood
                rw [e₂.left_inv (mem_chart_source _ _)]; exact hw.2.2⟩)
        have hev : (fun z ↦ P₂.func j (f.toFun (e.symm z))) =ᶠ[𝓝 w]
            ((P₂.func j ∘ e₂.symm) ∘ (e₂ ∘ f.toFun ∘ e.symm)) := by
          filter_upwards [(e.isOpen_inter_preimage_symm
            (e₂.open_source.preimage f.continuous)).mem_nhds
            ⟨hw.1, mem_chart_source _ _⟩] with z hz
          change P₂.func j (f.toFun (e.symm z)) = P₂.func j (e₂.symm (e₂ (f.toFun (e.symm z))))
          rw [e₂.left_inv hz.2]
        exact ((hP₂_cd.comp w hf_cd).congr_of_eventuallyEq hev).contDiffWithinAt
      exact h1.mul h2
    · intro e he
      have h1 : ContDiffOn ℝ ∞ (fun z ↦ P₁.func i (f_inv.toFun (e.symm z)))
          (e.target ∩ e.symm ⁻¹' U₂) := by
        intro w hw
        let e₁ := chartAt (Fin n → ℂ) (f_inv.toFun (e.symm w))
        have he₁ : e₁ ∈ atlas (Fin n → ℂ) M₁ := chart_mem_atlas _ _
        have hfi_cd : ContDiffAt ℝ ∞ (e₁ ∘ f_inv.toFun ∘ e.symm) w :=
          (f_inv.contDiffOn_inCharts he he₁).contDiffAt
            ((e.isOpen_inter_preimage_symm (e₁.open_source.preimage f_inv.continuous)).mem_nhds
              ⟨hw.1, mem_chart_source _ _⟩)
        have hP₁_cd : ContDiffAt ℝ ∞ (P₁.func i ∘ e₁.symm) (e₁ (f_inv.toFun (e.symm w))) :=
          (P₁.contDiffOn_chart i e₁ he₁).contDiffAt
            ((e₁.isOpen_inter_preimage_symm P₁.isOpen_hood).mem_nhds
              ⟨e₁.map_source (mem_chart_source _ _), by
                change e₁.symm (e₁ (f_inv.toFun (e.symm w))) ∈ P₁.openHood
                rw [e₁.left_inv (mem_chart_source _ _)]; exact hw.2.1⟩)
        have hev : (fun z ↦ P₁.func i (f_inv.toFun (e.symm z))) =ᶠ[𝓝 w]
            ((P₁.func i ∘ e₁.symm) ∘ (e₁ ∘ f_inv.toFun ∘ e.symm)) := by
          filter_upwards [(e.isOpen_inter_preimage_symm
            (e₁.open_source.preimage f_inv.continuous)).mem_nhds
            ⟨hw.1, mem_chart_source _ _⟩] with z hz
          change P₁.func i (f_inv.toFun (e.symm z)) =
            P₁.func i (e₁.symm (e₁ (f_inv.toFun (e.symm z))))
          rw [e₁.left_inv hz.2]
        exact ((hP₁_cd.comp w hfi_cd).congr_of_eventuallyEq hev).contDiffWithinAt
      have h2 : ContDiffOn ℝ ∞ (P₂.func j ∘ e.symm) (e.target ∩ e.symm ⁻¹' U₂) :=
        (P₂.contDiffOn_chart j e he).mono fun w hw ↦ ⟨hw.1, hw.2.2⟩
      exact h1.mul h2
  let raw₁ (i : Fin P₁.count) (j : Fin P₂.count) : CInfDifferentialForm n M₁ (2 * n) :=
    compactCInfSmul (fun x ↦ P₁.func i x * P₂.func j (f.toFun x)) U₁
      (f.toFun ⁻¹' K₂) hU₁ hK₁ hK₁_U₁ (hcd_comp i j).1
      ((cinfFormEquivReal n M₁ (2 * n)).symm fα.val) hfαK
  let raw₂ (i : Fin P₁.count) (j : Fin P₂.count) : CInfDifferentialForm n M₂ (2 * n) :=
    compactCInfSmul (fun y ↦ P₁.func i (f_inv.toFun y) * P₂.func j y) U₂
      K₂ hU₂ hK₂ hK₂_U₂ (hcd_comp i j).2
      ((cinfFormEquivReal n M₂ (2 * n)).symm α.val) hαK
  let piece₁ (i : Fin P₁.count) (j : Fin P₂.count) : CompactCInfForm (Fin n → ℂ) M₁ (2 * n) :=
    let L₁ := (P₁.supp_compact i).choose
    let L₂ := (P₂.supp_compact j).choose
    ⟨cinfFormEquivReal n M₁ (2 * n) (raw₁ i j),
      ⟨(f.toFun ⁻¹' K₂) ∩ L₁ ∩ (f.toFun ⁻¹' L₂),
        (hK₁.inter_right (P₁.supp_compact i).choose_spec.1.isClosed).inter_right
          ((P₂.supp_compact j).choose_spec.1.isClosed.preimage f.continuous),
        fun x hx e he hxe ↦ by
          change (raw₁ i j).inChart e he (e x) = 0
          rw [compactCInfSmul_inChart_of_mem (e.map_source hxe), e.left_inv hxe]
          by_cases hk : x ∈ f.toFun ⁻¹' K₂
          · by_cases hl1 : x ∈ L₁
            · have hl2 : f.toFun x ∉ L₂ := fun h ↦ hx ⟨⟨hk, hl1⟩, h⟩
              have h0 : P₂.func j (f.toFun x) = 0 := by
                by_contra hne; exact hl2 ((P₂.supp_compact j).choose_spec.2.2 hne)
              rw [h0, mul_zero, Complex.ofReal_zero, zero_smul]
            · have h0 : P₁.func i x = 0 := by
                by_contra hne; exact hl1 ((P₁.supp_compact i).choose_spec.2.2 hne)
              rw [h0, zero_mul, Complex.ofReal_zero, zero_smul]
          · rw [hfαK e he (e x) (e.map_source hxe) (by rwa [e.left_inv hxe]), smul_zero]⟩⟩
  let piece₂ (i : Fin P₁.count) (j : Fin P₂.count) : CompactCInfForm (Fin n → ℂ) M₂ (2 * n) :=
    let L₁ := (P₁.supp_compact i).choose
    let L₂ := (P₂.supp_compact j).choose
    ⟨cinfFormEquivReal n M₂ (2 * n) (raw₂ i j),
      ⟨K₂ ∩ (f_inv.toFun ⁻¹' L₁) ∩ L₂,
        (hK₂.inter_right ((P₁.supp_compact i).choose_spec.1.isClosed.preimage
          f_inv.continuous)).inter_right (P₂.supp_compact j).choose_spec.1.isClosed,
        fun y hy e he hye ↦ by
          change (raw₂ i j).inChart e he (e y) = 0
          rw [compactCInfSmul_inChart_of_mem (e.map_source hye), e.left_inv hye]
          by_cases hk : y ∈ K₂
          · by_cases hl1 : f_inv.toFun y ∈ L₁
            · have hl2 : y ∉ L₂ := fun h ↦ hy ⟨⟨hk, hl1⟩, h⟩
              have h0 : P₂.func j y = 0 := by
                by_contra hne; exact hl2 ((P₂.supp_compact j).choose_spec.2.2 hne)
              rw [h0, mul_zero, Complex.ofReal_zero, zero_smul]
            · have h0 : P₁.func i (f_inv.toFun y) = 0 := by
                by_contra hne; exact hl1 ((P₁.supp_compact i).choose_spec.2.2 hne)
              rw [h0, zero_mul, Complex.ofReal_zero, zero_smul]
          · rw [hαK e he (e y) (e.map_source hye) (by rwa [e.left_inv hye]), smul_zero]⟩⟩
  have hsum_eval₁ : ∀ {ι : Type} (s : Finset ι) (g : ι → CompactCInfForm (Fin n → ℂ) M₁ (2 * n))
      (e : OpenPartialHomeomorph M₁ (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M₁) (w : Fin n → ℂ),
      (∑ i ∈ s, g i).val.inChart e he w = ∑ i ∈ s, (g i).val.inChart e he w := by
    intro ι s g e he w; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a).val.inChart e he w + (∑ x ∈ t, g x).val.inChart e he w = _; rw [ih]
  have hsum_eval₂ : ∀ {ι : Type} (s : Finset ι) (g : ι → CompactCInfForm (Fin n → ℂ) M₂ (2 * n))
      (e : OpenPartialHomeomorph M₂ (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M₂) (w : Fin n → ℂ),
      (∑ i ∈ s, g i).val.inChart e he w = ∑ i ∈ s, (g i).val.inChart e he w := by
    intro ι s g e he w; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a).val.inChart e he w + (∑ x ∈ t, g x).val.inChart e he w = _; rw [ih]
  have hfα_sum : fα = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count, piece₁ i j := by
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    rw [hsum_eval₁ Finset.univ (fun i ↦ ∑ j : Fin P₂.count, piece₁ i j) e he w]
    simp_rw [hsum_eval₁ Finset.univ (fun j ↦ piece₁ _ j) e he w]
    by_cases hw : w ∈ e.target
    · change fα.val.inChart e he w = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
        (raw₁ i j).inChart e he w
      simp_rw [raw₁, compactCInfSmul_inChart_of_mem hw, ← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ f.toFun ⁻¹' K₂
      · have hs : ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
            P₁.func i (e.symm w) * P₂.func j (f.toFun (e.symm w)) = 1 := by
          simp_rw [← Finset.mul_sum, P₂.sum_eq_one (f.toFun (e.symm w)) (P₂.subset_hood hmem),
            mul_one]
          exact P₁.sum_eq_one (e.symm w) (P₁.subset_hood hmem)
        rw [hs, Complex.ofReal_one, one_smul]; rfl
      · rw [hfαK e he w hw hmem, smul_zero]; exact hfαK e he w hw hmem
    · rw [fα.val.zero_outside e he w hw]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        (piece₁ i j).val.zero_outside e he w hw
  have hα_sum : α = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count, piece₂ i j := by
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    rw [hsum_eval₂ Finset.univ (fun i ↦ ∑ j : Fin P₂.count, piece₂ i j) e he w]
    simp_rw [hsum_eval₂ Finset.univ (fun j ↦ piece₂ _ j) e he w]
    by_cases hw : w ∈ e.target
    · change α.val.inChart e he w = ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
        (raw₂ i j).inChart e he w
      simp_rw [raw₂, compactCInfSmul_inChart_of_mem hw, ← Finset.sum_smul, ← Complex.ofReal_sum]
      by_cases hmem : e.symm w ∈ K₂
      · have hs : ∑ i : Fin P₁.count, ∑ j : Fin P₂.count,
            P₁.func i (f_inv.toFun (e.symm w)) * P₂.func j (e.symm w) = 1 := by
          simp_rw [← Finset.mul_sum, P₂.sum_eq_one (e.symm w) (P₂.subset_hood hmem), mul_one]
          exact P₁.sum_eq_one (f_inv.toFun (e.symm w)) (P₁.subset_hood
            (by change f.toFun (f_inv.toFun (e.symm w)) ∈ K₂; rwa [hright]))
        rw [hs, Complex.ofReal_one, one_smul]; rfl
      · rw [hαK e he w hw hmem, smul_zero]; exact hαK e he w hw hmem
    · rw [α.val.zero_outside e he w hw]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        (piece₂ i j).val.zero_outside e he w hw
  rw [hfα_sum, hα_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let e₁ := P₁.chart i
  let e₂ := P₂.chart j
  let he₁ := P₁.chart_mem i
  let he₂ := P₂.chart_mem j
  let L₁ := (P₁.supp_compact i).choose
  let L₂ := (P₂.supp_compact j).choose
  let K₁_ij : Set M₁ := (f.toFun ⁻¹' K₂) ∩ L₁ ∩ (f.toFun ⁻¹' L₂)
  let K₂_ij : Set M₂ := K₂ ∩ (f_inv.toFun ⁻¹' L₁) ∩ L₂
  have hK₁_ij : IsCompact K₁_ij :=
    (hK₁.inter_right (P₁.supp_compact i).choose_spec.1.isClosed).inter_right
      ((P₂.supp_compact j).choose_spec.1.isClosed.preimage f.continuous)
  have hK₂_ij : IsCompact K₂_ij :=
    (hK₂.inter_right ((P₁.supp_compact i).choose_spec.1.isClosed.preimage
      f_inv.continuous)).inter_right (P₂.supp_compact j).choose_spec.1.isClosed
  have hK₁_sub : K₁_ij ⊆ e₁.source := fun x hx ↦ (P₁.supp_compact i).choose_spec.2.1 hx.1.2
  have hK₂_sub : K₂_ij ⊆ e₂.source := fun y hy ↦ (P₂.supp_compact j).choose_spec.2.1 hy.2
  have hp1_van : ∀ (e : OpenPartialHomeomorph M₁ (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M₁)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K₁_ij → (piece₁ i j).val.inChart e he w = 0 :=
    fun e he w hw hnot ↦ by
      change (raw₁ i j).inChart e he w = 0
      rw [compactCInfSmul_inChart_of_mem hw]
      by_cases hk : e.symm w ∈ f.toFun ⁻¹' K₂
      · by_cases hl1 : e.symm w ∈ L₁
        · have hl2 : f.toFun (e.symm w) ∉ L₂ := fun h ↦ hnot ⟨⟨hk, hl1⟩, h⟩
          have hz : P₂.func j (f.toFun (e.symm w)) = 0 := by
            by_contra hne; exact hl2 ((P₂.supp_compact j).choose_spec.2.2 hne)
          rw [hz, mul_zero, Complex.ofReal_zero, zero_smul]
        · have hz : P₁.func i (e.symm w) = 0 := by
            by_contra hne; exact hl1 ((P₁.supp_compact i).choose_spec.2.2 hne)
          rw [hz, zero_mul, Complex.ofReal_zero, zero_smul]
      · rw [hfαK e he w hw hk, smul_zero]
  have hp2_van : ∀ (e : OpenPartialHomeomorph M₂ (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) M₂)
      (w : Fin n → ℂ), w ∈ e.target → e.symm w ∉ K₂_ij → (piece₂ i j).val.inChart e he w = 0 :=
    fun e he w hw hnot ↦ by
      change (raw₂ i j).inChart e he w = 0
      rw [compactCInfSmul_inChart_of_mem hw]
      by_cases hk : e.symm w ∈ K₂
      · by_cases hl1 : f_inv.toFun (e.symm w) ∈ L₁
        · have hl2 : e.symm w ∉ L₂ := fun h ↦ hnot ⟨⟨hk, hl1⟩, h⟩
          have hz : P₂.func j (e.symm w) = 0 := by
            by_contra hne; exact hl2 ((P₂.supp_compact j).choose_spec.2.2 hne)
          rw [hz, mul_zero, Complex.ofReal_zero, zero_smul]
        · have hz : P₁.func i (f_inv.toFun (e.symm w)) = 0 := by
            by_contra hne; exact hl1 ((P₁.supp_compact i).choose_spec.2.2 hne)
          rw [hz, zero_mul, Complex.ofReal_zero, zero_smul]
      · rw [hαK e he w hw hk, smul_zero]
  rw [compactManifoldIntegral_eq_chartIntegral_of_support_subset he₁ (piece₁ i j) hK₁_ij hK₁_sub
        hp1_van,
      compactManifoldIntegral_eq_chartIntegral_of_support_subset he₂ (piece₂ i j) hK₂_ij hK₂_sub
        hp2_van]
  dsimp only [chartIntegral]
  let Ω₁ : Set (Fin n → ℂ) := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
  let Ω₂ : Set (Fin n → ℂ) := e₂.target ∩ e₂.symm ⁻¹' (f_inv.toFun ⁻¹' e₁.source)
  have hΩ₁_open : IsOpen Ω₁ := e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
  have hΩ₂_open : IsOpen Ω₂ :=
    e₂.isOpen_inter_preimage_symm (e₁.open_source.preimage f_inv.continuous)
  let φ : (Fin n → ℂ) → (Fin n → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
  have hφ_img : φ '' Ω₁ = Ω₂ := by
    ext y; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨e₂.map_source hw2, ?_⟩
      change f_inv.toFun (e₂.symm (e₂ (f.toFun (e₁.symm w)))) ∈ e₁.source
      rw [e₂.left_inv hw2, hleft (e₁.symm w)]
      exact e₁.map_target hw1
    · rintro ⟨hy1, hy2⟩
      refine ⟨e₁ (f_inv.toFun (e₂.symm y)), ⟨e₁.map_source hy2, ?_⟩, ?_⟩
      · change f.toFun (e₁.symm (e₁ (f_inv.toFun (e₂.symm y)))) ∈ e₂.source
        rw [e₁.left_inv hy2, hright (e₂.symm y)]
        exact e₂.map_target hy1
      · change e₂ (f.toFun (e₁.symm (e₁ (f_inv.toFun (e₂.symm y))))) = y
        rw [e₁.left_inv hy2, hright (e₂.symm y), e₂.right_inv hy1]
  have hφ_inj : Set.InjOn φ Ω₁ := fun w₁ hw₁ w₂ hw₂ hEq ↦ by
    have h1 := congrArg (fun y ↦ e₁ (f_inv.toFun (e₂.symm y))) hEq
    change e₁ (f_inv.toFun (e₂.symm (e₂ (f.toFun (e₁.symm w₁))))) =
      e₁ (f_inv.toFun (e₂.symm (e₂ (f.toFun (e₁.symm w₂))))) at h1
    rw [e₂.left_inv hw₁.2, e₂.left_inv hw₂.2, hleft, hleft, e₁.right_inv hw₁.1,
      e₁.right_inv hw₂.1] at h1
    exact h1
  have hLHS_rest :
      (∫ w in e₁.target,
        ((cinfFormEquivReal n M₁ (2 * n)).symm (piece₁ i j).val).inChart e₁ he₁ w
          (stdRealBasis n)) =
      ∫ w in Ω₁,
        ((cinfFormEquivReal n M₁ (2 * n)).symm (piece₁ i j).val).inChart e₁ he₁ w
          (stdRealBasis n) := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (s := Ω₁) (t := e₁.target) e₁.open_target.measurableSet.nullMeasurableSet
      Set.inter_subset_left ?_
    filter_upwards with w hw
    have hnot : e₁.symm w ∉ K₁_ij := fun h ↦ hw.2 ⟨hw.1, (P₂.supp_compact j).choose_spec.2.1 h.2⟩
    change ((piece₁ i j).val.inChart e₁ he₁ w) (stdRealBasis n) = 0
    rw [hp1_van e₁ he₁ w hw.1 hnot]; rfl
  have hRHS_rest :
      (∫ y in e₂.target,
        ((cinfFormEquivReal n M₂ (2 * n)).symm (piece₂ i j).val).inChart e₂ he₂ y
          (stdRealBasis n)) =
      ∫ y in Ω₂,
        ((cinfFormEquivReal n M₂ (2 * n)).symm (piece₂ i j).val).inChart e₂ he₂ y
          (stdRealBasis n) := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (s := Ω₂) (t := e₂.target) e₂.open_target.measurableSet.nullMeasurableSet
      Set.inter_subset_left ?_
    filter_upwards with y hy
    have hnot : e₂.symm y ∉ K₂_ij := fun h ↦ hy.2 ⟨hy.1, (P₁.supp_compact i).choose_spec.2.1 h.1.2⟩
    change ((piece₂ i j).val.inChart e₂ he₂ y) (stdRealBasis n) = 0
    rw [hp2_van e₂ he₂ y hy.1 hnot]; rfl
  rw [hLHS_rest, hRHS_rest, ← hφ_img]
  have hfd_w : ∀ w ∈ Ω₁, HasFDerivWithinAt φ (fderiv ℝ φ w) Ω₁ w := fun w hw ↦
    ((f.contDiffOn_inCharts he₁ he₂).contDiffAt (hΩ₁_open.mem_nhds hw)).differentiableAt
      (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hΩ₁_open.measurableSet hfd_w hφ_inj]
  refine MeasureTheory.setIntegral_congr_fun hΩ₁_open.measurableSet fun w hw ↦ ?_
  have hφw_tgt : φ w ∈ e₂.target := e₂.map_source hw.2
  have hsym_φ : e₂.symm (φ w) = f.toFun (e₁.symm w) := e₂.left_inv hw.2
  change ((raw₁ i j).inChart e₁ he₁ w) (stdRealBasis n) =
    |(fderiv ℝ φ w).det| • ((raw₂ i j).inChart e₂ he₂ (φ w)) (stdRealBasis n)
  rw [compactCInfSmul_inChart_of_mem hw.1, compactCInfSmul_inChart_of_mem hφw_tgt,
    hsym_φ, hleft (e₁.symm w)]
  change ((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
      ((realCInfPullbackForm f (2 * n) α.val).inChart e₁ he₁ w (stdRealBasis n)) =
    |(fderiv ℝ φ w).det| •
      (((P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w)) : ℝ) : ℂ) *
        (α.val.inChart e₂ he₂ (φ w) (stdRealBasis n)))
  rw [realCInfPullbackForm_inChart_of_mem f α.val he₁ he₂ hw.1 hw.2]
  have hdet_eq : (α.val.inChart e₂ he₂ (φ w)).compContinuousLinearMap (fderiv ℝ φ w)
      (stdRealBasis n) = ((fderiv ℝ φ w).det) • (α.val.inChart e₂ he₂ (φ w) (stdRealBasis n)) := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have h := topAlt_compCLM_stdRealBasis (α.val.inChart e₂ he₂ (φ w)) (fderiv ℝ φ w)
    simpa [ContinuousLinearMap.det, Complex.real_smul] using h
  have hdiffC : DifferentiableAt ℂ φ w := hholo e₁ he₁ e₂ he₂ w hw.1 hw.2
  have hfd_eq : fderiv ℝ φ w = (fderiv ℂ φ w).restrictScalars ℝ :=
    (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdet_nn : 0 ≤ (fderiv ℝ φ w).det := by
    rw [ContinuousLinearMap.det, hfd_eq]
    exact det_restrictScalars_complex_nonneg (fderiv ℂ φ w).toLinearMap
  change ↑(P₁.func i (e₁.symm w) * P₂.func j (f.toFun (e₁.symm w))) *
      (((α.val.inChart e₂ he₂ (φ w)).compContinuousLinearMap (fderiv ℝ φ w))
        (stdRealBasis n)) = _
  rw [hdet_eq, abs_of_nonneg hdet_nn, Complex.real_smul, Complex.real_smul]
  ring

end SmoothLocusAtlasAndPullback

-- === SECTION 2: Cochain Compatibility Lemma and the p = 0 Case ===

section CocycleCompatibilityAndCodimZero

/-- **Universal Smooth-Singular Restriction Compatibility**:
on ANY open subset `W ≤ U₀ = X(ℂ) \ Z_sing(ℂ)`, restricting
`deRhamIso⁻¹ (1 ⊗ irreducibleCycleClass)` to `W` and mapping to smooth-singular cohomology agrees
identically with restricting `relativeRatToSmoothSingular (subvarietySmoothThomClass η hη)` along
`W ↪ U₀` and forgetting the relative subset! -/
theorem irreducibleCycleClass_smoothSingular_restrict_eq {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (W : Opens (ComplexPoints toSpecC))
    (hWU₀ : W ≤ subvarietySmoothAmbientOpen (d := d) toSpecC η) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let M := ComplexPoints toSpecC
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let Z_pts := subvarietyComplexPoints toSpecC η
    let x_X : CInfDeRhamCohomology d M (2 * p) :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
        (complexificationMap _ (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη))
    let τ_sm := relativeRatToSmoothSingular (Fin d → ℂ) U₀ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * p)
      (subvarietySmoothThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)
    realCInfDeRhamToSmoothSingular (Fin d → ℂ) W (2 * p)
        (realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W) (2 * p)
          (cinfDeRhamEquivReal d M (2 * p) x_X)) =
      ((SimplexFamilyMap.ofRealSmooth
          (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀)).pullbackCochainHom ℂ).cohom (2 * p)
        (((smoothSimplexFamily (Fin d → ℂ) U₀).relativePairSES ℂ
          (Subtype.val ⁻¹' Z_ptsᶜ)).i.cohom (2 * p) τ_sm) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro M U₀ Z_pts x_X τ_sm
  let xC : Complexification (RationalSingularCohomology (TopCat.of M) (2 * p)) :=
    complexificationMap _ (irreducibleCycleClass (d := d) (p := p) (toSpecC := toSpecC) η hη)
  have hxC_cmp : realSingularToSmoothSingular (Fin d → ℂ) M (2 * p) xC =
      realCInfDeRhamToSmoothSingular (Fin d → ℂ) M (2 * p)
        (cinfDeRhamEquivReal d M (2 * p) x_X) := by
    rw [realSingularToSmoothSingular_eq_complex d M (2 * p)]
    have hiso : smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p) x_X = xC :=
      (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).apply_symm_apply xC
    rw [← hiso]
    dsimp only [smoothProjective_deRhamIso, deRhamIsomorphism_of_goodCover]
    have hbij := singularToSmoothSingular_bijective_of_goodCover (2 * p)
      (exists_goodCover_smoothProjective (d := d) (toSpecC := toSpecC)).choose_spec.choose_spec
    exact (LinearEquiv.ofBijective (singularToSmoothSingular d M (2 * p)) hbij).apply_symm_apply
      (cinfDeRhamToSmoothSingular d M (2 * p) x_X)
  let iW := RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W
  rw [realCInfDeRhamToSmoothSingular_pullback iW (cinfDeRhamEquivReal d M (2 * p) x_X),
    ← hxC_cmp, ← realSingularToSmoothSingular_pullback iW xC]
  have hsm_eq : subvarietySmoothThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη =
      subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC) η hη
        (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη) := by
    dsimp only [subvarietyThomClass]
    exact ((subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC)
      η hη).apply_symm_apply _).symm
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (subvarietyThomClass (d := d) (p := p) (toSpecC := toSpecC) η hη)
  have hτ_eq : τ_sm = relativeRatToSmoothSingular (Fin d → ℂ) U₀ (Subtype.val ⁻¹' Z_ptsᶜ) (2 * p)
      (subvariety_excision_singularLocus_equiv (d := d) (p := p) (toSpecC := toSpecC) η hη
        (Submodule.Quotient.mk z)) := by
    dsimp only [τ_sm]; rw [hsm_eq, ← hz]
  rw [hτ_eq]
  have hxC_eq : xC = complexificationMap _ (contCohomEquivRationalSingular M (2 * p)
      (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom (2 * p)
        (Submodule.Quotient.mk z))) := by
    dsimp only [xC, irreducibleCycleClass]; rw [← hz]
  rw [hxC_eq]
  have hbc : LinearMap.baseChange ℂ
      (singularCohomologyPullback (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩) (2 * p))
      (complexificationMap _ (contCohomEquivRationalSingular M (2 * p)
        (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom (2 * p)
          (Submodule.Quotient.mk z)))) =
      (1 : ℂ) ⊗ₜ[ℚ]
        singularCohomologyPullback (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩) (2 * p)
          (contCohomEquivRationalSingular M (2 * p)
            (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom (2 * p)
              (Submodule.Quotient.mk z))) := rfl
  rw [hbc]
  have hpb_rat :
      singularCohomologyPullback (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩) (2 * p)
          (contCohomEquivRationalSingular M (2 * p)
            (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom (2 * p)
              (Submodule.Quotient.mk z))) =
        singularCohomologyEquivRational (TopCat.of W) (2 * p)
          (Submodule.Quotient.mk
            ⟨fun σ ↦ z.val.val
                ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩)).app
                  (op ⦋2 * p⦌) σ, trivial⟩,
              by
                change singularCoboundary (TopCat.of W) (2 * p) _ = 0
                funext σ
                have hdz : ((contSimplexFamily M).relativeCochainComplex ℚ Z_ptsᶜ).d (2 * p)
                    z.val = 0 := z.prop
                have h0 := congrFun (congrArg Subtype.val hdz)
                  ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩)).app
                    (op ⦋2 * p + 1⦌) σ, trivial⟩
                exact h0⟩) := by
    change singularCohomologyPullback (TopCat.ofHom ⟨iW.toFun, iW.continuous⟩) (2 * p)
        (singularCohomologyEquivRational (TopCat.of M) (2 * p)
          ((singularCohomologyGroupEquivFamily M (2 * p)).symm
            (((contSimplexFamily M).relativePairSES ℚ Z_ptsᶜ).i.cohom (2 * p)
              (Submodule.Quotient.mk z)))) = _
    rw [← singularCohomologyEquivRational_pullback]
    congr 1
  rw [hpb_rat, realSingularToSmoothSingular_mk]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; funext σ
  simp only [one_smul]
  refine congrArg (fun a : ℚ ↦ (a : ℂ)) (congrArg z.val.val (Subtype.ext ?_))
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋2 * p⦌)).injective
  ext1 t; rfl

/-- Helper: wedging a constant `0`-form on the left scales any `k`-form up to `finCongr`. -/
private lemma altWedge_constOfIsEmpty_left {d k : ℕ} (c : ℂ)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c) α =
      altDomCast (Nat.zero_add k).symm (c • α) := by
  ext u
  rw [altDomCast_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hperm := altWedge_eq_perm_sum
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c) α u
  have hsum : ∑ σ : Equiv.Perm (Fin (0 + k)),
      ((Equiv.Perm.sign σ : ℤ) •
        ((ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c)
          (fun i : Fin 0 ↦ u (σ (Fin.castAdd k i))) *
        α (fun j : Fin k ↦ u (σ (Fin.natAdd 0 j))))) =
      ((Nat.factorial k : ℂ) * (c * α (u ∘ finCongr (Nat.zero_add k).symm))) := by
    have hterm : ∀ σ : Equiv.Perm (Fin (0 + k)),
        ((Equiv.Perm.sign σ : ℤ) •
          ((ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c)
            (fun i : Fin 0 ↦ u (σ (Fin.castAdd k i))) *
          α (fun j : Fin k ↦ u (σ (Fin.natAdd 0 j))))) =
        c * α (u ∘ finCongr (Nat.zero_add k).symm) := fun σ ↦ by
      let σ' : Equiv.Perm (Fin k) := Equiv.permCongr (finCongr (Nat.zero_add k)) σ
      have harg : (fun j : Fin k ↦ u (σ (Fin.natAdd 0 j))) =
          (u ∘ finCongr (Nat.zero_add k).symm) ∘ σ' := by
        funext j; dsimp [σ']; congr 1; apply Fin.ext; simp
      have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ :=
        Equiv.Perm.sign_permCongr (finCongr (Nat.zero_add k)) σ
      have hmp : α ((u ∘ finCongr (Nat.zero_add k).symm) ∘ σ') =
          (Equiv.Perm.sign σ' : ℤ) • α (u ∘ finCongr (Nat.zero_add k).symm) :=
        α.toAlternatingMap.map_perm (u ∘ finCongr (Nat.zero_add k).symm) σ'
      change (Equiv.Perm.sign σ : ℤ) • (c * α (fun j : Fin k ↦ u (σ (Fin.natAdd 0 j)))) = _
      rw [harg, hmp, hsign, mul_smul_comm, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_zsmul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, Nat.zero_add]
  have hfac : ((Nat.factorial 0 * Nat.factorial k : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero 0) (Nat.factorial_ne_zero k))
  apply mul_left_cancel₀ hfac
  rw [hperm, hsum, Nat.factorial_zero, one_mul]

/-- Helper: holomorphic chart-compatibility of `Z_reg(ℂ) → U_Z` in codimension `0`. -/
private lemma subvarietySmooth_codZero_holo {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((0 : ℕ) : ℕ∞))
    (U_Z : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hUZ : (U_Z : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      Set.ofPred fun y ↦ y.val ∈ subvarietyComplexPoints toSpecC η) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d 0 toSpecC η hη
    letI := subvarietySmoothIsManifold d 0 toSpecC η hη
    letI := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
    let g : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) Zreg U_Z :=
      RealSmoothMap.codRestrictOpens
        (subvarietySmoothInclusion (d := d) (p := 0) (toSpecC := toSpecC) η hη) U_Z
        (fun y ↦ by rw [← SetLike.mem_coe, hUZ]; exact y.prop.1)
    ∀ (e₁ : OpenPartialHomeomorph Zreg (Fin d → ℂ)) (_he₁ : e₁ ∈ atlas (Fin d → ℂ) Zreg)
      (e₂ : OpenPartialHomeomorph U_Z (Fin d → ℂ)) (_he₂ : e₂ ∈ atlas (Fin d → ℂ) U_Z)
      (w : Fin d → ℂ), w ∈ e₁.target → g.toFun (e₁.symm w) ∈ e₂.source →
        DifferentiableAt ℂ (e₂ ∘ g.toFun ∘ e₁.symm) w := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d 0 toSpecC η hη
  let _ := subvarietySmoothIsManifold d 0 toSpecC η hη
  let _ := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro Zreg g e₁ he₁ e₂ he₂ w hw hsrc
  rcases he₁ with ⟨z₀, Φ, rfl⟩
  have hw_ball : w ∈ Metric.ball (0 : Fin d → ℂ) Φ.r₁ := hw
  have hwtgt : (w, (0 : Fin 0 → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target := by
    rw [Φ.target_eq]; exact ⟨hw_ball, Metric.mem_ball_self Φ.hr₂⟩
  let x := (subvarietySmoothTangentialChart z₀.prop Φ).symm w
  have hgx : g.toFun x ∈ e₂.source := hsrc
  let eM := chartAt (Fin d → ℂ) x.val
  let eU₀ := eM.subtypeRestr ⟨(g.toFun x).val⟩
  let eUZ := eU₀.subtypeRestr ⟨g.toFun x⟩
  have hmd_inv : ContMDiffAt (𝓘(ℂ, (Fin (d - 0) → ℂ) × (Fin 0 → ℂ))) (𝓘(ℂ, Fin d → ℂ)) ω
      Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin 0 → ℂ)) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hwtgt)
  have hsym_w : Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin 0 → ℂ)) = x.val :=
    (subvarietySmoothTangentialChart_symm_val z₀.prop Φ hw_ball).symm
  have hcd1 : ContDiffAt ℂ ω (fun u : Fin d → ℂ ↦
      eM (Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin 0 → ℂ)))) w := by
    have h1 := (contMDiffAt_iff.mp hmd_inv).2
    rw [hsym_w] at h1
    have h2 : ContDiffAt ℂ ω (eM ∘ Φ.toOpenPartialHomeomorph.symm) (w, (0 : Fin 0 → ℂ)) := by
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
        id_eq, contDiffWithinAt_univ] using h1
    exact ContDiffAt.comp (g := eM ∘ Φ.toOpenPartialHomeomorph.symm)
      (f := fun u : Fin d → ℂ ↦ (u, (0 : Fin 0 → ℂ))) w h2
      (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : Fin 0 → ℂ))))
  have htr2 : ContDiffAt ℂ ω (eUZ.symm.trans e₂) (eUZ (g.toFun x)) := by
    have hmem : eUZ.symm.trans e₂ ∈ contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ)) :=
      StructureGroupoid.compatible (contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ)))
        (chart_mem_atlas _ (g.toFun x)) he₂
    have hcdOn : ContDiffOn ℂ ω (eUZ.symm.trans e₂) (eUZ.symm.trans e₂).source := by
      simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
        Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
    exact hcdOn.contDiffAt ((eUZ.symm.trans e₂).open_source.mem_nhds
      ⟨eUZ.map_source (mem_chart_source _ (g.toFun x)), by
        change eUZ.symm (eUZ (g.toFun x)) ∈ e₂.source
        rw [eUZ.left_inv (mem_chart_source _ (g.toFun x))]; exact hgx⟩)
  have hpt : eM (Φ.toOpenPartialHomeomorph.symm (w, (0 : Fin 0 → ℂ))) = eUZ (g.toFun x) := by
    rw [hsym_w]; rfl
  have hcomp := ContDiffAt.comp (g := (eUZ.symm.trans e₂ : (Fin d → ℂ) → Fin d → ℂ)) w
    (hpt.symm ▸ htr2) hcd1
  have hopenN : IsOpen (Metric.ball (0 : Fin d → ℂ) Φ.r₁ ∩
      (subvarietySmoothTangentialChart z₀.prop Φ).symm ⁻¹' (g.toFun ⁻¹' eUZ.source)) :=
    (subvarietySmoothTangentialChart z₀.prop Φ).isOpen_inter_preimage_symm
      (eUZ.open_source.preimage g.continuous)
  have hmem_eUZ :
      w ∈ (subvarietySmoothTangentialChart z₀.prop Φ).symm ⁻¹' (g.toFun ⁻¹' eUZ.source) :=
    mem_chart_source (Fin d → ℂ) (g.toFun x)
  have hev : (e₂ ∘ g.toFun ∘ (subvarietySmoothTangentialChart z₀.prop Φ).symm) =ᶠ[𝓝 w]
      ((eUZ.symm.trans e₂) ∘ fun u ↦
        eM (Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin 0 → ℂ)))) := by
    filter_upwards [hopenN.mem_nhds ⟨hw_ball, hmem_eUZ⟩] with u hu
    have hu_val : ((subvarietySmoothTangentialChart z₀.prop Φ).symm u).val =
        Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin 0 → ℂ)) :=
      subvarietySmoothTangentialChart_symm_val z₀.prop Φ hu.1
    change e₂ (g.toFun ((subvarietySmoothTangentialChart z₀.prop Φ).symm u)) =
      e₂ (eUZ.symm (eM (Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin 0 → ℂ)))))
    rw [← hu_val]
    have heq_e : eM ((subvarietySmoothTangentialChart z₀.prop Φ).symm u).val =
        eUZ (g.toFun ((subvarietySmoothTangentialChart z₀.prop Φ).symm u)) := rfl
    rw [heq_e, eUZ.left_inv hu.2]
  exact (hcomp.congr_of_eventuallyEq hev).differentiableAt (by simp)

/-- Helper: in codimension `0`, integrating the `Z_reg`-clopen-indicator wedge `χβ` over `U₀`
equals integrating `ι_{Z_reg}^* β₀'` over `Z_reg(ℂ)`. -/
private lemma integral_chiZ_wedge_eq_pullback_codZero {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((0 : ℕ) : ℕ∞))
    (U_Z : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hUZ : (U_Z : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      Set.ofPred fun y ↦ y.val ∈ subvarietyComplexPoints toSpecC η)
    (hZ_closed : IsClosed (U_Z : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d 0 toSpecC η hη
    letI := subvarietySmoothIsManifold d 0 toSpecC η hη
    letI := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    ∀ (indZ : U₀ → ℂ)
      (_hind_one : ∀ y : U₀, y.val ∈ subvarietyComplexPoints toSpecC η → indZ y = 1)
      (_hind_zero : ∀ y : U₀, y.val ∉ subvarietyComplexPoints toSpecC η → indZ y = 0)
      (β₀' χβ : CompactCInfForm (Fin d → ℂ) U₀ (2 * d)),
      (∀ (eU : OpenPartialHomeomorph U₀ (Fin d → ℂ)) (heU : eU ∈ atlas (Fin d → ℂ) U₀)
        (w : Fin d → ℂ), w ∈ eU.target →
        χβ.val.inChart eU heU w = indZ (eU.symm w) • β₀'.val.inChart eU heU w) →
      compactManifoldIntegral d U₀ χβ =
        compactManifoldIntegral (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (subvarietySmoothPullbackCompactForm η hη (2 * d) β₀') := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d 0 toSpecC η hη
  let _ := subvarietySmoothIsManifold d 0 toSpecC η hη
  let _ := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro U₀ indZ hind_one hind_zero β₀' χβ hχβ_inChart
  let Z_pts := subvarietyComplexPoints toSpecC η
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  obtain ⟨K_U, hKU_comp, hβ₀_supp⟩ := β₀'.prop
  have hχβ_supp : ∀ y ∉ K_U ∩ (U_Z : Set U₀), ∀ (eU : OpenPartialHomeomorph U₀ (Fin d → ℂ))
      (heU : eU ∈ atlas (Fin d → ℂ) U₀), y ∈ eU.source → χβ.val.inChart eU heU (eU y) = 0 := by
    intro y hy eU heU hyU
    rw [hχβ_inChart eU heU (eU y) (eU.map_source hyU), eU.left_inv hyU]
    by_cases hk : y ∈ K_U
    · have hnz : y.val ∉ Z_pts := fun h ↦ hy ⟨hk, by rw [hUZ]; exact h⟩
      rw [hind_zero y hnz, zero_smul]
    · rw [hβ₀_supp y hk eU heU hyU, smul_zero]
  let χβ_UZ : CompactCInfForm (Fin d → ℂ) U_Z (2 * d) :=
    restrictCompactCInfForm U_Z χβ.val (hKU_comp.inter_right hZ_closed)
      Set.inter_subset_right hχβ_supp
  have hχβ_ext : compactCInfExtendByZeroForm (Fin d → ℂ) U_Z (2 * d) χβ_UZ = χβ :=
    Subtype.ext (extendByZero_restrictCompactCInfForm U_Z χβ.val
      (hKU_comp.inter_right hZ_closed) Set.inter_subset_right hχβ_supp)
  have hInt_UZ : compactManifoldIntegral d U₀ χβ = compactManifoldIntegral d U_Z χβ_UZ := by
    rw [← hχβ_ext, compactManifoldIntegral_extendByZero U_Z]
  rw [hInt_UZ]
  have hUZ_mem : ∀ y : U_Z, y.val.val ∈ Z_pts := fun y ↦ by
    have h : y.val ∈ (U_Z : Set U₀) := y.prop; rw [hUZ] at h; exact h
  let gInvFun : U_Z → Zreg := fun y ↦ ⟨y.val.val, hUZ_mem y, y.val.prop⟩
  let g : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) Zreg U_Z :=
    RealSmoothMap.codRestrictOpens
      (subvarietySmoothInclusion (d := d) (p := 0) (toSpecC := toSpecC) η hη) U_Z
      (fun y ↦ by rw [← SetLike.mem_coe, hUZ]; exact y.prop.1)
  let g_inv : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_Z Zreg :=
    RealSmoothMap.ofLocalChart gInvFun
      (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) fun y ↦ by
        let z : Zreg := gInvFun y
        let Φ := Classical.choice (exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0)
          η hη z.val z.prop)
        let eM := chartAt (Fin d → ℂ) z.val
        let eU₀ := eM.subtypeRestr ⟨y.val⟩
        let eUZ := eU₀.subtypeRestr ⟨y⟩
        let eZ := subvarietySmoothTangentialChart z.prop Φ
        have hgy_src : gInvFun y ∈ eZ.source := by
          rw [subvarietySmoothTangentialChart_source]; exact Φ.mem_source
        refine ⟨eUZ, chart_mem_atlas _ y, eZ, ⟨z, Φ, rfl⟩, mem_chart_source _ y, hgy_src, ?_⟩
        have hmd : ContMDiffAt (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, (Fin (d - 0) → ℂ) × (Fin 0 → ℂ))) ω
            Φ.toOpenPartialHomeomorph z.val :=
          Φ.contMDiffOn_toFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_source.mem_nhds
            Φ.mem_source)
        have hcd : ContDiffAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ eM.symm) (eM z.val) := by
          have h1 := (contMDiffAt_iff.mp hmd).2
          simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
            OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
            id_eq, contDiffWithinAt_univ] using h1
        have hcd_r : ContDiffAt ℝ ∞ (fun w ↦ (Φ.toOpenPartialHomeomorph (eM.symm w)).1)
            (eUZ y) :=
          ((contDiffAt_fst.comp (g := Prod.fst) _ hcd).restrict_scalars ℝ).of_le (by simp)
        have hev : (eZ ∘ gInvFun ∘ eUZ.symm) =ᶠ[𝓝 (eUZ y)]
            (fun w ↦ (Φ.toOpenPartialHomeomorph (eM.symm w)).1) := by
          filter_upwards [eUZ.open_target.mem_nhds (eUZ.map_source (mem_chart_source _ y))]
            with w hw
          have h1 : (eUZ.symm w).val = eU₀.symm w := eU₀.subtypeRestr_symm_apply ⟨y⟩ hw
          have h2 : (eU₀.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨y.val⟩ hw.1
          change (Φ.toOpenPartialHomeomorph (gInvFun (eUZ.symm w)).val).1 = _
          dsimp only [gInvFun]; rw [h1, h2]
        exact hcd_r.congr_of_eventuallyEq hev
  have hholo_g := subvarietySmooth_codZero_holo η hη U_Z hUZ
  have hbiholo := compactManifoldIntegral_pullback_eq_of_biholomorphism g g_inv
    (fun _ ↦ rfl) (fun _ ↦ rfl) hholo_g χβ_UZ
  rw [← hbiholo]
  change compactManifoldIntegral d Zreg _ =
    compactManifoldIntegral d Zreg (subvarietySmoothPullbackCompactForm η hη (2 * d) β₀')
  congr 1
  apply Subtype.ext; apply RealCInfForm.ext; intro eZ heZ w
  by_cases hw : w ∈ eZ.target
  · let y : U_Z := g.toFun (eZ.symm w)
    let eU₀ := chartAt (Fin d → ℂ) y.val
    let eUZ := eU₀.subtypeRestr ⟨y⟩
    have heU₀ : eU₀ ∈ atlas (Fin d → ℂ) U₀ := chart_mem_atlas _ _
    have heUZ : eUZ ∈ atlas (Fin d → ℂ) U_Z := chart_mem_atlas _ _
    have hy_src : y ∈ eUZ.source := mem_chart_source _ y
    have hy_tgt : eUZ y ∈ eUZ.target := eUZ.map_source hy_src
    let ι₀ := subvarietySmoothInclusion (d := d) (p := 0) (toSpecC := toSpecC) η hη
    change (realCInfPullbackForm g (2 * d) χβ_UZ.val).inChart eZ heZ w =
      (realCInfPullbackForm ι₀ (2 * d) β₀'.val).inChart eZ heZ w
    rw [realCInfPullbackForm_inChart_of_mem g χβ_UZ.val heZ heUZ hw hy_src,
      realCInfPullbackForm_inChart_of_mem ι₀ β₀'.val heZ heU₀ hw (mem_chart_source _ _)]
    have hpb_UZ := realCInfPullbackForm_inChart_of_mem
      (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_Z) χβ.val heUZ heU₀ hy_tgt
      (by rw [eUZ.left_inv hy_src]; exact mem_chart_source _ _)
    have hev_id : (eU₀ ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_Z).toFun ∘ eUZ.symm)
        =ᶠ[𝓝 (eUZ y)] _root_.id := by
      filter_upwards [eUZ.open_target.mem_nhds hy_tgt] with z hz; exact eUZ.right_inv hz
    rw [hev_id.fderiv_eq, fderiv_id, eUZ.left_inv hy_src] at hpb_UZ
    have hUZ_eq : χβ_UZ.val.inChart eUZ heUZ (eUZ y) =
        β₀'.val.inChart eU₀ heU₀ (eU₀ (ι₀.toFun (eZ.symm w))) := by
      have h1 : χβ_UZ.val.inChart eUZ heUZ (eUZ y) = χβ.val.inChart eU₀ heU₀ (eU₀ y.val) := by
        ext v; exact congrArg (fun f ↦ f v) hpb_UZ
      have h2 := hχβ_inChart eU₀ heU₀ (eU₀ y.val) (eU₀.map_source (mem_chart_source _ _))
      rw [eU₀.left_inv (mem_chart_source _ _), hind_one y.val (hUZ_mem y), one_smul] at h2
      exact h1.trans h2
    have hmap_eq : (eUZ ∘ g.toFun ∘ eZ.symm) = (eU₀ ∘ ι₀.toFun ∘ eZ.symm) := funext fun _ ↦ rfl
    exact congrArg₂ ContinuousAlternatingMap.compContinuousLinearMap hUZ_eq
      (congrArg (fun F ↦ fderiv ℝ F w) hmap_eq)
  · rw [(realCInfPullbackForm g (2 * d) χβ_UZ.val).zero_outside eZ heZ w hw,
      (subvarietySmoothPullbackCompactForm η hη (2 * d) β₀').val.zero_outside eZ heZ w hw]

/-- **Exact Compact-Support Pairing Identity (`p = 0` Case)**:
when `Order.coheight η = 0`, `Z_reg(ℂ)` is a clopen complex `d`-submanifold of `U₀`, and for every
`β ∈ H^{2d}_{c,dR}(U₀, ℂ)`, `⟨cl_0([Z]), [ext₀ β]⟩_X = ∫_{Z_reg} ι_{Z_reg}^* β`! -/
theorem irreducibleCycleClass_pairing_compactSupport_zero {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((0 : ℕ) : ℕ∞))
    (β : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfDeRhamCohomology (Fin d → ℂ)
        (subvarietySmoothAmbientOpen (d := d) toSpecC η) (2 * (d - 0))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d 0 toSpecC η hη
    letI := subvarietySmoothIsManifold d 0 toSpecC η hη
    letI := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let M := ComplexPoints toSpecC
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    deRhamPoincarePairing d M (by omega : 2 * 0 ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * 0)).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC)
            η hη)))
        ((cinfDeRhamEquivReal d M (2 * d - 2 * 0)).symm
          (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * 0)
            (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * 0) β))) =
      compactDeRhamTraceTop (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactCohom η hη (2 * (d - 0)) β) := by
  classical
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d 0 toSpecC η hη
  let _ := subvarietySmoothIsManifold d 0 toSpecC η hη
  let _ := isManifold_real_infty (d - 0) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro M U₀
  let Z_pts := subvarietyComplexPoints toSpecC η
  let x_X : CInfDeRhamCohomology d M 0 :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) 0).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := 0) (toSpecC := toSpecC) η hη))
  have hZ_open : IsOpen (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    have hy_sm : y.val ∈ subvarietySmoothComplexPoints (toSpecC := toSpecC) η := ⟨hy, y.prop⟩
    obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := 0) η hη y.val hy_sm
    refine ⟨Subtype.val ⁻¹' Φ.toOpenPartialHomeomorph.source, fun y' hy' ↦ ?_,
      Φ.toOpenPartialHomeomorph.open_source.preimage continuous_subtypeVal, Φ.mem_source⟩
    exact (Φ.mem_subvariety_iff y'.val hy').mpr (Subsingleton.elim _ _)
  have hZ_closed : IsClosed (Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts) :=
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage continuous_subtypeVal
  let U_Z : Opens U₀ := ⟨Set.ofPred fun y : U₀ ↦ y.val ∈ Z_pts, hZ_open⟩
  let A₀ : Opens U₀ := ⟨Subtype.val ⁻¹' Z_ptsᶜ,
    (isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isOpen_compl.preimage
      continuous_subtypeVal⟩
  let indZ : U₀ → ℂ := fun y ↦ if y.val ∈ Z_pts then 1 else 0
  let const0 (c : ℂ) : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) c
  let χ_Z : RealCInfForm (Fin d → ℂ) U₀ 0 :=
    { inChart := fun e _ w ↦ if w ∈ e.target then const0 (indZ (e.symm w)) else 0
      zero_outside := fun _ _ _ hw ↦ by simp [hw]
      contDiffOn := fun e _ w hw ↦ by
        by_cases hy : (e.symm w).val ∈ Z_pts
        · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (U_Z : Set U₀)) :=
            e.isOpen_inter_preimage_symm hZ_open
          have hev : (fun z ↦ if z ∈ e.target then const0 (indZ (e.symm z)) else 0) =ᶠ[𝓝 w]
              fun _ ↦ const0 1 := by
            filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
            have hzZ : (e.symm z).val ∈ Z_pts := hz.2
            simp only [hz.1, ↓reduceIte, indZ, hzZ]
          exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
        · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (A₀ : Set U₀)) :=
            e.isOpen_inter_preimage_symm A₀.isOpen
          have hev : (fun z ↦ if z ∈ e.target then const0 (indZ (e.symm z)) else 0) =ᶠ[𝓝 w]
              fun _ ↦ 0 := by
            filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
            have hnz : (e.symm z).val ∉ Z_pts := hz.2
            simp only [hz.1, ↓reduceIte, indZ, hnz]; ext _; rfl
          exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
      pullback_compat := fun e₁ _ e₂ _ w hw ↦ by
        have hw1 : w ∈ e₁.target := hw.1
        have hw2 : (e₁.symm.trans e₂) w ∈ e₂.target := e₂.map_source hw.2
        have hsym : e₂.symm ((e₁.symm.trans e₂) w) = e₁.symm w := e₂.left_inv hw.2
        simp only [hw1, hw2, ↓reduceIte]; rw [hsym]; ext _; rfl }
  have hχ_closed : realCInfExtDeriv (Fin d → ℂ) U₀ 0 χ_Z = 0 := by
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [realCInfExtDeriv_inChart_of_mem χ_Z e he hw]
      by_cases hy : (e.symm w).val ∈ Z_pts
      · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (U_Z : Set U₀)) :=
          e.isOpen_inter_preimage_symm hZ_open
        have hev : χ_Z.inChart e he =ᶠ[𝓝 w] fun _ ↦ const0 1 := by
          filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
          have hzZ : (e.symm z).val ∈ Z_pts := hz.2
          change (if z ∈ e.target then const0 (indZ (e.symm z)) else 0) = const0 1
          simp only [hz.1, ↓reduceIte, indZ, hzZ]
        rw [hev.extDeriv_eq]; ext v
        rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, fderiv_const_apply]
        simp
      · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (A₀ : Set U₀)) :=
          e.isOpen_inter_preimage_symm A₀.isOpen
        have hev : χ_Z.inChart e he =ᶠ[𝓝 w] fun _ ↦ 0 := by
          filter_upwards [hopen.mem_nhds ⟨hw, hy⟩] with z hz
          have hnz : (e.symm z).val ∉ Z_pts := hz.2
          change (if z ∈ e.target then const0 (indZ (e.symm z)) else 0) = 0
          simp only [hz.1, ↓reduceIte, indZ, hnz]; ext _; rfl
        rw [hev.extDeriv_eq]; ext v
        rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, fderiv_const_apply]
        simp
    · rw [(realCInfExtDeriv (Fin d → ℂ) U₀ 0 χ_Z).zero_outside e he w hw]; rfl
  have hχ_sm :
      realCInfDeRhamToSmoothSingular (Fin d → ℂ) U₀ 0 (realCInfDeRhamClass χ_Z hχ_closed) =
        ((smoothSimplexFamily (Fin d → ℂ) U₀).relativePairSES ℂ
          (Subtype.val ⁻¹' Z_ptsᶜ)).i.cohom 0
          (relativeRatToSmoothSingular (Fin d → ℂ) U₀ (Subtype.val ⁻¹' Z_ptsᶜ) 0
            (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη)) := by
    have hcov0 : U_Z ⊔ A₀ = ⊤ := by
      apply Opens.ext; ext y
      simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
      exact em (y.val ∈ Z_pts)
    have hEmpty : IsEmpty (U_Z ⊓ A₀ : Opens U₀) := ⟨fun p ↦ p.prop.2 p.prop.1⟩
    let one_Z : ((contSimplexFamily U₀).restrictOpens U_Z).RelativeCohomology ℚ
        (Subtype.val ⁻¹' (A₀ : Set U₀)) 0 :=
      Submodule.Quotient.mk ⟨⟨fun _ ↦ 1, fun σ hσ ↦ by
        obtain ⟨q, hq⟩ := (((contSimplexFamily U₀).restrictOpens U_Z).simplexRange_nonempty σ)
        exact ((hσ hq) q.prop).elim⟩, by
        apply Subtype.ext; funext σ
        change ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) * 1 = 0
        rw [Fin.sum_univ_two]; norm_num⟩
    have hspec :
        (contSimplexFamily U₀).openPullbackRelative ℚ U_Z (A₀ : Set U₀) 0
            (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) = one_Z ∧
          (contSimplexFamily U₀).openPullbackRelative ℚ A₀ (A₀ : Set U₀) 0
            (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη) = 0 := by
      have hss : Subsingleton
          (((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).RelativeCohomology ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀)) 0) :=
        ((contSimplexFamily U₀).restrictOpens (U_Z ⊓ A₀)).relativeCohomology_subsingleton_isEmpty
          ℚ _ 0
      simpa only [subvarietySmoothThomClass] using
        ((contSimplexFamily U₀).relativeOpenMV_gluing ℚ hcov0 A₀ 0 (fun _ hm ↦ nomatch hm)
          one_Z 0 (Subsingleton.elim _ _)).choose_spec.1
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (subvarietySmoothThomClass (d := d) (p := 0) (toSpecC := toSpecC) η hη)
    rw [← hz] at hspec ⊢
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; funext σ
    let y₀ : U₀ := (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val)
      (simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩)
    have hLHS_pt : realCInfSimplexIntegral (Fin d → ℂ) U₀ 0 σ χ_Z = indZ y₀ := by
      obtain ⟨U_σ, g_σ, hUσ, hsubσ, hg_cont, hagree, hg_cd⟩ := σ.prop
      rw [realCInfSimplexIntegral_eq_of_ext σ hUσ hsubσ hg_cont hagree hg_cd χ_Z]
      have h0Δ : (0 : Fin 0 → ℝ) ∈ stdEuclideanSimplex 0 := ⟨fun j ↦ j.elim0, by simp⟩
      have hg0 : g_σ 0 = y₀ := hagree 0 h0Δ
      let e := chartAt (Fin d → ℂ) y₀
      have he : e ∈ atlas (Fin d → ℂ) U₀ := chart_mem_atlas _ _
      have hy_src : g_σ 0 ∈ e.source := hg0 ▸ mem_chart_source _ _
      dsimp only [euclideanSimplexIntegral]
      rw [realPullbackAlongSmoothMap_chart_indep hUσ hg_cont hg_cd χ_Z he (hsubσ h0Δ) hy_src, hg0]
      change ((if e y₀ ∈ e.target then const0 (indZ (e.symm (e y₀))) else 0).compContinuousLinearMap
        _) _ = indZ y₀
      have hmem_t : e y₀ ∈ e.target := e.map_source (mem_chart_source _ _)
      simp only [hmem_t, ↓reduceIte]
      rw [e.left_inv (mem_chart_source _ _)]; rfl
    change realCInfSimplexIntegral (Fin d → ℂ) U₀ 0 σ χ_Z = (z.val.val ⟨σ.val, trivial⟩ : ℂ)
    rw [hLHS_pt]
    by_cases hy : y₀.val ∈ Z_pts
    · have hσ_UZ : (contSimplexFamily U₀).simplexRange ⟨σ.val, trivial⟩ ⊆ (U_Z : Set U₀) := by
        rintro _ ⟨t, rfl⟩
        have ht : t = simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩ := Subsingleton.elim _ _
        rw [ht]; exact hy
      let σZ : ((contSimplexFamily U₀).restrictOpens U_Z).Simplex 0 :=
        ⟨(TopCat.toSSetObjEquiv (TopCat.of U_Z) (op ⦋0⦌)).symm
          ⟨fun t ↦ ⟨(TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val) t,
            hσ_UZ ⟨t, rfl⟩⟩, Continuous.subtype_mk
              ((TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌) σ.val).continuous) _⟩, trivial⟩
      have hz1 : z.val.val ⟨σ.val, trivial⟩ = 1 := by
        have hsub0 : _ ∈ (((contSimplexFamily U₀).restrictOpens U_Z).relativeCochainComplex ℚ
            (Subtype.val ⁻¹' (A₀ : Set U₀))).B 0 := (Submodule.Quotient.eq _).mp hspec.1
        rw [SimpleCochainComplex.B, Submodule.mem_bot, sub_eq_zero] at hsub0
        have h2 : z.val.val ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U_Z → U₀),
            continuous_subtypeVal⟩)).app (op ⦋0⦌) σZ.val, trivial⟩ = 1 :=
          congrFun (congrArg (fun c ↦ c.val.val) hsub0) σZ
        have hσ_eq : (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U_Z → U₀),
            continuous_subtypeVal⟩)).app (op ⦋0⦌) σZ.val, trivial⟩ :
            (contSimplexFamily U₀).Simplex 0) = ⟨σ.val, trivial⟩ := by
          apply Subtype.ext
          apply (TopCat.toSSetObjEquiv (TopCat.of U₀) (op ⦋0⦌)).injective
          ext1 t
          change ((TopCat.toSSetObjEquiv (TopCat.of U_Z) (op ⦋0⦌) σZ.val) t).val = _
          simp only [σZ, Equiv.apply_symm_apply]; rfl
        rwa [hσ_eq] at h2
      rw [hz1, Rat.cast_one]; simp [indZ, hy]
    · have hσ_A₀ : (contSimplexFamily U₀).simplexRange ⟨σ.val, trivial⟩ ⊆ (A₀ : Set U₀) := by
        rintro _ ⟨t, rfl⟩
        have ht : t = simplexEmbedToStd 0 ⟨0, ⟨fun j ↦ j.elim0, by simp⟩⟩ := Subsingleton.elim _ _
        rw [ht]; exact hy
      have hz0 : z.val.val ⟨σ.val, trivial⟩ = 0 := z.val.prop ⟨σ.val, trivial⟩ hσ_A₀
      rw [hz0, Rat.cast_zero]; simp [indZ, hy]
  obtain ⟨⟨β₀, hβ₀_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  let β₀' : CompactCInfForm (Fin d → ℂ) U₀ (2 * d) := β₀
  obtain ⟨K_U, hKU_comp, hβ₀_supp⟩ := β₀'.prop
  let K : Set M := Subtype.val '' K_U
  have hK_comp : IsCompact K := hKU_comp.image continuous_subtypeVal
  have hK_sub : K ⊆ (U₀ : Set M) := by rintro _ ⟨y, _, rfl⟩; exact y.prop
  obtain ⟨r, B, hKW, hWU₀, hcc⟩ :=
    exists_finiteChartConvexUnion_of_isCompact_subset (d := d) (toSpecC := toSpecC)
      U₀ hK_comp hK_sub
  let W : Opens M := Finset.univ.sup B
  have hgoodW : IsGoodCover (Fin d → ℂ) r (fun i : Fin r ↦
      (⟨Subtype.val ⁻¹' (B i : Set M), (B i).isOpen.preimage continuous_subtypeVal⟩ : Opens W)) :=
    isGoodCover_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have : SigmaCompactSpace W :=
    sigmaCompactSpace_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have hbijW := realCInfDeRhamToSmoothSingular_bijective_of_goodCover hgoodW 0
  have hxW_eq :
      realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W) 0
          (cinfDeRhamEquivReal d M 0 x_X) =
        realCInfDeRhamPullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀) 0
          (realCInfDeRhamClass χ_Z hχ_closed) := by
    apply hbijW.1
    rw [realCInfDeRhamToSmoothSingular_pullback
      (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀) (realCInfDeRhamClass χ_Z hχ_closed),
      hχ_sm]
    exact irreducibleCycleClass_smoothSingular_restrict_eq (d := d) (p := 0)
      (toSpecC := toSpecC) η hη W hWU₀
  let β_M : CompactCInfForm (Fin d → ℂ) M (2 * d) :=
    compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * d) β₀'
  have hβM_supp : ∀ x ∉ K, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M), x ∈ e.source → β_M.val.inChart e he (e x) = 0 :=
    fun x hx e he hxe ↦
      compactCInfExtendByZeroForm_vanish_of_notMem_image U₀ β₀' hβ₀_supp he (e.map_source hxe)
        (by rwa [e.left_inv hxe])
  let β_W : CompactCInfForm (Fin d → ℂ) W (2 * d) :=
    restrictCompactCInfForm W β_M.val hK_comp hKW hβM_supp
  have hβ_ext : compactCInfExtendByZeroForm (Fin d → ℂ) W (2 * d) β_W = β_M :=
    Subtype.ext (extendByZero_restrictCompactCInfForm W β_M.val hK_comp hKW hβM_supp)
  have hβ_le : compactCInfExtendByZeroLeForm (Fin d → ℂ) hWU₀ (2 * d) β_W = β₀' := by
    apply compactCInfExtendByZeroForm_injective U₀ (2 * d)
    rw [compactCInfExtendByZeroForm_comp hWU₀, hβ_ext]
  have hβW_cl : compactCInfExtDeriv (Fin d → ℂ) W (2 * d) β_W = 0 :=
    compactCInfExtDeriv_top_eq_zero β_W
  have hLHS :
      deRhamPoincarePairing d M (by omega : 2 * 0 ≤ 2 * d) x_X
          ((cinfDeRhamEquivReal d M (2 * d - 2 * 0)).symm
            (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * 0)
              (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * 0)
                (Submodule.Quotient.mk ⟨β₀, hβ₀_cl⟩)))) =
        compactManifoldIntegral d U₀
          (compactCInfCastDeg (by omega : 0 + 2 * d = 2 * d)
            (compactCInfWedgeRight d U₀ 0 (2 * d) χ_Z β₀')) := by
    rw [← compactDeRhamPoincarePairing_eq_deRhamPoincarePairing_of_compact
      (by omega : 2 * 0 ≤ 2 * d)]
    have hcls_eq : compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d)
          (Submodule.Quotient.mk ⟨β₀, hβ₀_cl⟩) =
        compactCInfExtendByZero (Fin d → ℂ) W (2 * d) (compactCInfDeRhamClass β_W hβW_cl) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hβ_ext.symm
    change compactDeRhamPoincarePairing d M (by omega : 0 ≤ 2 * d) x_X
        (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d) (Submodule.Quotient.mk ⟨β₀, hβ₀_cl⟩)) = _
    rw [hcls_eq]
    have hextW := compactDeRhamPoincarePairing_extendByZero (by omega : 0 ≤ 2 * d) W x_X
      (compactCInfDeRhamClass β_W hβW_cl)
    change compactDeRhamPoincarePairing d M (by omega : 0 ≤ 2 * d) x_X
        (compactCInfExtendByZero (Fin d → ℂ) W (2 * d - 0) (compactCInfDeRhamClass β_W hβW_cl)) = _
    rw [hextW, hxW_eq]
    change realCompactDeRhamPoincarePairingEq d W (by omega : 0 + 2 * d = 2 * d)
        (realCInfDeRhamPullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWU₀) 0
          (realCInfDeRhamClass χ_Z hχ_closed))
        (compactCInfDeRhamClass β_W hβW_cl) = _
    rw [← realCompactDeRhamPoincarePairingEq_extendByZeroLe (by omega : 0 + 2 * d = 2 * d) hWU₀]
    change compactManifoldIntegral d U₀
        (compactCInfCastDeg (by omega : 0 + 2 * d = 2 * d)
          (compactCInfWedgeRight d U₀ 0 (2 * d) χ_Z
            (compactCInfExtendByZeroLeForm (Fin d → ℂ) hWU₀ (2 * d) β_W))) = _
    rw [hβ_le]
  rw [hLHS]
  let χβ : CompactCInfForm (Fin d → ℂ) U₀ (2 * d) :=
    compactCInfCastDeg (by omega : 0 + 2 * d = 2 * d)
      (compactCInfWedgeRight d U₀ 0 (2 * d) χ_Z β₀')
  have hχβ_inChart : ∀ (eU : OpenPartialHomeomorph U₀ (Fin d → ℂ)) (heU : eU ∈ atlas (Fin d → ℂ) U₀)
      (w : Fin d → ℂ), w ∈ eU.target →
      χβ.val.inChart eU heU w = indZ (eU.symm w) • β₀'.val.inChart eU heU w := by
    intro eU heU w hw
    ext v
    change altDomCast (by omega : 0 + 2 * d = 2 * d)
        (altWedge (if w ∈ eU.target then const0 (indZ (eU.symm w)) else 0)
          (β₀'.val.inChart eU heU w)) v =
      indZ (eU.symm w) * (β₀'.val.inChart eU heU w v)
    simp only [hw, ↓reduceIte]
    rw [altDomCast_apply, altWedge_constOfIsEmpty_left, altDomCast_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 2
  exact integral_chiZ_wedge_eq_pullback_codZero η hη U_Z rfl hZ_closed indZ
    (fun y hy ↦ by change (if y.val ∈ subvarietyComplexPoints toSpecC η then 1 else 0) = 1
                   simp only [hy, ↓reduceIte])
    (fun y hy ↦ by change (if y.val ∈ subvarietyComplexPoints toSpecC η then 1 else 0) = 0
                   simp only [hy, ↓reduceIte]) β₀' χβ hχβ_inChart

end CocycleCompatibilityAndCodimZero

-- === SECTION 3: Euclidean Distance Gauge, Local Thom Forms, and Holomorphic Fubini Decomposition ===

section EuclideanGaugeAndLocalThomForms

/-- Helper: `complexSqNorm v ≤ p * ‖v‖ ^ 2` for any `v : Fin p → ℂ`. -/
lemma complexSqNorm_le_mul_norm_sq {p : ℕ} (v : Fin p → ℂ) :
    complexSqNorm v ≤ (p : ℝ) * ‖v‖ ^ 2 := by
  have hterm : ∀ i : Fin p, Complex.normSq (v i) ≤ ‖v‖ ^ 2 := fun i ↦ by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
  calc complexSqNorm v = ∑ i : Fin p, Complex.normSq (v i) := rfl
    _ ≤ ∑ _i : Fin p, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (p : ℝ) * ‖v‖ ^ 2 := by simp [nsmul_eq_mul]

/-- Helper: `‖v‖ ≤ √(complexSqNorm v)` for any `v : Fin p → ℂ`. -/
lemma norm_le_sqrt_complexSqNorm {p : ℕ} (v : Fin p → ℂ) :
    ‖v‖ ≤ Real.sqrt (complexSqNorm v) := by
  rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (norm_sq_le_complexSqNorm v)

/-- Helper: `√(complexSqNorm v) ≤ √p * ‖v‖` for any `v : Fin p → ℂ`. -/
lemma sqrt_complexSqNorm_le {p : ℕ} (v : Fin p → ℂ) :
    Real.sqrt (complexSqNorm v) ≤ Real.sqrt (p : ℝ) * ‖v‖ := by
  calc Real.sqrt (complexSqNorm v)
      ≤ Real.sqrt ((p : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (complexSqNorm_le_mul_norm_sq v)
    _ = Real.sqrt (p : ℝ) * Real.sqrt (‖v‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg p) _
    _ = Real.sqrt (p : ℝ) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]

/-- Helper: any `C^∞` map `F : E₁ → E₂` on an open set `U` that is injective on `U` with
injective real derivative `fderiv ℝ F q` at every point of a compact subset `K ⊆ U` satisfies a
uniform bi-Lipschitz lower bound `c * ‖q₁ - q₂‖ ≤ ‖F q₁ - F q₂‖` on `K`. -/
private lemma compact_bilipschitz_of_contDiff_inj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U K : Set E₁} (_hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E₁ → E₂} (hF_reg : ∀ q ∈ U, ContDiffAt ℝ ∞ F q ∧ Function.Injective (fderiv ℝ F q))
    (hF_injOn : Set.InjOn F U) :
    ∃ c > 0, ∀ q₁ ∈ K, ∀ q₂ ∈ K, c * ‖q₁ - q₂‖ ≤ ‖F q₁ - F q₂‖ := by
  classical
  have hloc_ball : ∀ q ∈ K, ∃ ρ > 0, ∃ m > 0,
      ∀ x ∈ Metric.ball q ρ, ∀ y ∈ Metric.ball q ρ, m * ‖x - y‖ ≤ ‖F x - F y‖ := by
    intro q hq
    obtain ⟨hcd_q, hinj_q⟩ := hF_reg q (hKU hq)
    obtain ⟨K_a, hKa_pos, hKa_anti⟩ := LinearMap.exists_antilipschitzWith
      (fderiv ℝ F q).toLinearMap (LinearMap.ker_eq_bot.mpr hinj_q)
    let m : ℝ := (2 * (K_a : ℝ))⁻¹
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (K_a : ℝ) := NNReal.coe_pos.mpr hKa_pos
      positivity
    have hfd_lb : ∀ h : E₁, 2 * m * ‖h‖ ≤ ‖fderiv ℝ F q h‖ := fun h ↦ by
      have hdist := hKa_anti.le_mul_dist h 0
      simp only [dist_zero_right, map_zero] at hdist
      have hKa_r : (0 : ℝ) < (K_a : ℝ) := NNReal.coe_pos.mpr hKa_pos
      have hm_eq : 2 * m = (K_a : ℝ)⁻¹ := by dsimp only [m]; field_simp
      rw [hm_eq, inv_mul_le_iff₀ hKa_r]
      exact hdist
    have hF_cd_U : ContDiffOn ℝ ∞ F U := fun x hx ↦ (hF_reg x hx).1.contDiffWithinAt
    have hDF_cd_U : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF_cd_U.fderiv_of_isOpen _hU (by simp)
    have hDF_cont : ContinuousAt (fderiv ℝ F) q :=
      hDF_cd_U.continuousOn.continuousAt (_hU.mem_nhds (hKU hq))
    have hball_ex : ∃ ρ₀ > 0, Metric.ball q ρ₀ ⊆ U ∧
        ∀ x ∈ Metric.ball q ρ₀, ‖fderiv ℝ F x - fderiv ℝ F q‖ ≤ m := by
      have h1 : {x | ‖fderiv ℝ F x - fderiv ℝ F q‖ < m} ∈ 𝓝 q := by
        have hcont_sub : ContinuousAt (fun x ↦ ‖fderiv ℝ F x - fderiv ℝ F q‖) q :=
          (hDF_cont.sub continuousAt_const).norm
        exact hcont_sub.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using hm_pos))
      obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (_hU.mem_nhds (hKU hq)) h1)
      exact ⟨ρ₀, hρ₀_pos, fun x hx ↦ (hρ₀_sub hx).1, fun x hx ↦ (hρ₀_sub hx).2.le⟩
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_U, hρ₀_df⟩ := hball_ex
    refine ⟨ρ₀, hρ₀_pos, m, hm_pos, fun x hx y hy ↦ ?_⟩
    let G : E₁ → E₂ := fun z ↦ F z - fderiv ℝ F q z
    have hG_diff : ∀ z ∈ Metric.ball q ρ₀, DifferentiableAt ℝ G z := fun z hz ↦
      ((hF_reg z (hρ₀_U hz)).1.differentiableAt (by simp)).sub (fderiv ℝ F q).differentiableAt
    have hG_df : ∀ z ∈ Metric.ball q ρ₀, ‖fderiv ℝ G z‖ ≤ m := fun z hz ↦ by
      have hfdG : fderiv ℝ G z = fderiv ℝ F z - fderiv ℝ F q :=
        (((hF_reg z (hρ₀_U hz)).1.differentiableAt (by simp)).hasFDerivAt.sub
          (fderiv ℝ F q).hasFDerivAt).fderiv
      rw [hfdG]; exact hρ₀_df z hz
    have h2 : ‖F x - F y - fderiv ℝ F q (x - y)‖ ≤ m * ‖x - y‖ := by
      have hmvt := (convex_ball q ρ₀).norm_image_sub_le_of_norm_fderiv_le hG_diff hG_df hy hx
      have hGeq : G x - G y = F x - F y - fderiv ℝ F q (x - y) := by
        dsimp only [G]; rw [map_sub]; abel
      rwa [hGeq] at hmvt
    have h3 : ‖fderiv ℝ F q (x - y)‖ ≤ ‖F x - F y‖ + ‖F x - F y - fderiv ℝ F q (x - y)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (F x - F y) (F x - F y - fderiv ℝ F q (x - y))
    linarith [hfd_lb (x - y)]
  by_cases hKne : K.Nonempty
  · let ρ_ch (q : K) : ℝ := (hloc_ball q.val q.prop).choose
    let m_ch (q : K) : ℝ := (hloc_ball q.val q.prop).choose_spec.2.choose
    have hρ_pos : ∀ q : K, 0 < ρ_ch q := fun q ↦ (hloc_ball q.val q.prop).choose_spec.1
    have hm_pos : ∀ q : K, 0 < m_ch q :=
      fun q ↦ (hloc_ball q.val q.prop).choose_spec.2.choose_spec.1
    have hball_lb : ∀ q : K, ∀ x ∈ Metric.ball q.val (ρ_ch q),
        ∀ y ∈ Metric.ball q.val (ρ_ch q), m_ch q * ‖x - y‖ ≤ ‖F x - F y‖ :=
      fun q ↦ (hloc_ball q.val q.prop).choose_spec.2.choose_spec.2
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : K ↦ Metric.ball q.val (ρ_ch q / 2))
      (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr
        ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨x, hx⟩))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      have hmem := ht hx₀
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨q, hqt, _⟩ := hmem
      exact ⟨q, hqt⟩
    let ρ_min : ℝ := t.inf' ht_ne (fun q ↦ ρ_ch q / 2)
    let m_loc : ℝ := t.inf' ht_ne m_ch
    have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff ht_ne).mpr fun q _ ↦ half_pos (hρ_pos q)
    have hm_loc_pos : 0 < m_loc := (Finset.lt_inf'_iff ht_ne).mpr fun q _ ↦ hm_pos q
    let S_sep : Set (E₁ × E₁) := (K ×ˢ K) ∩ {p | ρ_min ≤ ‖p.1 - p.2‖}
    have hS_comp : IsCompact S_sep :=
      (hK.prod hK).inter_right (isClosed_le continuous_const
        (continuous_fst.sub continuous_snd).norm)
    have hF_cont_K : ContinuousOn F K :=
      fun q hq ↦ (hF_reg q (hKU hq)).1.continuousAt.continuousWithinAt
    have hnorm_cont : ContinuousOn (fun p : E₁ × E₁ ↦ ‖F p.1 - F p.2‖) S_sep :=
      ((hF_cont_K.comp continuousOn_fst (fun _ (hp : _ ∈ S_sep) ↦ hp.1.1)).sub
        (hF_cont_K.comp continuousOn_snd (fun _ (hp : _ ∈ S_sep) ↦ hp.1.2))).norm
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : E₁)
    let D_K : ℝ := 2 * max R_K 0 + 1
    have hDK_pos : 0 < D_K := by
      have : 0 ≤ max R_K 0 := le_max_right _ _
      dsimp only [D_K]; linarith
    have hsep_lb : ∃ m_sep > 0, ∀ q₁ ∈ K, ∀ q₂ ∈ K,
        ρ_min ≤ ‖q₁ - q₂‖ → m_sep * ‖q₁ - q₂‖ ≤ ‖F q₁ - F q₂‖ := by
      by_cases hSne : S_sep.Nonempty
      · obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_comp.exists_isMinOn hSne hnorm_cont
        have hp₀_pos : 0 < ‖F p₀.1 - F p₀.2‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro hEq
          have hp_eq : p₀.1 = p₀.2 := hF_injOn (hKU hp₀S.1.1) (hKU hp₀S.1.2) hEq
          have h0 : ρ_min ≤ 0 := by simpa [hp_eq] using hp₀S.2
          linarith
        refine ⟨‖F p₀.1 - F p₀.2‖ / D_K, div_pos hp₀_pos hDK_pos, fun q₁ hq₁ q₂ hq₂ hge ↦ ?_⟩
        have h1 : ‖q₁‖ ≤ max R_K 0 :=
          (by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hRK hq₁) : ‖q₁‖ ≤ R_K).trans
            (le_max_left _ _)
        have h2 : ‖q₂‖ ≤ max R_K 0 :=
          (by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hRK hq₂) : ‖q₂‖ ≤ R_K).trans
            (le_max_left _ _)
        have hq_norm : ‖q₁ - q₂‖ ≤ D_K := by
          calc ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le _ _
            _ ≤ max R_K 0 + max R_K 0 := add_le_add h1 h2
            _ ≤ D_K := by dsimp only [D_K]; linarith
        have hmin : ‖F p₀.1 - F p₀.2‖ ≤ ‖F q₁ - F q₂‖ :=
          Set.mem_Ici.mp (hp₀_min (show (q₁, q₂) ∈ S_sep from ⟨⟨hq₁, hq₂⟩, hge⟩))
        calc (‖F p₀.1 - F p₀.2‖ / D_K) * ‖q₁ - q₂‖
            ≤ (‖F p₀.1 - F p₀.2‖ / D_K) * D_K :=
              mul_le_mul_of_nonneg_left hq_norm (div_pos hp₀_pos hDK_pos).le
          _ = ‖F p₀.1 - F p₀.2‖ := div_mul_cancel₀ _ hDK_pos.ne'
          _ ≤ ‖F q₁ - F q₂‖ := hmin
      · exact ⟨1, zero_lt_one, fun q₁ hq₁ q₂ hq₂ hge ↦
          (hSne ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, hge⟩).elim⟩
    obtain ⟨m_sep, hm_sep_pos, hm_sep⟩ := hsep_lb
    refine ⟨min m_loc m_sep, lt_min hm_loc_pos hm_sep_pos, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    by_cases hlt : ‖q₁ - q₂‖ < ρ_min
    · have hmem := ht hq₁
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨q, hqt, hq₁_ball⟩ := hmem
      have hρ_le : ρ_min ≤ ρ_ch q / 2 := Finset.inf'_le (f := fun q ↦ ρ_ch q / 2) hqt
      have hq₁_in : q₁ ∈ Metric.ball q.val (ρ_ch q) :=
        Metric.ball_subset_ball (by linarith [hρ_pos q]) hq₁_ball
      have hq₂_in : q₂ ∈ Metric.ball q.val (ρ_ch q) := by
        rw [Metric.mem_ball] at hq₁_ball ⊢
        calc dist q₂ q.val ≤ dist q₂ q₁ + dist q₁ q.val := dist_triangle _ _ _
          _ = ‖q₁ - q₂‖ + dist q₁ q.val := by rw [dist_comm, dist_eq_norm]
          _ < ρ_min + ρ_ch q / 2 := add_lt_add hlt hq₁_ball
          _ ≤ ρ_ch q / 2 + ρ_ch q / 2 := by linarith
          _ = ρ_ch q := add_halves _
      have hml : min m_loc m_sep ≤ m_ch q :=
        (min_le_left _ _).trans (Finset.inf'_le (f := m_ch) hqt)
      exact (mul_le_mul_of_nonneg_right hml (norm_nonneg _)).trans
        (hball_lb q q₁ hq₁_in q₂ hq₂_in)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
        (hm_sep q₁ hq₁ q₂ hq₂ (not_lt.mp hlt))
  · exact ⟨1, zero_lt_one, fun q₁ hq₁ _ _ ↦ (hKne ⟨q₁, hq₁⟩).elim⟩

/-- Helper: `q ↦ Φe (Φ.symm q)` is `C^∞` with injective real derivative on `Φ.target`. -/
private lemma subvariety_chartEmbed_reg {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) :
    let E_prod := (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)
    let F : E_prod → projSpaceEmbedSpace e.ambientDim :=
      fun q ↦ smoothProjectiveEuclideanEmbed e (Φ.toOpenPartialHomeomorph.symm q)
    ∀ q ∈ Φ.toOpenPartialHomeomorph.target,
      ContDiffAt ℝ ∞ F q ∧ Function.Injective (fderiv ℝ F q) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let Φe := smoothProjectiveEuclideanEmbed e
  intro E_prod F q hq
  let x := Φ.toOpenPartialHomeomorph.symm q
  let c := chartAt (Fin d → ℂ) x
  have hx_src : x ∈ c.source := mem_chart_source _ x
  have hc : c ∈ atlas (Fin d → ℂ) (ComplexPoints toSpecC) := chart_mem_atlas _ x
  have hq_src : x ∈ Φ.toOpenPartialHomeomorph.source := Φ.toOpenPartialHomeomorph.map_target hq
  have hmd_inv : ContMDiffAt (𝓘(ℂ, E_prod)) (𝓘(ℂ, Fin d → ℂ)) ω
      Φ.toOpenPartialHomeomorph.symm q :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds hq)
  have hmd_to : ContMDiffAt (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, E_prod)) ω
      Φ.toOpenPartialHomeomorph x :=
    Φ.contMDiffOn_toFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_source.mem_nhds hq_src)
  have hg_cdC : ContDiffAt ℂ ω (c ∘ Φ.toOpenPartialHomeomorph.symm) q := by
    have h1 := (contMDiffAt_iff.mp hmd_inv).2
    simpa only [E_prod, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
      id_eq, contDiffWithinAt_univ] using h1
  have hh_cdC : ContDiffAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x) := by
    have h1 := (contMDiffAt_iff.mp hmd_to).2
    simpa only [E_prod, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
      id_eq, contDiffWithinAt_univ] using h1
  have hg_cd : ContDiffAt ℝ ∞ (c ∘ Φ.toOpenPartialHomeomorph.symm) q :=
    (hg_cdC.restrict_scalars ℝ).of_le (by simp)
  have hh_cd : ContDiffAt ℝ ∞ (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x) :=
    (hh_cdC.restrict_scalars ℝ).of_le (by simp)
  have hΦe_cd : ContDiffAt ℝ ∞ (fun w ↦ Φe (c.symm w)) (c x) :=
    smoothProjectiveEuclideanEmbed_contDiffAt e hc (c.map_source hx_src)
  have hopen : IsOpen (Φ.toOpenPartialHomeomorph.target ∩
      Φ.toOpenPartialHomeomorph.symm ⁻¹' c.source) :=
    Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm c.open_source
  have hev_F : F =ᶠ[𝓝 q] ((fun w ↦ Φe (c.symm w)) ∘ (c ∘ Φ.toOpenPartialHomeomorph.symm)) := by
    filter_upwards [hopen.mem_nhds ⟨hq, hx_src⟩] with y hy
    change Φe (Φ.toOpenPartialHomeomorph.symm y) =
      Φe (c.symm (c (Φ.toOpenPartialHomeomorph.symm y)))
    rw [c.left_inv hy.2]
  have hF_cd : ContDiffAt ℝ ∞ F q := (hΦe_cd.comp q hg_cd).congr_of_eventuallyEq hev_F
  have hev_id : ((Φ.toOpenPartialHomeomorph ∘ c.symm) ∘ (c ∘ Φ.toOpenPartialHomeomorph.symm))
      =ᶠ[𝓝 q] id := by
    filter_upwards [hopen.mem_nhds ⟨hq, hx_src⟩] with y hy
    change Φ.toOpenPartialHomeomorph (c.symm (c (Φ.toOpenPartialHomeomorph.symm y))) = y
    rw [c.left_inv hy.2, Φ.toOpenPartialHomeomorph.right_inv hy.1]
  have hcomp_id := (hh_cd.differentiableAt (by simp)).hasFDerivAt.comp q
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hfd_comp : (fderiv ℝ (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x)).comp
      (fderiv ℝ (c ∘ Φ.toOpenPartialHomeomorph.symm) q) = ContinuousLinearMap.id ℝ E_prod := by
    rw [← hcomp_id.fderiv, hev_id.fderiv_eq, fderiv_id]
  have hg_inj : Function.Injective (fderiv ℝ (c ∘ Φ.toOpenPartialHomeomorph.symm) q) := by
    intro a b hab
    have h1 := congrArg (fderiv ℝ (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x)) hab
    change ((fderiv ℝ (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x)).comp
      (fderiv ℝ (c ∘ Φ.toOpenPartialHomeomorph.symm) q)) a =
      ((fderiv ℝ (Φ.toOpenPartialHomeomorph ∘ c.symm) (c x)).comp
      (fderiv ℝ (c ∘ Φ.toOpenPartialHomeomorph.symm) q)) b at h1
    rw [hfd_comp] at h1
    exact h1
  have hΦe_inj : Function.Injective (fderiv ℝ (fun w ↦ Φe (c.symm w)) (c x)) :=
    smoothProjectiveEuclideanEmbed_fderiv_injective e hc (c.map_source hx_src)
  have hfd_F : fderiv ℝ F q =
      (fderiv ℝ (fun w ↦ Φe (c.symm w)) (c x)).comp
        (fderiv ℝ (c ∘ Φ.toOpenPartialHomeomorph.symm) q) := by
    rw [hev_F.fderiv_eq]
    exact ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp q
      (hg_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact ⟨hF_cd, by rw [hfd_F]; exact hΦe_inj.comp hg_inj⟩

/-- **Bi-Lipschitz Euclidean Distance Gauge in a Submanifold Chart**:
for any projective embedding `e : X ↪ ℙ^N_ℂ`, submanifold chart `Φ` of codimension `p' + 1`,
and shrunk closed polydisc `closedBall 0 r₁' ×ˢ closedBall 0 r₂' ⊆ Φ.target`, the ambient Euclidean
distance `δ(x) = infDist (Φ_e x) (Φ_e '' Z(ℂ))` is bi-Lipschitz to the smooth normal distance
`√(complexSqNorm v)`! -/
theorem subvariety_infDist_biLipschitz_inChart {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC)
    {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {r₁' r₂' : ℝ} (_hr₁'0 : 0 < r₁') (hr₁' : r₁' < Φ.r₁)
    (hr₂'0 : 0 < r₂') (hr₂' : r₂' < Φ.r₂) :
    let Φe := smoothProjectiveEuclideanEmbed e
    let Z_pts := subvarietyComplexPoints toSpecC η
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (u : Fin (d - (p' + 1)) → ℂ) (v : Fin (p' + 1) → ℂ),
        u ∈ Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁' →
        v ∈ Metric.closedBall (0 : Fin (p' + 1) → ℂ) r₂' →
        c₁ * Real.sqrt (complexSqNorm v) ≤
          Metric.infDist (Φe (Φ.toOpenPartialHomeomorph.symm (u, v))) (Φe '' Z_pts) ∧
        Metric.infDist (Φe (Φ.toOpenPartialHomeomorph.symm (u, v))) (Φe '' Z_pts) ≤
          c₂ * Real.sqrt (complexSqNorm v) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  intro Φe Z_pts
  let E_prod := (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)
  let F : E_prod → projSpaceEmbedSpace e.ambientDim :=
    fun q ↦ Φe (Φ.toOpenPartialHomeomorph.symm q)
  have hF_reg : ∀ q ∈ Φ.toOpenPartialHomeomorph.target,
      ContDiffAt ℝ ∞ F q ∧ Function.Injective (fderiv ℝ F q) :=
    subvariety_chartEmbed_reg e Φ
  have hF_cdOn : ContDiffOn ℝ ∞ F Φ.toOpenPartialHomeomorph.target :=
    fun q hq ↦ (hF_reg q hq).1.contDiffWithinAt
  have hF_injOn : Set.InjOn F Φ.toOpenPartialHomeomorph.target := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hxEq : Φ.toOpenPartialHomeomorph.symm q₁ = Φ.toOpenPartialHomeomorph.symm q₂ :=
      (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).injective hEq
    have h2 := congrArg Φ.toOpenPartialHomeomorph hxEq
    rwa [Φ.toOpenPartialHomeomorph.right_inv hq₁, Φ.toOpenPartialHomeomorph.right_inv hq₂] at h2
  -- Shrunk compact boxes `C_box ⊆ int(K_ext) ⊆ K_ext ⊆ Φ.target`:
  let r₁'' : ℝ := (r₁' + Φ.r₁) / 2
  let r₂'' : ℝ := (r₂' + Φ.r₂) / 2
  have hr₁'' : r₁' < r₁'' ∧ r₁'' < Φ.r₁ :=
    ⟨by dsimp only [r₁'']; linarith, by dsimp only [r₁'']; linarith⟩
  have hr₂'' : r₂' < r₂'' ∧ r₂'' < Φ.r₂ :=
    ⟨by dsimp only [r₂'']; linarith, by dsimp only [r₂'']; linarith⟩
  let C_box : Set E_prod :=
    Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁' ×ˢ
      Metric.closedBall (0 : Fin (p' + 1) → ℂ) r₂'
  let K_ext : Set E_prod :=
    Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁'' ×ˢ
      Metric.closedBall (0 : Fin (p' + 1) → ℂ) r₂''
  have hC_comp : IsCompact C_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_comp : IsCompact K_ext := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hC_sub_K : C_box ⊆ K_ext :=
    Set.prod_mono (Metric.closedBall_subset_closedBall hr₁''.1.le)
      (Metric.closedBall_subset_closedBall hr₂''.1.le)
  have hK_sub_tgt : K_ext ⊆ Φ.toOpenPartialHomeomorph.target := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [Φ.target_eq]
    exact ⟨Metric.closedBall_subset_ball hr₁''.2 hu, Metric.closedBall_subset_ball hr₂''.2 hv⟩
  -- Upper Lipschitz bound on convex compact `C_box`:
  have hDF_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) Φ.toOpenPartialHomeomorph.target :=
    hF_cdOn.fderiv_of_isOpen Φ.toOpenPartialHomeomorph.open_target (by simp)
  have hDF_cont : ContinuousOn (fderiv ℝ F) Φ.toOpenPartialHomeomorph.target := hDF_cd.continuousOn
  obtain ⟨L, hL⟩ := hC_comp.exists_bound_of_continuousOn
    (hDF_cont.mono (hC_sub_K.trans hK_sub_tgt))
  let c₂ : ℝ := max L 1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper : ∀ u ∈ Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁',
      ∀ v ∈ Metric.closedBall (0 : Fin (p' + 1) → ℂ) r₂',
      Metric.infDist (F (u, v)) (Φe '' Z_pts) ≤ c₂ * Real.sqrt (complexSqNorm v) := by
    intro u hu v hv
    have hu0_tgt : (u, (0 : Fin (p' + 1) → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target :=
      hK_sub_tgt (hC_sub_K ⟨hu, Metric.mem_closedBall_self hr₂'0.le⟩)
    have hmemZ : Φ.toOpenPartialHomeomorph.symm (u, (0 : Fin (p' + 1) → ℂ)) ∈ Z_pts :=
      (Φ.mem_subvariety_iff _ (Φ.toOpenPartialHomeomorph.map_target hu0_tgt)).mpr
        (by rw [Φ.toOpenPartialHomeomorph.right_inv hu0_tgt])
    have hinf_le : Metric.infDist (F (u, v)) (Φe '' Z_pts) ≤ ‖F (u, v) - F (u, 0)‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨_, hmemZ, rfl⟩
    have hC_conv : Convex ℝ C_box := (convex_closedBall _ _).prod (convex_closedBall _ _)
    have hmvt : ‖F (u, v) - F (u, 0)‖ ≤ c₂ * ‖(u, v) - (u, (0 : Fin (p' + 1) → ℂ))‖ :=
      hC_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun q hq ↦ (hF_reg q (hK_sub_tgt (hC_sub_K hq))).1.differentiableAt (by simp))
        (fun q hq ↦ (hL q hq).trans (le_max_left _ _))
        ⟨hu, Metric.mem_closedBall_self hr₂'0.le⟩ ⟨hu, hv⟩
    have hdiff_norm : ‖(u, v) - (u, (0 : Fin (p' + 1) → ℂ))‖ = ‖v‖ := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg v)]
    rw [hdiff_norm] at hmvt
    exact hinf_le.trans (hmvt.trans
      (mul_le_mul_of_nonneg_left (norm_le_sqrt_complexSqNorm v) hc₂_pos.le))
  -- Lower bound 1: Uniform bi-Lipschitz lower bound on compact `K_ext`:
  obtain ⟨c_near, hc_near_pos, hc_near⟩ := compact_bilipschitz_of_contDiff_inj
    Φ.toOpenPartialHomeomorph.open_target hK_comp hK_sub_tgt hF_reg hF_injOn
  -- Lower bound 2: Positive gap to `Z_pts` outside `U_mid = Φ.symm '' (ball r₁'' ×ˢ ball r₂'')`:
  let B_mid : Set E_prod :=
    Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) r₁'' ×ˢ Metric.ball (0 : Fin (p' + 1) → ℂ) r₂''
  have hB_mid_open : IsOpen B_mid := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_mid_sub : B_mid ⊆ K_ext :=
    Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  let U_mid : Set (ComplexPoints toSpecC) := Φ.toOpenPartialHomeomorph.symm '' B_mid
  have hU_mid_open : IsOpen U_mid := by
    have hEq : U_mid = Φ.toOpenPartialHomeomorph.source ∩ Φ.toOpenPartialHomeomorph ⁻¹' B_mid := by
      ext x; constructor
      · rintro ⟨q, hq, rfl⟩
        have hqt := hK_sub_tgt (hB_mid_sub hq)
        exact ⟨Φ.toOpenPartialHomeomorph.map_target hqt,
          by simpa [Φ.toOpenPartialHomeomorph.right_inv hqt] using hq⟩
      · rintro ⟨hx_src, hx_B⟩
        exact ⟨Φ.toOpenPartialHomeomorph x, hx_B, Φ.toOpenPartialHomeomorph.left_inv hx_src⟩
    rw [hEq]
    exact Φ.toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      Φ.toOpenPartialHomeomorph.open_source hB_mid_open
  let Z_far : Set (ComplexPoints toSpecC) := Z_pts \ U_mid
  have hZ_far_comp : IsCompact Z_far :=
    ((isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).sdiff hU_mid_open).isCompact
  have hfar_lb : ∃ η_far > 0, ∀ q ∈ C_box, ∀ x ∈ Z_far, η_far ≤ dist (F q) (Φe x) := by
    by_cases hne : (C_box ×ˢ Z_far).Nonempty
    · have hcont1 : ContinuousOn (fun p : E_prod × ComplexPoints toSpecC ↦ F p.1)
          (C_box ×ˢ Z_far) :=
        (hF_cdOn.continuousOn.mono (hC_sub_K.trans hK_sub_tgt)).comp continuousOn_fst
          fun _ (hp : _ ∈ C_box ×ˢ Z_far) ↦ hp.1
      have hcont2 : ContinuousOn (fun p : E_prod × ComplexPoints toSpecC ↦ Φe p.2)
          (C_box ×ˢ Z_far) :=
        (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).continuous.continuousOn.comp
          continuousOn_snd fun _ _ ↦ Set.mem_univ _
      have hcont : ContinuousOn (fun p : E_prod × ComplexPoints toSpecC ↦ dist (F p.1) (Φe p.2))
          (C_box ×ˢ Z_far) :=
        continuous_dist.comp_continuousOn (hcont1.prodMk hcont2)
      obtain ⟨p₀, hp₀, hp₀_min⟩ := (hC_comp.prod hZ_far_comp).exists_isMinOn hne hcont
      have hpos : 0 < dist (F p₀.1) (Φe p₀.2) := by
        rw [dist_pos]
        intro hEq
        have hxEq : Φ.toOpenPartialHomeomorph.symm p₀.1 = p₀.2 :=
          (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).injective hEq
        have hp₁_mid : p₀.1 ∈ B_mid :=
          ⟨Metric.closedBall_subset_ball hr₁''.1 hp₀.1.1,
            Metric.closedBall_subset_ball hr₂''.1 hp₀.1.2⟩
        exact hp₀.2.2 ⟨p₀.1, hp₁_mid, hxEq⟩
      exact ⟨dist (F p₀.1) (Φe p₀.2), hpos, fun q hq x hx ↦
        isMinOn_iff.mp hp₀_min (q, x) ⟨hq, hx⟩⟩
    · exact ⟨1, zero_lt_one, fun q hq x hx ↦ (hne ⟨(q, x), hq, hx⟩).elim⟩
  obtain ⟨η_far, hη_far_pos, hη_far⟩ := hfar_lb
  -- Combine into global lower constant `c₁ > 0`:
  have hsqrt_p_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let c₁_a : ℝ := c_near / Real.sqrt ((p' + 1 : ℕ) : ℝ)
  let c₁_b : ℝ := η_far / (Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' + 1)
  have hc₁_a_pos : 0 < c₁_a := div_pos hc_near_pos hsqrt_p_pos
  have hc₁_b_pos : 0 < c₁_b := div_pos hη_far_pos (by positivity)
  let c₁ : ℝ := min (min c₁_a c₁_b) c₂
  have hc₁_pos : 0 < c₁ := lt_min (lt_min hc₁_a_pos hc₁_b_pos) hc₂_pos
  refine ⟨c₁, c₂, hc₁_pos, min_le_right _ _, fun u v hu hv ↦ ⟨?_, hupper u hu v hv⟩⟩
  have hZ_ne : (Φe '' Z_pts).Nonempty := by
    have hzZ : z ∈ Z_pts :=
      (Φ.mem_subvariety_iff z Φ.mem_source).mpr (by rw [Φ.map_base])
    exact ⟨Φe z, z, hzZ, rfl⟩
  rw [Metric.le_infDist hZ_ne]
  rintro _ ⟨x, hxZ, rfl⟩
  by_cases hx_mid : x ∈ U_mid
  · rcases hx_mid with ⟨⟨u', v'⟩, hmid, rfl⟩
    have hqt' : (u', v') ∈ Φ.toOpenPartialHomeomorph.target := hK_sub_tgt (hB_mid_sub hmid)
    have hv'0 : v' = 0 := by
      have h0 := (Φ.mem_subvariety_iff _ (Φ.toOpenPartialHomeomorph.map_target hqt')).mp hxZ
      rwa [Φ.toOpenPartialHomeomorph.right_inv hqt'] at h0
    subst hv'0
    have hdist_ge := hc_near (u, v) (hC_sub_K ⟨hu, hv⟩) (u', 0) (hB_mid_sub hmid)
    have hv_le : ‖v‖ ≤ ‖(u, v) - (u', (0 : Fin (p' + 1) → ℂ))‖ := by
      rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def]; exact le_max_right _ _
    have hsq_le : c₁_a * Real.sqrt (complexSqNorm v) ≤ c_near * ‖v‖ := by
      have h1 := sqrt_complexSqNorm_le v
      dsimp only [c₁_a]
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_p_pos]
      calc c_near * Real.sqrt (complexSqNorm v)
          ≤ c_near * (Real.sqrt ((p' + 1 : ℕ) : ℝ) * ‖v‖) :=
            mul_le_mul_of_nonneg_left h1 hc_near_pos.le
        _ = c_near * ‖v‖ * Real.sqrt ((p' + 1 : ℕ) : ℝ) := by ring
    have hc₁_le : c₁ ≤ c₁_a := (min_le_left _ _).trans (min_le_left _ _)
    calc c₁ * Real.sqrt (complexSqNorm v)
        ≤ c₁_a * Real.sqrt (complexSqNorm v) :=
          mul_le_mul_of_nonneg_right hc₁_le (Real.sqrt_nonneg _)
      _ ≤ c_near * ‖v‖ := hsq_le
      _ ≤ c_near * ‖(u, v) - (u', 0)‖ := mul_le_mul_of_nonneg_left hv_le hc_near_pos.le
      _ ≤ ‖F (u, v) - F (u', 0)‖ := hdist_ge
      _ = dist (F (u, v)) (F (u', 0)) := (dist_eq_norm _ _).symm
  · have hfar_ge : η_far ≤ dist (F (u, v)) (Φe x) := hη_far (u, v) ⟨hu, hv⟩ x ⟨hxZ, hx_mid⟩
    have hv_bd : Real.sqrt (complexSqNorm v) ≤ Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' + 1 := by
      have hv_norm : ‖v‖ ≤ r₂' := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hv
      calc Real.sqrt (complexSqNorm v)
          ≤ Real.sqrt ((p' + 1 : ℕ) : ℝ) * ‖v‖ := sqrt_complexSqNorm_le v
        _ ≤ Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' :=
            mul_le_mul_of_nonneg_left hv_norm hsqrt_p_pos.le
        _ ≤ Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' + 1 := by linarith
    have hc₁_le : c₁ ≤ c₁_b := (min_le_left _ _).trans (min_le_right _ _)
    have hden_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' + 1 := by positivity
    calc c₁ * Real.sqrt (complexSqNorm v)
        ≤ c₁_b * Real.sqrt (complexSqNorm v) :=
          mul_le_mul_of_nonneg_right hc₁_le (Real.sqrt_nonneg _)
      _ ≤ c₁_b * (Real.sqrt ((p' + 1 : ℕ) : ℝ) * r₂' + 1) :=
          mul_le_mul_of_nonneg_left hv_bd hc₁_b_pos.le
      _ = η_far := div_mul_cancel₀ _ hden_pos.ne'
      _ ≤ dist (F (u, v)) (Φe x) := hfar_ge

/-- Fixed smooth nonnegative unit-integral 1D bump function supported in `(-1/2, 1/2)`. -/
def stdUnitBump1D : ℝ → ℝ :=
  (exists_unitBump1D (a := 1) zero_lt_one).choose

lemma stdUnitBump1D_contDiff : ContDiff ℝ ∞ stdUnitBump1D :=
  (exists_unitBump1D (a := 1) zero_lt_one).choose_spec.1

lemma stdUnitBump1D_nonneg (t : ℝ) : 0 ≤ stdUnitBump1D t :=
  (exists_unitBump1D (a := 1) zero_lt_one).choose_spec.2.1 t

lemma stdUnitBump1D_eq_zero {t : ℝ} (ht : 1 / 2 ≤ abs t) : stdUnitBump1D t = 0 :=
  (exists_unitBump1D (a := 1) zero_lt_one).choose_spec.2.2.1 t ht

lemma stdUnitBump1D_integral : ∫ t : ℝ, stdUnitBump1D t = 1 :=
  (exists_unitBump1D (a := 1) zero_lt_one).choose_spec.2.2.2

/-- Rescaled `2p`-dimensional product bump density on `Fin p → ℂ` with integral `1` and support
in `{‖v‖ < ε}`. -/
def stdNormalBump (p : ℕ) (ε : ℝ) (v : Fin p → ℂ) : ℝ :=
  ε ^ (-(2 * p : ℤ)) * ∏ i : Fin (2 * p), stdUnitBump1D (((realCoordEquiv p).symm v i) / ε)

lemma stdNormalBump_contDiff (p : ℕ) {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ ∞ (stdNormalBump p ε) := by
  refine contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin (2 * p)),
      ContDiff ℝ ∞ (fun v : Fin p → ℂ ↦
        ∏ i ∈ s, stdUnitBump1D (((realCoordEquiv p).symm v i) / ε)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine (stdUnitBump1D_contDiff.comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * p) ↦ ℝ) a).comp
          (realCoordEquiv p).symm.toContinuousLinearMap).contDiff.div_const ε)).mul ih
  exact hprod Finset.univ

lemma stdNormalBump_nonneg (p : ℕ) {ε : ℝ} (hε : 0 < ε) (v : Fin p → ℂ) :
    0 ≤ stdNormalBump p ε v :=
  mul_nonneg (zpow_nonneg hε.le _) (Finset.prod_nonneg fun _ _ ↦ stdUnitBump1D_nonneg _)

lemma stdNormalBump_eq_zero_of_norm_ge (p : ℕ) {ε : ℝ} (hε : 0 < ε) {v : Fin p → ℂ}
    (hv : ε ≤ ‖v‖) : stdNormalBump p ε v = 0 := by
  have hex : ∃ j : Fin p, ε ≤ ‖v j‖ := by
    by_contra hnot; push Not at hnot
    rw [Pi.norm_def] at hv
    let εnn : NNReal := ⟨ε, hε.le⟩
    have hlt_nn : (Finset.univ.sup fun b : Fin p ↦ ‖v b‖₊) < εnn :=
      (Finset.sup_lt_iff (show (0 : NNReal) < εnn from hε)).mpr fun b _ ↦ by
        exact_mod_cast hnot b
    have hlt : ((Finset.univ.sup fun b : Fin p ↦ ‖v b‖₊ : NNReal) : ℝ) < ε := by
      exact_mod_cast hlt_nn
    linarith
  obtain ⟨j, hj⟩ := hex
  have hsum : ε ≤ |((v j).re)| + |((v j).im)| := hj.trans (Complex.norm_le_abs_re_add_abs_im (v j))
  have hex_i : ∃ i : Fin (2 * p), ε / 2 ≤ |((realCoordEquiv p).symm v i)| := by
    by_cases hre : ε / 2 ≤ |(v j).re|
    · refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
      simpa [realCoordEquiv] using hre
    · refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
      have him : ε / 2 ≤ |(v j).im| := by linarith
      have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin p) = j := Fin.ext (by dsimp; omega)
      simpa [realCoordEquiv, hdiv] using him
  obtain ⟨i, hi⟩ := hex_i
  have hdiv : 1 / 2 ≤ |((realCoordEquiv p).symm v i) / ε| := by
    rw [abs_div, abs_of_pos hε, div_le_div_iff₀ zero_lt_two hε]; linarith
  have h0 : stdUnitBump1D (((realCoordEquiv p).symm v i) / ε) = 0 := stdUnitBump1D_eq_zero hdiv
  dsimp only [stdNormalBump]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]

lemma stdNormalBump_integral_eq_one (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ v : Fin p → ℂ, stdNormalBump p ε v = 1 := by
  dsimp only [stdNormalBump]
  rw [MeasureTheory.integral_const_mul]
  have hpull := (measurePreserving_realCoordEquiv p).integral_comp
    (realCoordEquiv p).toHomeomorph.measurableEmbedding
    (fun v : Fin p → ℂ ↦ ∏ i : Fin (2 * p), stdUnitBump1D (((realCoordEquiv p).symm v i) / ε))
  rw [← hpull]
  have hsimp : (fun y : Fin (2 * p) → ℝ ↦
      ∏ i : Fin (2 * p), stdUnitBump1D (((realCoordEquiv p).symm (realCoordEquiv p y) i) / ε)) =
      fun y ↦ ∏ i : Fin (2 * p), stdUnitBump1D (y i / ε) := funext fun y ↦ by simp
  rw [hsimp]
  have hprod_int : ∀ m : ℕ,
      ∫ y : Fin m → ℝ, ∏ i : Fin m, stdUnitBump1D (y i / ε) =
        (∫ t : ℝ, stdUnitBump1D (t / ε)) ^ m := by
    intro m; induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero,
        MeasureTheory.integral_const, smul_eq_mul, mul_one]
      change (MeasureTheory.Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
      simp
    | succ m ih =>
      have hmp' := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hcongr : (fun y : Fin (m + 1) → ℝ ↦
          stdUnitBump1D ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 y).1 / ε) *
            ∏ i : Fin m, stdUnitBump1D
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 y).2 i / ε)) =
          fun y : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), stdUnitBump1D (y i / ε) :=
        funext fun y ↦ (Fin.prod_univ_succ (fun i ↦ stdUnitBump1D (y i / ε))).symm
      have hcomp := hmp'.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
        (fun q : ℝ × (Fin m → ℝ) ↦
          stdUnitBump1D (q.1 / ε) * ∏ i : Fin m, stdUnitBump1D (q.2 i / ε))
      rw [hcongr] at hcomp
      rw [hcomp, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (f := fun t : ℝ ↦ stdUnitBump1D (t / ε))
          (g := fun z : Fin m → ℝ ↦ ∏ i : Fin m, stdUnitBump1D (z i / ε)), ih, pow_succ']
  have hz : (-(2 * (p : ℤ))) = -(((2 * p : ℕ) : ℤ)) := by push_cast; rfl
  rw [hprod_int, Measure.integral_comp_div stdUnitBump1D ε, smul_eq_mul, abs_of_pos hε,
    stdUnitBump1D_integral, mul_one, hz, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_pos hε _).ne']

lemma exists_stdNormalBump_bound (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε : ℝ}, 0 < ε → ∀ v : Fin p → ℂ,
      stdNormalBump p ε v ≤ M * ε ^ (-(2 * p : ℤ)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    stdUnitBump1D_contDiff.continuous.continuousOn
  let M₁ : ℝ := max B 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hbd1 : ∀ t : ℝ, stdUnitBump1D t ≤ M₁ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · calc stdUnitBump1D t ≤ ‖stdUnitBump1D t‖ := le_abs_self _
        _ ≤ B := hB t ht
        _ ≤ M₁ := le_max_left _ _
    · have hge : 1 / 2 ≤ abs t := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [stdUnitBump1D_eq_zero hge]; exact hM₁_nn
  refine ⟨M₁ ^ (2 * p), pow_nonneg hM₁_nn _, fun {ε} hε v ↦ ?_⟩
  dsimp only [stdNormalBump]
  rw [mul_comm (M₁ ^ (2 * p))]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hε.le _)
  have hprod_le : ∀ s : Finset (Fin (2 * p)),
      ∏ i ∈ s, stdUnitBump1D (((realCoordEquiv p).symm v i) / ε) ≤ M₁ ^ s.card := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hbd1 _) ih (Finset.prod_nonneg fun _ _ ↦ stdUnitBump1D_nonneg _) hM₁_nn
  simpa using hprod_le Finset.univ

/-- Canonical `ℂ`-linear equivalence `(Fin (d - p) → ℂ) × (Fin p → ℂ) ≃L[ℂ] (Fin d → ℂ)`
for `p ≤ d`, placing tangential coordinates first (`0 .. d - p - 1`) and normal coordinates last
(`d - p .. d - 1`). -/
def finSplitEquiv (d p : ℕ) (hp : p ≤ d) :
    ((Fin (d - p) → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ) :=
  let eIdx : Fin (d - p) ⊕ Fin p ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hp))
  let toLin : ((Fin (d - p) → ℂ) × (Fin p → ℂ)) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun q i ↦ match eIdx.symm i with
        | Sum.inl j => q.1 j
        | Sum.inr k => q.2 k
      invFun := fun w ↦ (fun j ↦ w (eIdx (Sum.inl j)), fun k ↦ w (eIdx (Sum.inr k)))
      map_add' := fun _ _ ↦ funext fun i ↦ by
        simp only [Pi.add_apply]; cases eIdx.symm i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]; cases eIdx.symm i <;> rfl
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun j ↦ by simp) (funext fun k ↦ by simp)
      right_inv := fun w ↦ funext fun i ↦ by
        dsimp only
        cases h : eIdx.symm i with
        | inl j =>
          have hi : i = eIdx (Sum.inl j) := (Equiv.symm_apply_eq eIdx).mp h
          rw [hi]
        | inr k =>
          have hi : i = eIdx (Sum.inr k) := (Equiv.symm_apply_eq eIdx).mp h
          rw [hi] }
  toLin.toContinuousLinearEquiv

private lemma finSplitEquiv_apply {d p : ℕ} (hp : p ≤ d) (q : (Fin (d - p) → ℂ) × (Fin p → ℂ))
    (i : Fin d) :
    finSplitEquiv d p hp q i =
      match (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hp))).symm i with
      | Sum.inl j => q.1 j
      | Sum.inr k => q.2 k := rfl

/-- **Holomorphic Submanifold Orientation Sign Lemma (`+1` Exact Wedge Splitting)**:
when `p ≤ d`, wedging a normal `2p`-form `π₂^* a` with a `2(d - p)`-form `b` on `Fin d → ℂ`
and evaluating on `stdRealBasis d` yields **EXACTLY `+1 * a(stdRealBasis p) * b(tangential basis)`**
(since both `2p` and `2(d - p)` are even, the block-swap sign is `(-1)^(4 p (d - p)) = +1`)! -/
theorem altWedge_normalTop_tangentialTop_stdRealBasis {d p : ℕ} (hp : p ≤ d)
    (a : (Fin p → ℂ) [⋀^Fin (2 * p)]→L[ℝ] ℂ)
    (b : (Fin d → ℂ) [⋀^Fin (2 * (d - p))]→L[ℝ] ℂ) :
    let ψ := finSplitEquiv d p hp
    let π₂ : (Fin d → ℂ) →L[ℝ] (Fin p → ℂ) :=
      (ContinuousLinearMap.snd ℝ (Fin (d - p) → ℂ) (Fin p → ℂ)).comp
        (ψ.symm.toContinuousLinearMap.restrictScalars ℝ)
    let ι₁ : (Fin (d - p) → ℂ) →L[ℝ] (Fin d → ℂ) :=
      (ψ.toContinuousLinearMap.restrictScalars ℝ).comp
        (ContinuousLinearMap.inl ℝ (Fin (d - p) → ℂ) (Fin p → ℂ))
    altDomCast (by omega : 2 * p + 2 * (d - p) = 2 * d)
        (altWedge (a.compContinuousLinearMap π₂) b) (stdRealBasis d) =
      a (stdRealBasis p) * b (fun i ↦ ι₁ (stdRealBasis (d - p) i)) := by
  intro ψ π₂ ι₁
  have hcast_eq : 2 * p + 2 * (d - p) = 2 * d := by omega
  have hcomm_eq : 2 * (d - p) + 2 * p = 2 * d := by omega
  -- Check how `stdRealBasis d` splits under `π₂` and `ι₁`:
  have hstd_tan : ∀ j : Fin (2 * (d - p)),
      stdRealBasis d (finCongr hcomm_eq (Fin.castAdd (2 * p) j)) =
        ι₁ (stdRealBasis (d - p) j) := by
    intro j; funext m
    rcases Nat.even_or_odd' j.val with ⟨k, hk | hk⟩
    · have hk_lt : k < d - p := by have := j.isLt; omega
      have hLHS : stdRealBasis d ⟨2 * k, by omega⟩ m =
          Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨k, by omega⟩ : Fin d) (1 : ℂ) m := by
        simpa using congrFun (stdRealBasis_even d ⟨k, by omega⟩) m
      have hRHS_b : stdRealBasis (d - p) j =
          Pi.single (M := fun _ : Fin (d - p) ↦ ℂ) (⟨k, hk_lt⟩ : Fin (d - p)) (1 : ℂ) := by
        have hj_eq : j = ⟨2 * k, by omega⟩ := Fin.ext hk
        rw [hj_eq]; exact stdRealBasis_even (d - p) ⟨k, hk_lt⟩
      have hfin_eq : finCongr hcomm_eq (Fin.castAdd (2 * p) j) = ⟨2 * k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin_eq, hLHS, hRHS_b]
      change Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨k, by omega⟩ : Fin d) (1 : ℂ) m =
        finSplitEquiv d p hp
          (Pi.single (M := fun _ : Fin (d - p) ↦ ℂ) (⟨k, hk_lt⟩ : Fin (d - p)) (1 : ℂ), 0) m
      rw [finSplitEquiv_apply]
      split
      · rename_i j' hj'
        have hm : m = ⟨j'.val, by omega⟩ := by
          have := (Equiv.symm_apply_eq _).mp hj'
          apply Fin.ext; simpa [finSumFinEquiv] using congrArg Fin.val this
        subst hm
        by_cases hkj : j'.val = k
        · have hj'_eq : j' = ⟨k, hk_lt⟩ := Fin.ext hkj
          subst hj'_eq; simp
        · have hj'_ne : j' ≠ ⟨k, hk_lt⟩ := fun h ↦ hkj (congrArg Fin.val h)
          have hm_ne : (⟨j'.val, by omega⟩ : Fin d) ≠ ⟨k, by omega⟩ :=
            fun h ↦ hkj (congrArg Fin.val h)
          dsimp only
          rw [Pi.single_eq_of_ne hm_ne, Pi.single_eq_of_ne hj'_ne]
      · rename_i k' hk'
        have hm : m = ⟨d - p + k'.val, by omega⟩ := by
          have := (Equiv.symm_apply_eq _).mp hk'
          apply Fin.ext; simpa [finSumFinEquiv] using congrArg Fin.val this
        have hne : m ≠ ⟨k, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hm.symm.trans h); dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]; rfl
    · have hk_lt : k < d - p := by have := j.isLt; omega
      have hLHS : stdRealBasis d ⟨2 * k + 1, by omega⟩ m =
          Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨k, by omega⟩ : Fin d) Complex.I m := by
        simpa using congrFun (stdRealBasis_odd d ⟨k, by omega⟩) m
      have hRHS_b : stdRealBasis (d - p) j =
          Pi.single (M := fun _ : Fin (d - p) ↦ ℂ) (⟨k, hk_lt⟩ : Fin (d - p)) Complex.I := by
        have hj_eq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
        rw [hj_eq]; exact stdRealBasis_odd (d - p) ⟨k, hk_lt⟩
      have hfin_eq : finCongr hcomm_eq (Fin.castAdd (2 * p) j) = ⟨2 * k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin_eq, hLHS, hRHS_b]
      change Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨k, by omega⟩ : Fin d) Complex.I m =
        finSplitEquiv d p hp
          (Pi.single (M := fun _ : Fin (d - p) ↦ ℂ) (⟨k, hk_lt⟩ : Fin (d - p)) Complex.I, 0) m
      rw [finSplitEquiv_apply]
      split
      · rename_i j' hj'
        have hm : m = ⟨j'.val, by omega⟩ := by
          have := (Equiv.symm_apply_eq _).mp hj'
          apply Fin.ext; simpa [finSumFinEquiv] using congrArg Fin.val this
        subst hm
        by_cases hkj : j'.val = k
        · have hj'_eq : j' = ⟨k, hk_lt⟩ := Fin.ext hkj
          subst hj'_eq; simp
        · have hj'_ne : j' ≠ ⟨k, hk_lt⟩ := fun h ↦ hkj (congrArg Fin.val h)
          have hm_ne : (⟨j'.val, by omega⟩ : Fin d) ≠ ⟨k, by omega⟩ :=
            fun h ↦ hkj (congrArg Fin.val h)
          dsimp only
          rw [Pi.single_eq_of_ne hm_ne, Pi.single_eq_of_ne hj'_ne]
      · rename_i k' hk'
        have hm : m = ⟨d - p + k'.val, by omega⟩ := by
          have := (Equiv.symm_apply_eq _).mp hk'
          apply Fin.ext; simpa [finSumFinEquiv] using congrArg Fin.val this
        have hne : m ≠ ⟨k, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hm.symm.trans h); dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]; rfl
  have hπ₂_tan : ∀ j : Fin (2 * (d - p)),
      π₂ (stdRealBasis d (finCongr hcomm_eq (Fin.castAdd (2 * p) j))) = 0 := fun j ↦ by
    rw [hstd_tan j]
    change (ψ.symm (ψ (stdRealBasis (d - p) j, 0))).2 = 0
    rw [ψ.symm_apply_apply]
  have hπ₂_norm : ∀ k : Fin (2 * p),
      π₂ (stdRealBasis d (finCongr hcomm_eq (Fin.natAdd (2 * (d - p)) k))) =
        stdRealBasis p k := by
    intro k; funext r
    rcases Nat.even_or_odd' k.val with ⟨l, hl | hl⟩
    · have hl_lt : l < p := by have := k.isLt; omega
      have hfin_eq : finCongr hcomm_eq (Fin.natAdd (2 * (d - p)) k) =
          ⟨2 * (d - p + l), by omega⟩ := Fin.ext (by dsimp; omega)
      have hR : stdRealBasis p k =
          Pi.single (M := fun _ : Fin p ↦ ℂ) (⟨l, hl_lt⟩ : Fin p) (1 : ℂ) := by
        have hk_eq : k = ⟨2 * l, by omega⟩ := Fin.ext hl
        rw [hk_eq]; exact stdRealBasis_even p ⟨l, hl_lt⟩
      rw [hfin_eq, stdRealBasis_even d ⟨d - p + l, by omega⟩, hR]
      change (Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨d - p + l, by omega⟩ : Fin d) (1 : ℂ))
          ⟨d - p + r.val, by omega⟩ =
        Pi.single (M := fun _ : Fin p ↦ ℂ) (⟨l, hl_lt⟩ : Fin p) (1 : ℂ) r
      by_cases hrl : r.val = l
      · have hr_eq : r = ⟨l, hl_lt⟩ := Fin.ext hrl
        subst hr_eq; simp
      · have hr_ne : r ≠ ⟨l, hl_lt⟩ := fun h ↦ hrl (congrArg Fin.val h)
        have hm_ne : (⟨d - p + r.val, by omega⟩ : Fin d) ≠ ⟨d - p + l, by omega⟩ :=
          fun h ↦ hrl (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne hm_ne, Pi.single_eq_of_ne hr_ne]
    · have hl_lt : l < p := by have := k.isLt; omega
      have hfin_eq : finCongr hcomm_eq (Fin.natAdd (2 * (d - p)) k) =
          ⟨2 * (d - p + l) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hR : stdRealBasis p k =
          Pi.single (M := fun _ : Fin p ↦ ℂ) (⟨l, hl_lt⟩ : Fin p) Complex.I := by
        have hk_eq : k = ⟨2 * l + 1, by omega⟩ := Fin.ext hl
        rw [hk_eq]; exact stdRealBasis_odd p ⟨l, hl_lt⟩
      rw [hfin_eq, stdRealBasis_odd d ⟨d - p + l, by omega⟩, hR]
      change (Pi.single (M := fun _ : Fin d ↦ ℂ) (⟨d - p + l, by omega⟩ : Fin d) Complex.I)
          ⟨d - p + r.val, by omega⟩ =
        Pi.single (M := fun _ : Fin p ↦ ℂ) (⟨l, hl_lt⟩ : Fin p) Complex.I r
      by_cases hrl : r.val = l
      · have hr_eq : r = ⟨l, hl_lt⟩ := Fin.ext hrl
        subst hr_eq; simp
      · have hr_ne : r ≠ ⟨l, hl_lt⟩ := fun h ↦ hrl (congrArg Fin.val h)
        have hm_ne : (⟨d - p + r.val, by omega⟩ : Fin d) ≠ ⟨d - p + l, by omega⟩ :=
          fun h ↦ hrl (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne hm_ne, Pi.single_eq_of_ne hr_ne]
  -- Now evaluate `altWedge` using `altWedge_comm` (even × even sign = +1!) and permutation sum:
  have hcomm := altWedge_comm (a.compContinuousLinearMap π₂) b
  have hsign_even : ((-1 : ℂ) ^ ((2 * p) * (2 * (d - p)))) = 1 := by
    have hev : Even ((2 * p) * (2 * (d - p))) := ⟨2 * p * (d - p), by ring⟩
    exact hev.neg_one_pow
  rw [hsign_even, one_smul] at hcomm
  rw [altDomCast_apply, ← hcomm, altDomCast_apply]
  let u : Fin (2 * (d - p) + 2 * p) → Fin d → ℂ :=
    fun t ↦ stdRealBasis d (finCongr hcomm_eq t)
  have hu_eq : (stdRealBasis d ∘ finCongr hcast_eq) ∘ finCongr (Nat.add_comm _ _) = u :=
    funext fun _ ↦ rfl
  rw [hu_eq]
  have hfac_ne : ((Nat.factorial (2 * (d - p)) * Nat.factorial (2 * p) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  apply mul_left_cancel₀ hfac_ne
  rw [altWedge_eq_perm_sum]
  -- Only permutations preserving the tangential/normal block split contribute nonzero terms:
  let P_split : Finset (Equiv.Perm (Fin (2 * (d - p) + 2 * p))) :=
    Finset.univ.filter fun τ ↦
      ∀ k : Fin (2 * p), 2 * (d - p) ≤ (τ (Fin.natAdd (2 * (d - p)) k)).val
  have hzero_out : ∀ τ : Equiv.Perm (Fin (2 * (d - p) + 2 * p)), τ ∉ P_split →
      (Equiv.Perm.sign τ : ℤ) •
        (b (fun j ↦ u (τ (Fin.castAdd (2 * p) j))) *
          (a.compContinuousLinearMap π₂) (fun k ↦ u (τ (Fin.natAdd (2 * (d - p)) k)))) = 0 := by
    intro τ hτ
    simp only [P_split, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hτ
    obtain ⟨k, hk⟩ := hτ
    have harg0 : π₂ (u (τ (Fin.natAdd (2 * (d - p)) k))) = 0 := by
      have heq : τ (Fin.natAdd (2 * (d - p)) k) =
          Fin.castAdd (2 * p) ⟨(τ (Fin.natAdd (2 * (d - p)) k)).val, hk⟩ := Fin.ext rfl
      rw [heq]; exact hπ₂_tan _
    have ha0 : (a.compContinuousLinearMap π₂) (fun k' ↦ u (τ (Fin.natAdd (2 * (d - p)) k'))) = 0 :=
      a.map_coord_zero k harg0
    rw [ha0, mul_zero, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ P_split) (fun τ _ hτ ↦ hzero_out τ hτ)]
  -- Biject `P_split` with `Perm (Fin (2 * (d - p))) × Perm (Fin (2 * p))`:
  let toSplit : Equiv.Perm (Fin (2 * (d - p))) × Equiv.Perm (Fin (2 * p)) →
      Equiv.Perm (Fin (2 * (d - p) + 2 * p)) := fun ⟨σ₁, σ₂⟩ ↦
    finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr σ₁ σ₂).trans finSumFinEquiv)
  have htoSplit_mem : ∀ q, toSplit q ∈ P_split := fun ⟨σ₁, σ₂⟩ ↦ by
    simp only [P_split, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    have hval : toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k) =
        Fin.natAdd (2 * (d - p)) (σ₂ k) := by
      simp [toSplit]
    rw [hval]; simp
  have htoSplit_inj : Function.Injective toSplit := by
    rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ hEq
    refine Prod.ext (Equiv.ext fun j ↦ ?_) (Equiv.ext fun k ↦ ?_)
    · have h := Equiv.congr_fun hEq (Fin.castAdd (2 * p) j)
      simpa [toSplit, Fin.ext_iff] using h
    · have h := Equiv.congr_fun hEq (Fin.natAdd (2 * (d - p)) k)
      have h1 : toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k) =
          Fin.natAdd (2 * (d - p)) (σ₂ k) := by simp [toSplit]
      have h2 : toSplit (τ₁, τ₂) (Fin.natAdd (2 * (d - p)) k) =
          Fin.natAdd (2 * (d - p)) (τ₂ k) := by simp [toSplit]
      rw [h1, h2] at h
      exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
  have hP_eq : P_split = Finset.univ.image toSplit := by
    ext τ; constructor
    · intro hτ
      simp only [P_split, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      have htan : ∀ j : Fin (2 * (d - p)), (τ (Fin.castAdd (2 * p) j)).val < 2 * (d - p) := by
        intro j
        by_contra hge; push Not at hge
        let f : Fin (2 * p) ↪ Fin (2 * p) :=
          ⟨fun k ↦ ⟨(τ (Fin.natAdd (2 * (d - p)) k)).val - 2 * (d - p), by
              have := (τ (Fin.natAdd (2 * (d - p)) k)).isLt; omega⟩,
            fun k₁ k₂ h ↦ by
              have hval : (τ (Fin.natAdd (2 * (d - p)) k₁)).val =
                  (τ (Fin.natAdd (2 * (d - p)) k₂)).val := by
                have := congrArg Fin.val h; dsimp at this
                have h1 := hτ k₁; have h2 := hτ k₂; omega
              have hEq := τ.injective (Fin.ext hval)
              exact Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)⟩
        have hsurj := Finite.surjective_of_injective f.injective
        obtain ⟨k, hk⟩ := hsurj ⟨(τ (Fin.castAdd (2 * p) j)).val - 2 * (d - p), by
          have := (τ (Fin.castAdd (2 * p) j)).isLt; omega⟩
        have hv : (τ (Fin.natAdd (2 * (d - p)) k)).val = (τ (Fin.castAdd (2 * p) j)).val := by
          have hfk : (f k).val = (τ (Fin.castAdd (2 * p) j)).val - 2 * (d - p) :=
            congrArg Fin.val hk
          have hfk_eq : (f k).val = (τ (Fin.natAdd (2 * (d - p)) k)).val - 2 * (d - p) := rfl
          have h1 := hτ k; omega
        have hEq := τ.injective (Fin.ext hv)
        have := congrArg Fin.val hEq; simp at this; omega
      let σ₁_fun : Fin (2 * (d - p)) → Fin (2 * (d - p)) :=
        fun j ↦ ⟨(τ (Fin.castAdd (2 * p) j)).val, htan j⟩
      let σ₂_fun : Fin (2 * p) → Fin (2 * p) :=
        fun k ↦ ⟨(τ (Fin.natAdd (2 * (d - p)) k)).val - 2 * (d - p), by
          have := (τ (Fin.natAdd (2 * (d - p)) k)).isLt; have := hτ k; omega⟩
      have hσ₁_inj : Function.Injective σ₁_fun := fun j₁ j₂ h ↦ by
        have hval : (τ (Fin.castAdd (2 * p) j₁)).val = (τ (Fin.castAdd (2 * p) j₂)).val :=
          congrArg (Fin.val : Fin (2 * (d - p)) → ℕ) h
        have hEq := τ.injective (Fin.ext hval)
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      have hσ₂_inj : Function.Injective σ₂_fun := fun k₁ k₂ h ↦ by
        have h1 := hτ k₁; have h2 := hτ k₂
        have hv : (τ (Fin.natAdd (2 * (d - p)) k₁)).val =
            (τ (Fin.natAdd (2 * (d - p)) k₂)).val := by
          have := congrArg (Fin.val : Fin (2 * p) → ℕ) h; dsimp [σ₂_fun] at this; omega
        have hEq := τ.injective (Fin.ext hv)
        exact Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)
      let σ₁ := Equiv.ofBijective σ₁_fun ⟨hσ₁_inj, Finite.surjective_of_injective hσ₁_inj⟩
      let σ₂ := Equiv.ofBijective σ₂_fun ⟨hσ₂_inj, Finite.surjective_of_injective hσ₂_inj⟩
      refine Finset.mem_image.mpr ⟨(σ₁, σ₂), Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
      by_cases hx : x.val < 2 * (d - p)
      · let j : Fin (2 * (d - p)) := ⟨x.val, hx⟩
        have hx_eq : x = Fin.castAdd (2 * p) j := Fin.ext rfl
        rw [hx_eq]
        have h1 : toSplit (σ₁, σ₂) (Fin.castAdd (2 * p) j) = Fin.castAdd (2 * p) (σ₁ j) := by
          simp [toSplit]
        rw [h1]; apply Fin.ext; rfl
      · let k : Fin (2 * p) := ⟨x.val - 2 * (d - p), by omega⟩
        have hx_eq : x = Fin.natAdd (2 * (d - p)) k := Fin.ext (by dsimp [k]; omega)
        rw [hx_eq]
        have h1 : toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k) =
            Fin.natAdd (2 * (d - p)) (σ₂ k) := by simp [toSplit]
        rw [h1]; apply Fin.ext
        change 2 * (d - p) + ((τ (Fin.natAdd (2 * (d - p)) k)).val - 2 * (d - p)) =
          (τ (Fin.natAdd (2 * (d - p)) k)).val
        have h2 := hτ k; omega
    · rintro hmem
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
      exact htoSplit_mem q
  rw [hP_eq, Finset.sum_image (fun _ _ _ _ h ↦ htoSplit_inj h)]
  have hterm : ∀ q : Equiv.Perm (Fin (2 * (d - p))) × Equiv.Perm (Fin (2 * p)),
      (Equiv.Perm.sign (toSplit q) : ℤ) •
        (b (fun j ↦ u (toSplit q (Fin.castAdd (2 * p) j))) *
          (a.compContinuousLinearMap π₂) (fun k ↦ u (toSplit q (Fin.natAdd (2 * (d - p)) k)))) =
      a (stdRealBasis p) * b (fun i ↦ ι₁ (stdRealBasis (d - p) i)) := by
    rintro ⟨σ₁, σ₂⟩
    have hsign : Equiv.Perm.sign (toSplit (σ₁, σ₂)) =
        Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
      have h1 : toSplit (σ₁, σ₂) = Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ₁ σ₂) :=
        rfl
      rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have hb_arg : (fun j ↦ u (toSplit (σ₁, σ₂) (Fin.castAdd (2 * p) j))) =
        (fun i ↦ ι₁ (stdRealBasis (d - p) i)) ∘ σ₁ := by
      funext j
      have h1 : toSplit (σ₁, σ₂) (Fin.castAdd (2 * p) j) = Fin.castAdd (2 * p) (σ₁ j) := by
        simp [toSplit]
      rw [h1]; exact hstd_tan (σ₁ j)
    have ha_arg : (fun k ↦ π₂ (u (toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k)))) =
        stdRealBasis p ∘ σ₂ := by
      funext k
      have h1 : toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k) =
          Fin.natAdd (2 * (d - p)) (σ₂ k) := by simp [toSplit]
      rw [h1]; exact hπ₂_norm (σ₂ k)
    change (Equiv.Perm.sign (toSplit (σ₁, σ₂)) : ℤ) •
      (b.toAlternatingMap (fun j ↦ u (toSplit (σ₁, σ₂) (Fin.castAdd (2 * p) j))) *
        a.toAlternatingMap (fun k ↦ π₂ (u (toSplit (σ₁, σ₂) (Fin.natAdd (2 * (d - p)) k))))) = _
    rw [hb_arg, ha_arg, b.toAlternatingMap.map_perm, a.toAlternatingMap.map_perm, hsign]
    simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
    have hs1 : ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) = 1 := by
      have h : (Equiv.Perm.sign σ₁ : ℤ) * (Equiv.Perm.sign σ₁ : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      exact_mod_cast h
    have hs2 : ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) = 1 := by
      have h : (Equiv.Perm.sign σ₂ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      exact_mod_cast h
    change (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ)) *
        ((((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * b fun i ↦ ι₁ (stdRealBasis (d - p) i)) *
          (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * a (stdRealBasis p))) = _
    calc (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ)) *
          ((((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * b fun i ↦ ι₁ (stdRealBasis (d - p) i)) *
            (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * a (stdRealBasis p)))
        = (((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₁ : ℤ) : ℂ)) *
          (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ)) *
          (a (stdRealBasis p) * b fun i ↦ ι₁ (stdRealBasis (d - p) i)) := by ring
      _ = a (stdRealBasis p) * b fun i ↦ ι₁ (stdRealBasis (d - p) i) := by
          rw [hs1, hs2, one_mul, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- Smooth normal coordinate projection `π_Φ : U_Φ → B_ℂ(0, Φ.r₂)` of a
`HolomorphicSubmanifoldChart`. -/
def localChartNormalProj {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    RealSmoothMap (Fin d → ℂ) (Fin (p' + 1) → ℂ)
      (chartOpenInSmoothLocus Φ) (uliftBall.{u} (p' + 1) Φ.r₂) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let U_Φ := chartOpenInSmoothLocus Φ
  let B := uliftBall.{u} (p' + 1) Φ.r₂
  let fFun : U_Φ → B := fun y ↦
    ⟨ULift.up (Φ.toOpenPartialHomeomorph y.val.val).2, by
      have htgt := Φ.toOpenPartialHomeomorph.map_source y.prop
      rw [Φ.target_eq] at htgt; exact htgt.2⟩
  RealSmoothMap.ofLocalChart fFun
    (Continuous.subtype_mk (continuous_uliftUp.comp (continuous_snd.comp
      (Φ.toOpenPartialHomeomorph.continuousOn.comp_continuous
        (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.prop))) _)
    fun y ↦ by
      let eM := chartAt (Fin d → ℂ) y.val.val
      let eU₀ := eM.subtypeRestr ⟨y.val⟩
      let eU := eU₀.subtypeRestr ⟨y⟩
      let eB := chartAt (Fin (p' + 1) → ℂ) (fFun y)
      refine ⟨eU, chart_mem_atlas _ y, eB, chart_mem_atlas _ (fFun y),
        mem_chart_source _ y, mem_chart_source _ (fFun y), ?_⟩
      have hmd : ContMDiffAt (𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ))) ω
          Φ.toOpenPartialHomeomorph y.val.val :=
        Φ.contMDiffOn_toFun.contMDiffAt
          (Φ.toOpenPartialHomeomorph.open_source.mem_nhds y.prop)
      have hcd : ContDiffAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ eM.symm) (eM y.val.val) := by
        have h1 := (contMDiffAt_iff.mp hmd).2
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using h1
      have hcd_r : ContDiffAt ℝ ∞ (fun w ↦ (Φ.toOpenPartialHomeomorph (eM.symm w)).2) (eU y) :=
        ((contDiffAt_snd.comp (g := Prod.snd) _ hcd).restrict_scalars ℝ).of_le (by simp)
      have hev : (eB ∘ fFun ∘ eU.symm) =ᶠ[𝓝 (eU y)]
          (fun w ↦ (Φ.toOpenPartialHomeomorph (eM.symm w)).2) := by
        filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source _ y))] with w hw
        have h1 : (eU.symm w).val = eU₀.symm w := eU₀.subtypeRestr_symm_apply ⟨y⟩ hw
        have h2 : (eU₀.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨y.val⟩ hw.1
        change (Φ.toOpenPartialHomeomorph (eU.symm w).val.val).2 = _
        rw [h1, h2]
      exact hcd_r.congr_of_eventuallyEq hev

/-- Standard unit-integral bump `2(p'+1)`-form on `uliftBall.{u} (p' + 1) r` (`0 < ε < r`). -/
def stdNormalThomFormOnBall (p' : ℕ) {r ε : ℝ} (hε0 : 0 < ε) (hεr : ε < r) :
    letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
    CompactCInfForm (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) r) (2 * (p' + 1)) :=
  letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let α : (Fin (p' + 1) → ℂ) → ((Fin (p' + 1) → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) :=
    fun v ↦ Complex.ofRealCLM (stdNormalBump (p' + 1) ε v) • topAltFormC (p' + 1)
  have hα_cd : ContDiff ℝ ∞ α :=
    (Complex.ofRealCLM.contDiff.comp (stdNormalBump_contDiff (p' + 1) hε0)).smul contDiff_const
  compactCInfFormOfULiftOpen.{u} (uliftBall.{u} (p' + 1) r) α hα_cd
    (isCompact_closedBall (0 : Fin (p' + 1) → ℂ) ε)
    (show Metric.closedBall (0 : Fin (p' + 1) → ℂ) ε ⊆
        ULift.up ⁻¹' (uliftBall.{u} (p' + 1) r : Set (ULift.{u} (Fin (p' + 1) → ℂ))) from
      fun _ hv ↦ Metric.closedBall_subset_ball hεr hv)
    (fun v hv ↦ by
      have hgt : ε < ‖v‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hv
      dsimp only [α]
      rw [stdNormalBump_eq_zero_of_norm_ge (p' + 1) hε0 hgt.le, map_zero, zero_smul])

/-- **Single-Chart Local Thom Form `θ_{Φ, ε}`** on `chartOpenInSmoothLocus Φ` (`0 < ε < Φ.r₂`):
pullback along `localChartNormalProj Φ` of `stdNormalThomFormOnBall p' hε0 hεr`. -/
def localChartThomForm {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    RealCInfForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ) (2 * (p' + 1)) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  realCInfPullbackForm (localChartNormalProj Φ) (2 * (p' + 1))
    (stdNormalThomFormOnBall.{u} p' hε0 hεr).val

lemma localChartThomForm_closed {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    realCInfExtDeriv (Fin d → ℂ) (chartOpenInSmoothLocus Φ) (2 * (p' + 1))
      (localChartThomForm Φ hε0 hεr) = 0 := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  dsimp only [localChartThomForm]
  rw [realCInfExtDeriv_pullbackForm]
  have h0 : realCInfExtDeriv (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) Φ.r₂) (2 * (p' + 1))
      (stdNormalThomFormOnBall.{u} p' hε0 hεr).val = 0 :=
    congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero (stdNormalThomFormOnBall.{u} p' hε0 hεr))
  rw [h0, map_zero]

lemma localChartThomForm_vanish_of_norm_ge {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂)
    (y : chartOpenInSmoothLocus Φ) (hy : ε ≤ ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖)
    (eU : OpenPartialHomeomorph (chartOpenInSmoothLocus Φ) (Fin d → ℂ))
    (heU : eU ∈ atlas (Fin d → ℂ) (chartOpenInSmoothLocus Φ)) (hyeU : y ∈ eU.source) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    (localChartThomForm Φ hε0 hεr).inChart eU heU (eU y) = 0 := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  let π := localChartNormalProj Φ
  let eB := chartAt (Fin (p' + 1) → ℂ) (π.toFun y)
  have heB : eB ∈ atlas (Fin (p' + 1) → ℂ) (uliftBall.{u} (p' + 1) Φ.r₂) := chart_mem_atlas _ _
  have hsym : eU.symm (eU y) = y := eU.left_inv hyeU
  dsimp only [localChartThomForm]
  rw [realCInfPullbackForm_inChart_of_mem π _ heU heB (eU.map_source hyeU)
    (by rw [hsym]; exact mem_chart_source _ _)]
  have hpt : eB (π.toFun (eU.symm (eU y))) = (Φ.toOpenPartialHomeomorph y.val.val).2 := by
    rw [hsym]; rfl
  have htgt : eB (π.toFun (eU.symm (eU y))) ∈ eB.target := by
    rw [hsym]; exact eB.map_source (mem_chart_source _ _)
  have hin : (stdNormalThomFormOnBall.{u} p' hε0 hεr).val.inChart eB heB
      (eB (π.toFun (eU.symm (eU y)))) = 0 := by
    dsimp only [stdNormalThomFormOnBall]
    rw [compactCInfFormOfULiftOpen_inChart _ _ _ _ _ _ (π.toFun y) htgt, hpt,
      stdNormalBump_eq_zero_of_norm_ge (p' + 1) hε0 hy, map_zero, zero_smul]
  rw [hin]; ext _; rfl

/-- **Smooth-Singular Relative Thom Class of `localChartThomForm Φ hε0 hεr`**:
in `H^{2(p'+1)}_{sm}(U_Φ, {ε < ‖(Φ y).2‖}; ℂ)`, `[localChartThomForm Φ]` equals the image of
`localSubmanifoldThomClass Φ` under `relativeRatToSmoothSingular ∘ relativeMono`. -/
theorem localChartThomForm_relClass_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let U_Φ := chartOpenInSmoothLocus Φ
    let Z_pts := subvarietyComplexPoints toSpecC η
    let A_ε : Set U_Φ := Set.ofPred fun y : U_Φ ↦ ε < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖
    let hsub : A_ε ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' Z_ptsᶜ : Set U₀) := fun y hy hZ ↦ by
      have h0 : (Φ.toOpenPartialHomeomorph y.val.val).2 = 0 :=
        (Φ.mem_subvariety_iff y.val.val y.prop).mp hZ
      have hy' : ε < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖ := hy
      rw [h0, norm_zero] at hy'
      linarith
    let φ_θ : ((smoothSimplexFamily (Fin d → ℂ) U_Φ).relativeCochainComplex ℂ A_ε).obj
        (2 * (p' + 1)) :=
      ⟨realCInfDeRhamCochainMap (Fin d → ℂ) U_Φ (2 * (p' + 1)) (localChartThomForm Φ hε0 hεr),
        fun σ hσ ↦ realCInfSimplexIntegral_eq_zero_of_disjoint (C := A_εᶜ)
          (localChartThomForm Φ hε0 hεr)
          (fun y hy eU heU hyeU ↦ localChartThomForm_vanish_of_norm_ge Φ hε0 hεr y
            (not_not.mp hy).le eU heU hyeU) σ (by simpa only [compl_compl] using hσ)⟩
    have hφ_d : ((smoothSimplexFamily (Fin d → ℂ) U_Φ).relativeCochainComplex ℂ A_ε).d
        (2 * (p' + 1)) φ_θ = 0 := by
      apply Subtype.ext
      change realSmoothSingularCoboundary (Fin d → ℂ) U_Φ (2 * (p' + 1))
        (realCInfDeRhamCochainMap (Fin d → ℂ) U_Φ (2 * (p' + 1)) (localChartThomForm Φ hε0 hεr)) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap, localChartThomForm_closed, map_zero]
    ((smoothSimplexFamily (Fin d → ℂ) U_Φ).relativeCochainComplex ℂ A_ε).mkClass φ_θ hφ_d =
      relativeRatToSmoothSingular (Fin d → ℂ) U_Φ A_ε (2 * (p' + 1))
        ((contSimplexFamily U_Φ).relativeMono ℚ hsub (2 * (p' + 1))
          (SimplexFamily.contRestrictOpensRelativeEquiv ℚ U_Φ (Subtype.val ⁻¹' Z_ptsᶜ)
            (2 * (p' + 1)) (localSubmanifoldThomClass Φ))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  intro U₀ U_Φ Z_pts A_ε hsub φ_θ hφ_d
  let N := p' + 1
  let B := uliftBall.{u} N Φ.r₂
  let π := localChartNormalProj Φ
  let A_B : Set B := Set.ofPred fun w : B ↦ ε < ‖w.val.down‖
  let η_B : CompactCInfForm (Fin N → ℂ) B (2 * N) := stdNormalThomFormOnBall.{u} p' hε0 hεr
  have hηB_supp : ∀ x : B, ε < ‖x.val.down‖ →
      ∀ (e : OpenPartialHomeomorph B (Fin N → ℂ)) (he : e ∈ atlas (Fin N → ℂ) B),
        x ∈ e.source → η_B.val.inChart e he (e x) = 0 := fun x hx e he hxe ↦ by
    have hnot : x.val.down ∉ Metric.closedBall (0 : Fin N → ℂ) ε := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    dsimp only [η_B, stdNormalThomFormOnBall]
    exact compactCInfFormOfULiftOpen_eq_zero_of_notMem B _ _ _ _ _ hnot e he hxe
  have hInt_B : compactManifoldIntegral N B η_B = 1 := by
    dsimp only [η_B, stdNormalThomFormOnBall]
    rw [compactManifoldIntegral_ofULiftOpen]
    have hpt : (fun v : Fin N → ℂ ↦
        (Complex.ofRealCLM (stdNormalBump N ε v) • topAltFormC N) (stdRealBasis N)) =
        fun v ↦ Complex.ofRealCLM (stdNormalBump N ε v) := funext fun v ↦ by
      rw [ContinuousAlternatingMap.smul_apply, topAltFormC_stdRealBasis, smul_eq_mul, mul_one]
    rw [hpt, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM,
      stdNormalBump_integral_eq_one N hε0]
    · simp [Complex.ofRealCLM_apply]
    · exact (stdNormalBump_contDiff N hε0).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun v hv ↦ by
          by_contra hnot
          have hgt : ε < ‖v‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
          exact hv (stdNormalBump_eq_zero_of_norm_ge N hε0 hgt.le))
  have hstd := stdBallThomClass_eq_deRham.{u} p' hε0.le hεr η_B hηB_supp
  dsimp only at hstd
  rw [hInt_B, one_smul] at hstd
  have hπ_maps : Set.MapsTo (SimplexFamilyMap.ofRealSmooth π).toFun A_ε A_B := fun _ hy ↦ hy
  have hpb := congrArg (((SimplexFamilyMap.ofRealSmooth π).pullbackRelativeHom ℂ hπ_maps).cohom
    (2 * N)) hstd
  let φ_B : ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ A_B).obj (2 * N) :=
    ⟨realCInfDeRhamCochainMap (Fin N → ℂ) B (2 * N) η_B.val, fun σ hσ ↦
      realCInfSimplexIntegral_eq_zero_of_disjoint (C := A_Bᶜ) η_B.val
        (fun x hx e he hxe ↦ hηB_supp x (not_not.mp hx) e he hxe) σ
        (by simpa only [compl_compl] using hσ)⟩
  have hφB_d : ((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ A_B).d (2 * N)
      φ_B = 0 := by
    apply Subtype.ext
    change realSmoothSingularCoboundary (Fin N → ℂ) B (2 * N)
      (realCInfDeRhamCochainMap (Fin N → ℂ) B (2 * N) η_B.val) = 0
    have h0 : realCInfExtDeriv (Fin N → ℂ) B (2 * N) η_B.val = 0 :=
      congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η_B)
    rw [realSmoothSingularCoboundary_deRhamCochainMap, h0, map_zero]
  have hLHS_eq :
      ((SimplexFamilyMap.ofRealSmooth π).pullbackRelativeHom ℂ hπ_maps).cohom (2 * N)
          (((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ A_B).mkClass φ_B hφB_d) =
        ((smoothSimplexFamily (Fin d → ℂ) U_Φ).relativeCochainComplex ℂ A_ε).mkClass φ_θ hφ_d := by
    rw [pullbackRelativeHom_cohom_mkClass_eq]
    apply Subtype.ext; funext σ
    exact (realCInfSimplexIntegral_pullbackForm π σ η_B.val).symm
  have hLHS_match :
      ((SimplexFamilyMap.ofRealSmooth π).pullbackRelativeHom ℂ hπ_maps).cohom (2 * N)
          (((smoothSimplexFamily (Fin N → ℂ) B).relativeCochainComplex ℂ A_B).mkClass φ_B hφB_d) =
        ((SimplexFamilyMap.ofRealSmooth π).pullbackRelativeHom ℂ hπ_maps).cohom (2 * N)
          (relativeRatToSmoothSingular (Fin N → ℂ) B A_B (2 * N)
            ((contSimplexFamily B).relativeMono ℚ
              (fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hε0.le hx)) (2 * N)
              (stdBallThomClass.{u} p' Φ.hr₂))) := hpb
  rw [hLHS_eq] at hLHS_match
  refine hLHS_match.trans ?_
  -- Match RHS cocycle directly with `localSubmanifoldThomClass Φ`:
  dsimp only [localSubmanifoldThomClass]
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨zB, hzB⟩ := Submodule.Quotient.mk_surjective _ (stdBallThomClass.{u} p' Φ.hr₂)
  rw [← hzB]
  rfl

end EuclideanGaugeAndLocalThomForms

-- === SECTION 4: Single-Chart Fubini Limit, Annulus Vanishing, and Relative MV Naturality ===

section SingleChartLimitAndRelativeMV

/-- `finSplitEquiv d p hp` preserves Lebesgue measure `volume` on `(ℂ^{d-p} × ℂ^p) ≃ ℂ^d`. -/
private lemma finSplitEquiv_measurePreserving (d p : ℕ) (hp : p ≤ d) :
    MeasureTheory.MeasurePreserving (finSplitEquiv d p hp) volume volume := by
  let eIdx : Fin (d - p) ⊕ Fin p ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hp))
  have h1 := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin (d - p) ⊕ Fin p ↦ ℂ)
  have h2 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℂ) eIdx
  have hcomp := h2.comp h1
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℂ) eIdx ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (d - p) ⊕ Fin p ↦ ℂ)).symm) =
      (finSplitEquiv d p hp : ((Fin (d - p) → ℂ) × (Fin p → ℂ)) → (Fin d → ℂ)) := by
    funext ⟨u, v⟩; funext i
    rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, finSplitEquiv_apply]
    have hi : i = eIdx (eIdx.symm i) := (eIdx.apply_symm_apply i).symm
    conv_lhs => rw [hi]
    rw [Equiv.piCongrLeft_apply]
    cases eIdx.symm i <;> simp
  rwa [hfun] at hcomp

/-- The open polydisc `Ω_Φ ⊆ ULift (Fin d → ℂ)` corresponding to a `HolomorphicSubmanifoldChart`
via `finSplitEquiv`. -/
private def submanifoldChartULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d) :
    Opens (ULift.{u} (Fin d → ℂ)) :=
  let ψ := finSplitEquiv d (p' + 1) hp
  ⟨{w | (ψ.symm w.down).1 ∈ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ.r₁ ∧
        (ψ.symm w.down).2 ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) Φ.r₂},
    (((Metric.isOpen_ball.preimage (continuous_fst.comp ψ.symm.continuous)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp ψ.symm.continuous))).preimage
      continuous_uliftDown)⟩

private lemma mem_submanifoldChartULiftOpen_iff {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    (w : ULift.{u} (Fin d → ℂ)) :
    w ∈ submanifoldChartULiftOpen.{u} Φ hp ↔
      ((finSplitEquiv d (p' + 1) hp).symm w.down).1 ∈ Metric.ball 0 Φ.r₁ ∧
      ((finSplitEquiv d (p' + 1) hp).symm w.down).2 ∈ Metric.ball 0 Φ.r₂ := Iff.rfl

/-- Biholomorphism `Ω_Φ → chartOpenInSmoothLocus Φ` via `Φ.symm ∘ ψ.symm`. -/
private def submanifoldChartFromULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      (submanifoldChartULiftOpen.{u} Φ hp) (chartOpenInSmoothLocus Φ) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω := submanifoldChartULiftOpen.{u} Φ hp
  let fFun : Ω → chartOpenInSmoothLocus Φ := fun w ↦
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact w.prop
    have hsrc : Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down) ∈
        Φ.toOpenPartialHomeomorph.source := Φ.toOpenPartialHomeomorph.map_target htgt
    ⟨⟨Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down),
      holomorphicSubmanifoldChart_notMem_sing Φ hsrc⟩, hsrc⟩
  RealSmoothMap.ofLocalChart fFun
    (Continuous.subtype_mk (Continuous.subtype_mk
      (Φ.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (ψ.symm.continuous.comp (continuous_uliftDown.comp continuous_subtypeVal)) fun w ↦ by
          rw [Φ.target_eq]; exact w.prop) _) _)
    fun w ↦ by
      let eΩ := chartAt (Fin d → ℂ) w
      let eM := chartAt (Fin d → ℂ) (fFun w).val.val
      let eU₀ := eM.subtypeRestr ⟨(fFun w).val⟩
      let eU := eU₀.subtypeRestr ⟨fFun w⟩
      refine ⟨eΩ, chart_mem_atlas _ w, eU, chart_mem_atlas _ (fFun w),
        mem_chart_source _ w, mem_chart_source _ (fFun w), ?_⟩
      have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
        rw [Φ.target_eq]; exact w.prop
      have hmd : ContMDiffAt (𝓘(ℂ, (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)))
          (𝓘(ℂ, Fin d → ℂ)) ω Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down) :=
        Φ.contMDiffOn_invFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds htgt)
      have hcd : ContDiffAt ℂ ω (eM ∘ Φ.toOpenPartialHomeomorph.symm) (ψ.symm w.val.down) := by
        have h1 := (contMDiffAt_iff.mp hmd).2
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using h1
      have hcd_r : ContDiffAt ℝ ∞ (fun z ↦ eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm z)))
          (eΩ w) :=
        ((hcd.comp (eΩ w) ψ.symm.contDiff.contDiffAt).restrict_scalars ℝ).of_le (by simp)
      have hev : (eU ∘ fFun ∘ eΩ.symm) =ᶠ[𝓝 (eΩ w)]
          (fun z ↦ eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm z))) := by
        filter_upwards [eΩ.open_target.mem_nhds (eΩ.map_source (mem_chart_source _ w))] with z hz
        change eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm (eΩ.symm z).val.down)) = _
        have h1 : (eΩ.symm z).val.down = z := eΩ.right_inv hz
        rw [h1]
      exact hcd_r.congr_of_eventuallyEq hev

/-- Inverse biholomorphism `chartOpenInSmoothLocus Φ → Ω_Φ` via `ψ ∘ Φ`. -/
private def submanifoldChartToULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      (chartOpenInSmoothLocus Φ) (submanifoldChartULiftOpen.{u} Φ hp) :=
  letI := smoothProjectiveChartedSpace d toSpecC
  letI := smoothProjectiveIsManifold d toSpecC
  letI := isManifold_real_infty d (ComplexPoints toSpecC)
  letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω := submanifoldChartULiftOpen.{u} Φ hp
  let gFun : chartOpenInSmoothLocus Φ → Ω := fun y ↦
    ⟨ULift.up (finSplitEquiv d (p' + 1) hp (Φ.toOpenPartialHomeomorph y.val.val)),
      (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
        have htgt := Φ.toOpenPartialHomeomorph.map_source y.prop
        rw [Φ.target_eq] at htgt
        dsimp only
        rw [(finSplitEquiv d (p' + 1) hp).symm_apply_apply]
        exact ⟨htgt.1, htgt.2⟩)⟩
  RealSmoothMap.ofLocalChart gFun
    (Continuous.subtype_mk (continuous_uliftUp.comp (ψ.continuous.comp
      (Φ.toOpenPartialHomeomorph.continuousOn_toFun.comp_continuous
        (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.prop))) _)
    fun y ↦ by
      let eM := chartAt (Fin d → ℂ) y.val.val
      let eU₀ := eM.subtypeRestr ⟨y.val⟩
      let eU := eU₀.subtypeRestr ⟨y⟩
      let eΩ := chartAt (Fin d → ℂ) (gFun y)
      refine ⟨eU, chart_mem_atlas _ y, eΩ, chart_mem_atlas _ (gFun y),
        mem_chart_source _ y, mem_chart_source _ (gFun y), ?_⟩
      have hmd : ContMDiffAt (𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ))) ω
          Φ.toOpenPartialHomeomorph y.val.val :=
        Φ.contMDiffOn_toFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_source.mem_nhds y.prop)
      have hcd : ContDiffAt ℂ ω (Φ.toOpenPartialHomeomorph ∘ eM.symm) (eM y.val.val) := by
        have h1 := (contMDiffAt_iff.mp hmd).2
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
          id_eq, contDiffWithinAt_univ] using h1
      have hcd_r : ContDiffAt ℝ ∞ (fun w ↦ ψ (Φ.toOpenPartialHomeomorph (eM.symm w))) (eU y) :=
        ((ψ.contDiff.contDiffAt.comp (eU y) hcd).restrict_scalars ℝ).of_le (by simp)
      have hev : (eΩ ∘ gFun ∘ eU.symm) =ᶠ[𝓝 (eU y)]
          (fun w ↦ ψ (Φ.toOpenPartialHomeomorph (eM.symm w))) := by
        filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source _ y))] with w hw
        have h1 : (eU.symm w).val = eU₀.symm w := eU₀.subtypeRestr_symm_apply ⟨y⟩ hw
        have h2 : (eU₀.symm w).val = eM.symm w := eM.subtypeRestr_symm_apply ⟨y.val⟩ hw.1
        change ψ (Φ.toOpenPartialHomeomorph (eU.symm w).val.val) = _
        rw [h1, h2]
      exact hcd_r.congr_of_eventuallyEq hev

/-- Helper: `submanifoldChartFromULiftOpen` is holomorphic in complex atlas charts. -/
private lemma submanifoldChartFromULiftOpen_holo {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    let Ω := submanifoldChartULiftOpen.{u} Φ hp
    let U_Φ := chartOpenInSmoothLocus Φ
    let h_Φ := submanifoldChartFromULiftOpen.{u} Φ hp
    ∀ (e₁ : OpenPartialHomeomorph Ω (Fin d → ℂ)) (_he₁ : e₁ ∈ atlas (Fin d → ℂ) Ω)
      (e₂ : OpenPartialHomeomorph U_Φ (Fin d → ℂ)) (_he₂ : e₂ ∈ atlas (Fin d → ℂ) U_Φ)
      (w : Fin d → ℂ), w ∈ e₁.target → h_Φ.toFun (e₁.symm w) ∈ e₂.source →
        DifferentiableAt ℂ (e₂ ∘ h_Φ.toFun ∘ e₁.symm) w := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro Ω U_Φ h_Φ e₁ he₁ e₂ he₂ w hw hsrc
  let ψ := finSplitEquiv d (p' + 1) hp
  let xΩ := e₁.symm w
  let y := h_Φ.toFun xΩ
  let eΩ0 := chartAt (Fin d → ℂ) xΩ
  let eU0 := chartAt (Fin d → ℂ) y
  let eM := chartAt (Fin d → ℂ) y.val.val
  have htr1 : ContDiffAt ℂ ω (e₁.symm.trans eΩ0) w := by
    have hmem := StructureGroupoid.compatible (contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ))) he₁
      (chart_mem_atlas _ xΩ)
    have hcdOn : ContDiffOn ℂ ω (e₁.symm.trans eΩ0) (e₁.symm.trans eΩ0).source := by
      simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
        Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
    exact hcdOn.contDiffAt ((e₁.symm.trans eΩ0).open_source.mem_nhds
      ⟨hw, by change e₁.symm w ∈ eΩ0.source; exact mem_chart_source _ xΩ⟩)
  have htr2 : ContDiffAt ℂ ω (eU0.symm.trans e₂) (eU0 y) := by
    have hmem := StructureGroupoid.compatible (contDiffGroupoid ω (𝓘(ℂ, Fin d → ℂ)))
      (chart_mem_atlas _ y) he₂
    have hcdOn : ContDiffOn ℂ ω (eU0.symm.trans e₂) (eU0.symm.trans e₂).source := by
      simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
        Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
    exact hcdOn.contDiffAt ((eU0.symm.trans e₂).open_source.mem_nhds
      ⟨eU0.map_source (mem_chart_source _ y), by
        change eU0.symm (eU0 y) ∈ e₂.source
        rw [eU0.left_inv (mem_chart_source _ y)]; exact hsrc⟩)
  have htgt : ψ.symm xΩ.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
    rw [Φ.target_eq]; exact xΩ.prop
  have hy_val : Φ.toOpenPartialHomeomorph.symm (ψ.symm xΩ.val.down) = y.val.val := rfl
  have hmd : ContMDiffAt (𝓘(ℂ, (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)))
      (𝓘(ℂ, Fin d → ℂ)) ω Φ.toOpenPartialHomeomorph.symm (ψ.symm xΩ.val.down) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.toOpenPartialHomeomorph.open_target.mem_nhds htgt)
  have hmid : ContDiffAt ℂ ω (fun z ↦ eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm z)))
      (eΩ0 xΩ) := by
    have h1 := (contMDiffAt_iff.mp hmd).2
    rw [hy_val] at h1
    have h2 : ContDiffAt ℂ ω (eM ∘ Φ.toOpenPartialHomeomorph.symm) (ψ.symm xΩ.val.down) := by
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Set.range_id, Function.id_comp, Function.comp_id,
        id_eq, contDiffWithinAt_univ] using h1
    exact h2.comp (eΩ0 xΩ) ψ.symm.contDiff.contDiffAt
  have hpt : eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm (eΩ0 xΩ))) = eU0 y := by
    change eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm xΩ.val.down)) = eM y.val.val
    rw [hy_val]
  have hcomp := (hpt.symm ▸ htr2).comp w (hmid.comp w htr1)
  have hopenN : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (h_Φ.toFun ⁻¹' eU0.source)) :=
    e₁.isOpen_inter_preimage_symm (eU0.open_source.preimage h_Φ.continuous)
  have hev : (e₂ ∘ h_Φ.toFun ∘ e₁.symm) =ᶠ[𝓝 w]
      ((eU0.symm.trans e₂) ∘ (fun z ↦ eM (Φ.toOpenPartialHomeomorph.symm (ψ.symm z))) ∘
        (e₁.symm.trans eΩ0)) := by
    filter_upwards [hopenN.mem_nhds
      ⟨hw, by change h_Φ.toFun (e₁.symm w) ∈ eU0.source; exact mem_chart_source _ y⟩] with u hu
    change e₂ (h_Φ.toFun (e₁.symm u)) = e₂ (eU0.symm (eU0 (h_Φ.toFun (e₁.symm u))))
    rw [eU0.left_inv hu.2]
  exact (hcomp.congr_of_eventuallyEq hev).differentiableAt (by simp)

/-- Helper 1 for `localChartThomForm_wedge_tendsto`: single-chart Fubini formula for
`∫_{U_Φ} θ_{Φ, ε} ∧ γ`. -/
private lemma localChartThomForm_wedge_integral_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} (hp : p' + 1 ≤ d)
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (γ : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         letI := isManifold_real_infty d (ComplexPoints toSpecC)
         CompactCInfForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ) (2 * (d - (p' + 1))))
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    let ψ := finSplitEquiv d (p' + 1) hp
    let ι₁ : (Fin (d - (p' + 1)) → ℂ) →L[ℝ] (Fin d → ℂ) :=
      (ψ.toContinuousLinearMap.restrictScalars ℝ).comp
        (ContinuousLinearMap.inl ℝ (Fin (d - (p' + 1)) → ℂ) (Fin (p' + 1) → ℂ))
    let Ω := submanifoldChartULiftOpen.{u} Φ hp
    let w₀ : Ω := ⟨ULift.up 0, (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
      rw [map_zero]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩)⟩
    let eΩ := chartAt (Fin d → ℂ) w₀
    let gForm := (realCInfPullbackForm (submanifoldChartFromULiftOpen.{u} Φ hp)
      (2 * (d - (p' + 1))) γ.val).inChart eΩ (chart_mem_atlas _ w₀)
    compactManifoldIntegral d (chartOpenInSmoothLocus Φ)
      (compactCInfCastDeg (by omega : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d)
        (compactCInfWedgeRight d (chartOpenInSmoothLocus Φ) (2 * (p' + 1))
          (2 * (d - (p' + 1))) (localChartThomForm Φ hε0 hεr) γ)) =
    ∫ u : Fin (d - (p' + 1)) → ℂ,
      ∫ v : Fin (p' + 1) → ℂ,
        (stdNormalBump (p' + 1) ε v : ℂ) *
          gForm (ψ (u, v)) (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  intro ψ ι₁ Ω w₀ eΩ gForm
  have hcast : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d := by omega
  let π₂ : (Fin d → ℂ) →L[ℝ] (Fin (p' + 1) → ℂ) :=
    (ContinuousLinearMap.snd ℝ (Fin (d - (p' + 1)) → ℂ) (Fin (p' + 1) → ℂ)).comp
      (ψ.symm.toContinuousLinearMap.restrictScalars ℝ)
  let U_Φ := chartOpenInSmoothLocus Φ
  let h_Φ := submanifoldChartFromULiftOpen.{u} Φ hp
  let h_Φ_inv := submanifoldChartToULiftOpen.{u} Φ hp
  have hleft : ∀ w : Ω, h_Φ_inv.toFun (h_Φ.toFun w) = w := fun w ↦ by
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact w.prop
    apply Subtype.ext; apply ULift.ext
    change ψ (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down))) =
      w.val.down
    rw [Φ.toOpenPartialHomeomorph.right_inv htgt, ψ.apply_symm_apply]
  have hright : ∀ y : U_Φ, h_Φ.toFun (h_Φ_inv.toFun y) = y := fun y ↦ by
    apply Subtype.ext; apply Subtype.ext
    change Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))) =
      y.val.val
    rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv y.prop]
  have heΩ : eΩ ∈ atlas (Fin d → ℂ) Ω := chart_mem_atlas _ w₀
  have heΩ_src : ∀ w : Ω, w ∈ eΩ.source := fun _ ↦ by
    rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact Set.mem_univ _
  have heΩ_tgt : eΩ.target = ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) :=
    Set.ext fun _ ↦ by
      rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl]
      simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
  obtain ⟨K_γ, hKγ_comp, hγ_supp⟩ := γ.prop
  let K_Ω : Set (Fin d → ℂ) := (fun w : Ω ↦ w.val.down) '' (h_Φ_inv.toFun '' K_γ)
  have hKΩ_comp : IsCompact K_Ω :=
    (hKγ_comp.image h_Φ_inv.continuous).image (continuous_uliftDown.comp continuous_subtypeVal)
  have hKΩ_sub : K_Ω ⊆ ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) := by
    rintro _ ⟨w, _, rfl⟩; exact w.prop
  have hgForm_zero : ∀ w ∉ K_Ω, gForm w = 0 := fun w hw ↦ by
    by_cases hwΩ : w ∈ eΩ.target
    · let xΩ : Ω := eΩ.symm w
      have hx_not : h_Φ.toFun xΩ ∉ K_γ := fun hmem ↦ by
        apply hw
        refine ⟨h_Φ_inv.toFun (h_Φ.toFun xΩ), ⟨h_Φ.toFun xΩ, hmem, rfl⟩, ?_⟩
        rw [hleft]; exact eΩ.right_inv hwΩ
      let eU := chartAt (Fin d → ℂ) (h_Φ.toFun xΩ)
      dsimp only [gForm]
      rw [realCInfPullbackForm_inChart_of_mem h_Φ γ.val heΩ (chart_mem_atlas _ _) hwΩ
        (mem_chart_source _ _)]
      rw [hγ_supp _ hx_not eU (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    · exact (realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).zero_outside eΩ heΩ w hwΩ
  have hgForm_cd : ContDiff ℝ ∞ gForm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ eΩ.target
    · exact ((realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).contDiffOn eΩ heΩ).contDiffAt
        (eΩ.open_target.mem_nhds hw)
    · have hnot : w ∉ K_Ω := fun h ↦ hw (heΩ_tgt.symm ▸ hKΩ_sub h)
      have hev : gForm =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hKΩ_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
        exact hgForm_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let G : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) → ℂ :=
    fun q ↦ gForm (ψ q) (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i))
  have hG_cont : Continuous G := by
    let ev : ((Fin d → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i))
    exact ev.continuous.comp (hgForm_cd.continuous.comp ψ.continuous)
  let η_ε : CompactCInfForm (Fin d → ℂ) U_Φ (2 * d) :=
    compactCInfCastDeg hcast
      (compactCInfWedgeRight d U_Φ (2 * (p' + 1)) (2 * (d - (p' + 1)))
        (localChartThomForm Φ hε0 hεr) γ)
  rw [← compactManifoldIntegral_pullback_eq_of_biholomorphism h_Φ h_Φ_inv hleft hright
    (submanifoldChartFromULiftOpen_holo Φ hp) η_ε]
  let α_ε : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ) := fun w ↦
    Complex.ofRealCLM (stdNormalBump (p' + 1) ε (π₂ w)) •
      altDomCast hcast (altWedge ((topAltFormC (p' + 1)).compContinuousLinearMap π₂) (gForm w))
  have hα_cd : ContDiff ℝ ∞ α_ε := by
    let wedgeCLM : ((Fin d → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) →L[ℝ]
        ((Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℂ) :=
      (altDomCast hcast).toContinuousLinearMap.comp
        (altWedgeCLM d (2 * (p' + 1)) (2 * (d - (p' + 1)))
          ((topAltFormC (p' + 1)).compContinuousLinearMap π₂))
    exact (Complex.ofRealCLM.contDiff.comp
      ((stdNormalBump_contDiff (p' + 1) hε0).comp π₂.contDiff)).smul
      (wedgeCLM.contDiff.comp hgForm_cd)
  have hα_supp : ∀ w ∉ K_Ω, α_ε w = 0 := fun w hw ↦ by
    dsimp only [α_ε]; rw [hgForm_zero w hw, altWedge_zero_right_form, map_zero, smul_zero]
  let formΩ := compactCInfFormOfULiftOpen.{u} Ω α_ε hα_cd hKΩ_comp hKΩ_sub hα_supp
  have hform_eq : ∀ hp_comp,
      (⟨realCInfPullbackForm h_Φ (2 * d) η_ε.val, hp_comp⟩ :
        CompactCInfForm (Fin d → ℂ) Ω (2 * d)) = formΩ := by
    intro hp_comp
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · let xΩ : Ω := e.symm w
      have hcomp_tr : (e.symm.trans eΩ) w = xΩ.val.down := rfl
      have htr_mem : w ∈ (e.symm.trans eΩ).source := ⟨hw, heΩ_src xΩ⟩
      rw [← (realCInfPullbackForm h_Φ (2 * d) η_ε.val).pullback_compat e he eΩ heΩ w htr_mem,
        ← formΩ.val.pullback_compat e he eΩ heΩ w htr_mem, hcomp_tr]
      congr 1
      have hxtgt : xΩ.val.down ∈ eΩ.target := by rw [heΩ_tgt]; exact xΩ.prop
      have hsym_xΩ : eΩ.symm xΩ.val.down = xΩ := eΩ.left_inv (heΩ_src xΩ)
      have hformΩ_pt : formΩ.val.inChart eΩ heΩ xΩ.val.down = α_ε xΩ.val.down := by
        dsimp only [formΩ]
        exact compactCInfFormOfULiftOpen_inChart Ω α_ε hα_cd hKΩ_comp hKΩ_sub hα_supp w₀ hxtgt
      rw [hformΩ_pt]
      let yU : U_Φ := h_Φ.toFun xΩ
      let eU := chartAt (Fin d → ℂ) yU
      have heU : eU ∈ atlas (Fin d → ℂ) U_Φ := chart_mem_atlas _ yU
      have hy_src : yU ∈ eU.source := mem_chart_source _ yU
      rw [realCInfPullbackForm_inChart_of_mem h_Φ η_ε.val heΩ heU hxtgt
        (by rw [hsym_xΩ]; exact hy_src), hsym_xΩ]
      change ((realCInfCastDeg hcast (realCInfWedge d U_Φ (2 * (p' + 1)) (2 * (d - (p' + 1)))
          (localChartThomForm Φ hε0 hεr) γ.val)).inChart eU heU (eU yU)).compContinuousLinearMap
          (fderiv ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down) = _
      rw [realCInfCastDeg_inChart, realCInfWedge_inChart]
      have hcast_clm : ∀ (ξ : (Fin d → ℂ) [⋀^Fin (2 * (p' + 1) + 2 * (d - (p' + 1)))]→L[ℝ] ℂ)
          (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
          (altDomCast hcast ξ).compContinuousLinearMap A =
            altDomCast hcast (ξ.compContinuousLinearMap A) := fun _ _ ↦ by ext _; rfl
      rw [hcast_clm, altWedge_compContinuousLinearMap]
      let π := localChartNormalProj Φ
      let B := uliftBall.{u} (p' + 1) Φ.r₂
      let eB := chartAt (Fin (p' + 1) → ℂ) (π.toFun yU)
      have heB : eB ∈ atlas (Fin (p' + 1) → ℂ) B := chart_mem_atlas _ _
      have hθ_pt : ((localChartThomForm Φ hε0 hεr).inChart eU heU (eU yU)).compContinuousLinearMap
          (fderiv ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down) =
          Complex.ofRealCLM (stdNormalBump (p' + 1) ε (π₂ xΩ.val.down)) •
            (topAltFormC (p' + 1)).compContinuousLinearMap π₂ := by
        dsimp only [localChartThomForm]
        rw [realCInfPullbackForm_inChart_of_mem π _ heU heB (eU.map_source hy_src)
          (by rw [eU.left_inv hy_src]; exact mem_chart_source _ _),
          eU.left_inv hy_src]
        have hB_tgt : eB (π.toFun yU) ∈ eB.target := eB.map_source (mem_chart_source _ _)
        have hB_in : (stdNormalThomFormOnBall.{u} p' hε0 hεr).val.inChart eB heB
            (eB (π.toFun yU)) =
            Complex.ofRealCLM (stdNormalBump (p' + 1) ε (π₂ xΩ.val.down)) •
              topAltFormC (p' + 1) := by
          dsimp only [stdNormalThomFormOnBall]
          rw [compactCInfFormOfULiftOpen_inChart _ _ _ _ _ _ (π.toFun yU) hB_tgt]
          have hpt_eq : eB (π.toFun yU) = π₂ xΩ.val.down := by
            have htgt : ψ.symm xΩ.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
              rw [Φ.target_eq]; exact xΩ.prop
            change (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm
              (ψ.symm xΩ.val.down))).2 = (ψ.symm xΩ.val.down).2
            rw [Φ.toOpenPartialHomeomorph.right_inv htgt]
          rw [hpt_eq]
        rw [hB_in]
        have hcomp_fd : (fderiv ℝ (eB ∘ π.toFun ∘ eU.symm) (eU yU)).comp
            (fderiv ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down) = π₂ := by
          have hd1 : DifferentiableAt ℝ (eB ∘ π.toFun ∘ eU.symm) (eU yU) :=
            ((π.contDiffOn_inCharts heU heB).contDiffAt
              ((eU.isOpen_inter_preimage_symm (eB.open_source.preimage π.continuous)).mem_nhds
                ⟨eU.map_source hy_src, by
                  change π.toFun (eU.symm (eU yU)) ∈ eB.source
                  rw [eU.left_inv hy_src]; exact mem_chart_source _ _⟩)
            ).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down :=
            ((h_Φ.contDiffOn_inCharts heΩ heU).contDiffAt
              ((eΩ.isOpen_inter_preimage_symm (eU.open_source.preimage h_Φ.continuous)).mem_nhds
                ⟨hxtgt, by
                  change h_Φ.toFun (eΩ.symm xΩ.val.down) ∈ eU.source
                  rw [hsym_xΩ]; exact hy_src⟩)).differentiableAt (by simp)
          have hev_π : ((eB ∘ π.toFun ∘ eU.symm) ∘ (eU ∘ h_Φ.toFun ∘ eΩ.symm)) =ᶠ[𝓝 xΩ.val.down]
              π₂ := by
            have hopen : IsOpen (eΩ.target ∩ eΩ.symm ⁻¹' (h_Φ.toFun ⁻¹' eU.source)) :=
              eΩ.isOpen_inter_preimage_symm (eU.open_source.preimage h_Φ.continuous)
            filter_upwards [hopen.mem_nhds ⟨hxtgt, by
              change h_Φ.toFun (eΩ.symm xΩ.val.down) ∈ eU.source
              rw [hsym_xΩ]; exact hy_src⟩] with u hu
            have huΩ : ULift.up u ∈ Ω := by
              have h := hu.1
              rwa [heΩ_tgt] at h
            have hu_tgt : ψ.symm u ∈ Φ.toOpenPartialHomeomorph.target := by
              rw [Φ.target_eq]; exact huΩ
            have hsym_u : (eΩ.symm u).val.down = u := eΩ.right_inv hu.1
            change (Φ.toOpenPartialHomeomorph (eU.symm (eU (h_Φ.toFun (eΩ.symm u)))).val.val).2 =
              (ψ.symm u).2
            rw [eU.left_inv hu.2]
            change (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm
              (ψ.symm (eΩ.symm u).val.down))).2 = (ψ.symm u).2
            rw [hsym_u, Φ.toOpenPartialHomeomorph.right_inv hu_tgt]
          have hev_pt : (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down = eU yU := by
            change eU (h_Φ.toFun (eΩ.symm xΩ.val.down)) = eU yU
            rw [hsym_xΩ]
          rw [← hev_pt] at hd1 ⊢
          rw [← fderiv_comp xΩ.val.down hd1 hd2, hev_π.fderiv_eq, π₂.fderiv]
        ext v
        change Complex.ofRealCLM (stdNormalBump (p' + 1) ε (π₂ xΩ.val.down)) *
            topAltFormC (p' + 1) (fun i ↦
              ((fderiv ℝ (eB ∘ π.toFun ∘ eU.symm) (eU yU)).comp
                (fderiv ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down)) (v i)) = _
        rw [hcomp_fd]; rfl
      have hγ_pt : (γ.val.inChart eU heU (eU yU)).compContinuousLinearMap
          (fderiv ℝ (eU ∘ h_Φ.toFun ∘ eΩ.symm) xΩ.val.down) = gForm xΩ.val.down := by
        dsimp only [gForm]
        rw [realCInfPullbackForm_inChart_of_mem h_Φ γ.val heΩ heU hxtgt
          (by rw [hsym_xΩ]; exact hy_src), hsym_xΩ]
      rw [hθ_pt, hγ_pt]
      dsimp only [α_ε]
      rw [altWedge_smul_left]; ext _; rfl
    · rw [(realCInfPullbackForm h_Φ (2 * d) η_ε.val).zero_outside e he w hw,
        formΩ.val.zero_outside e he w hw]
  rw [hform_eq]
  dsimp only [formΩ]
  rw [compactManifoldIntegral_ofULiftOpen]
  have hpt_eval : (fun w : Fin d → ℂ ↦ α_ε w (stdRealBasis d)) =
      fun w ↦ (stdNormalBump (p' + 1) ε (π₂ w) : ℂ) *
        gForm w (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i)) := funext fun w ↦ by
    dsimp only [α_ε]
    rw [ContinuousAlternatingMap.smul_apply,
      altWedge_normalTop_tangentialTop_stdRealBasis hp (topAltFormC (p' + 1)) (gForm w),
      topAltFormC_stdRealBasis, one_mul]
    rfl
  rw [hpt_eval, ← (finSplitEquiv_measurePreserving d (p' + 1) hp).integral_comp
    ψ.toHomeomorph.measurableEmbedding]
  have hG_int : MeasureTheory.Integrable (fun q : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) ↦
      (stdNormalBump (p' + 1) ε q.2 : ℂ) * G q) (volume.prod volume) := by
    have hcont : Continuous (fun q : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) ↦
        (stdNormalBump (p' + 1) ε q.2 : ℂ) * G q) :=
      (Complex.continuous_ofReal.comp ((stdNormalBump_contDiff (p' + 1) hε0).continuous.comp
        continuous_snd)).mul hG_cont
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hKΩ_comp.image ψ.symm.continuous)
        fun q hq ↦ ?_)
    by_contra hnot
    have hnotΩ : ψ q ∉ K_Ω := fun h ↦ hnot ⟨ψ q, h, ψ.symm_apply_apply q⟩
    have hG0 : G q = 0 := by dsimp only [G]; rw [hgForm_zero (ψ q) hnotΩ]; rfl
    exact hq (by dsimp only; rw [hG0, mul_zero])
  have hEq_fun : (fun q : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) ↦
      (stdNormalBump (p' + 1) ε (π₂ (ψ q)) : ℂ) *
        gForm (ψ q) (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i))) =
      fun q ↦ (stdNormalBump (p' + 1) ε q.2 : ℂ) * G q := funext fun q ↦ by
    have hπ : π₂ (ψ q) = q.2 := by
      change (ψ.symm (ψ q)).2 = q.2; rw [ψ.symm_apply_apply]
    rw [hπ]
  rw [hEq_fun, MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.integral_prod _ hG_int

/-- Helper 2 for `localChartThomForm_wedge_tendsto`: single-chart tangential integral formula for
`∫_{Z_reg} ι_{Z_reg}^* (ext₀ γ)`. -/
private lemma subvarietySmoothPullback_extendByZero_integral_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    (hp : p' + 1 ≤ d) {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (γ : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         letI := isManifold_real_infty d (ComplexPoints toSpecC)
         CompactCInfForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ) (2 * (d - (p' + 1)))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    letI := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
    letI := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
    letI := isManifold_real_infty (d - (p' + 1))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let ψ := finSplitEquiv d (p' + 1) hp
    let ι₁ : (Fin (d - (p' + 1)) → ℂ) →L[ℝ] (Fin d → ℂ) :=
      (ψ.toContinuousLinearMap.restrictScalars ℝ).comp
        (ContinuousLinearMap.inl ℝ (Fin (d - (p' + 1)) → ℂ) (Fin (p' + 1) → ℂ))
    let Ω := submanifoldChartULiftOpen.{u} Φ hp
    let w₀ : Ω := ⟨ULift.up 0, (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
      rw [map_zero]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩)⟩
    let eΩ := chartAt (Fin d → ℂ) w₀
    let gForm := (realCInfPullbackForm (submanifoldChartFromULiftOpen.{u} Φ hp)
      (2 * (d - (p' + 1))) γ.val).inChart eΩ (chart_mem_atlas _ w₀)
    compactManifoldIntegral (d - (p' + 1))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
      (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
        (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ)
          (2 * (d - (p' + 1))) γ)) =
    ∫ u : Fin (d - (p' + 1)) → ℂ,
      gForm (ψ (u, 0)) (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let _ := isManifold_real_infty (d - (p' + 1)) (ULift.{u} (Fin (d - (p' + 1)) → ℂ))
  let _ := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
  let _ := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
  let _ := isManifold_real_infty (d - (p' + 1))
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro ψ ι₁ Ω w₀ eΩ gForm
  let U_Φ := chartOpenInSmoothLocus Φ
  let Zreg := subvarietySmoothComplexPoints (toSpecC := toSpecC) η
  let h_Φ := submanifoldChartFromULiftOpen.{u} Φ hp
  let h_Φ_inv := submanifoldChartToULiftOpen.{u} Φ hp
  have hleft : ∀ w : Ω, h_Φ_inv.toFun (h_Φ.toFun w) = w := fun w ↦ by
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact w.prop
    apply Subtype.ext; apply ULift.ext
    change ψ (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down))) =
      w.val.down
    rw [Φ.toOpenPartialHomeomorph.right_inv htgt, ψ.apply_symm_apply]
  have heΩ : eΩ ∈ atlas (Fin d → ℂ) Ω := chart_mem_atlas _ w₀
  have heΩ_src : ∀ w : Ω, w ∈ eΩ.source := fun _ ↦ by
    rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact Set.mem_univ _
  have heΩ_tgt : eΩ.target = ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) :=
    Set.ext fun _ ↦ by
      rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl]
      simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
  obtain ⟨K_γ, hKγ_comp, hγ_supp⟩ := γ.prop
  let K_Ω : Set (Fin d → ℂ) := (fun w : Ω ↦ w.val.down) '' (h_Φ_inv.toFun '' K_γ)
  have hKΩ_comp : IsCompact K_Ω :=
    (hKγ_comp.image h_Φ_inv.continuous).image (continuous_uliftDown.comp continuous_subtypeVal)
  have hKΩ_sub : K_Ω ⊆ ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) := by
    rintro _ ⟨w, _, rfl⟩; exact w.prop
  have hgForm_zero : ∀ w ∉ K_Ω, gForm w = 0 := fun w hw ↦ by
    by_cases hwΩ : w ∈ eΩ.target
    · let xΩ : Ω := eΩ.symm w
      have hx_not : h_Φ.toFun xΩ ∉ K_γ := fun hmem ↦ by
        apply hw
        refine ⟨h_Φ_inv.toFun (h_Φ.toFun xΩ), ⟨h_Φ.toFun xΩ, hmem, rfl⟩, ?_⟩
        rw [hleft]; exact eΩ.right_inv hwΩ
      let eU := chartAt (Fin d → ℂ) (h_Φ.toFun xΩ)
      dsimp only [gForm]
      rw [realCInfPullbackForm_inChart_of_mem h_Φ γ.val heΩ (chart_mem_atlas _ _) hwΩ
        (mem_chart_source _ _)]
      rw [hγ_supp _ hx_not eU (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    · exact (realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).zero_outside eΩ heΩ w hwΩ
  have hgForm_cd : ContDiff ℝ ∞ gForm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ eΩ.target
    · exact ((realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).contDiffOn eΩ heΩ).contDiffAt
        (eΩ.open_target.mem_nhds hw)
    · have hnot : w ∉ K_Ω := fun h ↦ hw (heΩ_tgt.symm ▸ hKΩ_sub h)
      have hev : gForm =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hKΩ_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
        exact hgForm_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let hz_sm : z ∈ Zreg := ⟨(Φ.mem_subvariety_iff z Φ.mem_source).mpr (by rw [Φ.map_base]),
    holomorphicSubmanifoldChart_notMem_sing Φ Φ.mem_source⟩
  let eZ := subvarietySmoothTangentialChart hz_sm Φ
  have heZ : eZ ∈ atlas (Fin (d - (p' + 1)) → ℂ) Zreg := ⟨⟨z, hz_sm⟩, Φ, rfl⟩
  let W_Z : Opens Zreg := ⟨eZ.source, eZ.open_source⟩
  let B₁ : Opens (ULift.{u} (Fin (d - (p' + 1)) → ℂ)) := uliftBall.{u} (d - (p' + 1)) Φ.r₁
  let β_Z := subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
    (compactCInfExtendByZeroForm (Fin d → ℂ) U_Φ (2 * (d - (p' + 1))) γ)
  let K_Z : Set Zreg := (subvarietySmoothInclusion η hη).toFun ⁻¹' (Subtype.val '' K_γ)
  have hKZ_comp : IsCompact K_Z :=
    isCompact_preimage_subvarietySmoothInclusion (d := d) η (hKγ_comp.image continuous_subtypeVal)
  have hKZ_sub : K_Z ⊆ (W_Z : Set Zreg) := fun y hy ↦ by
    rcases hy with ⟨yU, _, hy_eq⟩
    change y ∈ eZ.source
    rw [subvarietySmoothTangentialChart_source]
    have hyU_eq : y.val = yU.val.val := congrArg Subtype.val hy_eq.symm
    change y.val ∈ Φ.toOpenPartialHomeomorph.source
    rw [hyU_eq]; exact yU.prop
  have hβZ_supp : ∀ y ∉ K_Z, ∀ (e : OpenPartialHomeomorph Zreg (Fin (d - (p' + 1)) → ℂ))
      (he : e ∈ atlas (Fin (d - (p' + 1)) → ℂ) Zreg), y ∈ e.source →
        β_Z.val.inChart e he (e y) = 0 := by
    intro y hy e he hye
    let ι := subvarietySmoothInclusion (d := d) (toSpecC := toSpecC) η hη
    let eU₀ := chartAt (Fin d → ℂ) (ι.toFun y)
    have hsrcU₀ : ι.toFun y ∈ eU₀.source := mem_chart_source _ (ι.toFun y)
    change (realCInfPullbackForm ι (2 * (d - (p' + 1)))
      (compactCInfExtendByZeroForm (Fin d → ℂ) U_Φ (2 * (d - (p' + 1))) γ).val).inChart
        e he (e y) = 0
    rw [realCInfPullbackForm_inChart_of_mem ι _ he (chart_mem_atlas _ (ι.toFun y))
      (e.map_source hye) (by rw [e.left_inv hye]; exact hsrcU₀), e.left_inv hye]
    rw [compactCInfExtendByZeroForm_vanish_of_notMem_image U_Φ γ hγ_supp
      (chart_mem_atlas _ (ι.toFun y)) (eU₀.map_source hsrcU₀)
      (by rw [eU₀.left_inv hsrcU₀]; exact hy)]
    ext _; rfl
  let β_W := restrictCompactCInfForm W_Z β_Z.val hKZ_comp hKZ_sub hβZ_supp
  have hInt_W : compactManifoldIntegral (d - (p' + 1)) Zreg β_Z =
      compactManifoldIntegral (d - (p' + 1)) W_Z β_W := by
    have hExt : compactCInfExtendByZeroForm (Fin (d - (p' + 1)) → ℂ) W_Z (2 * (d - (p' + 1)))
        β_W = β_Z :=
      Subtype.ext (extendByZero_restrictCompactCInfForm W_Z β_Z.val hKZ_comp hKZ_sub hβZ_supp)
    rw [← hExt, compactManifoldIntegral_extendByZero W_Z]
  rw [hInt_W]
  let toW : RealSmoothMap (Fin (d - (p' + 1)) → ℂ) (Fin (d - (p' + 1)) → ℂ) B₁ W_Z :=
    RealSmoothMap.ofLocalChart
      (fun u : B₁ ↦ ⟨eZ.symm u.val.down, eZ.map_target u.prop⟩)
      (Continuous.subtype_mk (eZ.continuousOn_invFun.comp_continuous
        (continuous_uliftDown.comp continuous_subtypeVal) fun u ↦ u.prop) _)
      fun u ↦ by
        let yW : W_Z := ⟨eZ.symm u.val.down, eZ.map_target u.prop⟩
        let eB := chartAt (Fin (d - (p' + 1)) → ℂ) u
        let eW := chartAt (Fin (d - (p' + 1)) → ℂ) yW
        let eM := chartAt (Fin (d - (p' + 1)) → ℂ) yW.val
        refine ⟨eB, chart_mem_atlas _ u, eW, chart_mem_atlas _ yW, mem_chart_source _ u,
          mem_chart_source _ yW, ?_⟩
        have hmem_tr : u.val.down ∈ (eZ.symm.trans eM).source :=
          ⟨u.prop, by change yW.val ∈ eM.source; exact mem_chart_source _ yW.val⟩
        have hcd_tr : ContDiffAt ℝ ∞ (eZ.symm.trans eM) (eB u) :=
          (realChartTransition_contDiffOn heZ (chart_mem_atlas _ yW.val)).contDiffAt
            ((eZ.symm.trans eM).open_source.mem_nhds hmem_tr)
        have hev : (eW ∘ (fun x : B₁ ↦ (⟨eZ.symm x.val.down, eZ.map_target x.prop⟩ : W_Z)) ∘
            eB.symm) =ᶠ[𝓝 (eB u)] (eZ.symm.trans eM) := by
          filter_upwards [eB.open_target.mem_nhds
            (eB.map_source (mem_chart_source _ u))] with v hv
          have h1 : (eB.symm v).val.down = v := eB.right_inv hv
          change eM (eZ.symm (eB.symm v).val.down) = eM (eZ.symm v)
          rw [h1]
        exact hcd_tr.congr_of_eventuallyEq hev
  let fromW : RealSmoothMap (Fin (d - (p' + 1)) → ℂ) (Fin (d - (p' + 1)) → ℂ) W_Z B₁ :=
    RealSmoothMap.ofLocalChart
      (fun y : W_Z ↦ ⟨ULift.up (eZ y.val), eZ.map_source y.prop⟩)
      (Continuous.subtype_mk (continuous_uliftUp.comp (eZ.continuousOn_toFun.comp_continuous
        continuous_subtypeVal fun y ↦ y.prop)) _)
      fun y ↦ by
        let xB : B₁ := ⟨ULift.up (eZ y.val), eZ.map_source y.prop⟩
        let eW := chartAt (Fin (d - (p' + 1)) → ℂ) y
        let eM := chartAt (Fin (d - (p' + 1)) → ℂ) y.val
        let eB := chartAt (Fin (d - (p' + 1)) → ℂ) xB
        refine ⟨eW, chart_mem_atlas _ y, eB, chart_mem_atlas _ xB,
          mem_chart_source _ y, mem_chart_source _ xB, ?_⟩
        have hmem_tr : eM y.val ∈ (eM.symm.trans eZ).source :=
          ⟨eM.map_source (mem_chart_source _ y.val), by
            change eM.symm (eM y.val) ∈ eZ.source
            rw [eM.left_inv (mem_chart_source _ y.val)]; exact y.prop⟩
        have hcd_tr : ContDiffAt ℝ ∞ (eM.symm.trans eZ) (eW y) :=
          (realChartTransition_contDiffOn (chart_mem_atlas _ y.val) heZ).contDiffAt
            ((eM.symm.trans eZ).open_source.mem_nhds hmem_tr)
        have hev : (eB ∘ (fun x : W_Z ↦ (⟨ULift.up (eZ x.val), eZ.map_source x.prop⟩ : B₁)) ∘
            eW.symm) =ᶠ[𝓝 (eW y)] (eM.symm.trans eZ) := by
          filter_upwards [eW.open_target.mem_nhds
            (eW.map_source (mem_chart_source _ y))] with v hv
          change eZ ((Subtype.val ∘ (eM.subtypeRestr ⟨y⟩).symm) v) = eZ (eM.symm v)
          rw [eM.subtypeRestr_symm_apply ⟨y⟩ hv]
        exact hcd_tr.congr_of_eventuallyEq hev
  have hW_left : ∀ u : B₁, fromW.toFun (toW.toFun u) = u := fun u ↦
    Subtype.ext (ULift.ext (eZ.right_inv u.prop))
  have hW_right : ∀ y : W_Z, toW.toFun (fromW.toFun y) = y := fun y ↦
    Subtype.ext (eZ.left_inv y.prop)
  have hW_holo : ∀ (e₁ : OpenPartialHomeomorph B₁ (Fin (d - (p' + 1)) → ℂ)),
      e₁ ∈ atlas (Fin (d - (p' + 1)) → ℂ) B₁ →
      ∀ (e₂ : OpenPartialHomeomorph W_Z (Fin (d - (p' + 1)) → ℂ)),
        e₂ ∈ atlas (Fin (d - (p' + 1)) → ℂ) W_Z →
        ∀ u, u ∈ e₁.target → toW.toFun (e₁.symm u) ∈ e₂.source →
          DifferentiableAt ℂ (e₂ ∘ toW.toFun ∘ e₁.symm) u := by
    intro e₁ he₁ e₂ he₂ u hu hsrc
    let xB := e₁.symm u
    let yW := toW.toFun xB
    let eB0 := chartAt (Fin (d - (p' + 1)) → ℂ) xB
    let eM := chartAt (Fin (d - (p' + 1)) → ℂ) yW.val
    let eW0 := chartAt (Fin (d - (p' + 1)) → ℂ) yW
    have htr1 : ContDiffAt ℂ ω (e₁.symm.trans eB0) u := by
      have hmem := StructureGroupoid.compatible
        (contDiffGroupoid ω (𝓘(ℂ, Fin (d - (p' + 1)) → ℂ))) he₁ (chart_mem_atlas _ xB)
      have hcdOn : ContDiffOn ℂ ω (e₁.symm.trans eB0) (e₁.symm.trans eB0).source := by
        simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
          Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
      exact hcdOn.contDiffAt ((e₁.symm.trans eB0).open_source.mem_nhds
        ⟨hu, by change e₁.symm u ∈ eB0.source; exact mem_chart_source _ xB⟩)
    have htrM : ContDiffAt ℂ ω (eZ.symm.trans eM) (eB0 xB) := by
      have hmem := StructureGroupoid.compatible
        (contDiffGroupoid ω (𝓘(ℂ, Fin (d - (p' + 1)) → ℂ))) heZ (chart_mem_atlas _ yW.val)
      have hcdOn : ContDiffOn ℂ ω (eZ.symm.trans eM) (eZ.symm.trans eM).source := by
        simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
          Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
      exact hcdOn.contDiffAt ((eZ.symm.trans eM).open_source.mem_nhds
        ⟨xB.prop, by change yW.val ∈ eM.source; exact mem_chart_source _ yW.val⟩)
    have htr2 : ContDiffAt ℂ ω (eW0.symm.trans e₂) (eW0 yW) := by
      have hmem := StructureGroupoid.compatible
        (contDiffGroupoid ω (𝓘(ℂ, Fin (d - (p' + 1)) → ℂ))) (chart_mem_atlas _ yW) he₂
      have hcdOn : ContDiffOn ℂ ω (eW0.symm.trans e₂) (eW0.symm.trans e₂).source := by
        simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
          Set.inter_univ, Function.id_comp, Function.comp_id] using hmem.1
      exact hcdOn.contDiffAt ((eW0.symm.trans e₂).open_source.mem_nhds
        ⟨eW0.map_source (mem_chart_source _ yW), by
          change eW0.symm (eW0 yW) ∈ e₂.source
          rw [eW0.left_inv (mem_chart_source _ yW)]; exact hsrc⟩)
    have hcomp := (htr2.comp (eB0 xB) htrM).comp u htr1
    have hev : (e₂ ∘ toW.toFun ∘ e₁.symm) =ᶠ[𝓝 u]
        ((eW0.symm.trans e₂) ∘ (eZ.symm.trans eM) ∘ (e₁.symm.trans eB0)) := by
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (toW.toFun ⁻¹' eW0.source)) :=
        e₁.isOpen_inter_preimage_symm (eW0.open_source.preimage toW.continuous)
      filter_upwards [hopen.mem_nhds ⟨hu, by
        change toW.toFun (e₁.symm u) ∈ eW0.source
        exact mem_chart_source _ yW⟩] with v hv
      have h1 : (eZ.symm.trans eM) ((e₁.symm.trans eB0) v) = eW0 (toW.toFun (e₁.symm v)) := rfl
      change e₂ (toW.toFun (e₁.symm v)) =
        e₂ (eW0.symm ((eZ.symm.trans eM) ((e₁.symm.trans eB0) v)))
      rw [h1, eW0.left_inv hv.2]
    exact (hcomp.congr_of_eventuallyEq hev).differentiableAt (by simp)
  rw [← compactManifoldIntegral_pullback_eq_of_biholomorphism toW fromW hW_left hW_right hW_holo
    β_W]
  let α_Z : (Fin (d - (p' + 1)) → ℂ) →
      ((Fin (d - (p' + 1)) → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) :=
    fun u ↦ (gForm (ι₁ u)).compContinuousLinearMap ι₁
  have hαZ_cd : ContDiff ℝ ∞ α_Z := by
    let pullCLM : ((Fin d → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) →L[ℝ]
        ((Fin (d - (p' + 1)) → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM ι₁
    exact pullCLM.contDiff.comp (hgForm_cd.comp ι₁.contDiff)
  let K₁ : Set (Fin (d - (p' + 1)) → ℂ) := Prod.fst '' (ψ.symm '' K_Ω)
  have hK₁_comp : IsCompact K₁ := (hKΩ_comp.image ψ.symm.continuous).image continuous_fst
  have hK₁_sub : K₁ ⊆ ULift.up ⁻¹' (B₁ : Set (ULift.{u} (Fin (d - (p' + 1)) → ℂ))) := by
    rintro _ ⟨q, ⟨w, hw, rfl⟩, rfl⟩; exact (hKΩ_sub hw).1
  have hαZ_supp : ∀ u ∉ K₁, α_Z u = 0 := fun u hu ↦ by
    have hnot : ι₁ u ∉ K_Ω := fun hmem ↦ hu ⟨ψ.symm (ι₁ u), ⟨ι₁ u, hmem, rfl⟩, by
      change (ψ.symm (ψ (u, 0))).1 = u; rw [ψ.symm_apply_apply]⟩
    dsimp only [α_Z]; rw [hgForm_zero (ι₁ u) hnot]; ext _; rfl
  let formB₁ := compactCInfFormOfULiftOpen.{u} B₁ α_Z hαZ_cd hK₁_comp hK₁_sub hαZ_supp
  have hformB_eq : ∀ hp_comp,
      (⟨realCInfPullbackForm toW (2 * (d - (p' + 1))) β_W.val, hp_comp⟩ :
        CompactCInfForm (Fin (d - (p' + 1)) → ℂ) B₁ (2 * (d - (p' + 1)))) = formB₁ := by
    intro hp_comp
    apply Subtype.ext; apply RealCInfForm.ext; intro e he u
    by_cases hu : u ∈ e.target
    · let xB : B₁ := e.symm u
      let eB0 := chartAt (Fin (d - (p' + 1)) → ℂ) xB
      have heB0 : eB0 ∈ atlas (Fin (d - (p' + 1)) → ℂ) B₁ := chart_mem_atlas _ xB
      have htr_mem : u ∈ (e.symm.trans eB0).source :=
        ⟨hu, by change e.symm u ∈ eB0.source; exact mem_chart_source _ xB⟩
      rw [← (realCInfPullbackForm toW _ β_W.val).pullback_compat e he eB0 heB0 u htr_mem,
        ← formB₁.val.pullback_compat e he eB0 heB0 u htr_mem]
      congr 1
      have hcomp_tr : (e.symm.trans eB0) u = xB.val.down := rfl
      rw [hcomp_tr]
      have hxtgt : xB.val.down ∈ eB0.target := eB0.map_source (mem_chart_source _ xB)
      have hformB₁_pt : formB₁.val.inChart eB0 heB0 xB.val.down = α_Z xB.val.down := by
        dsimp only [formB₁]
        exact compactCInfFormOfULiftOpen_inChart B₁ α_Z hαZ_cd hK₁_comp hK₁_sub hαZ_supp xB hxtgt
      rw [hformB₁_pt]
      let ιMap : RealSmoothMap (Fin (d - (p' + 1)) → ℂ) (Fin d → ℂ) B₁ Ω :=
        RealSmoothMap.ofULiftOpen (fun v ↦ ι₁ v)
          (fun v ↦ (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
            change (ψ.symm (ψ (v.val.down, 0))).1 ∈ _ ∧ (ψ.symm (ψ (v.val.down, 0))).2 ∈ _
            rw [ψ.symm_apply_apply]; exact ⟨v.prop, Metric.mem_ball_self Φ.hr₂⟩))
          ι₁.contDiff.contDiffOn
      have hmap_comp : (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_Φ).comp
          (h_Φ.comp ιMap) = (subvarietySmoothInclusion η hη).comp
          ((RealSmoothMap.opensSubtypeVal (E := Fin (d - (p' + 1)) → ℂ) W_Z).comp toW) := by
        apply RealSmoothMap.ext; intro v
        apply Subtype.ext
        change Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (v.val.down, 0))) =
          (eZ.symm v.val.down).val
        rw [ψ.symm_apply_apply, subvarietySmoothTangentialChart_symm_val hz_sm Φ v.prop]
      have hpb_eq : realCInfPullbackForm toW (2 * (d - (p' + 1))) β_W.val =
          realCInfPullbackForm ιMap (2 * (d - (p' + 1)))
            (realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val) := by
        change realCInfPullbackForm toW (2 * (d - (p' + 1)))
            (realCInfPullbackForm
              (RealSmoothMap.opensSubtypeVal (E := Fin (d - (p' + 1)) → ℂ) W_Z) _
              (realCInfPullbackForm (subvarietySmoothInclusion η hη) _
                (compactCInfExtendByZeroForm (Fin d → ℂ) U_Φ _ γ).val)) = _
        rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp, ← hmap_comp,
          realCInfPullbackForm_comp, realCInfPullbackForm_comp,
          realCInfPullbackForm_compactCInfExtendByZeroForm]
      rw [hpb_eq]
      have hι_src : ιMap.toFun xB ∈ eΩ.source := heΩ_src _
      rw [realCInfPullbackForm_inChart_of_mem ιMap _ heB0 heΩ hxtgt hι_src]
      have hev_ι : (eΩ ∘ ιMap.toFun ∘ eB0.symm) =ᶠ[𝓝 xB.val.down] ι₁ := by
        filter_upwards [eB0.open_target.mem_nhds hxtgt] with v hv
        change ι₁ (eB0.symm v).val.down = ι₁ v
        have h1 : (eB0.symm v).val.down = v := eB0.right_inv hv
        rw [h1]
      rw [hev_ι.fderiv_eq, ι₁.fderiv]
      have hsym_xB : eB0.symm xB.val.down = xB := eB0.left_inv (mem_chart_source _ xB)
      rw [hsym_xB]; rfl
    · rw [(realCInfPullbackForm toW _ β_W.val).zero_outside e he u hu,
        formB₁.val.zero_outside e he u hu]
  rw [hformB_eq]
  dsimp only [formB₁]
  rw [compactManifoldIntegral_ofULiftOpen]
  rfl

/-- **Single-Chart Holomorphic Fubini & `ε → 0⁺` Pairing Limit**:
for ANY compactly supported `(2d - 2(p' + 1))`-form `γ` on `chartOpenInSmoothLocus Φ` (not
necessarily closed!), `∫_{U_Φ} θ_{Φ, ε} ∧ γ → ∫_{Z_reg} ι_{Z_reg}^* (ext₀ γ)` as `ε → 0⁺`! -/
theorem localChartThomForm_wedge_tendsto {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (γ : letI := smoothProjectiveChartedSpace d toSpecC
         letI := smoothProjectiveIsManifold d toSpecC
         letI := isManifold_real_infty d (ComplexPoints toSpecC)
         CompactCInfForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ) (2 * (d - (p' + 1)))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
    letI := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
    letI := isManifold_real_infty (d - (p' + 1))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    ∀ δ > 0, ∃ ε₀ > 0, ε₀ < Φ.r₂ ∧ ∀ (ε : ℝ) (hε0 : 0 < ε) (_hεlt : ε < ε₀) (hεr : ε < Φ.r₂),
      ‖compactManifoldIntegral d (chartOpenInSmoothLocus Φ)
          (compactCInfCastDeg
            (by have := (subvariety_smoothLocus_relativeDimension (d := d)
                  (toSpecC := toSpecC) η hη).1; omega)
            (compactCInfWedgeRight d (chartOpenInSmoothLocus Φ) (2 * (p' + 1))
              (2 * (d - (p' + 1))) (localChartThomForm Φ hε0 hεr) γ)) -
        compactManifoldIntegral (d - (p' + 1))
          (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
            (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus Φ)
              (2 * (d - (p' + 1))) γ))‖ ≤ δ := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let _ := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
  let _ := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
  let _ := isManifold_real_infty (d - (p' + 1))
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro δ hδ
  have hp : p' + 1 ≤ d :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
  let ψ := finSplitEquiv d (p' + 1) hp
  let ι₁ : (Fin (d - (p' + 1)) → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ψ.toContinuousLinearMap.restrictScalars ℝ).comp
      (ContinuousLinearMap.inl ℝ (Fin (d - (p' + 1)) → ℂ) (Fin (p' + 1) → ℂ))
  let Ω := submanifoldChartULiftOpen.{u} Φ hp
  let h_Φ := submanifoldChartFromULiftOpen.{u} Φ hp
  let h_Φ_inv := submanifoldChartToULiftOpen.{u} Φ hp
  have hleft : ∀ w : Ω, h_Φ_inv.toFun (h_Φ.toFun w) = w := fun w ↦ by
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact w.prop
    apply Subtype.ext; apply ULift.ext
    change ψ (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down))) =
      w.val.down
    rw [Φ.toOpenPartialHomeomorph.right_inv htgt, ψ.apply_symm_apply]
  let w₀ : Ω := ⟨ULift.up 0, (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
    rw [map_zero]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩)⟩
  let eΩ := chartAt (Fin d → ℂ) w₀
  have heΩ : eΩ ∈ atlas (Fin d → ℂ) Ω := chart_mem_atlas _ w₀
  have heΩ_tgt : eΩ.target = ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) :=
    Set.ext fun _ ↦ by
      rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl]
      simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
  obtain ⟨K_γ, hKγ_comp, hγ_supp⟩ := γ.prop
  let K_Ω : Set (Fin d → ℂ) := (fun w : Ω ↦ w.val.down) '' (h_Φ_inv.toFun '' K_γ)
  have hKΩ_comp : IsCompact K_Ω :=
    (hKγ_comp.image h_Φ_inv.continuous).image (continuous_uliftDown.comp continuous_subtypeVal)
  have hKΩ_sub : K_Ω ⊆ ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) := by
    rintro _ ⟨w, _, rfl⟩; exact w.prop
  let gForm : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) :=
    (realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).inChart eΩ heΩ
  have hgForm_zero : ∀ w ∉ K_Ω, gForm w = 0 := fun w hw ↦ by
    by_cases hwΩ : w ∈ eΩ.target
    · let xΩ : Ω := eΩ.symm w
      have hx_not : h_Φ.toFun xΩ ∉ K_γ := fun hmem ↦ by
        apply hw
        refine ⟨h_Φ_inv.toFun (h_Φ.toFun xΩ), ⟨h_Φ.toFun xΩ, hmem, rfl⟩, ?_⟩
        rw [hleft]; exact eΩ.right_inv hwΩ
      let eU := chartAt (Fin d → ℂ) (h_Φ.toFun xΩ)
      dsimp only [gForm]
      rw [realCInfPullbackForm_inChart_of_mem h_Φ γ.val heΩ (chart_mem_atlas _ _) hwΩ
        (mem_chart_source _ _)]
      rw [hγ_supp _ hx_not eU (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
    · exact (realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).zero_outside eΩ heΩ w hwΩ
  have hgForm_cd : ContDiff ℝ ∞ gForm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ eΩ.target
    · exact ((realCInfPullbackForm h_Φ (2 * (d - (p' + 1))) γ.val).contDiffOn eΩ heΩ).contDiffAt
        (eΩ.open_target.mem_nhds hw)
    · have hnot : w ∉ K_Ω := fun h ↦ hw (heΩ_tgt.symm ▸ hKΩ_sub h)
      have hev : gForm =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [hKΩ_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
        exact hgForm_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let G : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) → ℂ :=
    fun q ↦ gForm (ψ q) (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i))
  have hG_cont : Continuous G := by
    let ev : ((Fin d → ℂ) [⋀^Fin (2 * (d - (p' + 1)))]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (fun i ↦ ι₁ (stdRealBasis (d - (p' + 1)) i))
    exact ev.continuous.comp (hgForm_cd.continuous.comp ψ.continuous)
  let K₁ : Set (Fin (d - (p' + 1)) → ℂ) := Prod.fst '' (ψ.symm '' K_Ω)
  have hK₁_comp : IsCompact K₁ := (hKΩ_comp.image ψ.symm.continuous).image continuous_fst
  have hG_zero_out : ∀ u ∉ K₁, ∀ v, G (u, v) = 0 := fun u hu v ↦ by
    have hnot : ψ (u, v) ∉ K_Ω := fun hmem ↦
      hu ⟨(u, v), ⟨ψ (u, v), hmem, ψ.symm_apply_apply _⟩, rfl⟩
    dsimp only [G]; rw [hgForm_zero (ψ (u, v)) hnot]; rfl
  let V₁ : ℝ := (volume K₁).toReal
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hη_pos : 0 < δ / (V₁ + 1) := div_pos hδ (by linarith)
  let S_uc : Set ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)) :=
    K₁ ×ˢ Metric.closedBall (0 : Fin (p' + 1) → ℂ) (Φ.r₂ / 2)
  have hS_uc_comp : IsCompact S_uc := hK₁_comp.prod (isCompact_closedBall _ _)
  have huc := hS_uc_comp.uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := huc (δ / (V₁ + 1)) hη_pos
  let ε₀ : ℝ := min r_uc (Φ.r₂ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hr_uc_pos (half_pos Φ.hr₂)
  have hε₀_lt : ε₀ < Φ.r₂ := (min_le_right _ _).trans_lt (half_lt_self Φ.hr₂)
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun ε hε0 hεlt hεr ↦ ?_⟩
  rw [localChartThomForm_wedge_integral_eq hp Φ γ hε0 hεr,
    subvarietySmoothPullback_extendByZero_integral_eq hη hp Φ γ]
  -- Combine into `∫ u ∈ K₁, ∫ v, stdNormalBump ε v * (G (u, v) - G (u, 0))`:
  have hG0_int : MeasureTheory.Integrable (fun u ↦ G (u, 0)) :=
    (hG_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₁_comp fun u hu ↦ by
        by_contra hnot; exact hu (hG_zero_out u hnot 0))
  have hFε_int : MeasureTheory.Integrable (fun u ↦
      ∫ v : Fin (p' + 1) → ℂ, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) := by
    have hcont : Continuous (fun q : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) ↦
        (stdNormalBump (p' + 1) ε q.2 : ℂ) * G q) :=
      (Complex.continuous_ofReal.comp ((stdNormalBump_contDiff (p' + 1) hε0).continuous.comp
        continuous_snd)).mul hG_cont
    have hint2 : MeasureTheory.Integrable (fun q : (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ) ↦
        (stdNormalBump (p' + 1) ε q.2 : ℂ) * G q) (volume.prod volume) :=
      hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hKΩ_comp.image ψ.symm.continuous)
          fun q hq ↦ by
            by_contra hnot
            have hnotΩ : ψ q ∉ K_Ω := fun h ↦ hnot ⟨ψ q, h, ψ.symm_apply_apply q⟩
            have hG0 : G q = 0 := by dsimp only [G]; rw [hgForm_zero (ψ q) hnotΩ]; rfl
            exact hq (by dsimp only; rw [hG0, mul_zero]))
    exact hint2.integral_prod_left
  rw [← MeasureTheory.integral_sub hFε_int hG0_int]
  have hdiff_set : (∫ u, ((∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) - G (u, 0))) =
      ∫ u in K₁, ((∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) - G (u, 0)) := by
    rw [← MeasureTheory.setIntegral_univ]
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      MeasurableSet.univ.nullMeasurableSet (Set.subset_univ K₁) ?_
    filter_upwards with u hu
    have h1 : ∀ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v) = 0 := fun v ↦ by
      rw [hG_zero_out u hu.2 v, mul_zero]
    simp [h1, hG_zero_out u hu.2 0]
  rw [hdiff_set]
  have hpt_bd : ∀ u ∈ K₁, ‖(∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) - G (u, 0)‖ ≤
      δ / (V₁ + 1) := by
    intro u hu
    have hbump_int : MeasureTheory.Integrable (fun v ↦ stdNormalBump (p' + 1) ε v) :=
      (stdNormalBump_contDiff (p' + 1) hε0).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun v hv ↦ by
          by_contra hnot
          have hgt : ε < ‖v‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
          exact hv (stdNormalBump_eq_zero_of_norm_ge (p' + 1) hε0 hgt.le))
    have hbumpC_int : MeasureTheory.Integrable (fun v ↦ (stdNormalBump (p' + 1) ε v : ℂ)) :=
      Complex.ofRealCLM.integrable_comp hbump_int
    have h1 : G (u, 0) = ∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, 0) := by
      rw [MeasureTheory.integral_mul_const,
        show (∫ v, (stdNormalBump (p' + 1) ε v : ℂ)) =
            Complex.ofRealCLM (∫ v, stdNormalBump (p' + 1) ε v) from
          Complex.ofRealCLM.integral_comp_comm hbump_int,
        stdNormalBump_integral_eq_one (p' + 1) hε0]
      simp [Complex.ofRealCLM_apply]
    have hprod_int : MeasureTheory.Integrable
        (fun v ↦ (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) :=
      ((Complex.continuous_ofReal.comp (stdNormalBump_contDiff (p' + 1) hε0).continuous).mul
        (hG_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun v hv ↦ by
          by_contra hnot
          have hgt : ε < ‖v‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
          exact hv (by
            dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
            rw [stdNormalBump_eq_zero_of_norm_ge (p' + 1) hε0 hgt.le, Complex.ofReal_zero,
              zero_mul]))
    conv_lhs => rw [h1, ← MeasureTheory.integral_sub hprod_int (hbumpC_int.mul_const _)]
    have hsub_eq : (fun v ↦ (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v) -
        (stdNormalBump (p' + 1) ε v : ℂ) * G (u, 0)) =
        fun v ↦ (stdNormalBump (p' + 1) ε v : ℂ) * (G (u, v) - G (u, 0)) := funext fun v ↦ by ring
    rw [hsub_eq]
    calc ‖∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * (G (u, v) - G (u, 0))‖
        ≤ ∫ v, ‖(stdNormalBump (p' + 1) ε v : ℂ) * (G (u, v) - G (u, 0))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ v, stdNormalBump (p' + 1) ε v * (δ / (V₁ + 1)) := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _) (hbump_int.mul_const _) (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (stdNormalBump_nonneg (p' + 1) hε0 v)]
          by_cases hv : ‖v‖ < ε
          · have hv_mem : (u, v) ∈ S_uc := ⟨hu, Metric.mem_closedBall.mpr (by
              rw [dist_zero_right]; linarith [min_le_right r_uc (Φ.r₂ / 2)])⟩
            have h0_mem : (u, (0 : Fin (p' + 1) → ℂ)) ∈ S_uc :=
              ⟨hu, Metric.mem_closedBall_self (half_pos Φ.hr₂).le⟩
            have hdist : dist (u, v) (u, (0 : Fin (p' + 1) → ℂ)) < r_uc := by
              rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
              exact hv.trans (hεlt.trans_le (min_le_left _ _))
            have hG_lt : ‖G (u, v) - G (u, 0)‖ < δ / (V₁ + 1) := by
              simpa [dist_eq_norm] using hr_uc (u, v) hv_mem (u, 0) h0_mem hdist
            exact mul_le_mul_of_nonneg_left hG_lt.le (stdNormalBump_nonneg (p' + 1) hε0 v)
          · rw [stdNormalBump_eq_zero_of_norm_ge (p' + 1) hε0 (not_lt.mp hv), zero_mul, zero_mul]
      _ = δ / (V₁ + 1) := by
          rw [MeasureTheory.integral_mul_const, stdNormalBump_integral_eq_one (p' + 1) hε0, one_mul]
  have hvol_lt : volume K₁ < ⊤ := hK₁_comp.measure_lt_top
  calc ‖∫ u in K₁, ((∫ v, (stdNormalBump (p' + 1) ε v : ℂ) * G (u, v)) - G (u, 0))‖
      ≤ (δ / (V₁ + 1)) * (volume K₁).toReal :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt_bd
    _ = δ * (V₁ / (V₁ + 1)) := by dsimp only [V₁]; ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
    _ = δ := mul_one δ

/-- Helper: positivity of `complexSqNorm v` for `v ≠ 0`. -/
private lemma complexSqNorm_pos_of_ne_zero {p : ℕ} {v : Fin p → ℂ} (hv : v ≠ 0) :
    0 < complexSqNorm v :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv)) (norm_sq_le_complexSqNorm v)

/-- Helper: real scaling identity for `complexSqNorm`. -/
private lemma complexSqNorm_smul_real {p : ℕ} (c : ℝ) (v : Fin p → ℂ) :
    complexSqNorm (c • v) = c ^ 2 * complexSqNorm v := by
  dsimp only [complexSqNorm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Complex.normSq ((c : ℂ) * v i) = c ^ 2 * Complex.normSq (v i)
  rw [map_mul, Complex.normSq_ofReal, sq]

/-- **Zero-Convexity Product Ellipsoid Annulus Vanishing (`m < 2(p'+1)`)**:
for **ANY** open `D ⊆ ℂ^{d - (p'+1)}` (NO convexity required!), `0 < ρ < R`, and `m < 2(p'+1)`,
`H^m_{sm}(D × E(R), D × (E(R) \ Ē(ρ)); ℂ) = 0`! -/
theorem productEllipsoidAnnulus_relativeCohomology_subsingleton {d p' : ℕ}
    {D : Set (Fin (d - (p' + 1)) → ℂ)} (hD : IsOpen D) {ρ R : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
    {m : ℕ} (hm : m < 2 * (p' + 1)) :
    let E := (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)
    let P : Opens (ULift.{u} E) :=
      ⟨{q | q.down.1 ∈ D ∧ complexSqNorm q.down.2 < R ^ 2},
        ((hD.preimage continuous_fst).inter
          (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
            continuous_const)).preimage continuous_uliftDown⟩
    let A_ρ : Set P := {w | ρ ^ 2 < complexSqNorm w.val.down.2}
    Subsingleton ((smoothSimplexFamily E P).RelativeCohomology ℂ A_ρ m) := by
  let _ := isManifold_real_infty (d - (p' + 1)) (Fin (d - (p' + 1)) → ℂ)
  intro E P A_ρ
  let A_0 : Set P := {w | w.val.down.2 ≠ 0}
  have hSub0 : Subsingleton ((smoothSimplexFamily E P).RelativeCohomology ℂ A_0 m) :=
    (open_submanifold_relativeHomology_and_cohomology_subsingleton.{u} P hm).2.2
  have hsub : A_ρ ⊆ A_0 := fun w hw h0 ↦ by
    have hw' : ρ ^ 2 < complexSqNorm w.val.down.2 := hw
    rw [h0] at hw'
    have hsq0 : complexSqNorm (0 : Fin (p' + 1) → ℂ) = 0 := by simp [complexSqNorm]
    rw [hsq0] at hw'; nlinarith
  -- Construct `RealSmoothHomotopyEquiv` between `P_ρ` and `P_0` fixing tangential `u`:
  let P_0 : Opens (ULift.{u} E) :=
    ⟨{q | q.down.1 ∈ D ∧ complexSqNorm q.down.2 < R ^ 2 ∧ q.down.2 ≠ 0},
      ((hD.preimage continuous_fst).inter
        ((isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
          continuous_const).inter
          (isClosed_singleton.isOpen_compl.preimage continuous_snd))).preimage continuous_uliftDown⟩
  let P_ρ : Opens (ULift.{u} E) :=
    ⟨{q | q.down.1 ∈ D ∧ ρ ^ 2 < complexSqNorm q.down.2 ∧ complexSqNorm q.down.2 < R ^ 2},
      ((hD.preimage continuous_fst).inter
        ((isOpen_lt continuous_const
          ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)).inter
          (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
            continuous_const))).preimage continuous_uliftDown⟩
  let R' : ℝ := (ρ + R) / 2
  have hR'_gt : ρ < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < R := by dsimp only [R']; linarith
  have hR'_pos : 0 < R' := hρ0.trans hR'_gt
  let s : (Fin (p' + 1) → ℂ) → ℝ := fun v ↦ R' / Real.sqrt (complexSqNorm v)
  let Nnz : Set (Fin (p' + 1) → ℂ) := {v | v ≠ 0}
  have hs_cdOn : ContDiffOn ℝ ∞ s Nnz :=
    contDiffOn_const.div
      ((contDiff_complexSqNorm (p' + 1)).contDiffOn.sqrt fun v hv ↦
        (complexSqNorm_pos_of_ne_zero hv).ne')
      fun v hv ↦ (Real.sqrt_pos.mpr (complexSqNorm_pos_of_ne_zero hv)).ne'
  have hnorm_rad : ∀ (t : ℝ) (v : Fin (p' + 1) → ℂ), v ≠ 0 →
      let c := (1 - Real.smoothTransition t) * s v + Real.smoothTransition t
      0 < c ∧ Real.sqrt (complexSqNorm (c • v)) =
        (1 - Real.smoothTransition t) * R' +
          Real.smoothTransition t * Real.sqrt (complexSqNorm v) := by
    intro t v hv c
    have hr_pos : 0 < Real.sqrt (complexSqNorm v) :=
      Real.sqrt_pos.mpr (complexSqNorm_pos_of_ne_zero hv)
    have hs_pos : 0 < s v := div_pos hR'_pos hr_pos
    have ht0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have ht1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have hc_pos : 0 < c := by
      dsimp only [c]
      rcases eq_or_lt_of_le ht1 with h1 | hlt
      · rw [h1]; linarith
      · have : 0 < (1 - Real.smoothTransition t) * s v := mul_pos (sub_pos.mpr hlt) hs_pos
        linarith
    refine ⟨hc_pos, ?_⟩
    rw [complexSqNorm_smul_real, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
    dsimp only [c, s]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
  let Enz : Set E := {q | q.2 ≠ 0}
  have h21 : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.2.1) (Set.univ ×ˢ Enz) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have h22 : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.2.2) (Set.univ ×ˢ Enz) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hτ : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Real.smoothTransition p.1) (Set.univ ×ˢ Enz) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hH_cdOn : ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ (p.2.1, ((1 - Real.smoothTransition p.1) * s p.2.2 +
        Real.smoothTransition p.1) • p.2.2))
      (Set.univ ×ˢ Enz) :=
    h21.prodMk ((((contDiffOn_const.sub hτ).mul
      (hs_cdOn.comp h22 fun _ hp ↦ hp.2)).add hτ).smul h22)
  let incMap : RealSmoothMap E E P_ρ P_0 :=
    RealSmoothMap.ofULiftOpen id
      (fun q ↦ ⟨q.prop.1, q.prop.2.2, fun h0 ↦ by
        have h1 := q.prop.2.1
        have hv0 : q.val.down.2 = 0 := h0
        rw [hv0] at h1
        have hsq0 : complexSqNorm (0 : Fin (p' + 1) → ℂ) = 0 := by simp [complexSqNorm]
        rw [hsq0] at h1; nlinarith⟩)
      contDiff_id.contDiffOn
  let toPρ : RealSmoothMap E E P_0 P_ρ :=
    RealSmoothMap.ofULiftOpen (fun q : E ↦ (q.1, s q.2 • q.2))
      (fun q ↦ by
        have hv_pos : 0 < complexSqNorm q.val.down.2 := complexSqNorm_pos_of_ne_zero q.prop.2.2
        have hsq : complexSqNorm (s q.val.down.2 • q.val.down.2) = R' ^ 2 := by
          rw [complexSqNorm_smul_real]; dsimp only [s]
          rw [div_pow, Real.sq_sqrt hv_pos.le, div_mul_cancel₀ _ hv_pos.ne']
        refine ⟨q.prop.1, ?_, ?_⟩
        · rw [hsq]; nlinarith
        · rw [hsq]; nlinarith)
      (contDiffOn_fst.prodMk
        ((hs_cdOn.comp contDiffOn_snd
          fun _ (hq : _ ∈ ULift.up ⁻¹' (P_0 : Set (ULift.{u} E))) ↦ hq.2.2).smul contDiffOn_snd))
  let hEq : RealSmoothHomotopyEquiv E E P_ρ P_0 :=
    { toFun := incMap
      invFun := toPρ
      left_inv := RealSmoothHomotopy.ofULiftOpen
        (fun t (q : E) ↦ (q.1, ((1 - Real.smoothTransition t) * s q.2 +
          Real.smoothTransition t) • q.2))
        (fun t q ↦ by
          have hv : q.val.down.2 ≠ 0 := fun h0 ↦ by
            have h1 := q.prop.2.1; rw [h0] at h1
            have hsq0 : complexSqNorm (0 : Fin (p' + 1) → ℂ) = 0 := by simp [complexSqNorm]
            rw [hsq0] at h1; nlinarith
          obtain ⟨hc_pos, hsqrt⟩ := hnorm_rad t q.val.down.2 hv
          have hr_gt : ρ < Real.sqrt (complexSqNorm q.val.down.2) := by
            rw [← Real.sqrt_sq hρ0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) q.prop.2.1
          have hr_lt : Real.sqrt (complexSqNorm q.val.down.2) < R := by
            rw [← Real.sqrt_sq (hρ0.trans hρR).le]
            exact Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) q.prop.2.2
          have ht0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
          have ht1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
          have hgt : ρ < Real.sqrt (complexSqNorm (((1 - Real.smoothTransition t) * s q.val.down.2 +
              Real.smoothTransition t) • q.val.down.2)) := by
            rw [hsqrt]
            rcases eq_or_lt_of_le ht0 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith
          have hlt : Real.sqrt (complexSqNorm (((1 - Real.smoothTransition t) * s q.val.down.2 +
              Real.smoothTransition t) • q.val.down.2)) < R := by
            rw [hsqrt]
            rcases eq_or_lt_of_le ht0 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith
          refine ⟨q.prop.1, ?_, ?_⟩
          · have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (complexSqNorm
              (((1 - Real.smoothTransition t) * s q.val.down.2 + Real.smoothTransition t) •
                q.val.down.2))]) hgt
            rwa [Real.sq_sqrt (complexSqNorm_nonneg _)] at hsq
          · have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (complexSqNorm
              (((1 - Real.smoothTransition t) * s q.val.down.2 + Real.smoothTransition t) •
                q.val.down.2))]) hlt
            rwa [Real.sq_sqrt (complexSqNorm_nonneg _)] at hsq)
        (hH_cdOn.mono fun p hp ↦ ⟨trivial, fun h0 ↦ by
          have h1 := hp.2.2.1; rw [h0] at h1
          have hsq0 : complexSqNorm (0 : Fin (p' + 1) → ℂ) = 0 := by simp [complexSqNorm]
          rw [hsq0] at h1; nlinarith⟩)
        (fun q ↦ Prod.ext rfl (by
          change ((1 - Real.smoothTransition 0) * s _ + Real.smoothTransition 0) • _ = _
          rw [Real.smoothTransition.zero, sub_zero, one_mul, add_zero]; rfl))
        (fun q ↦ Prod.ext rfl (by
          change ((1 - Real.smoothTransition 1) * s _ + Real.smoothTransition 1) • _ = _
          rw [Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_smul]; rfl))
      right_inv := RealSmoothHomotopy.ofULiftOpen
        (fun t (q : E) ↦ (q.1, ((1 - Real.smoothTransition t) * s q.2 +
          Real.smoothTransition t) • q.2))
        (fun t q ↦ by
          obtain ⟨hc_pos, hsqrt⟩ := hnorm_rad t q.val.down.2 q.prop.2.2
          have hr_lt : Real.sqrt (complexSqNorm q.val.down.2) < R := by
            rw [← Real.sqrt_sq (hρ0.trans hρR).le]
            exact Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) q.prop.2.1
          have ht0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
          have ht1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
          have hlt : Real.sqrt (complexSqNorm (((1 - Real.smoothTransition t) * s q.val.down.2 +
              Real.smoothTransition t) • q.val.down.2)) < R := by
            rw [hsqrt]
            rcases eq_or_lt_of_le ht0 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith
          refine ⟨q.prop.1, ?_, smul_ne_zero hc_pos.ne' q.prop.2.2⟩
          have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (complexSqNorm
            (((1 - Real.smoothTransition t) * s q.val.down.2 + Real.smoothTransition t) •
              q.val.down.2))]) hlt
          rwa [Real.sq_sqrt (complexSqNorm_nonneg _)] at hsq)
        (hH_cdOn.mono fun p hp ↦ ⟨trivial, hp.2.2.2⟩)
        (fun q ↦ Prod.ext rfl (by
          change ((1 - Real.smoothTransition 0) * s _ + Real.smoothTransition 0) • _ = _
          rw [Real.smoothTransition.zero, sub_zero, one_mul, add_zero]; rfl))
        (fun q ↦ Prod.ext rfl (by
          change ((1 - Real.smoothTransition 1) * s _ + Real.smoothTransition 1) • _ = _
          rw [Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_smul]; rfl)) }
  -- Deduce bijectivity of `pullbackSubsetHom` for `id : (P, A_ρ) → (P, A_0)` in all degrees:
  let Aρ_open : Opens P := ⟨A_ρ, isOpen_lt continuous_const
    ((contDiff_complexSqNorm (p' + 1)).continuous.comp
      (continuous_snd.comp (continuous_uliftDown.comp continuous_subtypeVal)))⟩
  let A0_open : Opens P := ⟨A_0, isClosed_singleton.isOpen_compl.preimage
    (continuous_snd.comp (continuous_uliftDown.comp continuous_subtypeVal))⟩
  have hPρ_le : P_ρ ≤ P := fun _ hq ↦ ⟨hq.1, hq.2.2⟩
  have hP0_le : P_0 ≤ P := fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  have hAρ_eq : Aρ_open = ⟨Subtype.val ⁻¹' (P_ρ : Set (ULift.{u} E)),
      P_ρ.isOpen.preimage continuous_subtypeVal⟩ := by
    apply Opens.ext; ext ⟨q, hq⟩; exact ⟨fun h ↦ ⟨hq.1, h, hq.2⟩, fun h ↦ h.2.1⟩
  have hA0_eq : A0_open = ⟨Subtype.val ⁻¹' (P_0 : Set (ULift.{u} E)),
      P_0.isOpen.preimage continuous_subtypeVal⟩ := by
    apply Opens.ext; ext ⟨q, hq⟩; exact ⟨fun h ↦ ⟨hq.1, hq.2, h⟩, fun h ↦ h.2.2⟩
  let idMap : SimplexFamilyMap (smoothSimplexFamily E P) (smoothSimplexFamily E P) :=
    { toFun := id
      continuous := continuous_id
      map_mem := fun hσ ↦ hσ }
  have hSub_bij : ∀ k, Function.Bijective
      ((idMap.pullbackSubsetHom ℂ hsub).cohom k) := by
    intro k
    let e0 := ((smoothSimplexFamily E P).subsetOpensCohomEquiv ℂ A0_open k).trans
      ((smoothRestrictOpensCohomEquiv A0_open k).trans
        ((opensEqDiffeo (E := E) hA0_eq).smoothSingularEquiv k |>.symm.trans
          ((opensPullbackDiffeo (E := E) hP0_le).smoothSingularEquiv k)))
    let eρ := ((smoothSimplexFamily E P).subsetOpensCohomEquiv ℂ Aρ_open k).trans
      ((smoothRestrictOpensCohomEquiv Aρ_open k).trans
        ((opensEqDiffeo (E := E) hAρ_eq).smoothSingularEquiv k |>.symm.trans
          ((opensPullbackDiffeo (E := E) hPρ_le).smoothSingularEquiv k)))
    have hcomm : eρ ∘ ((idMap.pullbackSubsetHom ℂ hsub).cohom k) =
        (hEq.smoothSingularEquiv k) ∘ e0 := by
      funext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
    have hcomp_bij : Function.Bijective (eρ ∘ ((idMap.pullbackSubsetHom ℂ hsub).cohom k)) := by
      rw [hcomm]; exact (hEq.smoothSingularEquiv k).bijective.comp e0.bijective
    exact (Function.Bijective.of_comp_iff' eρ.bijective _).mp hcomp_bij
  have hrel_bij := idMap.relativePair_homotopy_bijective ℂ hsub (fun k ↦ by
    have hid : (idMap.pullbackCochainHom ℂ).cohom k = LinearMap.id := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
    rw [hid]; exact Function.bijective_id) hSub_bij m
  exact hrel_bij.2.subsingleton

/-- **Relative Open-Cover Mayer–Vietoris Monotonicity Lemma**:
if `U ⊔ V = ⊤`, `A_big ≤ A_small : Opens M`, `τ₁, τ₂ ∈ H^{m+1}(M, A_small)` agree after
restricting to `U` and `V`, and `(U ⊓ V, U ⊓ V ∩ A_small) → (U ⊓ V, U ⊓ V ∩ A_big)` factors
through a `Subsingleton` intermediate group `H^m(U ⊓ V, A_mid)`, then `τ₁` and `τ₂` become equal
after `relativeMono` to `H^{m+1}(M, A_big)`! -/
theorem relativeOpenMV_mono_eq_of_factor_zero {M : Type u} [TopologicalSpace M]
    (F : SimplexFamily M) (K : Type*) [Field K] {U V : Opens M} (hUV : U ⊔ V = ⊤)
    {A_big A_small : Opens M} (hle : A_big ≤ A_small) (m : ℕ)
    (A_mid : Set (U ⊓ V : Opens M))
    (h1 : Subtype.val ⁻¹' (A_big : Set M) ⊆ A_mid)
    (h2 : A_mid ⊆ Subtype.val ⁻¹' (A_small : Set M))
    [hMid : Subsingleton ((F.restrictOpens (U ⊓ V)).RelativeCohomology K A_mid m)]
    {τ₁ τ₂ : F.RelativeCohomology K (A_small : Set M) (m + 1)}
    (hU : F.openPullbackRelative K U (A_small : Set M) (m + 1) τ₁ =
      F.openPullbackRelative K U (A_small : Set M) (m + 1) τ₂)
    (hV : F.openPullbackRelative K V (A_small : Set M) (m + 1) τ₁ =
      F.openPullbackRelative K V (A_small : Set M) (m + 1) τ₂) :
    F.relativeMono K hle (m + 1) τ₁ = F.relativeMono K hle (m + 1) τ₂ := by
  let x : F.RelativeCohomology K (A_small : Set M) (m + 1) := τ₁ - τ₂
  suffices hx0 : F.relativeMono K hle (m + 1) x = 0 by
    have hsub_eq : F.relativeMono K hle (m + 1) τ₁ - F.relativeMono K hle (m + 1) τ₂ = 0 := by
      rwa [← LinearMap.map_sub]
    exact sub_eq_zero.mp hsub_eq
  let S₁ := F.relativeOpenMVSES K U V (A_small : Set M)
  let S₂ := F.relativeOpenMVSES K U V (A_big : Set M)
  let hleU : (Subtype.val ⁻¹' (A_big : Set M) : Set U) ⊆ Subtype.val ⁻¹' (A_small : Set M) :=
    fun _ hp ↦ hle hp
  let hleV : (Subtype.val ⁻¹' (A_big : Set M) : Set V) ⊆ Subtype.val ⁻¹' (A_small : Set M) :=
    fun _ hp ↦ hle hp
  let hleUV : (Subtype.val ⁻¹' (A_big : Set M) : Set (U ⊓ V : Opens M)) ⊆
      Subtype.val ⁻¹' (A_small : Set M) := fun _ hp ↦ hle hp
  let mor : SimpleCochainSESMorphism S₁ S₂ :=
    { α :=
        { f := fun k ↦
            { toFun := fun φ ↦ ⟨φ.val, fun σ hσ ↦ φ.prop σ (hσ.trans hle)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      β :=
        { f := fun k ↦
            { toFun := fun p ↦
                (⟨p.1.val, fun σ hσ ↦ p.1.prop σ (hσ.trans hleU)⟩,
                 ⟨p.2.val, fun σ hσ ↦ p.2.prop σ (hσ.trans hleV)⟩)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      γ :=
        { f := fun k ↦
            { toFun := fun φ ↦ ⟨φ.val, fun σ hσ ↦ φ.prop σ (hσ.trans hleUV)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          comm := fun _ _ ↦ rfl }
      comm_i := fun _ _ ↦ rfl
      comm_p := fun _ _ ↦ rfl }
  let eSmall₁ := LinearEquiv.ofBijective
    ((F.smallRelativeToARestrictHom K U V (A_small : Set M)).cohom (m + 1))
    (F.smallRelativeToARestrict_bijective K hUV A_small (m + 1))
  let eSmall₂ := LinearEquiv.ofBijective
    ((F.smallRelativeToARestrictHom K U V (A_big : Set M)).cohom (m + 1))
    (F.smallRelativeToARestrict_bijective K hUV A_big (m + 1))
  let eProd₁ := SimpleCochainComplex.prodCohomEquiv
    ((F.restrictOpens U).relativeCochainComplex K (Subtype.val ⁻¹' (A_small : Set M)))
    ((F.restrictOpens V).relativeCochainComplex K (Subtype.val ⁻¹' (A_small : Set M))) (m + 1)
  have hi0 : S₁.i.cohom (m + 1) (eSmall₁ x) = 0 := by
    apply eProd₁.injective
    rw [map_zero]
    have hpair : eProd₁ (S₁.i.cohom (m + 1) (eSmall₁ x)) =
        (F.openPullbackRelative K U (A_small : Set M) (m + 1) x,
         F.openPullbackRelative K V (A_small : Set M) (m + 1) x) := by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← hz]; refine Prod.ext ?_ ?_ <;> (change Submodule.Quotient.mk _ = _; congr 1)
    rw [hpair]
    refine Prod.ext ?_ ?_
    · change F.openPullbackRelative K U (A_small : Set M) (m + 1) (τ₁ - τ₂) = 0
      rw [map_sub, hU, sub_self]
    · change F.openPullbackRelative K V (A_small : Set M) (m + 1) (τ₁ - τ₂) = 0
      rw [map_sub, hV, sub_self]
  obtain ⟨y, hy⟩ := (S₁.exact_δ_i m (eSmall₁ x)).mp hi0
  have hγ0 : mor.γ.cohom m y = 0 := by
    have hfac : mor.γ.cohom m y =
        (F.restrictOpens (U ⊓ V)).relativeMono K h1 m
          ((F.restrictOpens (U ⊓ V)).relativeMono K h2 m y) := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
    have hmid0 : (F.restrictOpens (U ⊓ V)).relativeMono K h2 m y = 0 :=
      @Subsingleton.elim _ hMid _ 0
    rw [hfac, hmid0, map_zero]
  apply eSmall₂.injective
  rw [map_zero]
  have hnat : eSmall₂ (F.relativeMono K hle (m + 1) x) = mor.α.cohom (m + 1) (eSmall₁ x) := by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← hz]; rfl
  rw [hnat, ← hy, mor.cohom_comm_δ m y, hγ0, map_zero]

end SingleChartLimitAndRelativeMV

-- === SECTION 5: Inductive Thom Gluing and Compactly Supported Pairing Theorem ===

section InductiveThomGluingAndCompactPairing

/-- Helper: every real coordinate of `v : Fin p → ℂ` is bounded in absolute value by `‖v‖`. -/
private lemma abs_realCoordEquiv_symm_le_norm {p : ℕ} (v : Fin p → ℂ) (i : Fin (2 * p)) :
    |(realCoordEquiv p).symm v i| ≤ ‖v‖ := by
  have hj : i.val / 2 < p := by have := i.isLt; omega
  let j : Fin p := ⟨i.val / 2, hj⟩
  have hcoord : (realCoordEquiv p).symm v i =
      if i.val % 2 = 0 then (v j).re else (v j).im := rfl
  rw [hcoord]
  split_ifs
  · exact (Complex.abs_re_le_norm (v j)).trans (norm_le_pi_norm v j)
  · exact (Complex.abs_im_le_norm (v j)).trans (norm_le_pi_norm v j)

/-- Helper: `complexSqNorm (realCoordEquiv p y) = ∑ i : Fin (2 * p), (y i) ^ 2`. -/
private lemma complexSqNorm_realCoordEquiv {p : ℕ} (y : Fin (2 * p) → ℝ) :
    complexSqNorm (realCoordEquiv p y) = ∑ i : Fin (2 * p), (y i) ^ 2 := by
  dsimp only [complexSqNorm]
  let e2 : Fin p × Fin 2 ≃ Fin (2 * p) :=
    { toFun := fun q ↦ ⟨2 * q.1.val + q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by have := i.isLt; omega⟩,
        ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp; have := b.isLt; omega
        · dsimp; have := b.isLt; omega
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
  rw [← e2.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : (realCoordEquiv p y j).re = y (e2 (j, 0)) := by
    simp only [realCoordEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
    exact congrArg y (Fin.ext (by dsimp [e2]))
  have h1 : (realCoordEquiv p y j).im = y (e2 (j, 1)) := by
    simp only [realCoordEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
    exact congrArg y (Fin.ext (by dsimp [e2]))
  rw [Complex.normSq_apply, h0, h1, sq, sq]

open Classical in
/-- Helper: `RealCInfForm` on an open `W : Opens (ULift.{u} (Fin n → ℂ))` from a `ContDiffOn`
function `α` on `ULift.up ⁻¹' W`. -/
private def realCInfFormOfULiftOpenOn {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiffOn ℝ ∞ α (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))) :
    RealCInfForm (Fin n → ℂ) W k where
  inChart e _ w := if w ∈ e.target then α w else 0
  zero_outside _ _ _ hw := by simp [hw]
  contDiffOn e he := by
    intro w hw
    obtain ⟨x, hx⟩ := Opens.chart_eq ⟨e.symm w⟩ he
    have htgt : e.target = ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))) := by
      rw [hx]; ext y; simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ if y ∈ e.target then α y else 0) e.target :=
      (htgt ▸ hα).congr fun y hy ↦ by simp [hy]
    exact hcd w hw
  pullback_compat e₁ he₁ e₂ he₂ w hw := by
    obtain ⟨x₁, hx₁⟩ := Opens.chart_eq ⟨e₁.symm w⟩ he₁
    obtain ⟨x₂, hx₂⟩ := Opens.chart_eq ⟨e₁.symm w⟩ he₂
    have heEq : e₁ = e₂ := hx₁.trans hx₂.symm
    subst heEq
    have hev : (e₁.symm.trans e₁) =ᶠ[𝓝 w] _root_.id := by
      filter_upwards [(e₁.symm.trans e₁).open_source.mem_nhds hw] with y hy
      exact e₁.right_inv hy.1
    have hpt : (e₁.symm.trans e₁) w = w := hev.eq_of_nhds
    have hfd : fderiv ℝ (e₁.symm.trans e₁) w = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
      rw [hev.fderiv_eq]; exact fderiv_id
    have hw1 : w ∈ e₁.target := hw.1
    rw [hfd, hpt]
    change (if w ∈ e₁.target then α w else 0).compContinuousLinearMap
        (ContinuousLinearMap.id ℝ (Fin n → ℂ)) = if w ∈ e₁.target then α w else 0
    simp only [hw1, ↓reduceIte]
    ext _; rfl

private lemma realCInfFormOfULiftOpenOn_inChart {n k : ℕ} (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiffOn ℝ ∞ α (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ)))))
    (e : OpenPartialHomeomorph W (Fin n → ℂ)) (he : e ∈ atlas (Fin n → ℂ) W)
    {w : Fin n → ℂ} (hw : w ∈ e.target) :
    (realCInfFormOfULiftOpenOn.{u} W α hα).inChart e he w = α w := by
  classical
  change (if w ∈ e.target then α w else 0) = α w
  simp [hw]

private lemma realCInfExtDeriv_realCInfFormOfULiftOpenOn {n k : ℕ}
    (W : Opens (ULift.{u} (Fin n → ℂ)))
    (α : (Fin n → ℂ) → ((Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ))
    (hα : ContDiffOn ℝ ∞ α (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ)))))
    (hdα : ContDiffOn ℝ ∞ (extDeriv α) (ULift.up ⁻¹' (W : Set (ULift.{u} (Fin n → ℂ))))) :
    realCInfExtDeriv (Fin n → ℂ) W k (realCInfFormOfULiftOpenOn.{u} W α hα) =
      realCInfFormOfULiftOpenOn.{u} W (extDeriv α) hdα := by
  apply RealCInfForm.ext; intro e he w
  by_cases hw : w ∈ e.target
  · rw [realCInfExtDeriv_inChart_of_mem _ e he hw,
      realCInfFormOfULiftOpenOn_inChart W (extDeriv α) hdα e he hw]
    have hev : (realCInfFormOfULiftOpenOn.{u} W α hα).inChart e he =ᶠ[𝓝 w] α := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      exact realCInfFormOfULiftOpenOn_inChart W α hα e he hy
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ _ w) =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α w)
    rw [hev.fderiv_eq]
  · rw [(realCInfExtDeriv (Fin n → ℂ) W k _).zero_outside e he w hw,
      (realCInfFormOfULiftOpenOn.{u} W (extDeriv α) hdα).zero_outside e he w hw]

/-- Product-ellipsoid overlap open `Ω_O ⊆ ULift (Fin d → ℂ)` in `Φ`-coordinates. -/
private def overlapULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (_Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov) (a_small : ℝ) :
    Opens (ULift.{u} (Fin d → ℂ)) :=
  let ψ := finSplitEquiv d (p' + 1) hp
  ⟨{w | (ψ.symm w.down).1 ∈ D_ov ∧ complexSqNorm (ψ.symm w.down).2 < a_small ^ 2},
    ((hD_open.preimage (continuous_fst.comp ψ.symm.continuous)).inter
      (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp
        (continuous_snd.comp ψ.symm.continuous)) continuous_const)).preimage
      continuous_uliftDown⟩

private lemma mem_overlapULiftOpen_iff {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov) (a_small : ℝ)
    (w : ULift.{u} (Fin d → ℂ)) :
    w ∈ overlapULiftOpen.{u} Φ hp hD_open a_small ↔
      ((finSplitEquiv d (p' + 1) hp).symm w.down).1 ∈ D_ov ∧
      complexSqNorm ((finSplitEquiv d (p' + 1) hp).symm w.down).2 < a_small ^ 2 := Iff.rfl

/-- Smooth map `Ω_O → O` induced by `Φ.symm ∘ ψ.symm` on an overlap open `O`. -/
private def overlapFromULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ.r₁)
    {a_small : ℝ} (ha_pos : 0 < a_small) (ha_lt : a_small < Φ.r₂)
    (O : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hO_eq : (O : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
        (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2}) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      (overlapULiftOpen.{u} Φ hp hD_open a_small) O := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω_O := overlapULiftOpen.{u} Φ hp hD_open a_small
  let hΩ_le : Ω_O ≤ submanifoldChartULiftOpen.{u} Φ hp := fun w hw ↦
    (mem_submanifoldChartULiftOpen_iff Φ hp w).mpr ⟨hD_sub hw.1, by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖(ψ.symm w.down).2‖ ≤ Real.sqrt (complexSqNorm (ψ.symm w.down).2) :=
            norm_le_sqrt_complexSqNorm _
        _ < Real.sqrt (a_small ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) hw.2
        _ = a_small := Real.sqrt_sq ha_pos.le
        _ < Φ.r₂ := ha_lt⟩
  let h_Φ := (submanifoldChartFromULiftOpen.{u} Φ hp).comp
    (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hΩ_le)
  let h_U₀ := (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) (chartOpenInSmoothLocus Φ)).comp h_Φ
  have hmem_O : ∀ w : Ω_O, h_U₀.toFun w ∈ (O : Set _) := fun w ↦ by
    rw [hO_eq]
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]; exact (mem_submanifoldChartULiftOpen_iff Φ hp w.val).mp (hΩ_le w.prop)
    refine ⟨Φ.toOpenPartialHomeomorph.map_target htgt, ?_, ?_⟩
    · change (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm
        (ψ.symm w.val.down))).1 ∈ D_ov
      rw [Φ.toOpenPartialHomeomorph.right_inv htgt]; exact w.prop.1
    · change complexSqNorm (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm
        (ψ.symm w.val.down))).2 < a_small ^ 2
      rw [Φ.toOpenPartialHomeomorph.right_inv htgt]; exact w.prop.2
  exact RealSmoothMap.ofLocalChart
    (fun w : Ω_O ↦ ⟨h_U₀.toFun w, hmem_O w⟩)
    (Continuous.subtype_mk h_U₀.continuous _)
    fun w ↦ by
      let yO : O := ⟨h_U₀.toFun w, hmem_O w⟩
      let e₁ := chartAt (Fin d → ℂ) w
      let eM := chartAt (Fin d → ℂ) yO.val
      let e₂ := chartAt (Fin d → ℂ) yO
      refine ⟨e₁, chart_mem_atlas _ w, e₂, chart_mem_atlas _ yO, mem_chart_source _ w,
        mem_chart_source _ yO, ?_⟩
      exact (h_U₀.contDiffOn_inCharts (chart_mem_atlas _ w) (chart_mem_atlas _ yO.val)
        ).contDiffAt ((e₁.isOpen_inter_preimage_symm
          (eM.open_source.preimage h_U₀.continuous)).mem_nhds
          ⟨e₁.map_source (mem_chart_source _ w), by
            change h_U₀.toFun (e₁.symm (e₁ w)) ∈ eM.source
            rw [e₁.left_inv (mem_chart_source _ w)]; exact mem_chart_source _ yO.val⟩)

/-- Inverse smooth map `O → Ω_O` induced by `ψ ∘ Φ` on an overlap open `O`. -/
private def overlapToULiftOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (a_small : ℝ) (O : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hO_eq : (O : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
        (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2}) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      O (overlapULiftOpen.{u} Φ hp hD_open a_small) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω_O := overlapULiftOpen.{u} Φ hp hD_open a_small
  let hO_le : O ≤ chartOpenInSmoothLocus Φ := fun y hy ↦ by
    have hy' : y ∈ (O : Set _) := hy; rw [hO_eq] at hy'; exact hy'.1
  let h_inv := (submanifoldChartToULiftOpen.{u} Φ hp).comp
    (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hO_le)
  let h_UL := (uliftOpenInclMap.{u} (submanifoldChartULiftOpen.{u} Φ hp)).comp h_inv
  have hmem_Ω : ∀ y : O, h_UL.toFun y ∈ Ω_O := fun y ↦ by
    have hy : y.val ∈ (O : Set _) := y.prop
    rw [hO_eq] at hy
    rw [mem_overlapULiftOpen_iff]
    change (ψ.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))).1 ∈ D_ov ∧
      complexSqNorm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))).2 < a_small ^ 2
    rw [ψ.symm_apply_apply]; exact ⟨hy.2.1, hy.2.2⟩
  exact RealSmoothMap.ofLocalChart
    (fun y : O ↦ ⟨h_UL.toFun y, hmem_Ω y⟩)
    (Continuous.subtype_mk h_UL.continuous _)
    fun y ↦ by
      let q : Ω_O := ⟨h_UL.toFun y, hmem_Ω y⟩
      let e₁ := chartAt (Fin d → ℂ) y
      let e₂ := chartAt (Fin d → ℂ) q
      refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ q, mem_chart_source _ y,
        mem_chart_source _ q, ?_⟩
      exact (h_UL.contDiffOn_inCharts (chart_mem_atlas _ y) (Set.mem_singleton _)).contDiffAt
        ((e₁.isOpen_inter_preimage_symm (isOpen_univ.preimage h_UL.continuous)).mem_nhds
          ⟨e₁.map_source (mem_chart_source _ y), trivial⟩)

/-- **Product-Ellipsoid Overlap Shrinking Lemma**:
given a compact `L_prev ⊆ W_prev` lying in `Z_pts` and a new holomorphic submanifold chart `Φ`
with inner tangential radius `0 < r₁ < Φ.r₁`, shrink `W_prev` to an open `W_prev' ≤ W_prev`
still containing `L_prev` and choose an open product-ellipsoid chart neighborhood
`V' = Φ⁻¹(B(0, (r₁ + Φ.r₁)/2) × E(a_small))` so that `W_prev' ⊓ V'` is **EXACTLY** a product
ellipsoid `Φ⁻¹(D_ov × E(a_small))`! -/
private lemma exists_productOverlap_shrinking {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X}
    {L_prev : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)}
    (hL_comp : IsCompact L_prev)
    (hL_sub_Z : ∀ y ∈ L_prev, y.val ∈ subvarietyComplexPoints toSpecC η)
    (W_prev : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hLW : L_prev ⊆ (W_prev : Set _))
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {r₁ : ℝ} (_hr₁0 : 0 < r₁) (hr₁ : r₁ < Φ.r₁) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let r₁_mid : ℝ := (r₁ + Φ.r₁) / 2
    ∃ (W_prev' : Opens U₀) (a_small : ℝ) (D_ov : Set (Fin (d - (p' + 1)) → ℂ)),
      W_prev' ≤ W_prev ∧ L_prev ⊆ (W_prev' : Set U₀) ∧
      0 < a_small ∧ a_small < Φ.r₂ ∧ IsOpen D_ov ∧
      D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) r₁_mid ∧
      let V' : Opens U₀ :=
        ⟨{y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
          (Φ.toOpenPartialHomeomorph y.val).1 ∈ Metric.ball 0 r₁_mid ∧
          complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2},
          ((Φ.toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
            Φ.toOpenPartialHomeomorph.open_source
            ((Metric.isOpen_ball.preimage continuous_fst).inter
              (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
                continuous_const)))).preimage continuous_subtypeVal⟩
      ((W_prev' ⊓ V' : Opens U₀) : Set U₀) =
        {y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
          (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
          complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2} := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  classical
  intro U₀ r₁_mid
  have hr₁_mid_gt : r₁ < r₁_mid := by dsimp only [r₁_mid]; linarith
  have hr₁_mid_lt : r₁_mid < Φ.r₁ := by dsimp only [r₁_mid]; linarith
  let M := ComplexPoints toSpecC
  let L_M : Set M := Subtype.val '' L_prev
  let W_M : Set M := Subtype.val '' (W_prev : Set U₀)
  have hLM_comp : IsCompact L_M := hL_comp.image continuous_subtypeVal
  have hWM_open : IsOpen W_M := U₀.isOpen.isOpenMap_subtypeVal _ W_prev.isOpen
  have hLM_sub : L_M ⊆ W_M := Set.image_mono hLW
  -- Shrink `W_M` to open `W''_M` with `L_M ⊆ W''_M` and `closure W''_M ⊆ W_M` (using T3 `M`):
  have hshrink : ∃ W''_M : Set M, IsOpen W''_M ∧ L_M ⊆ W''_M ∧ closure W''_M ⊆ W_M := by
    have hpt : ∀ x ∈ L_M, ∃ U_x : Set M, IsOpen U_x ∧ x ∈ U_x ∧ closure U_x ⊆ W_M := by
      intro x hx
      obtain ⟨C_x, hCx_nhds, hCx_cl, hCx_sub⟩ :=
        exists_mem_nhds_isClosed_subset (hWM_open.mem_nhds (hLM_sub hx))
      exact ⟨interior C_x, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCx_nhds,
        (closure_minimal interior_subset hCx_cl).trans hCx_sub⟩
    choose U_x hUx_open hUx_mem hUx_cl using hpt
    obtain ⟨t, ht⟩ := hLM_comp.elim_finite_subcover
      (fun x : L_M ↦ U_x x.val x.prop) (fun x ↦ hUx_open x.val x.prop)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hUx_mem x hx⟩)
    refine ⟨⋃ x ∈ t, U_x x.val x.prop, isOpen_biUnion fun x _ ↦ hUx_open x.val x.prop, ht, ?_⟩
    refine (closure_minimal (Set.iUnion₂_mono fun _ _ ↦ subset_closure)
      (isClosed_biUnion_finset (s := t) (f := fun x : L_M ↦ closure (U_x x.val x.prop))
        fun _ _ ↦ isClosed_closure)).trans ?_
    exact Set.iUnion₂_subset fun x _ ↦ hUx_cl x.val x.prop
  obtain ⟨W''_M, hW''M_open, hLM_W'', hclW''_W⟩ := hshrink
  let W'' : Opens U₀ := ⟨Subtype.val ⁻¹' W''_M, hW''M_open.preimage continuous_subtypeVal⟩
  have hW''_le : W'' ≤ W_prev := fun y hy ↦ by
    obtain ⟨y', hy', hEq⟩ := hclW''_W (subset_closure hy)
    have : y' = y := Subtype.ext hEq
    rwa [← this]
  -- Tangential compact overlap `K_u`:
  let slice0 : (Fin (d - (p' + 1)) → ℂ) → M := fun u ↦ Φ.toOpenPartialHomeomorph.symm (u, 0)
  have hslice_cont : ContinuousOn slice0 (Metric.closedBall 0 r₁_mid) :=
    Φ.toOpenPartialHomeomorph.continuousOn_invFun.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ by
        rw [Φ.target_eq]
        exact ⟨Metric.closedBall_subset_ball hr₁_mid_lt hu, Metric.mem_ball_self Φ.hr₂⟩
  let K_u : Set (Fin (d - (p' + 1)) → ℂ) :=
    Metric.closedBall 0 r₁_mid ∩ slice0 ⁻¹' closure W''_M
  have hKu_comp : IsCompact K_u :=
    isCompact_closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁_mid |>.of_isClosed_subset
      (hslice_cont.preimage_isClosed_of_isClosed
        (isCompact_closedBall 0 r₁_mid).isClosed isClosed_closure)
      Set.inter_subset_left
  -- Cover `K_u` by open polydiscs inside `Φ.target ∩ Φ.symm ⁻¹' W_M`:
  have hopen_inv : IsOpen (Φ.toOpenPartialHomeomorph.target ∩
      Φ.toOpenPartialHomeomorph.symm ⁻¹' W_M) :=
    Φ.toOpenPartialHomeomorph.continuousOn_invFun.isOpen_inter_preimage
      Φ.toOpenPartialHomeomorph.open_target hWM_open
  have hball_u : ∀ u ∈ K_u, ∃ δ > 0,
      Metric.ball (u, (0 : Fin (p' + 1) → ℂ)) δ ⊆
        Φ.toOpenPartialHomeomorph.target ∩ Φ.toOpenPartialHomeomorph.symm ⁻¹' W_M := by
    intro u hu
    have hmem : (u, (0 : Fin (p' + 1) → ℂ)) ∈
        Φ.toOpenPartialHomeomorph.target ∩ Φ.toOpenPartialHomeomorph.symm ⁻¹' W_M := by
      refine ⟨?_, hclW''_W hu.2⟩
      rw [Φ.target_eq]
      exact ⟨Metric.closedBall_subset_ball hr₁_mid_lt hu.1, Metric.mem_ball_self Φ.hr₂⟩
    exact Metric.isOpen_iff.mp hopen_inv _ hmem
  choose δ_u hδu_pos hδu_sub using hball_u
  obtain ⟨t, ht⟩ := hKu_comp.elim_finite_subcover
    (fun u : K_u ↦ Metric.ball u.val (δ_u u.val u.prop))
    (fun _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδu_pos u hu)⟩)
  let D_big' : Set (Fin (d - (p' + 1)) → ℂ) := ⋃ u ∈ t, Metric.ball u.val (δ_u u.val u.prop)
  have hDbig_open : IsOpen D_big' := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let a_mid : ℝ :=
    if htn : t.Nonempty then min (Φ.r₂ / 2) (t.inf' htn fun u ↦ δ_u u.val u.prop)
    else Φ.r₂ / 2
  have ha_mid_pos : 0 < a_mid := by
    dsimp only [a_mid]; split_ifs with htn
    · exact lt_min (half_pos Φ.hr₂) ((Finset.lt_inf'_iff htn).mpr fun u _ ↦ hδu_pos u.val u.prop)
    · exact half_pos Φ.hr₂
  have ha_mid_le : a_mid ≤ Φ.r₂ / 2 := by
    dsimp only [a_mid]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hDbig_maps : ∀ u ∈ D_big', ∀ v : Fin (p' + 1) → ℂ, complexSqNorm v < a_mid ^ 2 →
      (u, v) ∈ Φ.toOpenPartialHomeomorph.target ∧ Φ.toOpenPartialHomeomorph.symm (u, v) ∈ W_M := by
    intro u hu v hv
    simp only [D_big', Set.mem_iUnion] at hu
    obtain ⟨u₀, hu₀t, hu_ball⟩ := hu
    have htn : t.Nonempty := ⟨u₀, hu₀t⟩
    have ha_le_δ : a_mid ≤ δ_u u₀.val u₀.prop := by
      dsimp only [a_mid]; split_ifs
      exact (min_le_right _ _).trans (Finset.inf'_le (f := fun u : K_u ↦ δ_u u.val u.prop) hu₀t)
    have hv_lt : ‖v‖ < δ_u u₀.val u₀.prop := by
      calc ‖v‖ ≤ Real.sqrt (complexSqNorm v) := norm_le_sqrt_complexSqNorm v
        _ < Real.sqrt (a_mid ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg v) hv
        _ = a_mid := Real.sqrt_sq ha_mid_pos.le
        _ ≤ δ_u u₀.val u₀.prop := ha_le_δ
    have hq_ball : (u, v) ∈ Metric.ball (u₀.val, (0 : Fin (p' + 1) → ℂ)) (δ_u u₀.val u₀.prop) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt (Metric.mem_ball.mp hu_ball) hv_lt
    exact hδu_sub u₀.val u₀.prop hq_ball
  let a_small : ℝ := a_mid / 2
  have ha_small_pos : 0 < a_small := half_pos ha_mid_pos
  have ha_small_lt_mid : a_small < a_mid := half_lt_self ha_mid_pos
  have ha_small_lt : a_small < Φ.r₂ := by linarith [Φ.hr₂]
  -- Compact (hence closed!) closed product ellipsoid `K_V ⊆ U₀`:
  let E_cl : Set (Fin (p' + 1) → ℂ) := {v | complexSqNorm v ≤ a_small ^ 2}
  have hEcl_comp : IsCompact E_cl :=
    (isCompact_closedBall (0 : Fin (p' + 1) → ℂ) a_small).of_isClosed_subset
      (isClosed_le (contDiff_complexSqNorm (p' + 1)).continuous continuous_const)
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖v‖ ≤ Real.sqrt (complexSqNorm v) := norm_le_sqrt_complexSqNorm v
          _ ≤ Real.sqrt (a_small ^ 2) := Real.sqrt_le_sqrt hv
          _ = a_small := Real.sqrt_sq ha_small_pos.le
  let C_V : Set ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)) :=
    Metric.closedBall 0 r₁_mid ×ˢ E_cl
  have hCV_sub : C_V ⊆ Φ.toOpenPartialHomeomorph.target := fun q hq ↦ by
    rw [Φ.target_eq]
    refine ⟨Metric.closedBall_subset_ball hr₁_mid_lt hq.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖q.2‖ ≤ Real.sqrt (complexSqNorm q.2) := norm_le_sqrt_complexSqNorm q.2
      _ ≤ Real.sqrt (a_small ^ 2) := Real.sqrt_le_sqrt hq.2
      _ = a_small := Real.sqrt_sq ha_small_pos.le
      _ < Φ.r₂ := ha_small_lt
  have hKV_M_closed : IsClosed (Φ.toOpenPartialHomeomorph.symm '' C_V) :=
    ((isCompact_closedBall 0 r₁_mid).prod hEcl_comp |>.image_of_continuousOn
      (Φ.toOpenPartialHomeomorph.continuousOn_invFun.mono hCV_sub)).isClosed
  let K_V : Set U₀ := Subtype.val ⁻¹' (Φ.toOpenPartialHomeomorph.symm '' C_V)
  have hKV_closed : IsClosed K_V := hKV_M_closed.preimage continuous_subtypeVal
  let O_big : Opens U₀ :=
    ⟨{y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
      (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_big' ∧
      complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_mid ^ 2},
      ((Φ.toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
        Φ.toOpenPartialHomeomorph.open_source
        ((hDbig_open.preimage continuous_fst).inter
          (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
            continuous_const)))).preimage continuous_subtypeVal⟩
  have hObig_le : O_big ≤ W_prev := fun y hy ↦ by
    have hM := (hDbig_maps _ hy.2.1 _ hy.2.2).2
    rw [Φ.toOpenPartialHomeomorph.left_inv hy.1] at hM
    obtain ⟨y', hy', hEq⟩ := hM
    have : y' = y := Subtype.ext hEq
    rwa [← this]
  let W_prev' : Opens U₀ :=
    ⟨((W'' : Set U₀) \ K_V) ∪ (O_big : Set U₀), (W''.isOpen.sdiff hKV_closed).union O_big.isOpen⟩
  let D_ov : Set (Fin (d - (p' + 1)) → ℂ) := D_big' ∩ Metric.ball 0 r₁_mid
  refine ⟨W_prev', a_small, D_ov, ?_, ?_, ha_small_pos, ha_small_lt,
    hDbig_open.inter Metric.isOpen_ball, Set.inter_subset_right, ?_⟩
  · intro y hy
    rcases hy with hy1 | hy2
    · exact hW''_le hy1.1
    · exact hObig_le hy2
  · intro y hy
    have hyW'' : y ∈ W'' := hLM_W'' ⟨y, hy, rfl⟩
    by_cases hyKV : y ∈ K_V
    · right
      rcases hyKV with ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
      have hqt : (u, v) ∈ Φ.toOpenPartialHomeomorph.target := hCV_sub ⟨hu, hv⟩
      have hsrc : y.val ∈ Φ.toOpenPartialHomeomorph.source :=
        hEq ▸ Φ.toOpenPartialHomeomorph.map_target hqt
      have hΦy : Φ.toOpenPartialHomeomorph y.val = (u, v) := by
        rw [← hEq, Φ.toOpenPartialHomeomorph.right_inv hqt]
      have hv0 : v = 0 := by
        have h0 := (Φ.mem_subvariety_iff y.val hsrc).mp (hL_sub_Z y hy)
        rwa [hΦy] at h0
      subst hv0
      have huKu : u ∈ K_u := ⟨hu, by
        change Φ.toOpenPartialHomeomorph.symm (u, 0) ∈ closure W''_M
        rw [hEq]; exact subset_closure hyW''⟩
      refine ⟨hsrc, ?_, ?_⟩
      · rw [hΦy]; exact ht huKu
      · rw [hΦy]; simp only [complexSqNorm, Pi.zero_apply, map_zero, Finset.sum_const_zero]
        exact sq_pos_of_pos ha_mid_pos
    · exact Or.inl ⟨hyW'', hyKV⟩
  · ext y; constructor
    · rintro ⟨hyW', hyV'⟩
      have hyKV : y ∈ K_V := by
        refine ⟨Φ.toOpenPartialHomeomorph y.val, ⟨Metric.ball_subset_closedBall hyV'.2.1,
          hyV'.2.2.le⟩, Φ.toOpenPartialHomeomorph.left_inv hyV'.1⟩
      rcases hyW' with hy1 | hy2
      · exact (hy1.2 hyKV).elim
      · exact ⟨hyV'.1, ⟨hy2.2.1, hyV'.2.1⟩, hyV'.2.2⟩
    · rintro ⟨hsrc, ⟨hu_big, hu_ball⟩, hv_lt⟩
      refine ⟨Or.inr ⟨hsrc, hu_big, hv_lt.trans (by nlinarith)⟩, ⟨hsrc, hu_ball, hv_lt⟩⟩

private lemma extDeriv_pullback_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {k : ℕ} (L : E₁ →L[ℝ] E₂)
    {α : E₂ → (E₂ [⋀^Fin k]→L[ℝ] ℂ)} {x : E₁} (hα : DifferentiableAt ℝ α (L x)) :
    extDeriv (fun y ↦ (α (L y)).compContinuousLinearMap L) x =
      (extDeriv α (L x)).compContinuousLinearMap L := by
  have hfd : fderiv ℝ (fun y ↦ (α (L y)).compContinuousLinearMap L) x =
      (ContinuousAlternatingMap.compContinuousLinearMapCLM L).comp
        ((fderiv ℝ α (L x)).comp L) := by
    change fderiv ℝ ((ContinuousAlternatingMap.compContinuousLinearMapCLM L) ∘ α ∘ L) x = _
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM L).hasFDerivAt.comp x
      (hα.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  ext v
  rw [extDeriv, extDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- **Overlap Fiber-Box Primitive Lemma**:
on any product-ellipsoid overlap `O = Φ⁻¹(D_ov × E(a_small))`, there is a universal constant
`C_prim > 0` such that EVERY closed `2(p' + 1)`-form `Δ` on `O` vanishing for `ρ_van < ‖(Φ y).2‖`
whose smooth-singular relative class vanishes in `H^{2(p'+1)}_{sm}(O, {ρ_van < ‖(Φ y).2‖}; ℂ)`
admits a `C^∞` `(2p' + 1)`-form primitive `η_O` on `O` with `d η_O = Δ`, vanishing outside
`√(2(p'+1)) * a_fib ≤ √(complexSqNorm (Φ y).2)`, and satisfying the fiberwise `C_prim * a_fib * M_u`
norm bound! -/
private lemma exists_overlap_primitive_inChart {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ.r₁)
    {a_small : ℝ} (ha_pos : 0 < a_small) (ha_lt : a_small < Φ.r₂)
    (O : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hO_eq : (O : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
        (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2}) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    let ψ := finSplitEquiv d (p' + 1) hp
    let Ω_O := overlapULiftOpen.{u} Φ hp hD_open a_small
    let h_O := overlapFromULiftOpen.{u} Φ hp hD_open hD_sub ha_pos ha_lt O hO_eq
    ∃ C_prim > 0,
      ∀ {ρ_van a_fib : ℝ} (_hρ_pos : 0 < ρ_van) (_hρ_lt : ρ_van < a_fib)
        (_ha_fib : Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib <
          a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1))
        (Δ : RealCInfForm (Fin d → ℂ) O (2 * (p' + 1)))
        (_hΔ_cl : realCInfExtDeriv (Fin d → ℂ) O (2 * (p' + 1)) Δ = 0)
        (hΔ_van : ∀ (y : O), ρ_van < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖ →
          ∀ (e : OpenPartialHomeomorph O (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O),
            y ∈ e.source → Δ.inChart e he (e y) = 0)
        (_hΔ_rel0 :
          let A_ρ : Set O := Set.ofPred fun y : O ↦
            ρ_van < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖
          let φ_Δ : ((smoothSimplexFamily (Fin d → ℂ) O).relativeCochainComplex ℂ A_ρ).obj
              (2 * (p' + 1)) :=
            ⟨realCInfDeRhamCochainMap (Fin d → ℂ) O (2 * (p' + 1)) Δ,
              fun σ hσ ↦ realCInfSimplexIntegral_eq_zero_of_disjoint (C := A_ρᶜ) Δ
                (fun y hy e he hye ↦ hΔ_van y (not_not.mp hy) e he hye) σ
                (by simpa only [compl_compl] using hσ)⟩
          have hφ_d : ((smoothSimplexFamily (Fin d → ℂ) O).relativeCochainComplex ℂ A_ρ).d
              (2 * (p' + 1)) φ_Δ = 0 := by
            apply Subtype.ext
            change realSmoothSingularCoboundary (Fin d → ℂ) O (2 * (p' + 1))
              (realCInfDeRhamCochainMap (Fin d → ℂ) O (2 * (p' + 1)) Δ) = 0
            rw [realSmoothSingularCoboundary_deRhamCochainMap, _hΔ_cl, map_zero]
          ((smoothSimplexFamily (Fin d → ℂ) O).relativeCochainComplex ℂ A_ρ).mkClass φ_Δ hφ_d = 0),
      ∃ η_O : RealCInfForm (Fin d → ℂ) O (2 * p' + 1),
        realCInfExtDeriv (Fin d → ℂ) O (2 * p' + 1) η_O = Δ ∧
        (∀ (y : O), Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ≤
            Real.sqrt (complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2) →
          ∀ (e : OpenPartialHomeomorph O (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O),
            y ∈ e.source → η_O.inChart e he (e y) = 0) ∧
        (∀ (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ D_ov) (M_u : ℝ), 0 ≤ M_u →
          (∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
            let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
              change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
              rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
            ‖(realCInfPullbackForm h_O (2 * (p' + 1)) Δ).inChart
              (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤ M_u) →
          ∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
            let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
              change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
              rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
            ‖(realCInfPullbackForm h_O (2 * p' + 1) η_O).inChart
              (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
              C_prim * a_fib * M_u) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  classical
  intro ψ Ω_O h_O
  let h_O_inv := overlapToULiftOpen.{u} Φ hp hD_open a_small O hO_eq
  have hO_left : ∀ w : Ω_O, h_O_inv.toFun (h_O.toFun w) = w := fun w ↦ by
    have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]
      refine ⟨hD_sub w.prop.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖(ψ.symm w.val.down).2‖ ≤ Real.sqrt (complexSqNorm (ψ.symm w.val.down).2) :=
            norm_le_sqrt_complexSqNorm _
        _ < Real.sqrt (a_small ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) w.prop.2
        _ = a_small := Real.sqrt_sq ha_pos.le
        _ < Φ.r₂ := ha_lt
    apply Subtype.ext; apply ULift.ext
    change ψ (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm
      (ψ.symm w.val.down))) = w.val.down
    rw [Φ.toOpenPartialHomeomorph.right_inv htgt, ψ.apply_symm_apply]
  have hO_right : ∀ y : O, h_O.toFun (h_O_inv.toFun y) = y := fun y ↦ by
    have hy : y.val ∈ (O : Set _) := y.prop
    rw [hO_eq] at hy
    apply Subtype.ext; apply Subtype.ext
    change Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))) =
      y.val.val
    rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv hy.1]
  -- Fixed real-linear box equivalence `L_box : ℝ^{2(p'+1)} × ℂ^{d-(p'+1)} ≃L[ℝ] ℂ^d`:
  let ψ_R : ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)) ≃L[ℝ] (Fin d → ℂ) :=
    { ψ.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := ψ.continuous
      continuous_invFun := ψ.symm.continuous }
  let L_box : ((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ)) ≃L[ℝ] (Fin d → ℂ) :=
    ((realCoordEquiv (p' + 1)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin (d - (p' + 1)) → ℂ))).trans
      ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ψ_R)
  have hL_apply : ∀ y u, L_box (y, u) = ψ (u, realCoordEquiv (p' + 1) y) := fun _ _ ↦ rfl
  have hL_symm : ∀ w, L_box.symm w =
      ((realCoordEquiv (p' + 1)).symm (ψ.symm w).2, (ψ.symm w).1) := fun _ ↦ rfl
  obtain ⟨C_box, hCbox_pos, hfiberBox⟩ := fiberBox_exact_of_integral_zero (2 * p' + 1)
  let N_L : ℝ := ‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) *
    ‖L_box.symm.toContinuousLinearMap‖ ^ (2 * p' + 1) + 1
  have hNL_pos : 0 < N_L := by positivity
  refine ⟨C_box * N_L, mul_pos hCbox_pos hNL_pos, fun {ρ_van a_fib} hρ_pos hρ_lt ha_fib
      Δ hΔ_cl hΔ_van hΔ_rel0 ↦ ?_⟩
  let r_slice : ℝ := a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1)
  have hr_slice_pos : 0 < r_slice := div_pos ha_pos (by positivity)
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ 2 * (p' + 1))
  have ha_fib_pos : 0 < a_fib := hρ_pos.trans hρ_lt
  have ha_fib_lt_rslice : a_fib < r_slice := by
    calc a_fib = 1 * a_fib := (one_mul _).symm
      _ ≤ Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib :=
          mul_le_mul_of_nonneg_right hsqrt2_ge ha_fib_pos.le
      _ < r_slice := ha_fib
  have hρ_lt_rslice : ρ_van < r_slice := hρ_lt.trans ha_fib_lt_rslice
  let Δ_Ω_form : RealCInfForm (Fin d → ℂ) Ω_O (2 * (p' + 1)) :=
    realCInfPullbackForm h_O (2 * (p' + 1)) Δ
  -- Canonical Euclidean evaluation of `Δ_Ω_form` on `ULift.up ⁻¹' Ω_O`:
  let Δ_Ω : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) := fun w ↦
    if hw : ULift.up w ∈ Ω_O then
      let q : Ω_O := ⟨ULift.up w, hw⟩
      Δ_Ω_form.inChart (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) w
    else 0
  have hΔΩ_inChart : ∀ (q : Ω_O) (e : OpenPartialHomeomorph Ω_O (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) Ω_O) (w : Fin d → ℂ), w ∈ e.target →
      Δ_Ω_form.inChart e he w = Δ_Ω w := fun _ e he w hw ↦ by
    obtain ⟨x, hx⟩ := Opens.chart_eq ⟨e.symm w⟩ he
    have hsym_w : (e.symm w).val.down = w :=
      (congrArg (fun f : OpenPartialHomeomorph Ω_O (Fin d → ℂ) ↦ f (e.symm w)) hx).symm.trans
        (e.right_inv hw)
    have hwΩ : ULift.up w ∈ Ω_O := by rw [← hsym_w]; exact (e.symm w).prop
    dsimp only [Δ_Ω]; simp only [hwΩ, ↓reduceDIte]
    let q' : Ω_O := ⟨ULift.up w, hwΩ⟩
    have heEq : e = chartAt (Fin d → ℂ) q' := hx
    subst heEq; rfl
  have hΔΩ_cdOn : ContDiffOn ℝ ∞ Δ_Ω (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) := by
    intro w hw
    let q : Ω_O := ⟨ULift.up w, hw⟩
    let e := chartAt (Fin d → ℂ) q
    have htgt : e.target = ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ))) := by
      ext y; rw [show e = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨q⟩ from rfl]
      simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
    have hcd := Δ_Ω_form.contDiffOn e (chart_mem_atlas _ q)
    rw [htgt] at hcd
    exact (hcd.congr fun y hy ↦ (hΔΩ_inChart q e (chart_mem_atlas _ q) y (htgt.symm ▸ hy)).symm)
      w hw
  have hΔΩ_van : ∀ w, (hw : ULift.up w ∈ Ω_O) → ρ_van < ‖(ψ.symm w).2‖ → Δ_Ω w = 0 := by
    intro w hw hgt
    dsimp only [Δ_Ω]; simp only [hw, ↓reduceDIte]
    let q : Ω_O := ⟨ULift.up w, hw⟩
    let eO := chartAt (Fin d → ℂ) (h_O.toFun q)
    have hq_tgt : w ∈ (chartAt (Fin d → ℂ) q).target :=
      (chartAt (Fin d → ℂ) q).map_source (mem_chart_source _ q)
    have hsym : (chartAt (Fin d → ℂ) q).symm w = q :=
      (chartAt (Fin d → ℂ) q).left_inv (mem_chart_source _ q)
    dsimp only [Δ_Ω_form]
    rw [realCInfPullbackForm_inChart_of_mem h_O Δ (chart_mem_atlas _ q) (chart_mem_atlas _ _)
      hq_tgt (by rw [hsym]; exact mem_chart_source _ _), hsym]
    have hgt' : ρ_van < ‖(Φ.toOpenPartialHomeomorph (h_O.toFun q).val.val).2‖ := by
      have htgt : ψ.symm w ∈ Φ.toOpenPartialHomeomorph.target := by
        rw [Φ.target_eq]
        refine ⟨hD_sub hw.1, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖(ψ.symm w).2‖ ≤ Real.sqrt (complexSqNorm (ψ.symm w).2) := norm_le_sqrt_complexSqNorm _
          _ < Real.sqrt (a_small ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) hw.2
          _ = a_small := Real.sqrt_sq ha_pos.le
          _ < Φ.r₂ := ha_lt
      change ρ_van < ‖(Φ.toOpenPartialHomeomorph
        (Φ.toOpenPartialHomeomorph.symm (ψ.symm w))).2‖
      rwa [Φ.toOpenPartialHomeomorph.right_inv htgt]
    rw [hΔ_van (h_O.toFun q) hgt' eO (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl
  have hΔΩ_cl : ∀ w ∈ ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ))), extDeriv Δ_Ω w = 0 := by
    intro w hw
    let q : Ω_O := ⟨ULift.up w, hw⟩
    let e := chartAt (Fin d → ℂ) q
    have hwtgt : w ∈ e.target := e.map_source (mem_chart_source _ q)
    have hcl0 : realCInfExtDeriv (Fin d → ℂ) Ω_O (2 * (p' + 1)) Δ_Ω_form = 0 := by
      dsimp only [Δ_Ω_form]; rw [realCInfExtDeriv_pullbackForm, hΔ_cl, map_zero]
    have hpt0 := congrArg (fun ξ ↦ ξ.inChart e (chart_mem_atlas _ q) w) hcl0
    rw [realCInfExtDeriv_inChart_of_mem _ e (chart_mem_atlas _ q) hwtgt] at hpt0
    have hev : Δ_Ω_form.inChart e (chart_mem_atlas _ q) =ᶠ[𝓝 w] Δ_Ω := by
      filter_upwards [e.open_target.mem_nhds hwtgt] with y hy
      exact hΔΩ_inChart q e (chart_mem_atlas _ q) y hy
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Δ_Ω w) = 0
    rw [← hev.fderiv_eq]; exact hpt0
  -- Extended box form `α_Δ` on `ℝ^{2(p'+1)} × D_ov`:
  let α_Δ : (Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ) →
      (((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ)) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) :=
    fun p ↦ (Δ_Ω (L_box p)).compContinuousLinearMap L_box.toContinuousLinearMap
  have hL_in_Ω : ∀ y u, u ∈ D_ov → complexSqNorm (realCoordEquiv (p' + 1) y) < a_small ^ 2 →
      ULift.up (L_box (y, u)) ∈ Ω_O := fun y u hu hv ↦ by
    change (ψ.symm (ψ (u, realCoordEquiv (p' + 1) y))).1 ∈ D_ov ∧
      complexSqNorm (ψ.symm (ψ (u, realCoordEquiv (p' + 1) y))).2 < a_small ^ 2
    rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩
  have hα_van_ge : ∀ y u, ρ_van < ‖realCoordEquiv (p' + 1) y‖ → α_Δ (y, u) = 0 := fun y u hgt ↦ by
    dsimp only [α_Δ]
    by_cases hw : ULift.up (L_box (y, u)) ∈ Ω_O
    · have hgt' : ρ_van < ‖(ψ.symm (L_box (y, u))).2‖ := by
        change ρ_van < ‖(ψ.symm (ψ (u, realCoordEquiv (p' + 1) y))).2‖
        rwa [ψ.symm_apply_apply]
      rw [hΔΩ_van (L_box (y, u)) hw hgt']; ext _; rfl
    · dsimp only [Δ_Ω]; simp only [hw, ↓reduceDIte]; ext _; rfl
  have hα_cd : ContDiffOn ℝ ∞ α_Δ (Set.univ ×ˢ D_ov) := by
    intro ⟨y, u⟩ ⟨_, hu⟩
    by_cases hv : complexSqNorm (realCoordEquiv (p' + 1) y) < a_small ^ 2
    · have hΩ_open : IsOpen (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) :=
        Ω_O.isOpen.preimage continuous_uliftUp
      let compCLM : ((Fin d → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) →L[ℝ]
          (((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ)) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) :=
        ContinuousAlternatingMap.compContinuousLinearMapCLM L_box.toContinuousLinearMap
      exact (compCLM.contDiff.contDiffAt.comp (y, u)
        ((hΔΩ_cdOn.contDiffAt (hΩ_open.mem_nhds (hL_in_Ω y u hu hv))).comp (y, u)
          L_box.contDiff.contDiffAt)).contDiffWithinAt
    · push Not at hv
      have hgt : ρ_van < ‖realCoordEquiv (p' + 1) y‖ := by
        have hsqrt_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h1 := sqrt_complexSqNorm_le (realCoordEquiv (p' + 1) y)
        have h2 : a_small ≤ Real.sqrt (complexSqNorm (realCoordEquiv (p' + 1) y)) := by
          rw [← Real.sqrt_sq ha_pos.le]; exact Real.sqrt_le_sqrt hv
        have h3 : r_slice < a_small / Real.sqrt ((p' + 1 : ℕ) : ℝ) :=
          div_lt_div_of_pos_left ha_pos hsqrt_pos (by linarith)
        have h4 : a_small / Real.sqrt ((p' + 1 : ℕ) : ℝ) ≤ ‖realCoordEquiv (p' + 1) y‖ := by
          rw [div_le_iff₀ hsqrt_pos]; linarith
        linarith
      let S_far : Set ((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ)) :=
        {p | ρ_van < ‖realCoordEquiv (p' + 1) p.1‖}
      have hopen : IsOpen S_far :=
        isOpen_lt continuous_const
          ((realCoordEquiv (p' + 1)).continuous.comp continuous_fst).norm
      have hev : α_Δ =ᶠ[𝓝 (y, u)] fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds hgt] with p hp; exact hα_van_ge p.1 p.2 hp
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hα_supp : ∀ y u, u ∈ D_ov → (∃ i, a_fib ≤ abs (y i)) → α_Δ (y, u) = 0 := by
    intro y u _ ⟨i, hi⟩
    have hge : a_fib ≤ ‖realCoordEquiv (p' + 1) y‖ := by
      have h1 := abs_realCoordEquiv_symm_le_norm (realCoordEquiv (p' + 1) y) i
      rw [ContinuousLinearEquiv.symm_apply_apply] at h1
      exact hi.trans h1
    exact hα_van_ge y u (hρ_lt.trans_le hge)
  have hα_cl : ∀ p ∈ Set.univ ×ˢ D_ov, extDeriv α_Δ p = 0 := by
    rintro ⟨y, u⟩ ⟨_, hu⟩
    by_cases hv : complexSqNorm (realCoordEquiv (p' + 1) y) < a_small ^ 2
    · have hΩ_open : IsOpen (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) :=
        Ω_O.isOpen.preimage continuous_uliftUp
      have hd : DifferentiableAt ℝ Δ_Ω (L_box (y, u)) :=
        (hΔΩ_cdOn.contDiffAt (hΩ_open.mem_nhds (hL_in_Ω y u hu hv))).differentiableAt (by simp)
      change extDeriv (fun p ↦ (Δ_Ω (L_box.toContinuousLinearMap p)).compContinuousLinearMap
        L_box.toContinuousLinearMap) (y, u) = 0
      rw [extDeriv_pullback_clm L_box.toContinuousLinearMap hd]
      change (extDeriv Δ_Ω (L_box (y, u))).compContinuousLinearMap L_box.toContinuousLinearMap = 0
      rw [hΔΩ_cl (L_box (y, u)) (hL_in_Ω y u hu hv)]
      ext _; rfl
    · push Not at hv
      have hgt : ρ_van < ‖realCoordEquiv (p' + 1) y‖ := by
        have hsqrt_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h1 := sqrt_complexSqNorm_le (realCoordEquiv (p' + 1) y)
        have h2 : a_small ≤ Real.sqrt (complexSqNorm (realCoordEquiv (p' + 1) y)) := by
          rw [← Real.sqrt_sq ha_pos.le]; exact Real.sqrt_le_sqrt hv
        have h3 : r_slice < a_small / Real.sqrt ((p' + 1 : ℕ) : ℝ) :=
          div_lt_div_of_pos_left ha_pos hsqrt_pos (by linarith)
        have h4 : a_small / Real.sqrt ((p' + 1 : ℕ) : ℝ) ≤ ‖realCoordEquiv (p' + 1) y‖ := by
          rw [div_le_iff₀ hsqrt_pos]; linarith
        linarith
      let S_far : Set ((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ)) :=
        {p | ρ_van < ‖realCoordEquiv (p' + 1) p.1‖}
      have hopen : IsOpen S_far :=
        isOpen_lt continuous_const
          ((realCoordEquiv (p' + 1)).continuous.comp continuous_fst).norm
      have hev : α_Δ =ᶠ[𝓝 (y, u)] fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds hgt] with p hp; exact hα_van_ge p.1 p.2 hp
      change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α_Δ (y, u)) = 0
      rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      ext _; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  -- Prove fiberwise integral vanishes for every `u ∈ D_ov` using `stdBallThomClass_eq_deRham`:
  have hα_int0 : ∀ u ∈ D_ov,
      ∫ y in Set.univ.pi (fun _ : Fin (2 * (p' + 1)) ↦ Set.Icc (-a_fib) a_fib),
        α_Δ (y, u) (fun i ↦ (Pi.single i (1 : ℝ), (0 : Fin (d - (p' + 1)) → ℂ))) = 0 := by
    intro u hu
    let B := uliftBall.{u} (p' + 1) r_slice
    let ι₂ : (Fin (p' + 1) → ℂ) →L[ℝ] (Fin d → ℂ) :=
      (ψ.toContinuousLinearMap.restrictScalars ℝ).comp
        (ContinuousLinearMap.inr ℝ (Fin (d - (p' + 1)) → ℂ) (Fin (p' + 1) → ℂ))
    have hv_in : ∀ v : B, ULift.up (ψ (u, v.val.down)) ∈ Ω_O := fun v ↦ by
      change (ψ.symm (ψ (u, v.val.down))).1 ∈ D_ov ∧
        complexSqNorm (ψ.symm (ψ (u, v.val.down))).2 < a_small ^ 2
      rw [ψ.symm_apply_apply]
      refine ⟨hu, ?_⟩
      have hv_lt : ‖v.val.down‖ < r_slice := by
        have hb : v.val.down ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) r_slice := v.prop
        simpa only [Metric.mem_ball, dist_zero_right] using hb
      have hsq_le := complexSqNorm_le_mul_norm_sq v.val.down
      have hsq_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1 := by positivity
      have hprod : ((p' + 1 : ℕ) : ℝ) * r_slice ^ 2 < a_small ^ 2 := by
        dsimp only [r_slice]
        rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hsq_pos)]
        have hlt1 : ((p' + 1 : ℕ) : ℝ) < (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have hs := Real.sq_sqrt (Nat.cast_nonneg (p' + 1))
          have hnn := Real.sqrt_nonneg ((p' + 1 : ℕ) : ℝ)
          nlinarith
        nlinarith [sq_pos_of_pos ha_pos]
      have hlt2 : ((p' + 1 : ℕ) : ℝ) * ‖v.val.down‖ ^ 2 < ((p' + 1 : ℕ) : ℝ) * r_slice ^ 2 :=
        mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [norm_nonneg v.val.down]) hv_lt)
          (by positivity)
      linarith
    let sΩ : RealSmoothMap (Fin (p' + 1) → ℂ) (Fin d → ℂ) B Ω_O :=
      RealSmoothMap.ofULiftOpen (fun v ↦ ψ (u, v)) hv_in
        ((ψ.contDiff.restrict_scalars ℝ).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    let sO : RealSmoothMap (Fin (p' + 1) → ℂ) (Fin d → ℂ) B O := h_O.comp sΩ
    let f_u : (Fin (p' + 1) → ℂ) → ((Fin (p' + 1) → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) :=
      fun v ↦ (Δ_Ω (ψ (u, v))).compContinuousLinearMap ι₂
    have hfu_van : ∀ v, v ∉ Metric.closedBall (0 : Fin (p' + 1) → ℂ) ρ_van → f_u v = 0 := by
      intro v hv
      have hgt : ρ_van < ‖v‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hv
      have hgt' : ρ_van < ‖realCoordEquiv (p' + 1) ((realCoordEquiv (p' + 1)).symm v)‖ := by
        simpa using hgt
      have h0 : Δ_Ω (ψ (u, v)) = 0 := by
        by_cases hmem : ULift.up (ψ (u, v)) ∈ Ω_O
        · exact hΔΩ_van (ψ (u, v)) hmem (by rw [ψ.symm_apply_apply]; exact hgt)
        · dsimp only [Δ_Ω]; simp only [hmem, ↓reduceDIte]
      dsimp only [f_u]; rw [h0]; ext _; rfl
    have hfu_cd : ContDiff ℝ ∞ f_u := by
      rw [contDiff_iff_contDiffAt]; intro v
      by_cases hv : v ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) r_slice
      · have hΩ_open : IsOpen (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) :=
          Ω_O.isOpen.preimage continuous_uliftUp
        let pullCLM : ((Fin d → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) →L[ℝ]
            ((Fin (p' + 1) → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ) :=
          ContinuousAlternatingMap.compContinuousLinearMapCLM ι₂
        exact pullCLM.contDiff.contDiffAt.comp v
          ((hΔΩ_cdOn.contDiffAt (hΩ_open.mem_nhds (hv_in ⟨ULift.up v, hv⟩))).comp v
            ((ψ.contDiff.restrict_scalars ℝ).comp
              (contDiff_const.prodMk contDiff_id)).contDiffAt)
      · have hnot : v ∉ Metric.closedBall (0 : Fin (p' + 1) → ℂ) ρ_van := fun h ↦
          hv (Metric.closedBall_subset_ball hρ_lt_rslice h)
        have hev : f_u =ᶠ[𝓝 v] fun _ ↦ 0 := by
          filter_upwards [(isCompact_closedBall 0 ρ_van).isClosed.isOpen_compl.mem_nhds hnot]
            with w hw
          exact hfu_van w hw
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let η_B : CompactCInfForm (Fin (p' + 1) → ℂ) B (2 * (p' + 1)) :=
      compactCInfFormOfULiftOpen.{u} B f_u hfu_cd (isCompact_closedBall 0 ρ_van)
        (show Metric.closedBall (0 : Fin (p' + 1) → ℂ) ρ_van ⊆
            ULift.up ⁻¹' (B : Set (ULift.{u} (Fin (p' + 1) → ℂ))) from
          fun _ hv ↦ Metric.closedBall_subset_ball hρ_lt_rslice hv) hfu_van
    have hηB_eq : η_B.val = realCInfPullbackForm sO (2 * (p' + 1)) Δ := by
      apply RealCInfForm.ext; intro e he v
      by_cases hv : v ∈ e.target
      · let xB : B := e.symm v
        let eB0 := chartAt (Fin (p' + 1) → ℂ) xB
        obtain ⟨x₁, hx₁⟩ := Opens.chart_eq ⟨xB⟩ he
        have heEq : e = eB0 := hx₁
        have htr : v ∈ (e.symm.trans eB0).source :=
          ⟨hv, by change e.symm v ∈ eB0.source; exact mem_chart_source _ xB⟩
        have hev_id : (e.symm.trans eB0) =ᶠ[𝓝 v] _root_.id := by
          filter_upwards [(e.symm.trans eB0).open_source.mem_nhds htr] with w hw
          change eB0 (e.symm w) = w
          rw [← heEq]; exact e.right_inv hw.1
        rw [← η_B.val.pullback_compat e he eB0 (chart_mem_atlas _ xB) v htr,
          ← (realCInfPullbackForm sO _ Δ).pullback_compat e he eB0 (chart_mem_atlas _ xB) v htr,
          hev_id.eq_of_nhds, id_eq]
        congr 1
        have hvtgt : v ∈ eB0.target := heEq ▸ hv
        have hη_pt : η_B.val.inChart eB0 (chart_mem_atlas _ xB) v = f_u v :=
          compactCInfFormOfULiftOpen_inChart B f_u hfu_cd _ _ hfu_van xB hvtgt
        rw [hη_pt]
        have hsO_pb : realCInfPullbackForm sO (2 * (p' + 1)) Δ =
            realCInfPullbackForm sΩ (2 * (p' + 1)) Δ_Ω_form :=
          realCInfPullbackForm_comp h_O sΩ (2 * (p' + 1)) Δ
        rw [hsO_pb]
        let q : Ω_O := sΩ.toFun xB
        let eΩ := chartAt (Fin d → ℂ) q
        have hsym_v : eB0.symm v = xB := by
          have hv_eq : eB0 xB = v := hev_id.eq_of_nhds
          rw [← hv_eq, eB0.left_inv (mem_chart_source _ xB)]
        rw [realCInfPullbackForm_inChart_of_mem sΩ Δ_Ω_form (chart_mem_atlas _ xB)
          (chart_mem_atlas _ q) hvtgt (by rw [hsym_v]; exact mem_chart_source _ q), hsym_v]
        have hq_tgt : eΩ q ∈ eΩ.target := eΩ.map_source (mem_chart_source _ q)
        rw [hΔΩ_inChart q eΩ (chart_mem_atlas _ q) (eΩ q) hq_tgt]
        have hfd : fderiv ℝ (eΩ ∘ sΩ.toFun ∘ eB0.symm) v = ι₂ := by
          have hev_s : (eΩ ∘ sΩ.toFun ∘ eB0.symm) =ᶠ[𝓝 v] fun w ↦ ψ (u, w) := by
            filter_upwards [eB0.open_target.mem_nhds hvtgt] with w hw
            have h1 : (eB0.symm w).val.down = w := eB0.right_inv hw
            change ψ (u, (eB0.symm w).val.down) = ψ (u, w); rw [h1]
          have hfd_aff : HasFDerivAt (fun w : Fin (p' + 1) → ℂ ↦ ψ (u, w)) ι₂ v := by
            have hEq : (fun w : Fin (p' + 1) → ℂ ↦ ψ (u, w)) =
                fun w ↦ ψ (u, 0) + ι₂ w := funext fun w ↦ by
              change ψ (u, w) = ψ (u, 0) + ψ (0, w)
              rw [← map_add]; simp
            rw [hEq]
            simpa using (hasFDerivAt_const (ψ (u, 0)) v).add ι₂.hasFDerivAt
          rw [hev_s.fderiv_eq, hfd_aff.fderiv]
        have hpt_q : eΩ q = ψ (u, v) := by
          have hv_eq : xB.val.down = v := hev_id.eq_of_nhds
          change ψ (u, xB.val.down) = ψ (u, v); rw [hv_eq]
        rw [hfd, hpt_q]
      · rw [η_B.val.zero_outside e he v hv, (realCInfPullbackForm sO _ Δ).zero_outside e he v hv]
    have hηB_supp : ∀ x : B, ρ_van < ‖x.val.down‖ →
        ∀ (e : OpenPartialHomeomorph B (Fin (p' + 1) → ℂ)) (he : e ∈ atlas (Fin (p' + 1) → ℂ) B),
          x ∈ e.source → η_B.val.inChart e he (e x) = 0 := fun x hx e he hxe ↦
      compactCInfFormOfULiftOpen_eq_zero_of_notMem B f_u hfu_cd _ _ hfu_van
        (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx) e he hxe
    have hIntB_zero : compactManifoldIntegral (p' + 1) B η_B = 0 := by
      let A_B : Set B := Set.ofPred fun x : B ↦ ρ_van < ‖x.val.down‖
      let A_ρ : Set O := Set.ofPred fun y : O ↦ ρ_van < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖
      have hsO_maps : Set.MapsTo (SimplexFamilyMap.ofRealSmooth sO).toFun A_B A_ρ := by
        intro x hx
        have htgt : (u, x.val.down) ∈ Φ.toOpenPartialHomeomorph.target := by
          rw [Φ.target_eq]
          have hv_lt : ‖x.val.down‖ < r_slice := by
            have hb : x.val.down ∈ Metric.ball (0 : Fin (p' + 1) → ℂ) r_slice := x.prop
            simpa only [Metric.mem_ball, dist_zero_right] using hb
          refine ⟨hD_sub hu, ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : r_slice ≤ a_small :=
            div_le_self ha_pos.le (by linarith [Real.sqrt_nonneg ((p' + 1 : ℕ) : ℝ)])
          linarith
        change ρ_van < ‖(Φ.toOpenPartialHomeomorph
          (Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (u, x.val.down))))).2‖
        rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.right_inv htgt]
        exact hx
      let φ_B : ((smoothSimplexFamily (Fin (p' + 1) → ℂ) B).relativeCochainComplex ℂ A_B).obj
          (2 * (p' + 1)) :=
        ⟨realCInfDeRhamCochainMap (Fin (p' + 1) → ℂ) B (2 * (p' + 1)) η_B.val, fun σ hσ ↦
          realCInfSimplexIntegral_eq_zero_of_disjoint (C := A_Bᶜ) η_B.val
            (fun x hx e he hxe ↦ hηB_supp x (not_not.mp hx) e he hxe) σ
            (by simpa only [compl_compl] using hσ)⟩
      have hφB_d : ((smoothSimplexFamily (Fin (p' + 1) → ℂ) B).relativeCochainComplex ℂ A_B).d
          (2 * (p' + 1)) φ_B = 0 := by
        apply Subtype.ext
        change realSmoothSingularCoboundary (Fin (p' + 1) → ℂ) B (2 * (p' + 1))
          (realCInfDeRhamCochainMap (Fin (p' + 1) → ℂ) B (2 * (p' + 1)) η_B.val) = 0
        have htop0 : realCInfExtDeriv (Fin (p' + 1) → ℂ) B (2 * (p' + 1)) η_B.val = 0 :=
          congrArg Subtype.val (compactCInfExtDeriv_top_eq_zero η_B)
        rw [realSmoothSingularCoboundary_deRhamCochainMap, htop0, map_zero]
      have hcls0 : ((smoothSimplexFamily (Fin (p' + 1) → ℂ) B).relativeCochainComplex ℂ A_B).mkClass
          φ_B hφB_d = 0 := by
        have hpb := (congrArg
          (((SimplexFamilyMap.ofRealSmooth sO).pullbackRelativeHom ℂ hsO_maps).cohom
            (2 * (p' + 1))) hΔ_rel0).trans (map_zero _)
        refine Eq.trans ?_ hpb
        symm
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
        dsimp only [φ_B]
        rw [hηB_eq]
        exact (realCInfSimplexIntegral_pullbackForm sO σ Δ).symm
      have hstd := stdBallThomClass_eq_deRham.{u} p' hρ_pos.le hρ_lt_rslice η_B hηB_supp
      dsimp only at hstd
      have hmul0 : compactManifoldIntegral (p' + 1) B η_B •
          relativeRatToSmoothSingular (Fin (p' + 1) → ℂ) B A_B (2 * (p' + 1))
            ((contSimplexFamily B).relativeMono ℚ
              (fun _ hx ↦ norm_pos_iff.mp (lt_of_le_of_lt hρ_pos.le hx)) (2 * (p' + 1))
              (stdBallThomClass.{u} p' hr_slice_pos)) = 0 := hstd.symm.trans hcls0
      exact (smul_eq_zero.mp hmul0).resolve_right
        (stdBallThomClass_relativeRatToSmoothSingular_ne_zero.{u} p' hρ_pos.le hρ_lt_rslice)
    -- Convert `compactManifoldIntegral (p' + 1) B η_B = 0` to the fiber box integral:
    dsimp only [η_B] at hIntB_zero
    rw [compactManifoldIntegral_ofULiftOpen,
      ← (measurePreserving_realCoordEquiv (p' + 1)).integral_comp
        (realCoordEquiv (p' + 1)).toHomeomorph.measurableEmbedding] at hIntB_zero
    have hpt_eq : (fun y : Fin (2 * (p' + 1)) → ℝ ↦
        f_u (realCoordEquiv (p' + 1) y) (stdRealBasis (p' + 1))) =
        fun y ↦ α_Δ (y, u) (fun i ↦ (Pi.single i (1 : ℝ), (0 : Fin (d - (p' + 1)) → ℂ))) := by
      funext y
      dsimp only [f_u, α_Δ]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext i
      change ι₂ (stdRealBasis (p' + 1) i) = L_box (Pi.single i (1 : ℝ), 0)
      rw [stdRealBasis_eq_realCoordEquiv_single]
      rfl
    rw [hpt_eq] at hIntB_zero
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hIntB_zero
    · intro y hy
      simp only [Set.mem_univ_pi, Set.mem_Icc, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      have hge : a_fib ≤ abs (y i) := by
        rcases not_and_or.mp hi with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hα_supp y u hu ⟨i, hge⟩]; rfl
  -- Apply `fiberBox_exact_of_integral_zero (2 * p' + 1)` and push back to `O`!
  obtain ⟨β_box, hβ_cd, hβ_supp, hβ_d, hβ_bd⟩ :=
    hfiberBox hD_open ha_fib_pos hα_cd hα_supp hα_cl hα_int0
  let β_Ω : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin (2 * p' + 1)]→L[ℝ] ℂ) :=
    fun w ↦ (β_box (L_box.symm w)).compContinuousLinearMap L_box.symm.toContinuousLinearMap
  have hβΩ_cdOn : ContDiffOn ℝ ∞ β_Ω (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) := by
    let pullCLM : (((Fin (2 * (p' + 1)) → ℝ) × (Fin (d - (p' + 1)) → ℂ))
        [⋀^Fin (2 * p' + 1)]→L[ℝ] ℂ) →L[ℝ] ((Fin d → ℂ) [⋀^Fin (2 * p' + 1)]→L[ℝ] ℂ) :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM L_box.symm.toContinuousLinearMap
    exact pullCLM.contDiff.comp_contDiffOn
      (hβ_cd.comp L_box.symm.contDiff.contDiffOn fun w hw ↦ ⟨Set.mem_univ _, hw.1⟩)
  let η_Ω : RealCInfForm (Fin d → ℂ) Ω_O (2 * p' + 1) :=
    realCInfFormOfULiftOpenOn.{u} Ω_O β_Ω hβΩ_cdOn
  let η_O : RealCInfForm (Fin d → ℂ) O (2 * p' + 1) :=
    realCInfPullbackForm h_O_inv (2 * p' + 1) η_Ω
  have hηΩ_d : realCInfExtDeriv (Fin d → ℂ) Ω_O (2 * p' + 1) η_Ω = Δ_Ω_form := by
    have hdβΩ_cdOn : ContDiffOn ℝ ∞ (extDeriv β_Ω)
        (ULift.up ⁻¹' (Ω_O : Set (ULift.{u} (Fin d → ℂ)))) :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin d → ℂ) ℂ).contDiff.comp_contDiffOn
        (hβΩ_cdOn.fderiv_of_isOpen (Ω_O.isOpen.preimage continuous_uliftUp) (by simp))
    rw [realCInfExtDeriv_realCInfFormOfULiftOpenOn Ω_O β_Ω hβΩ_cdOn hdβΩ_cdOn]
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · rw [realCInfFormOfULiftOpenOn_inChart Ω_O (extDeriv β_Ω) hdβΩ_cdOn e he hw]
      obtain ⟨x, hx⟩ := Opens.chart_eq ⟨e.symm w⟩ he
      have hsym_w : (e.symm w).val.down = w :=
        (congrArg (fun f : OpenPartialHomeomorph Ω_O (Fin d → ℂ) ↦ f (e.symm w)) hx).symm.trans
          (e.right_inv hw)
      have hwΩ : ULift.up w ∈ Ω_O := by rw [← hsym_w]; exact (e.symm w).prop
      rw [hΔΩ_inChart ⟨ULift.up w, hwΩ⟩ e he w hw]
      have hd : DifferentiableAt ℝ β_box (L_box.symm w) :=
        (hβ_cd.contDiffAt ((isOpen_univ.prod hD_open).mem_nhds
          ⟨Set.mem_univ _, hwΩ.1⟩)).differentiableAt (by simp)
      change extDeriv (fun y ↦ (β_box (L_box.symm.toContinuousLinearMap y)
        ).compContinuousLinearMap L_box.symm.toContinuousLinearMap) w = Δ_Ω w
      rw [extDeriv_pullback_clm L_box.symm.toContinuousLinearMap hd]
      change (extDeriv β_box (L_box.symm w)).compContinuousLinearMap
        L_box.symm.toContinuousLinearMap = Δ_Ω w
      rw [hβ_d (L_box.symm w) ⟨Set.mem_univ _, hwΩ.1⟩]
      dsimp only [α_Δ]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, L_box.apply_symm_apply]
      congr 1; funext i; exact L_box.apply_symm_apply (v i)
    · rw [(realCInfFormOfULiftOpenOn.{u} Ω_O (extDeriv β_Ω) hdβΩ_cdOn).zero_outside e he w hw,
        Δ_Ω_form.zero_outside e he w hw]
  have hpb_ηO : realCInfPullbackForm h_O (2 * p' + 1) η_O = η_Ω := by
    dsimp only [η_O]
    rw [← realCInfPullbackForm_comp]
    have hid : h_O_inv.comp h_O = RealSmoothMap.id (Fin d → ℂ) Ω_O := RealSmoothMap.ext hO_left
    rw [hid, realCInfPullbackForm_id]
  refine ⟨η_O, ?_, ?_, ?_⟩
  · dsimp only [η_O]
    rw [realCInfExtDeriv_pullbackForm, hηΩ_d]
    change realCInfPullbackForm h_O_inv (2 * (p' + 1))
      (realCInfPullbackForm h_O (2 * (p' + 1)) Δ) = Δ
    rw [← realCInfPullbackForm_comp]
    have hid : h_O.comp h_O_inv = RealSmoothMap.id (Fin d → ℂ) O := RealSmoothMap.ext hO_right
    rw [hid, realCInfPullbackForm_id]
  · intro y hy e he hye
    have hyO : y.val ∈ (O : Set _) := y.prop
    rw [hO_eq] at hyO
    let q : Ω_O := h_O_inv.toFun y
    let eΩ := chartAt (Fin d → ℂ) q
    dsimp only [η_O]
    rw [realCInfPullbackForm_inChart_of_mem h_O_inv η_Ω he (chart_mem_atlas _ q)
      (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ q), e.left_inv hye,
      realCInfFormOfULiftOpenOn_inChart Ω_O β_Ω hβΩ_cdOn eΩ (chart_mem_atlas _ q)
        (eΩ.map_source (mem_chart_source _ q))]
    have hpt : eΩ q = ψ (Φ.toOpenPartialHomeomorph y.val.val) := rfl
    rw [hpt]
    have hcoord_ex : ∃ i : Fin (2 * (p' + 1)),
        a_fib ≤ abs ((realCoordEquiv (p' + 1)).symm (Φ.toOpenPartialHomeomorph y.val.val).2 i) := by
      by_contra hnot; push Not at hnot
      have hsq_lt : complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2 <
          ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2 := by
        have h1 := complexSqNorm_realCoordEquiv
          ((realCoordEquiv (p' + 1)).symm (Φ.toOpenPartialHomeomorph y.val.val).2)
        rw [ContinuousLinearEquiv.apply_symm_apply] at h1
        rw [h1]
        have hne : (Finset.univ : Finset (Fin (2 * (p' + 1)))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        calc ∑ i : Fin (2 * (p' + 1)),
              ((realCoordEquiv (p' + 1)).symm (Φ.toOpenPartialHomeomorph y.val.val).2 i) ^ 2
            < ∑ _i : Fin (2 * (p' + 1)), a_fib ^ 2 :=
              Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
                rw [← sq_abs]
                have hnn := abs_nonneg
                  ((realCoordEquiv (p' + 1)).symm (Φ.toOpenPartialHomeomorph y.val.val).2 i)
                exact sq_lt_sq' (by linarith) (hnot i)
          _ = ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2 := by simp [nsmul_eq_mul]
      have hsqrt_lt : Real.sqrt (complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2) <
          Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib := by
        calc Real.sqrt (complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2)
            < Real.sqrt (((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2) :=
              Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) hsq_lt
          _ = Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha_fib_pos.le]
      linarith
    have hβ0 : β_box (L_box.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))) = 0 := by
      rw [hL_symm, ψ.symm_apply_apply]
      exact hβ_supp _ _ hyO.2.1 hcoord_ex
    dsimp only [β_Ω]; rw [hβ0]; ext _; rfl
  · intro u hu M_u hMu hΔ_le v hv q
    rw [hpb_ηO, realCInfFormOfULiftOpenOn_inChart Ω_O β_Ω hβΩ_cdOn (chartAt (Fin d → ℂ) q)
      (chart_mem_atlas _ q) (by
        have h := (chartAt (Fin d → ℂ) q).map_source (mem_chart_source _ q); exact h)]
    have hα_box_le : ∀ y ∈ Set.univ.pi (fun _ : Fin (2 * (p' + 1)) ↦ Set.Icc (-a_fib) a_fib),
        ‖α_Δ (y, u)‖ ≤ ‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) * M_u := by
      intro y hy
      have hv'_lt : complexSqNorm (realCoordEquiv (p' + 1) y) < a_small ^ 2 := by
        rw [complexSqNorm_realCoordEquiv]
        have hle1 : ∑ i : Fin (2 * (p' + 1)), (y i) ^ 2 ≤
            ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2 := by
          calc ∑ i : Fin (2 * (p' + 1)), (y i) ^ 2
              ≤ ∑ _i : Fin (2 * (p' + 1)), a_fib ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hi := hy i (Set.mem_univ i)
                have habs : abs (y i) ≤ a_fib := abs_le.mpr hi
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y i)]) habs
            _ = ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2 := by simp [nsmul_eq_mul]
        have h1 : Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * a_fib < a_small :=
          ha_fib.trans_le (div_le_self ha_pos.le
            (by linarith [Real.sqrt_nonneg ((p' + 1 : ℕ) : ℝ)]))
        have h2 : ((2 * (p' + 1) : ℕ) : ℝ) * a_fib ^ 2 < a_small ^ 2 := by
          have hnn := mul_nonneg (Real.sqrt_nonneg ((2 * (p' + 1) : ℕ) : ℝ)) ha_fib_pos.le
          have hs := sq_lt_sq' (by linarith) h1
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
        linarith
      have hΔ_pt : ‖Δ_Ω (L_box (y, u))‖ ≤ M_u := by
        have hwΩ := hL_in_Ω y u hu hv'_lt
        dsimp only [Δ_Ω]; simp only [hwΩ, ↓reduceDIte]
        exact hΔ_le (realCoordEquiv (p' + 1) y) hv'_lt
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro w
      dsimp only [α_Δ]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖Δ_Ω (L_box (y, u)) (L_box.toContinuousLinearMap ∘ w)‖
          ≤ ‖Δ_Ω (L_box (y, u))‖ * ∏ i : Fin (2 * (p' + 1)), ‖L_box.toContinuousLinearMap (w i)‖ :=
            (Δ_Ω (L_box (y, u))).le_opNorm _
        _ ≤ M_u * ∏ i : Fin (2 * (p' + 1)), (‖L_box.toContinuousLinearMap‖ * ‖w i‖) :=
            mul_le_mul hΔ_pt (by
              gcongr with i _; exact L_box.toContinuousLinearMap.le_opNorm (w i))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hMu
        _ = ‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) * M_u *
            ∏ i : Fin (2 * (p' + 1)), ‖w i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
    have hβ_pt := hβ_bd u hu (‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) * M_u)
      (by positivity) hα_box_le ((realCoordEquiv (p' + 1)).symm v)
    have hL_pt : L_box.symm q.val.down = ((realCoordEquiv (p' + 1)).symm v, u) := by
      rw [hL_symm]; change ((realCoordEquiv (p' + 1)).symm (ψ.symm (ψ (u, v))).2,
        (ψ.symm (ψ (u, v))).1) = _; rw [ψ.symm_apply_apply]
    rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
    intro w
    dsimp only [β_Ω]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hL_pt]
    calc ‖β_box ((realCoordEquiv (p' + 1)).symm v, u) (L_box.symm.toContinuousLinearMap ∘ w)‖
        ≤ ‖β_box ((realCoordEquiv (p' + 1)).symm v, u)‖ *
            ∏ i : Fin (2 * p' + 1), ‖L_box.symm.toContinuousLinearMap (w i)‖ :=
          (β_box _).le_opNorm _
      _ ≤ (C_box * a_fib * (‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) * M_u)) *
            ∏ i : Fin (2 * p' + 1), (‖L_box.symm.toContinuousLinearMap‖ * ‖w i‖) :=
          mul_le_mul hβ_pt (by
            gcongr with i _; exact L_box.symm.toContinuousLinearMap.le_opNorm (w i))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (C_box * (‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) *
            ‖L_box.symm.toContinuousLinearMap‖ ^ (2 * p' + 1))) * a_fib * M_u *
            ∏ i : Fin (2 * p' + 1), ‖w i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ C_box * N_L * a_fib * M_u * ∏ i : Fin (2 * p' + 1), ‖w i‖ := by
          have h1 : ‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) *
              ‖L_box.symm.toContinuousLinearMap‖ ^ (2 * p' + 1) ≤ N_L := by
            dsimp only [N_L]; linarith
          have h2 : C_box * (‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) *
              ‖L_box.symm.toContinuousLinearMap‖ ^ (2 * p' + 1)) ≤ C_box * N_L :=
            mul_le_mul_of_nonneg_left h1 hCbox_pos.le
          have h3 : C_box * (‖L_box.toContinuousLinearMap‖ ^ (2 * (p' + 1)) *
              ‖L_box.symm.toContinuousLinearMap‖ ^ (2 * p' + 1)) * a_fib * M_u ≤
              C_box * N_L * a_fib * M_u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha_fib_pos.le) hMu
          exact mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Global Euclidean distance gauge from `y ∈ U₀` to `Z_pts` under a projective embedding `e`. -/
private noncomputable def subvarietyGauge {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (η : X)
    (y : subvarietySmoothAmbientOpen (d := d) toSpecC η) : ℝ :=
  Metric.infDist (smoothProjectiveEuclideanEmbed e y.val)
    (smoothProjectiveEuclideanEmbed e '' subvarietyComplexPoints toSpecC η)

private lemma subvarietyGauge_continuous {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (η : X) :
    Continuous (subvarietyGauge (d := d) e η) :=
  (Metric.continuous_infDist_pt _).comp
    ((isClosedEmbedding_smoothProjectiveEuclideanEmbed e).continuous.comp continuous_subtypeVal)

private lemma subvarietyGauge_pos_of_notMem {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e : ProjectiveEmbedding toSpecC) (η : X)
    (hZne : (subvarietyComplexPoints toSpecC η).Nonempty)
    {y : subvarietySmoothAmbientOpen (d := d) toSpecC η}
    (hy : y.val ∉ subvarietyComplexPoints toSpecC η) :
    0 < subvarietyGauge (d := d) e η y := by
  let Φe := smoothProjectiveEuclideanEmbed e
  have hcl : IsClosed (Φe '' subvarietyComplexPoints toSpecC η) :=
    ((isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).isCompact.image
      (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).continuous).isClosed
  have hnot : Φe y.val ∉ Φe '' subvarietyComplexPoints toSpecC η := by
    rintro ⟨x, hx, hEq⟩
    exact hy ((isClosedEmbedding_smoothProjectiveEuclideanEmbed e).injective hEq ▸ hx)
  exact (hcl.notMem_iff_infDist_pos (hZne.image Φe)).mp hnot

private lemma sigmaCompactSpace_opens_ambient {X : Scheme.{u}} {d : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (η : X)
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
    SigmaCompactSpace W := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let e : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  have : SecondCountableTopology (ComplexPoints toSpecC) :=
    (isClosedEmbedding_smoothProjectiveEuclideanEmbed e).isInducing.secondCountableTopology
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (Fin d → ℂ) W
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- **Generic Pullback `O(ε ^ s)` Bound on Compacts**:
if a family of `k`-forms `α ε` on `M₂` has `‖(α ε).inChart e₂ he₂ y‖ ≤ M * ε ^ s` on every
compact subset of every chart target of `M₂`, then its pullback along any `RealSmoothMap`
`f : M₁ → M₂` satisfies the same compact-chart `O(ε ^ s)` bound on `M₁`! -/
private lemma exists_pullback_bound_on_compact {d k : ℕ}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (Fin d → ℂ) M₁]
    [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d → ℂ) M₂]
    [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M₂] [T2Space M₂]
    (f : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) M₁ M₂)
    {ε₀ : ℝ} {s : ℤ}
    (α : ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) M₂ k)
    (hα : ∀ (e₂ : OpenPartialHomeomorph M₂ (Fin d → ℂ)) (he₂ : e₂ ∈ atlas (Fin d → ℂ) M₂)
      (K₂ : Set (Fin d → ℂ)), IsCompact K₂ → K₂ ⊆ e₂.target →
        ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ y ∈ K₂,
          ‖(α ε hε0 hεlt).inChart e₂ he₂ y‖ ≤ M * ε ^ s)
    (e₁ : OpenPartialHomeomorph M₁ (Fin d → ℂ)) (he₁ : e₁ ∈ atlas (Fin d → ℂ) M₁)
    {K₁ : Set (Fin d → ℂ)} (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ e₁.target) :
    ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ x ∈ K₁,
      ‖(realCInfPullbackForm f k (α ε hε0 hεlt)).inChart e₁ he₁ x‖ ≤ M * ε ^ s := by
  classical
  have hloc : ∀ x ∈ K₁, ∃ r > 0, Metric.closedBall x r ⊆ e₁.target ∧
      ∃ M_x ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ w ∈ Metric.closedBall x r,
        ‖(realCInfPullbackForm f k (α ε hε0 hεlt)).inChart e₁ he₁ w‖ ≤ M_x * ε ^ s := by
    intro x hx
    let e₂ := chartAt (Fin d → ℂ) (f.toFun (e₁.symm x))
    have he₂ : e₂ ∈ atlas (Fin d → ℂ) M₂ := chart_mem_atlas _ _
    let U_loc : Set (Fin d → ℂ) := e₁.target ∩ e₁.symm ⁻¹' (f.toFun ⁻¹' e₂.source)
    have hU_open : IsOpen U_loc :=
      e₁.isOpen_inter_preimage_symm (e₂.open_source.preimage f.continuous)
    have hxU : x ∈ U_loc := ⟨hK₁_sub hx, mem_chart_source _ _⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hcb_U : Metric.closedBall x r ⊆ U_loc :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    let φ : (Fin d → ℂ) → (Fin d → ℂ) := e₂ ∘ f.toFun ∘ e₁.symm
    have hφ_cd : ContDiffOn ℝ ∞ φ U_loc := f.contDiffOn_inCharts he₁ he₂
    have hK₂_comp : IsCompact (φ '' Metric.closedBall x r) :=
      (isCompact_closedBall x r).image_of_continuousOn (hφ_cd.continuousOn.mono hcb_U)
    have hK₂_sub : φ '' Metric.closedBall x r ⊆ e₂.target := by
      rintro _ ⟨w, hw, rfl⟩; exact e₂.map_source (hcb_U hw).2
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hα e₂ he₂ _ hK₂_comp hK₂_sub
    have hDφ_cd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U_loc := hφ_cd.fderiv_of_isOpen hU_open (by simp)
    have hDφ_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ φ w‖) (Metric.closedBall x r) :=
      (hDφ_cd.continuousOn.mono hcb_U).norm
    obtain ⟨B_d, hBd⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hDφ_cont
    let L : ℝ := max B_d 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    refine ⟨r, hr_pos, hcb_U.trans Set.inter_subset_left, M₂ * L ^ k, by positivity,
      fun ε hε0 hεlt w hw ↦ ?_⟩
    rw [realCInfPullbackForm_inChart_of_mem f (α ε hε0 hεlt) he₁ he₂ (hcb_U hw).1 (hcb_U hw).2]
    have hα_w : ‖(α ε hε0 hεlt).inChart e₂ he₂ (φ w)‖ ≤ M₂ * ε ^ s :=
      hM₂ ε hε0 hεlt (φ w) ⟨w, hw, rfl⟩
    have hfd_w : ‖fderiv ℝ φ w‖ ≤ L := by
      calc ‖fderiv ℝ φ w‖ ≤ ‖‖fderiv ℝ φ w‖‖ := le_abs_self _
        _ ≤ B_d := hBd w hw
        _ ≤ L := le_max_left _ _
    rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
    intro v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    calc ‖((α ε hε0 hεlt).inChart e₂ he₂ (φ w)) (fderiv ℝ φ w ∘ v)‖
        ≤ ‖(α ε hε0 hεlt).inChart e₂ he₂ (φ w)‖ * ∏ i : Fin k, ‖fderiv ℝ φ w (v i)‖ :=
          ((α ε hε0 hεlt).inChart e₂ he₂ (φ w)).le_opNorm _
      _ ≤ (M₂ * ε ^ s) * ∏ i : Fin k, (L * ‖v i‖) :=
          mul_le_mul hα_w (by
            gcongr with i _
            exact (fderiv ℝ φ w).le_opNorm (v i) |>.trans
              (mul_le_mul_of_nonneg_right hfd_w (norm_nonneg _)))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = M₂ * L ^ k * ε ^ s * ∏ i : Fin k, ‖v i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  choose r hr_pos _hr_sub M_x hMx_nn hMx using hloc
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover
    (fun x : K₁ ↦ Metric.ball x.val (r x.val x.prop))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  refine ⟨∑ x ∈ t, M_x x.val x.prop, Finset.sum_nonneg fun x _ ↦ hMx_nn x.val x.prop,
    fun ε hε0 hεlt w hw ↦ ?_⟩
  have hmem := ht hw
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨x₀, hx₀t, hw_ball⟩ := hmem
  have hle_x := hMx x₀.val x₀.prop ε hε0 hεlt w (Metric.ball_subset_closedBall hw_ball)
  have hsum_ge : M_x x₀.val x₀.prop ≤ ∑ x ∈ t, M_x x.val x.prop :=
    Finset.single_le_sum (fun x _ ↦ hMx_nn x.val x.prop) hx₀t
  exact hle_x.trans (mul_le_mul_of_nonneg_right hsum_ge (zpow_nonneg hε0.le s))

/-- **Generic `extendByZeroToM` `O(ε ^ s)` Bound on Compacts**:
if a family of `k`-forms `α ε` on an open `U : Opens M` has `‖(α ε).inChart eU heU y‖ ≤ M * ε ^ s`
on every compact subset of every chart target of `U`, and `w : M → ℝ` is smooth with
`tsupport w ⊆ U`, then `extendByZeroToM w α` has the same `O(ε ^ s)` bound on every compact subset
of every chart target of `M`! -/
private lemma exists_extendByZeroToM_bound_on_compact {d k : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M] [T2Space M]
    {U : Opens M} (w : M → ℝ)
    (hw_cd : ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (w ∘ e.symm) e.target)
    (hw_supp : tsupport w ⊆ (U : Set M))
    {ε₀ : ℝ} {s : ℤ}
    (α : ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) U k)
    (hα : ∀ (eU : OpenPartialHomeomorph U (Fin d → ℂ)) (heU : eU ∈ atlas (Fin d → ℂ) U)
      (KU : Set (Fin d → ℂ)), IsCompact KU → KU ⊆ eU.target →
        ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ y ∈ KU,
          ‖(α ε hε0 hεlt).inChart eU heU y‖ ≤ M * ε ^ s)
    (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
    {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ e.target) :
    ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ x ∈ K,
      ‖(extendByZeroToM w hw_cd hw_supp (α ε hε0 hεlt)).inChart e he x‖ ≤ C * ε ^ s := by
  classical
  let K_supp : Set (Fin d → ℂ) := K ∩ e.symm ⁻¹' tsupport w
  have hKsupp_comp : IsCompact K_supp :=
    hK.of_isClosed_subset
      ((e.continuousOn_invFun.mono hK_sub).preimage_isClosed_of_isClosed hK.isClosed
        (isClosed_tsupport w))
      Set.inter_subset_left
  have hKsupp_U : ∀ x ∈ K_supp, e.symm x ∈ U := fun _ hx ↦ hw_supp hx.2
  have hloc : ∀ x ∈ K_supp, ∃ r > 0, Metric.closedBall x r ⊆ e.target ∧
      ∃ C_x ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ v ∈ Metric.closedBall x r,
        ‖(extendByZeroToM w hw_cd hw_supp (α ε hε0 hεlt)).inChart e he v‖ ≤ C_x * ε ^ s := by
    intro x hx
    let xU : U := ⟨e.symm x, hKsupp_U x hx⟩
    let eM := chartAt (Fin d → ℂ) xU.val
    let eU := chartAt (Fin d → ℂ) xU
    let U_loc : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((U : Set M) ∩ eM.source)
    have hU_open : IsOpen U_loc := e.isOpen_inter_preimage_symm (U.isOpen.inter eM.open_source)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x
      ⟨hK_sub hx.1, hKsupp_U x hx, mem_chart_source _ xU.val⟩
    let r : ℝ := r₀ / 2
    have hcb : Metric.closedBall x r ⊆ U_loc :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    let tr : (Fin d → ℂ) → (Fin d → ℂ) := eM ∘ e.symm
    have htr_cd : ContDiffOn ℝ ∞ tr U_loc :=
      (realChartTransition_contDiffOn he (chart_mem_atlas _ xU.val)).mono
        fun _ hv ↦ ⟨hv.1, hv.2.2⟩
    let K_tr : Set (Fin d → ℂ) := tr '' Metric.closedBall x r
    have hKtr_comp : IsCompact K_tr :=
      (isCompact_closedBall x r).image_of_continuousOn (htr_cd.continuousOn.mono hcb)
    have hKtr_sub : K_tr ⊆ eU.target := by
      rintro _ ⟨v, hv, rfl⟩
      have hv' := hcb hv
      have hvU : (⟨e.symm v, hv'.2.1⟩ : U) ∈ eU.source := by
        change (⟨e.symm v, hv'.2.1⟩ : U) ∈ (eM.subtypeRestr ⟨xU⟩).source
        rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hv'.2.2
      exact eU.map_source hvU
    obtain ⟨M_α, hMα_nn, hMα⟩ := hα eU (chart_mem_atlas _ xU) K_tr hKtr_comp hKtr_sub
    obtain ⟨B_w, hBw⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (((hw_cd e he).continuousOn.mono (hcb.trans Set.inter_subset_left)).norm)
    have hDtr_cd : ContDiffOn ℝ ∞ (fderiv ℝ tr) U_loc := htr_cd.fderiv_of_isOpen hU_open (by simp)
    obtain ⟨B_d, hBd⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      ((hDtr_cd.continuousOn.mono hcb).norm)
    let Cw : ℝ := max B_w 0
    let L : ℝ := max B_d 0
    have hCw_nn : 0 ≤ Cw := le_max_right _ _
    have hL_nn : 0 ≤ L := le_max_right _ _
    refine ⟨r, half_pos hr₀_pos, hcb.trans Set.inter_subset_left,
      Cw * M_α * L ^ k, by positivity, fun ε hε0 hεlt v hv ↦ ?_⟩
    have hv' := hcb hv
    let vU : U := ⟨e.symm v, hv'.2.1⟩
    let β := α ε hε0 hεlt
    have hpt_eq : (extendByZeroToM w hw_cd hw_supp β).inChart e he v =
        (w (e.symm v) : ℂ) • (β.inChart eU (chart_mem_atlas _ xU) (tr v)).compContinuousLinearMap
          (fderiv ℝ tr v) := by
      have hvU_mem : e.symm v ∈ U := hv'.2.1
      dsimp only [extendByZeroToM]
      simp only [hv'.1, hvU_mem, ↓reduceDIte]
      congr 1
      let eMv := chartAt (Fin d → ℂ) vU.val
      let eUv := chartAt (Fin d → ℂ) vU
      have hsym : eU.symm (tr v) = vU := by
        apply Subtype.ext
        change (Subtype.val ∘ (eM.subtypeRestr ⟨xU⟩).symm) (tr v) = e.symm v
        rw [eM.subtypeRestr_symm_apply ⟨xU⟩ (hKtr_sub ⟨v, hv, rfl⟩)]
        exact eM.left_inv hv'.2.2
      have htr_mem : tr v ∈ (eU.symm.trans eUv).source := by
        refine ⟨hKtr_sub ⟨v, hv, rfl⟩, ?_⟩
        change eU.symm (tr v) ∈ eUv.source; rw [hsym]; exact mem_chart_source _ vU
      have hcompat := β.pullback_compat eU (chart_mem_atlas _ xU) eUv (chart_mem_atlas _ vU)
        (tr v) htr_mem
      have hfd_comp : fderiv ℝ (eMv ∘ e.symm) v =
          (fderiv ℝ (eU.symm.trans eUv) (tr v)).comp (fderiv ℝ tr v) := by
        have hd1 : DifferentiableAt ℝ (eU.symm.trans eUv) (tr v) :=
          ((realChartTransition_contDiffOn (chart_mem_atlas _ xU) (chart_mem_atlas _ vU)
            ).contDiffAt ((eU.symm.trans eUv).open_source.mem_nhds htr_mem)).differentiableAt
            (by simp)
        have hd2 : DifferentiableAt ℝ tr v :=
          (htr_cd.contDiffAt (hU_open.mem_nhds hv')).differentiableAt (by simp)
        have hev : (eMv ∘ e.symm) =ᶠ[𝓝 v] ((eU.symm.trans eUv) ∘ tr) := by
          filter_upwards [hU_open.mem_nhds hv'] with q hq
          have hqU : (⟨e.symm q, hq.2.1⟩ : U) ∈ eU.source := by
            change (⟨e.symm q, hq.2.1⟩ : U) ∈ (eM.subtypeRestr ⟨xU⟩).source
            rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hq.2.2
          have hsymq : (eU.symm (tr q)).val = e.symm q := by
            have hq_tgt : tr q ∈ (eM.subtypeRestr ⟨xU⟩).target := eU.map_source hqU
            change (Subtype.val ∘ (eM.subtypeRestr ⟨xU⟩).symm) (tr q) = e.symm q
            rw [eM.subtypeRestr_symm_apply ⟨xU⟩ hq_tgt]
            exact eM.left_inv hq.2.2
          change eMv (e.symm q) = eMv (eU.symm (tr q)).val; rw [hsymq]
        rw [hev.fderiv_eq, fderiv_comp v hd1 hd2]
      have hpt2 : (eU.symm.trans eUv) (tr v) = eUv vU := by
        change eUv (eU.symm (tr v)) = eUv vU; rw [hsym]
      rw [hfd_comp, ← hcompat, hpt2]; ext _; rfl
    rw [hpt_eq, norm_smul]
    have hw_le : ‖(w (e.symm v) : ℂ)‖ ≤ Cw := by
      rw [Complex.norm_real]
      exact (le_abs_self _).trans ((hBw v hv).trans (le_max_left _ _))
    have hα_le : ‖β.inChart eU (chart_mem_atlas _ xU) (tr v)‖ ≤ M_α * ε ^ s :=
      hMα ε hε0 hεlt (tr v) ⟨v, hv, rfl⟩
    have hfd_le : ‖fderiv ℝ tr v‖ ≤ L := (le_abs_self _).trans ((hBd v hv).trans (le_max_left _ _))
    have hcomp_le : ‖(β.inChart eU (chart_mem_atlas _ xU) (tr v)).compContinuousLinearMap
        (fderiv ℝ tr v)‖ ≤ M_α * L ^ k * ε ^ s := by
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro u
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖(β.inChart eU (chart_mem_atlas _ xU) (tr v)) (fderiv ℝ tr v ∘ u)‖
          ≤ ‖β.inChart eU (chart_mem_atlas _ xU) (tr v)‖ * ∏ i : Fin k, ‖fderiv ℝ tr v (u i)‖ :=
            (β.inChart eU (chart_mem_atlas _ xU) (tr v)).le_opNorm _
        _ ≤ (M_α * ε ^ s) * ∏ i : Fin k, (L * ‖u i‖) :=
            mul_le_mul hα_le (by
              gcongr with i _
              exact (fderiv ℝ tr v).le_opNorm (u i) |>.trans
                (mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _)))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = M_α * L ^ k * ε ^ s * ∏ i : Fin k, ‖u i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
    calc ‖(w (e.symm v) : ℂ)‖ *
          ‖(β.inChart eU (chart_mem_atlas _ xU) (tr v)).compContinuousLinearMap (fderiv ℝ tr v)‖
        ≤ Cw * (M_α * L ^ k * ε ^ s) := mul_le_mul hw_le hcomp_le (norm_nonneg _) hCw_nn
      _ = Cw * M_α * L ^ k * ε ^ s := by ring
  choose r hr_pos _ C_x hCx_nn hCx using hloc
  obtain ⟨t, ht⟩ := hKsupp_comp.elim_finite_subcover
    (fun x : K_supp ↦ Metric.ball x.val (r x.val x.prop))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  refine ⟨∑ x ∈ t, C_x x.val x.prop, Finset.sum_nonneg fun x _ ↦ hCx_nn x.val x.prop,
    fun ε hε0 hεlt v hv ↦ ?_⟩
  by_cases hvs : e.symm v ∈ tsupport w
  · have hmem := ht ⟨hv, hvs⟩; simp only [Set.mem_iUnion] at hmem
    obtain ⟨x₀, hx₀t, hv_ball⟩ := hmem
    exact (hCx x₀.val x₀.prop ε hε0 hεlt v (Metric.ball_subset_closedBall hv_ball)).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun x _ ↦ hCx_nn x.val x.prop) hx₀t) (zpow_nonneg hε0.le s))
  · have hw0 : w (e.symm v) = 0 := image_eq_zero_of_notMem_tsupport hvs
    have h0 : (extendByZeroToM w hw_cd hw_supp (α ε hε0 hεlt)).inChart e he v = 0 := by
      dsimp only [extendByZeroToM]
      simp only [hK_sub hv, ↓reduceDIte]
      split_ifs
      · simp [hw0]
      · rfl
    rw [h0, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun x _ ↦ hCx_nn x.val x.prop) (zpow_nonneg hε0.le s)

/-- On `chartOpenInSmoothLocus Φ`, `localChartThomForm Φ` is `O(ε^{-2(p'+1)})` on compacts. -/
private lemma exists_localChartThomForm_bound_on_chartOpen {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∀ (eΦ : OpenPartialHomeomorph (chartOpenInSmoothLocus Φ) (Fin d → ℂ))
      (heΦ : eΦ ∈ atlas (Fin d → ℂ) (chartOpenInSmoothLocus Φ))
      (KΦ : Set (Fin d → ℂ)), IsCompact KΦ → KΦ ⊆ eΦ.target →
        ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < Φ.r₂), ∀ y ∈ KΦ,
          ‖(localChartThomForm Φ hε0 hεr).inChart eΦ heΦ y‖ ≤ M * ε ^ (-(2 * (p' + 1) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty (p' + 1) (ULift.{u} (Fin (p' + 1) → ℂ))
  intro eΦ heΦ KΦ hKΦ hKΦ_sub
  obtain ⟨M_b, hMb_nn, hMb⟩ := exists_stdNormalBump_bound (p' + 1)
  let π := localChartNormalProj Φ
  let B := uliftBall.{u} (p' + 1) Φ.r₂
  have hloc : ∀ y ∈ KΦ, ∃ r > 0, Metric.closedBall y r ⊆ eΦ.target ∧
      ∃ M_y ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < Φ.r₂), ∀ v ∈ Metric.closedBall y r,
        ‖(localChartThomForm Φ hε0 hεr).inChart eΦ heΦ v‖ ≤ M_y * ε ^ (-(2 * (p' + 1) : ℤ)) := by
    intro y hy
    let eB := chartAt (Fin (p' + 1) → ℂ) (π.toFun (eΦ.symm y))
    have heB : eB ∈ atlas (Fin (p' + 1) → ℂ) B := chart_mem_atlas _ _
    let U_loc : Set (Fin d → ℂ) := eΦ.target ∩ eΦ.symm ⁻¹' (π.toFun ⁻¹' eB.source)
    have hU_open : IsOpen U_loc :=
      eΦ.isOpen_inter_preimage_symm (eB.open_source.preimage π.continuous)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open y
      ⟨hKΦ_sub hy, mem_chart_source (Fin (p' + 1) → ℂ) (π.toFun (eΦ.symm y))⟩
    let r : ℝ := r₀ / 2
    have hcb : Metric.closedBall y r ⊆ U_loc :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    let φ := eB ∘ π.toFun ∘ eΦ.symm
    have hφ_cd : ContDiffOn ℝ ∞ φ U_loc := π.contDiffOn_inCharts heΦ heB
    have hDφ_cd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U_loc := hφ_cd.fderiv_of_isOpen hU_open (by simp)
    obtain ⟨B_d, hBd⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn
      ((hDφ_cd.continuousOn.mono hcb).norm)
    let L : ℝ := max B_d 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    refine ⟨r, half_pos hr₀_pos, hcb.trans Set.inter_subset_left,
      M_b * ‖topAltFormC (p' + 1)‖ * L ^ (2 * (p' + 1)), by positivity,
      fun ε hε0 hεr v hv ↦ ?_⟩
    dsimp only [localChartThomForm]
    rw [realCInfPullbackForm_inChart_of_mem π _ heΦ heB (hcb hv).1 (hcb hv).2]
    have hBtgt : φ v ∈ eB.target := eB.map_source (hcb hv).2
    have hB_in : (stdNormalThomFormOnBall.{u} p' hε0 hεr).val.inChart eB heB (φ v) =
        Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v)) • topAltFormC (p' + 1) := by
      dsimp only [stdNormalThomFormOnBall]
      exact compactCInfFormOfULiftOpen_inChart B _ _ _ _ _ (π.toFun (eΦ.symm y)) hBtgt
    change ‖((stdNormalThomFormOnBall.{u} p' hε0 hεr).val.inChart eB heB (φ v)
      ).compContinuousLinearMap (fderiv ℝ φ v)‖ ≤ _
    rw [hB_in]
    have hbump_le : ‖Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v)) • topAltFormC (p' + 1)‖ ≤
        M_b * ‖topAltFormC (p' + 1)‖ * ε ^ (-(2 * (p' + 1) : ℤ)) := by
      rw [norm_smul]
      have hc : ‖Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v))‖ =
          stdNormalBump (p' + 1) ε (φ v) := by
        change ‖(stdNormalBump (p' + 1) ε (φ v) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (stdNormalBump_nonneg (p' + 1) hε0 _)]
      rw [hc]
      calc stdNormalBump (p' + 1) ε (φ v) * ‖topAltFormC (p' + 1)‖
          ≤ (M_b * ε ^ (-(2 * (p' + 1) : ℤ))) * ‖topAltFormC (p' + 1)‖ :=
            mul_le_mul_of_nonneg_right (hMb hε0 _) (norm_nonneg _)
        _ = M_b * ‖topAltFormC (p' + 1)‖ * ε ^ (-(2 * (p' + 1) : ℤ)) := by ring
    have hfd_v : ‖fderiv ℝ φ v‖ ≤ L := by
      calc ‖fderiv ℝ φ v‖ ≤ ‖‖fderiv ℝ φ v‖‖ := le_abs_self _
        _ ≤ B_d := hBd v hv
        _ ≤ L := le_max_left _ _
    rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
    intro u
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    calc ‖(Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v)) • topAltFormC (p' + 1))
          (fderiv ℝ φ v ∘ u)‖
        ≤ ‖Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v)) • topAltFormC (p' + 1)‖ *
            ∏ i : Fin (2 * (p' + 1)), ‖fderiv ℝ φ v (u i)‖ :=
          (Complex.ofRealCLM (stdNormalBump (p' + 1) ε (φ v)) • topAltFormC (p' + 1)).le_opNorm _
      _ ≤ (M_b * ‖topAltFormC (p' + 1)‖ * ε ^ (-(2 * (p' + 1) : ℤ))) *
            ∏ i : Fin (2 * (p' + 1)), (L * ‖u i‖) :=
          mul_le_mul hbump_le (by
            gcongr with i _
            exact (fderiv ℝ φ v).le_opNorm (u i) |>.trans
              (mul_le_mul_of_nonneg_right hfd_v (norm_nonneg _)))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = M_b * ‖topAltFormC (p' + 1)‖ * L ^ (2 * (p' + 1)) * ε ^ (-(2 * (p' + 1) : ℤ)) *
            ∏ i : Fin (2 * (p' + 1)), ‖u i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  classical
  choose r hr_pos _ M_y hMy_nn hMy using hloc
  obtain ⟨t, ht⟩ := hKΦ.elim_finite_subcover
    (fun y : KΦ ↦ Metric.ball y.val (r y.val y.prop))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩)
  refine ⟨∑ y ∈ t, M_y y.val y.prop, Finset.sum_nonneg fun y _ ↦ hMy_nn y.val y.prop,
    fun ε hε0 hεr v hv ↦ ?_⟩
  have hmem := ht hv; simp only [Set.mem_iUnion] at hmem
  obtain ⟨y₀, hy₀t, hv_ball⟩ := hmem
  exact (hMy y₀.val y₀.prop ε hε0 hεr v (Metric.ball_subset_closedBall hv_ball)).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun y _ ↦ hMy_nn y.val y.prop) hy₀t) (zpow_nonneg hε0.le _))

/-- Smooth inclusion from an open `U_W : Opens W` contained in `chartOpenInSmoothLocus Φ`. -/
private noncomputable def opensToChartOpenMap {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (U_W : Opens W)
    (hUW_sub : (U_W : Set W) ⊆ Subtype.val ⁻¹' (chartOpenInSmoothLocus Φ : Set _)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_W (chartOpenInSmoothLocus Φ) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  exact RealSmoothMap.ofLocalChart (fun x : U_W ↦ ⟨x.val.val, hUW_sub x.prop⟩)
    (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) fun x ↦ by
      let yΦ : chartOpenInSmoothLocus Φ := ⟨x.val.val, hUW_sub x.prop⟩
      let e₁ := chartAt (Fin d → ℂ) x
      let e₂ := chartAt (Fin d → ℂ) yΦ
      refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ yΦ,
        mem_chart_source _ x, mem_chart_source _ yΦ, ?_⟩
      have hev : (e₂ ∘ (fun t : U_W ↦ (⟨t.val.val, hUW_sub t.prop⟩ :
          chartOpenInSmoothLocus Φ)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] _root_.id := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))]
          with v hv
        have h1 : (e₁.symm v).val = (chartAt (Fin d → ℂ) x.val).symm v :=
          (chartAt (Fin d → ℂ) x.val).subtypeRestr_symm_apply ⟨x⟩ hv
        have h2 : ((chartAt (Fin d → ℂ) x.val).symm v).val =
            (chartAt (Fin d → ℂ) x.val.val).symm v :=
          (chartAt (Fin d → ℂ) x.val.val).subtypeRestr_symm_apply ⟨x.val⟩ hv.1
        change chartAt (Fin d → ℂ) x.val.val (e₁.symm v).val.val = v
        rw [h1, h2]
        exact (chartAt (Fin d → ℂ) x.val.val).right_inv hv.1.1
      exact contDiffAt_id.congr_of_eventuallyEq hev

/-- **Single-Chart Main-Term `O(ε^{-2(p'+1)})` Bound on Compacts**:
for any smooth cutoff `w : W → ℝ` with `tsupport w ⊆ U_Φ`, the extended local Thom term
`extendByZeroToM w (θ_{Φ, ε}|_{W ⊓ U_Φ})` is bounded by `M * ε ^ (-(2 * (p' + 1) : ℤ))` on every
compact subset of every chart target of `W`! -/
private lemma exists_localChartThomForm_bound_on_compact {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (U_W : Opens W)
    (hUW_sub : (U_W : Set W) ⊆ Subtype.val ⁻¹' (chartOpenInSmoothLocus Φ : Set _))
    (w : W → ℝ)
    (hw_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) W, ContDiffOn ℝ ∞ (w ∘ e.symm) e.target)
    (hw_supp : tsupport w ⊆ (U_W : Set W))
    (e : OpenPartialHomeomorph W (Fin d → ℂ))
    (he : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      e ∈ atlas (Fin d → ℂ) W)
    {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ e.target) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < Φ.r₂), ∀ x ∈ K,
      ‖(extendByZeroToM w hw_cd hw_supp
        (realCInfPullbackForm (opensToChartOpenMap Φ W U_W hUW_sub) (2 * (p' + 1))
          (localChartThomForm Φ hε0 hεr))).inChart
        e he x‖ ≤ M * ε ^ (-(2 * (p' + 1) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  exact exists_extendByZeroToM_bound_on_compact w hw_cd hw_supp
    (fun ε hε0 hεr ↦ realCInfPullbackForm (opensToChartOpenMap Φ W U_W hUW_sub) (2 * (p' + 1))
      (localChartThomForm Φ hε0 hεr))
    (fun eU heU KU hKU hKU_sub ↦ exists_pullback_bound_on_compact
      (opensToChartOpenMap Φ W U_W hUW_sub) (fun ε hε0 hεr ↦ localChartThomForm Φ hε0 hεr)
      (exists_localChartThomForm_bound_on_chartOpen Φ) eU heU hKU hKU_sub)
    e he hK hK_sub

/-- **Two-Form Gluing Lemma on an Open Cover `U_A ⊔ U_B = ⊤`**:
given closed `(k + 1)`-forms `Θ_A` on `U_A` and `Θ_B` on `U_B`, a `C^∞` partition of unity
`ρ_A + ρ_B = 1` subordinate to `{U_A, U_B}`, and a `k`-form primitive `η_O` on `U_A ⊓ U_B` with
`d η_O = Θ_A|_{U_A ⊓ U_B} - Θ_B|_{U_A ⊓ U_B}`, produces a global closed `(k + 1)`-form `Θ_new`
with exact restriction, exact pointwise formula, vanishing outside `A_mid`, and unchanged
relative smooth-singular cohomology classes on `(U_A, A_mid ∩ U_A)` and `(U_B, A_mid ∩ U_B)`! -/
private lemma glue_two_closed_forms_on_union {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {U_A U_B : Opens M} (hAB : U_A ⊔ U_B = ⊤)
    (ρ_A ρ_B : M → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ (U_A : Set M))
    (hρB_supp : tsupport ρ_B ⊆ (U_B : Set M))
    (hsum : ∀ x : M, ρ_A x + ρ_B x = 1)
    (Θ_A : RealCInfForm (Fin d → ℂ) U_A (k + 1))
    (Θ_B : RealCInfForm (Fin d → ℂ) U_B (k + 1))
    (hΘA_cl : realCInfExtDeriv (Fin d → ℂ) U_A (k + 1) Θ_A = 0)
    (hΘB_cl : realCInfExtDeriv (Fin d → ℂ) U_B (k + 1) Θ_B = 0)
    (η_O : RealCInfForm (Fin d → ℂ) (U_A ⊓ U_B : Opens M) k)
    (hη_d : realCInfExtDeriv (Fin d → ℂ) (U_A ⊓ U_B : Opens M) k η_O =
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_left : U_A ⊓ U_B ≤ U_A)) (k + 1) Θ_A -
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_right : U_A ⊓ U_B ≤ U_B)) (k + 1) Θ_B) :
    let swap : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_B ⊓ U_A : Opens M) (U_A ⊓ U_B : Opens M) :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) (le_inf inf_le_right inf_le_left)
    let η_A : RealCInfForm (Fin d → ℂ) U_A k := extendByZeroToLeft ρ_B hρB_cd hρB_supp η_O
    let η_B : RealCInfForm (Fin d → ℂ) U_B k :=
      extendByZeroToLeft ρ_A hρA_cd hρA_supp (realCInfPullbackForm swap k η_O)
    let α_A : RealCInfForm (Fin d → ℂ) U_A (k + 1) :=
      Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A k η_A
    let α_B : RealCInfForm (Fin d → ℂ) U_B (k + 1) :=
      Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B k η_B
    let Θ_new : RealCInfForm (Fin d → ℂ) M (k + 1) :=
      extendByZeroToM ρ_A hρA_cd hρA_supp α_A + extendByZeroToM ρ_B hρB_cd hρB_supp α_B
    realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A) (k + 1) Θ_new = α_A ∧
    realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B) (k + 1) Θ_new = α_B ∧
    realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new = 0 ∧
    (∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ) (_hw : w ∈ e.target),
      (e.symm w ∉ tsupport ρ_B →
        Θ_new.inChart e he w = (extendByZeroToM ρ_A hρA_cd hρA_supp Θ_A).inChart e he w) ∧
      (e.symm w ∉ tsupport ρ_A →
        Θ_new.inChart e he w = (extendByZeroToM ρ_B hρB_cd hρB_supp Θ_B).inChart e he w) ∧
      (∀ hO : e.symm w ∈ (U_A ⊓ U_B : Opens M),
        let xO : (U_A ⊓ U_B : Opens M) := ⟨e.symm w, hO⟩
        let eO := chartAt (Fin d → ℂ) xO
        Θ_new.inChart e he w =
          (extendByZeroToM ρ_A hρA_cd hρA_supp Θ_A).inChart e he w +
          (extendByZeroToM ρ_B hρB_cd hρB_supp Θ_B).inChart e he w -
          altDomCast (by omega : (0 + 1) + k = k + 1)
            (altWedge
              (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                (ρ_B (e.symm y) : ℂ)) w)
              ((η_O.inChart eO (chart_mem_atlas _ xO) (eO xO)).compContinuousLinearMap
                (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ e.symm) w))))) := by
  intro swap η_A η_B α_A α_B Θ_new
  let incL := RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left : U_A ⊓ U_B ≤ U_A)
  let incR := RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right : U_A ⊓ U_B ≤ U_B)
  let swapInv : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      (U_A ⊓ U_B : Opens M) (U_B ⊓ U_A : Opens M) :=
    RealSmoothMap.opensInclusion (E := Fin d → ℂ) (le_inf inf_le_right inf_le_left)
  -- Step 1: `η_A|_O + η_B|_O = η_O`, hence `α_A|_O = α_B|_O`!
  have hη_sum : realCInfPullbackForm incL k η_A + realCInfPullbackForm incR k η_B = η_O := by
    apply RealCInfForm.ext; intro eO heO w
    by_cases hw : w ∈ eO.target
    · have hA := realCInfPullbackForm_extendByZeroToLeft ρ_B hρB_cd hρB_supp η_O eO heO w hw
      have hB : (realCInfPullbackForm incR k η_B).inChart eO heO w =
          (ρ_A (eO.symm w).val : ℂ) • η_O.inChart eO heO w := by
        have hfac : incR = (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
            (inf_le_left : U_B ⊓ U_A ≤ U_B)).comp swapInv := RealSmoothMap.ext fun _ ↦ rfl
        rw [hfac, realCInfPullbackForm_comp]
        let x : (U_A ⊓ U_B : Opens M) := eO.symm w
        let x' : (U_B ⊓ U_A : Opens M) := ⟨x.val, x.prop.2, x.prop.1⟩
        let eBA := chartAt (Fin d → ℂ) x'
        have hx'_src : x' ∈ eBA.source := mem_chart_source _ x'
        rw [realCInfPullbackForm_inChart_of_mem swapInv _ heO (chart_mem_atlas _ x') hw hx'_src]
        have hswap_pt : swapInv.toFun (eO.symm w) = x' := rfl
        dsimp only [η_B]
        rw [hswap_pt, realCInfPullbackForm_extendByZeroToLeft ρ_A hρA_cd hρA_supp
            (realCInfPullbackForm swap k η_O) (chartAt (Fin d → ℂ) x') (chart_mem_atlas _ x')
            (chartAt (Fin d → ℂ) x' x') (eBA.map_source hx'_src), eBA.left_inv hx'_src]
        have hsmul : ∀ (c : ℂ) (ξ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
            (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
            (c • ξ).compContinuousLinearMap A = c • (ξ.compContinuousLinearMap A) :=
          fun _ _ _ ↦ by ext _; rfl
        rw [hsmul]; congr 1
        have hback : (realCInfPullbackForm swapInv k (realCInfPullbackForm swap k η_O)).inChart
            eO heO w = η_O.inChart eO heO w := by
          rw [← realCInfPullbackForm_comp]
          have hid : swap.comp swapInv = RealSmoothMap.id (Fin d → ℂ) (U_A ⊓ U_B : Opens M) :=
            RealSmoothMap.ext fun _ ↦ rfl
          rw [hid, realCInfPullbackForm_id]
        rw [← hback, realCInfPullbackForm_inChart_of_mem swapInv _ heO (chart_mem_atlas _ x')
          hw hx'_src]; rfl
      change (realCInfPullbackForm incL k η_A).inChart eO heO w +
        (realCInfPullbackForm incR k η_B).inChart eO heO w = η_O.inChart eO heO w
      rw [hA, hB, ← add_smul, ← Complex.ofReal_add, add_comm (ρ_B _), hsum,
        Complex.ofReal_one, one_smul]
    · change (realCInfPullbackForm incL k η_A).inChart eO heO w +
        (realCInfPullbackForm incR k η_B).inChart eO heO w = η_O.inChart eO heO w
      rw [(realCInfPullbackForm incL k η_A).zero_outside eO heO w hw,
        (realCInfPullbackForm incR k η_B).zero_outside eO heO w hw,
        η_O.zero_outside eO heO w hw, add_zero]
  have hagree : realCInfPullbackForm incL (k + 1) α_A = realCInfPullbackForm incR (k + 1) α_B := by
    have hd_sum : realCInfPullbackForm incL (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_A k η_A) +
        realCInfPullbackForm incR (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_B k η_B) =
        realCInfPullbackForm incL (k + 1) Θ_A - realCInfPullbackForm incR (k + 1) Θ_B := by
      rw [← realCInfExtDeriv_pullbackForm, ← realCInfExtDeriv_pullbackForm, ← map_add,
        hη_sum, hη_d]
    dsimp only [α_A, α_B]
    rw [map_sub, map_add]
    exact eq_of_sub_eq_zero (by
      have h1 : (realCInfPullbackForm incL (k + 1) Θ_A -
          realCInfPullbackForm incL (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_A k η_A)) -
          (realCInfPullbackForm incR (k + 1) Θ_B +
          realCInfPullbackForm incR (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_B k η_B)) =
        (realCInfPullbackForm incL (k + 1) Θ_A - realCInfPullbackForm incR (k + 1) Θ_B) -
          (realCInfPullbackForm incL (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_A k η_A) +
          realCInfPullbackForm incR (k + 1) (realCInfExtDeriv (Fin d → ℂ) U_B k η_B)) := by abel
      rw [h1, hd_sum, sub_self])
  have hagree_swap :
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_left : U_B ⊓ U_A ≤ U_B)) (k + 1) α_B =
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_right : U_B ⊓ U_A ≤ U_A)) (k + 1) α_A := by
    have hL : RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left : U_B ⊓ U_A ≤ U_B) =
        incR.comp swap := RealSmoothMap.ext fun _ ↦ rfl
    have hR : RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right : U_B ⊓ U_A ≤ U_A) =
        incL.comp swap := RealSmoothMap.ext fun _ ↦ rfl
    rw [hL, hR, realCInfPullbackForm_comp, realCInfPullbackForm_comp, hagree]
  -- Step 2: Restrictions `Θ_new|_{U_A} = α_A` and `Θ_new|_{U_B} = α_B`:
  have hresA : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A) (k + 1)
      Θ_new = α_A := by
    apply RealCInfForm.ext; intro eA heA w
    by_cases hw : w ∈ eA.target
    · dsimp only [Θ_new]; rw [map_add]
      change (realCInfPullbackForm _ (k + 1) (extendByZeroToM ρ_A hρA_cd hρA_supp α_A)).inChart
          eA heA w +
        (realCInfPullbackForm _ (k + 1) (extendByZeroToM ρ_B hρB_cd hρB_supp α_B)).inChart
          eA heA w = α_A.inChart eA heA w
      rw [realCInfPullbackForm_extendByZeroToM_self ρ_A hρA_cd hρA_supp α_A eA heA w hw,
        realCInfPullbackForm_extendByZeroToM_agree ρ_B hρB_cd hρB_supp α_B α_A hagree_swap
          eA heA w hw, ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]
    · rw [(realCInfPullbackForm _ (k + 1) Θ_new).zero_outside eA heA w hw,
        α_A.zero_outside eA heA w hw]
  have hresB : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B) (k + 1)
      Θ_new = α_B := by
    apply RealCInfForm.ext; intro eB heB w
    by_cases hw : w ∈ eB.target
    · dsimp only [Θ_new]; rw [map_add]
      change (realCInfPullbackForm _ (k + 1) (extendByZeroToM ρ_A hρA_cd hρA_supp α_A)).inChart
          eB heB w +
        (realCInfPullbackForm _ (k + 1) (extendByZeroToM ρ_B hρB_cd hρB_supp α_B)).inChart
          eB heB w = α_B.inChart eB heB w
      rw [realCInfPullbackForm_extendByZeroToM_agree ρ_A hρA_cd hρA_supp α_A α_B hagree
          eB heB w hw,
        realCInfPullbackForm_extendByZeroToM_self ρ_B hρB_cd hρB_supp α_B eB heB w hw,
        ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]
    · rw [(realCInfPullbackForm _ (k + 1) Θ_new).zero_outside eB heB w hw,
        α_B.zero_outside eB heB w hw]
  -- Step 3: `d Θ_new = 0` since its restrictions to `U_A` and `U_B` vanish!
  have hd_new : realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new = 0 := by
    have hdA : realCInfExtDeriv (Fin d → ℂ) U_A (k + 1) α_A = 0 := by
      dsimp only [α_A]; rw [map_sub, hΘA_cl, realCInfExtDeriv_sq, sub_zero]
    have hdB : realCInfExtDeriv (Fin d → ℂ) U_B (k + 1) α_B = 0 := by
      dsimp only [α_B]; rw [map_add, hΘB_cl, realCInfExtDeriv_sq, add_zero]
    apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · have hcover : e.symm w ∈ (U_A ⊔ U_B : Opens M) := by rw [hAB]; trivial
      have hvan_open : ∀ (W : Opens M) (hW : e.symm w ∈ W)
          (hpb0 : realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W)
            (k + 1 + 1) (realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new) = 0),
          (realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new).inChart e he w = 0 := fun W hW hpb0 ↦ by
        let x : W := ⟨e.symm w, hW⟩
        let eM := chartAt (Fin d → ℂ) x.val
        let eW := chartAt (Fin d → ℂ) x
        have h1 := congrArg (fun ξ ↦ ξ.inChart eW (chart_mem_atlas _ x) (eW x)) hpb0
        have hx_src : x ∈ eW.source := mem_chart_source _ x
        have hxtgt : eW x ∈ eW.target := eW.map_source hx_src
        rw [realCInfPullbackForm_inChart_of_mem _ _ (chart_mem_atlas _ x) (chart_mem_atlas _ x.val)
          hxtgt (by rw [eW.left_inv hx_src]; exact mem_chart_source _ x.val), eW.left_inv hx_src]
          at h1
        have hev : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W).toFun ∘ eW.symm) =ᶠ[
            𝓝 (eW x)] _root_.id := by
          filter_upwards [eW.open_target.mem_nhds hxtgt] with y hy; exact eW.right_inv hy
        rw [hev.fderiv_eq, fderiv_id] at h1
        have hpt0 : (realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new).inChart eM
            (chart_mem_atlas _ x.val) (eM x.val) = 0 := by
          ext v; exact congrArg (fun f ↦ f v) h1
        rw [← (realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new).pullback_compat e he eM
          (chart_mem_atlas _ x.val) w ⟨hw, mem_chart_source _ x.val⟩]
        change ((realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new).inChart eM
          (chart_mem_atlas _ x.val) (eM x.val)).compContinuousLinearMap _ = 0
        rw [hpt0]; ext _; rfl
      rcases hcover with hA | hB
      · exact hvan_open U_A hA (by rw [← realCInfExtDeriv_pullbackForm, hresA, hdA])
      · exact hvan_open U_B hB (by rw [← realCInfExtDeriv_pullbackForm, hresB, hdB])
    · exact (realCInfExtDeriv (Fin d → ℂ) M (k + 1) Θ_new).zero_outside e he w hw
  refine ⟨hresA, hresB, hd_new, fun e he w hw ↦ ⟨?_, ?_, ?_⟩⟩
  · -- Case 1: `e.symm w ∉ tsupport ρ_B`: `ρ_B = 0` near `e.symm w`, so `ρ_A = 1` and `d η_A = 0`!
    intro hnotB
    have hρB0 : ρ_B (e.symm w) = 0 := image_eq_zero_of_notMem_tsupport hnotB
    have hρA1 : ρ_A (e.symm w) = 1 := by linarith [hsum (e.symm w)]
    have hA : e.symm w ∈ U_A := hρA_supp (subset_tsupport ρ_A (by simp [hρA1]))
    let x : U_A := ⟨e.symm w, hA⟩
    let eM := chartAt (Fin d → ℂ) x.val
    let eA := chartAt (Fin d → ℂ) x
    have hx_src : x ∈ eA.source := mem_chart_source _ x
    have hpt_res : Θ_new.inChart e he w =
        (α_A.inChart eA (chart_mem_atlas _ x) (eA x)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ e.symm) w) := by
      have h1 := congrArg (fun ξ ↦ ξ.inChart eA (chart_mem_atlas _ x) (eA x)) hresA
      rw [realCInfPullbackForm_inChart_of_mem _ _ (chart_mem_atlas _ x) (chart_mem_atlas _ x.val)
        (eA.map_source hx_src) (by rw [eA.left_inv hx_src]; exact mem_chart_source _ x.val),
        eA.left_inv hx_src] at h1
      have hev : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A).toFun ∘ eA.symm) =ᶠ[
          𝓝 (eA x)] _root_.id := by
        filter_upwards [eA.open_target.mem_nhds (eA.map_source hx_src)] with y hy
        exact eA.right_inv hy
      rw [hev.fderiv_eq, fderiv_id] at h1
      have hpt : Θ_new.inChart eM (chart_mem_atlas _ x.val) (eM x.val) =
          α_A.inChart eA (chart_mem_atlas _ x) (eA x) := by
        ext v; exact congrArg (fun f ↦ f v) h1
      rw [← Θ_new.pullback_compat e he eM (chart_mem_atlas _ x.val) w
        ⟨hw, mem_chart_source _ x.val⟩]
      change (Θ_new.inChart eM (chart_mem_atlas _ x.val) (eM x.val)).compContinuousLinearMap _ = _
      rw [hpt]; rfl
    rw [hpt_res]
    have hηA_d0 : (realCInfExtDeriv (Fin d → ℂ) U_A k η_A).inChart eA (chart_mem_atlas _ x)
        (eA x) = 0 := by
      have hxtgt : eA x ∈ eA.target := eA.map_source hx_src
      rw [realCInfExtDeriv_inChart_of_mem η_A eA (chart_mem_atlas _ x) hxtgt]
      have hev0 : η_A.inChart eA (chart_mem_atlas _ x) =ᶠ[𝓝 (eA x)] fun _ ↦ 0 := by
        have hopen : IsOpen (eA.target ∩ eA.symm ⁻¹' (Subtype.val ⁻¹' (tsupport ρ_B)ᶜ)) :=
          eA.isOpen_inter_preimage_symm ((isClosed_tsupport ρ_B).isOpen_compl.preimage
            continuous_subtypeVal)
        filter_upwards [hopen.mem_nhds ⟨hxtgt, by
          change (eA.symm (eA x)).val ∉ tsupport ρ_B
          rw [eA.left_inv hx_src]; exact hnotB⟩] with y hy
        dsimp only [η_A, extendByZeroToLeft]
        simp only [hy.1, ↓reduceDIte]
        split_ifs
        · have h0 : ρ_B (eA.symm y).val = 0 := image_eq_zero_of_notMem_tsupport hy.2
          simp [h0]
        · rfl
      dsimp only [extDeriv]
      rw [hev0.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      ext _; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hαA_eq : α_A.inChart eA (chart_mem_atlas _ x) (eA x) =
        Θ_A.inChart eA (chart_mem_atlas _ x) (eA x) := by
      change Θ_A.inChart eA (chart_mem_atlas _ x) (eA x) -
        (realCInfExtDeriv (Fin d → ℂ) U_A k η_A).inChart eA (chart_mem_atlas _ x) (eA x) = _
      rw [hηA_d0, sub_zero]
    rw [hαA_eq]
    dsimp only [extendByZeroToM]
    simp only [hw, hA, ↓reduceDIte, hρA1, Complex.ofReal_one, one_smul]; rfl
  · -- Case 2: `e.symm w ∉ tsupport ρ_A`: symmetric, `ρ_A = 0`, `ρ_B = 1`, `d η_B = 0`!
    intro hnotA
    have hρA0 : ρ_A (e.symm w) = 0 := image_eq_zero_of_notMem_tsupport hnotA
    have hρB1 : ρ_B (e.symm w) = 1 := by linarith [hsum (e.symm w)]
    have hB : e.symm w ∈ U_B := hρB_supp (subset_tsupport ρ_B (by simp [hρB1]))
    let x : U_B := ⟨e.symm w, hB⟩
    let eM := chartAt (Fin d → ℂ) x.val
    let eB := chartAt (Fin d → ℂ) x
    have hx_src : x ∈ eB.source := mem_chart_source _ x
    have hpt_res : Θ_new.inChart e he w =
        (α_B.inChart eB (chart_mem_atlas _ x) (eB x)).compContinuousLinearMap
          (fderiv ℝ (eM ∘ e.symm) w) := by
      have h1 := congrArg (fun ξ ↦ ξ.inChart eB (chart_mem_atlas _ x) (eB x)) hresB
      rw [realCInfPullbackForm_inChart_of_mem _ _ (chart_mem_atlas _ x) (chart_mem_atlas _ x.val)
        (eB.map_source hx_src) (by rw [eB.left_inv hx_src]; exact mem_chart_source _ x.val),
        eB.left_inv hx_src] at h1
      have hev : (eM ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B).toFun ∘ eB.symm) =ᶠ[
          𝓝 (eB x)] _root_.id := by
        filter_upwards [eB.open_target.mem_nhds (eB.map_source hx_src)] with y hy
        exact eB.right_inv hy
      rw [hev.fderiv_eq, fderiv_id] at h1
      have hpt : Θ_new.inChart eM (chart_mem_atlas _ x.val) (eM x.val) =
          α_B.inChart eB (chart_mem_atlas _ x) (eB x) := by
        ext v; exact congrArg (fun f ↦ f v) h1
      rw [← Θ_new.pullback_compat e he eM (chart_mem_atlas _ x.val) w
        ⟨hw, mem_chart_source _ x.val⟩]
      change (Θ_new.inChart eM (chart_mem_atlas _ x.val) (eM x.val)).compContinuousLinearMap _ = _
      rw [hpt]; rfl
    rw [hpt_res]
    have hηB_d0 : (realCInfExtDeriv (Fin d → ℂ) U_B k η_B).inChart eB (chart_mem_atlas _ x)
        (eB x) = 0 := by
      have hxtgt : eB x ∈ eB.target := eB.map_source hx_src
      rw [realCInfExtDeriv_inChart_of_mem η_B eB (chart_mem_atlas _ x) hxtgt]
      have hev0 : η_B.inChart eB (chart_mem_atlas _ x) =ᶠ[𝓝 (eB x)] fun _ ↦ 0 := by
        have hopen : IsOpen (eB.target ∩ eB.symm ⁻¹' (Subtype.val ⁻¹' (tsupport ρ_A)ᶜ)) :=
          eB.isOpen_inter_preimage_symm ((isClosed_tsupport ρ_A).isOpen_compl.preimage
            continuous_subtypeVal)
        filter_upwards [hopen.mem_nhds ⟨hxtgt, by
          change (eB.symm (eB x)).val ∉ tsupport ρ_A
          rw [eB.left_inv hx_src]; exact hnotA⟩] with y hy
        dsimp only [η_B, extendByZeroToLeft]
        simp only [hy.1, ↓reduceDIte]
        split_ifs
        · have h0 : ρ_A (eB.symm y).val = 0 := image_eq_zero_of_notMem_tsupport hy.2
          simp [h0]
        · rfl
      dsimp only [extDeriv]
      rw [hev0.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      ext _; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hαB_eq : α_B.inChart eB (chart_mem_atlas _ x) (eB x) =
        Θ_B.inChart eB (chart_mem_atlas _ x) (eB x) := by
      change Θ_B.inChart eB (chart_mem_atlas _ x) (eB x) +
        (realCInfExtDeriv (Fin d → ℂ) U_B k η_B).inChart eB (chart_mem_atlas _ x) (eB x) = _
      rw [hηB_d0, add_zero]
    rw [hαB_eq]
    dsimp only [extendByZeroToM]
    simp only [hw, hB, ↓reduceDIte, hρB1, Complex.ofReal_one, one_smul]; rfl
  · -- Case 3: `e.symm w ∈ U_A ⊓ U_B`: use `extDeriv_smul_real_fun` on `ρ_B • η_O`!
    intro hO xO eO
    let xA : U_A := ⟨e.symm w, hO.1⟩
    let xB : U_B := ⟨e.symm w, hO.2⟩
    let eM := chartAt (Fin d → ℂ) xO.val
    let eA := chartAt (Fin d → ℂ) xA
    let eB := chartAt (Fin d → ℂ) xB
    let incO : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens M) M :=
      RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) (U_A ⊓ U_B : Opens M)
    have hΘ_on_O : realCInfPullbackForm incO (k + 1) Θ_new =
        realCInfPullbackForm incL (k + 1) Θ_A -
          realCInfExtDeriv (Fin d → ℂ) (U_A ⊓ U_B : Opens M) k
            (realCInfPullbackForm incL k η_A) := by
      have hfac : incO = (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A).comp incL :=
        RealSmoothMap.ext fun _ ↦ rfl
      rw [hfac, realCInfPullbackForm_comp, hresA]
      dsimp only [α_A]; rw [map_sub, realCInfExtDeriv_pullbackForm]
    have hxO_src : xO ∈ eO.source := mem_chart_source _ xO
    have hxO_tgt : eO xO ∈ eO.target := eO.map_source hxO_src
    have hΘ_eM : Θ_new.inChart eM (chart_mem_atlas _ xO.val) (eM xO.val) =
        (realCInfPullbackForm incO (k + 1) Θ_new).inChart eO (chart_mem_atlas _ xO) (eO xO) := by
      rw [realCInfPullbackForm_inChart_of_mem incO Θ_new (chart_mem_atlas _ xO)
        (chart_mem_atlas _ xO.val) hxO_tgt
        (by rw [eO.left_inv hxO_src]; exact mem_chart_source _ xO.val), eO.left_inv hxO_src]
      have hev : (eM ∘ incO.toFun ∘ eO.symm) =ᶠ[𝓝 (eO xO)] _root_.id := by
        filter_upwards [eO.open_target.mem_nhds hxO_tgt] with y hy; exact eO.right_inv hy
      rw [hev.fderiv_eq, fderiv_id]; ext _; rfl
    have hdηA_eO : (realCInfExtDeriv (Fin d → ℂ) (U_A ⊓ U_B : Opens M) k
          (realCInfPullbackForm incL k η_A)).inChart eO (chart_mem_atlas _ xO) (eO xO) =
        altDomCast (by omega : (0 + 1) + k = k + 1)
          (altWedge
            (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (ρ_B (eM.symm y) : ℂ)) (eM xO.val))
            (η_O.inChart eO (chart_mem_atlas _ xO) (eO xO))) +
        (ρ_B xO.val : ℂ) •
          ((realCInfPullbackForm incL (k + 1) Θ_A).inChart eO (chart_mem_atlas _ xO) (eO xO) -
           (realCInfPullbackForm incR (k + 1) Θ_B).inChart eO (chart_mem_atlas _ xO) (eO xO)) := by
      rw [realCInfExtDeriv_inChart_of_mem _ eO (chart_mem_atlas _ xO) hxO_tgt]
      have hev : (realCInfPullbackForm incL k η_A).inChart eO (chart_mem_atlas _ xO) =ᶠ[𝓝 (eO xO)]
          fun y ↦ (ρ_B (eM.symm y) : ℂ) • η_O.inChart eO (chart_mem_atlas _ xO) y := by
        filter_upwards [eO.open_target.mem_nhds hxO_tgt] with y hy
        rw [realCInfPullbackForm_extendByZeroToLeft ρ_B hρB_cd hρB_supp η_O eO
          (chart_mem_atlas _ xO) y hy]
        have hsymy : (eO.symm y).val = eM.symm y := eM.subtypeRestr_symm_apply ⟨xO⟩ hy
        rw [hsymy]
      have hfd_eq : extDeriv ((realCInfPullbackForm incL k η_A).inChart eO (chart_mem_atlas _ xO))
          (eO xO) = extDeriv (fun y ↦ (ρ_B (eM.symm y) : ℂ) •
            η_O.inChart eO (chart_mem_atlas _ xO) y) (eO xO) := by
        dsimp only [extDeriv]; rw [hev.fderiv_eq]
      rw [hfd_eq]
      have hρB_diff : DifferentiableAt ℝ (fun y ↦ ρ_B (eM.symm y)) (eO xO) :=
        ((hρB_cd eM (chart_mem_atlas _ xO.val)).contDiffAt
          (eM.open_target.mem_nhds (eM.map_source (mem_chart_source _ xO.val)))).differentiableAt
          (by simp)
      have hηO_diff : DifferentiableAt ℝ (η_O.inChart eO (chart_mem_atlas _ xO)) (eO xO) :=
        ((η_O.contDiffOn eO (chart_mem_atlas _ xO)).contDiffAt
          (eO.open_target.mem_nhds hxO_tgt)).differentiableAt (by simp)
      rw [extDeriv_smul_real_fun hρB_diff hηO_diff]
      have hpt_sym : eM.symm (eO xO) = xO.val := eM.left_inv (mem_chart_source _ xO.val)
      rw [hpt_sym]
      have hdηO_pt : extDeriv (η_O.inChart eO (chart_mem_atlas _ xO)) (eO xO) =
          (realCInfPullbackForm incL (k + 1) Θ_A).inChart eO (chart_mem_atlas _ xO) (eO xO) -
          (realCInfPullbackForm incR (k + 1) Θ_B).inChart eO (chart_mem_atlas _ xO) (eO xO) := by
        rw [← realCInfExtDeriv_inChart_of_mem η_O eO (chart_mem_atlas _ xO) hxO_tgt, hη_d]
        rfl
      rw [hdηO_pt]
      rfl
    have hΘA_eO : (realCInfPullbackForm incL (k + 1) Θ_A).inChart eO (chart_mem_atlas _ xO)
        (eO xO) = Θ_A.inChart eA (chart_mem_atlas _ xA) (eA xA) := by
      rw [realCInfPullbackForm_inChart_of_mem incL Θ_A (chart_mem_atlas _ xO)
        (chart_mem_atlas _ xA) hxO_tgt
        (by rw [eO.left_inv hxO_src]; exact mem_chart_source _ xA), eO.left_inv hxO_src]
      have hev : (eA ∘ incL.toFun ∘ eO.symm) =ᶠ[𝓝 (eO xO)] _root_.id := by
        filter_upwards [eO.open_target.mem_nhds hxO_tgt] with y hy; exact eO.right_inv hy
      rw [hev.fderiv_eq, fderiv_id]; ext _; rfl
    have hΘB_eO : (realCInfPullbackForm incR (k + 1) Θ_B).inChart eO (chart_mem_atlas _ xO)
        (eO xO) = Θ_B.inChart eB (chart_mem_atlas _ xB) (eB xB) := by
      rw [realCInfPullbackForm_inChart_of_mem incR Θ_B (chart_mem_atlas _ xO)
        (chart_mem_atlas _ xB) hxO_tgt
        (by rw [eO.left_inv hxO_src]; exact mem_chart_source _ xB), eO.left_inv hxO_src]
      have hev : (eB ∘ incR.toFun ∘ eO.symm) =ᶠ[𝓝 (eO xO)] _root_.id := by
        filter_upwards [eO.open_target.mem_nhds hxO_tgt] with y hy; exact eO.right_inv hy
      rw [hev.fderiv_eq, fderiv_id]; ext _; rfl
    have hΘ_eM_eq : Θ_new.inChart eM (chart_mem_atlas _ xO.val) (eM xO.val) =
        (ρ_A xO.val : ℂ) • Θ_A.inChart eA (chart_mem_atlas _ xA) (eA xA) +
        (ρ_B xO.val : ℂ) • Θ_B.inChart eB (chart_mem_atlas _ xB) (eB xB) -
        altDomCast (by omega : (0 + 1) + k = k + 1)
          (altWedge
            (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (ρ_B (eM.symm y) : ℂ)) (eM xO.val))
            (η_O.inChart eO (chart_mem_atlas _ xO) (eO xO))) := by
      rw [hΘ_eM, hΘ_on_O]
      change (realCInfPullbackForm incL (k + 1) Θ_A).inChart eO (chart_mem_atlas _ xO) (eO xO) -
        (realCInfExtDeriv (Fin d → ℂ) (U_A ⊓ U_B : Opens M) k
          (realCInfPullbackForm incL k η_A)).inChart eO (chart_mem_atlas _ xO) (eO xO) = _
      rw [hdηA_eO, hΘA_eO, hΘB_eO]
      have h1m : (1 : ℂ) - (ρ_B xO.val : ℂ) = (ρ_A xO.val : ℂ) := by
        have h := congrArg (Complex.ofReal) (hsum xO.val)
        simp only [Complex.ofReal_add, Complex.ofReal_one] at h
        linear_combination -h
      ext v
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linear_combination (Θ_A.inChart eA (chart_mem_atlas _ xA) (eA xA) v) * h1m
    -- Pull `hΘ_eM_eq` back along `A := fderiv ℝ (eM ∘ e.symm) w`:
    rw [← Θ_new.pullback_compat e he eM (chart_mem_atlas _ xO.val) w
      ⟨hw, mem_chart_source _ xO.val⟩]
    change (Θ_new.inChart eM (chart_mem_atlas _ xO.val) (eM xO.val)).compContinuousLinearMap
      (fderiv ℝ (eM ∘ e.symm) w) = _
    rw [hΘ_eM_eq]
    let A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (eM ∘ e.symm) w
    have hcomp_add : ∀ (a b : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
        (a + b).compContinuousLinearMap A =
          a.compContinuousLinearMap A + b.compContinuousLinearMap A := fun _ _ ↦ by ext _; rfl
    have hcomp_sub : ∀ (a b : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
        (a - b).compContinuousLinearMap A =
          a.compContinuousLinearMap A - b.compContinuousLinearMap A := fun _ _ ↦ by ext _; rfl
    have hcomp_smul : ∀ (c : ℂ) (a : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
        (c • a).compContinuousLinearMap A = c • a.compContinuousLinearMap A :=
      fun _ _ ↦ by ext _; rfl
    rw [hcomp_sub, hcomp_add, hcomp_smul, hcomp_smul]
    have hA_ext : (extendByZeroToM ρ_A hρA_cd hρA_supp Θ_A).inChart e he w =
        (ρ_A xO.val : ℂ) • (Θ_A.inChart eA (chart_mem_atlas _ xA) (eA xA)
          ).compContinuousLinearMap A := by
      have hAm : e.symm w ∈ U_A := hO.1
      dsimp only [extendByZeroToM]; simp only [hw, hAm, ↓reduceDIte]; rfl
    have hB_ext : (extendByZeroToM ρ_B hρB_cd hρB_supp Θ_B).inChart e he w =
        (ρ_B xO.val : ℂ) • (Θ_B.inChart eB (chart_mem_atlas _ xB) (eB xB)
          ).compContinuousLinearMap A := by
      have hBm : e.symm w ∈ U_B := hO.2
      dsimp only [extendByZeroToM]; simp only [hw, hBm, ↓reduceDIte]; rfl
    rw [hA_ext, hB_ext]
    congr 1
    have hcast_A : ∀ (ξ : (Fin d → ℂ) [⋀^Fin ((0 + 1) + k)]→L[ℝ] ℂ),
        (altDomCast (by omega : (0 + 1) + k = k + 1) ξ).compContinuousLinearMap A =
          altDomCast (by omega : (0 + 1) + k = k + 1) (ξ.compContinuousLinearMap A) :=
      fun _ ↦ by ext _; rfl
    rw [hcast_A, altWedge_compContinuousLinearMap]
    congr 2
    -- Identify `(d(ρ_B ∘ eM.symm)(eM xO.val)) ∘ A = d(ρ_B ∘ e.symm)(w)`:
    let fM : (Fin d → ℂ) → ℂ := fun y ↦ (ρ_B (eM.symm y) : ℂ)
    let fE : (Fin d → ℂ) → ℂ := fun y ↦ (ρ_B (e.symm y) : ℂ)
    let c0 := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Fin d → ℂ) ℂ (Fin 0)
      ).toContinuousLinearMap
    let gM : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (ρ_B (eM.symm y) : ℂ)
    let gE : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :=
      fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) (ρ_B (e.symm y) : ℂ)
    have hfM_diff : DifferentiableAt ℝ fM (eM xO.val) :=
      Complex.ofRealCLM.differentiableAt.comp _
        (((hρB_cd eM (chart_mem_atlas _ xO.val)).contDiffAt
          (eM.open_target.mem_nhds (eM.map_source (mem_chart_source _ xO.val)))).differentiableAt
          (by simp))
    have htr_diff : DifferentiableAt ℝ (eM ∘ e.symm) w :=
      ((realChartTransition_contDiffOn he (chart_mem_atlas _ xO.val)).contDiffAt
        ((e.symm.trans eM).open_source.mem_nhds ⟨hw, mem_chart_source _ xO.val⟩)).differentiableAt
        (by simp)
    have hev_f : fE =ᶠ[𝓝 w] (fM ∘ (eM ∘ e.symm)) := by
      filter_upwards [(e.symm.trans eM).open_source.mem_nhds ⟨hw, mem_chart_source _ xO.val⟩]
        with y hy
      have hy2 : e.symm y ∈ eM.source := hy.2
      dsimp only [fE, fM, Function.comp_apply]
      rw [eM.left_inv hy2]
    have hgM_diff : DifferentiableAt ℝ gM (eM xO.val) := c0.differentiableAt.comp _ hfM_diff
    have hgE_diff : DifferentiableAt ℝ gE w :=
      c0.differentiableAt.comp _ ((hfM_diff.comp w htr_diff).congr_of_eventuallyEq hev_f)
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      extDeriv_apply hgM_diff, extDeriv_apply hgE_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt_fM : (fun x ↦ gM x (i.removeNth (A ∘ v))) = fM := funext fun _ ↦ rfl
    have hpt_fE : (fun x ↦ gE x (i.removeNth v)) = fE := funext fun _ ↦ rfl
    rw [hpt_fM, hpt_fE, hev_f.fderiv_eq, fderiv_comp w hfM_diff htr_diff]
    rfl

/-- Smooth map from a doubly-nested open `A : Opens W` (`W : Opens M`) to `V : Opens M`. -/
private noncomputable def opensNestedToOuter {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W V : Opens M} {A : Opens W} (h : ∀ x : A, x.val.val ∈ V) :
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) A V :=
  RealSmoothMap.ofLocalChart (fun x : A ↦ ⟨x.val.val, h x⟩)
    (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _) fun x ↦ by
      let y : V := ⟨x.val.val, h x⟩
      let e₁ := chartAt (Fin d → ℂ) x
      let e₂ := chartAt (Fin d → ℂ) y
      refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ y,
        mem_chart_source _ x, mem_chart_source _ y, ?_⟩
      have hev : (e₂ ∘ (fun t : A ↦ (⟨t.val.val, h t⟩ : V)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)]
          _root_.id := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))]
          with v hv
        have h1s : (e₁.symm v).val = (chartAt (Fin d → ℂ) x.val).symm v :=
          (chartAt (Fin d → ℂ) x.val).subtypeRestr_symm_apply ⟨x⟩ hv
        have h2s : ((chartAt (Fin d → ℂ) x.val).symm v).val =
            (chartAt (Fin d → ℂ) x.val.val).symm v :=
          (chartAt (Fin d → ℂ) x.val.val).subtypeRestr_symm_apply ⟨x.val⟩ hv.1
        change chartAt (Fin d → ℂ) x.val.val (e₁.symm v).val.val = v
        rw [h1s, h2s]; exact (chartAt (Fin d → ℂ) x.val.val).right_inv hv.1.1
      exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Smooth map from `V : Opens M` into a doubly-nested open `A : Opens W` (`W : Opens M`). -/
private noncomputable def opensOuterToNested {d : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W V : Opens M} {A : Opens W} (hW : ∀ y : V, y.val ∈ W)
    (hA : ∀ y : V, (⟨y.val, hW y⟩ : W) ∈ A) :
    RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) V A :=
  RealSmoothMap.ofLocalChart (fun y : V ↦ ⟨⟨y.val, hW y⟩, hA y⟩)
    (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _) fun y ↦ by
      let x : A := ⟨⟨y.val, hW y⟩, hA y⟩
      let e₁ := chartAt (Fin d → ℂ) y
      let e₂ := chartAt (Fin d → ℂ) x
      refine ⟨e₁, chart_mem_atlas _ y, e₂, chart_mem_atlas _ x,
        mem_chart_source _ y, mem_chart_source _ x, ?_⟩
      have hev : (e₂ ∘ (fun t : V ↦ (⟨⟨t.val, hW t⟩, hA t⟩ : A)) ∘ e₁.symm) =ᶠ[𝓝 (e₁ y)]
          _root_.id := by
        filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ y))]
          with v hv
        have h1s : (e₁.symm v).val = (chartAt (Fin d → ℂ) y.val).symm v :=
          (chartAt (Fin d → ℂ) y.val).subtypeRestr_symm_apply ⟨y⟩ hv
        change chartAt (Fin d → ℂ) y.val (e₁.symm v).val = v
        rw [h1s]; exact (chartAt (Fin d → ℂ) y.val).right_inv hv.1
      exact contDiffAt_id.congr_of_eventuallyEq hev

private lemma realCInfPullbackForm_opensNestedToOuter_self {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W V : Opens M} {A : Opens W} (h : ∀ x : A, x.val.val ∈ V)
    (α : RealCInfForm (Fin d → ℂ) V k) (x : A) :
    let y : V := ⟨x.val.val, h x⟩
    (realCInfPullbackForm (opensNestedToOuter h) k α).inChart (chartAt (Fin d → ℂ) x)
        (chart_mem_atlas _ x) (chartAt (Fin d → ℂ) x x) =
      α.inChart (chartAt (Fin d → ℂ) y) (chart_mem_atlas _ y) (chartAt (Fin d → ℂ) y y) := by
  intro y
  let e₁ := chartAt (Fin d → ℂ) x
  let e₂ := chartAt (Fin d → ℂ) y
  have hx_src : x ∈ e₁.source := mem_chart_source _ x
  rw [realCInfPullbackForm_inChart_of_mem (opensNestedToOuter (d := d) h) α (chart_mem_atlas _ x)
    (chart_mem_atlas _ y) (e₁.map_source hx_src)
    (by rw [e₁.left_inv hx_src]; exact mem_chart_source _ y), e₁.left_inv hx_src]
  have hev : (e₂ ∘ (opensNestedToOuter (d := d) h).toFun ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] _root_.id := by
    filter_upwards [e₁.open_target.mem_nhds (e₁.map_source hx_src)] with v hv
    have h1s : (e₁.symm v).val = (chartAt (Fin d → ℂ) x.val).symm v :=
      (chartAt (Fin d → ℂ) x.val).subtypeRestr_symm_apply ⟨x⟩ hv
    have h2s : ((chartAt (Fin d → ℂ) x.val).symm v).val =
        (chartAt (Fin d → ℂ) x.val.val).symm v :=
      (chartAt (Fin d → ℂ) x.val.val).subtypeRestr_symm_apply ⟨x.val⟩ hv.1
    change chartAt (Fin d → ℂ) x.val.val (e₁.symm v).val.val = v
    rw [h1s, h2s]; exact (chartAt (Fin d → ℂ) x.val.val).right_inv hv.1.1
  rw [hev.fderiv_eq, fderiv_id]; ext _; rfl

/-- Relative smooth-singular cohomology class represented by a closed `C^∞` `k`-form `α`
vanishing on `A ⊆ M`. -/
private noncomputable def deRhamRelClass {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    (A : Set M) (α : RealCInfForm (Fin d → ℂ) M k)
    (hα_cl : realCInfExtDeriv (Fin d → ℂ) M k α = 0)
    (hα_van : ∀ y ∈ A, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
      y ∈ e.source → α.inChart e he (e y) = 0) :
    (smoothSimplexFamily (Fin d → ℂ) M).RelativeCohomology ℂ A k :=
  ((smoothSimplexFamily (Fin d → ℂ) M).relativeCochainComplex ℂ A).mkClass
    ⟨realCInfDeRhamCochainMap (Fin d → ℂ) M k α, fun σ hσ ↦
      realCInfSimplexIntegral_eq_zero_of_disjoint (C := Aᶜ) α
        (fun y hy e he hye ↦ hα_van y (not_not.mp hy) e he hye) σ
        (by simpa only [compl_compl] using hσ)⟩
    (by
      apply Subtype.ext
      change realSmoothSingularCoboundary (Fin d → ℂ) M k
        (realCInfDeRhamCochainMap (Fin d → ℂ) M k α) = 0
      rw [realSmoothSingularCoboundary_deRhamCochainMap, hα_cl, map_zero])

private lemma deRhamRelClass_eq_of_sub_eq_extDeriv {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    (A : Set M) (α β : RealCInfForm (Fin d → ℂ) M (k + 1))
    (hα_cl : realCInfExtDeriv (Fin d → ℂ) M (k + 1) α = 0)
    (hα_van : ∀ y ∈ A, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
      y ∈ e.source → α.inChart e he (e y) = 0)
    (hβ_cl : realCInfExtDeriv (Fin d → ℂ) M (k + 1) β = 0)
    (hβ_van : ∀ y ∈ A, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
      y ∈ e.source → β.inChart e he (e y) = 0)
    (η : RealCInfForm (Fin d → ℂ) M k)
    (hsub : α - β = realCInfExtDeriv (Fin d → ℂ) M k η)
    (hη_van : ∀ y ∈ A, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
      y ∈ e.source → η.inChart e he (e y) = 0) :
    deRhamRelClass A α hα_cl hα_van = deRhamRelClass A β hβ_cl hβ_van := by
  dsimp only [deRhamRelClass, SimpleCochainComplex.mkClass]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨⟨realCInfDeRhamCochainMap (Fin d → ℂ) M k η, fun σ hσ ↦
    realCInfSimplexIntegral_eq_zero_of_disjoint (C := Aᶜ) η
      (fun y hy e he hye ↦ hη_van y (not_not.mp hy) e he hye) σ
      (by simpa only [compl_compl] using hσ)⟩, ?_⟩
  apply Subtype.ext
  change realSmoothSingularCoboundary (Fin d → ℂ) M k
      (realCInfDeRhamCochainMap (Fin d → ℂ) M k η) =
    realCInfDeRhamCochainMap (Fin d → ℂ) M (k + 1) α -
      realCInfDeRhamCochainMap (Fin d → ℂ) M (k + 1) β
  rw [realSmoothSingularCoboundary_deRhamCochainMap, ← hsub, map_sub]

private lemma deRhamRelClass_pullback {d k : ℕ} {M₁ M₂ : Type u}
    [TopologicalSpace M₁] [ChartedSpace (Fin d → ℂ) M₁] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (Fin d → ℂ) M₂] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M₂]
    (f : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) M₁ M₂)
    {A₁ : Set M₁} {A₂ : Set M₂} (hmaps : Set.MapsTo f.toFun A₁ A₂)
    (α : RealCInfForm (Fin d → ℂ) M₂ k)
    (hα_cl : realCInfExtDeriv (Fin d → ℂ) M₂ k α = 0)
    (hα_van : ∀ y ∈ A₂, ∀ (e : OpenPartialHomeomorph M₂ (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M₂), y ∈ e.source → α.inChart e he (e y) = 0)
    (hpb_cl : realCInfExtDeriv (Fin d → ℂ) M₁ k (realCInfPullbackForm f k α) = 0)
    (hpb_van : ∀ y ∈ A₁, ∀ (e : OpenPartialHomeomorph M₁ (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M₁), y ∈ e.source →
        (realCInfPullbackForm f k α).inChart e he (e y) = 0) :
    ((SimplexFamilyMap.ofRealSmooth f).pullbackRelativeHom ℂ hmaps).cohom k
        (deRhamRelClass A₂ α hα_cl hα_van) =
      deRhamRelClass A₁ (realCInfPullbackForm f k α) hpb_cl hpb_van := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
  exact (realCInfSimplexIntegral_pullbackForm f σ α).symm

/-- Canonical target smooth-singular relative Thom class on an open `W : Opens U₀` relative to
`A_W ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' Z_ptsᶜ)`. -/
private noncomputable def targetRelThomClass {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (A_W : Set W)
    (hA_sub : A_W ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    (smoothSimplexFamily (Fin d → ℂ) W).RelativeCohomology ℂ A_W (2 * (p' + 1)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let Z_pts := subvarietyComplexPoints toSpecC η
  exact relativeRatToSmoothSingular (Fin d → ℂ) W A_W (2 * (p' + 1))
    ((contSimplexFamily W).relativeMono ℚ hA_sub (2 * (p' + 1))
      (SimplexFamily.contRestrictOpensRelativeEquiv ℚ W (Subtype.val ⁻¹' Z_ptsᶜ)
        (2 * (p' + 1))
        ((contSimplexFamily U₀).openPullbackRelative ℚ W (Subtype.val ⁻¹' Z_ptsᶜ)
          (2 * (p' + 1)) (subvarietySmoothThomClass (d := d) (p := p' + 1) η hη))))

private lemma targetRelThomClass_pullback_opensInclusion {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {W₁ W₂ : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)} (hW : W₁ ≤ W₂)
    {A₁ : Set W₁} {A₂ : Set W₂}
    (hmaps : Set.MapsTo (Set.inclusion hW) A₁ A₂)
    (hA₁ : A₁ ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ))
    (hA₂ : A₂ ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ((SimplexFamilyMap.ofRealSmooth
        (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hW)).pullbackRelativeHom ℂ hmaps).cohom
        (2 * (p' + 1)) (targetRelThomClass η hη W₂ A₂ hA₂) =
      targetRelThomClass η hη W₁ A₁ hA₁ := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (subvarietySmoothThomClass (d := d) (p := p' + 1) (toSpecC := toSpecC) η hη)
  dsimp only [targetRelThomClass]
  rw [← hz]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1

private lemma targetRelThomClass_mono {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    {A₁ A₂ : Set W} (hle : A₁ ⊆ A₂)
    (hA₂ : A₂ ⊆ Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    (smoothSimplexFamily (Fin d → ℂ) W).relativeMono ℂ hle (2 * (p' + 1))
        (targetRelThomClass η hη W A₂ hA₂) =
      targetRelThomClass η hη W A₁ (hle.trans hA₂) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (subvarietySmoothThomClass (d := d) (p := p' + 1) (toSpecC := toSpecC) η hη)
  dsimp only [targetRelThomClass]; rw [← hz]; rfl

private lemma localChartThomForm_deRhamRelClass_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < Φ.r₂) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U_Φ := chartOpenInSmoothLocus Φ
    let A_ε : Set U_Φ := Set.ofPred fun y : U_Φ ↦ ε < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖
    have hsub : A_ε ⊆ Subtype.val ⁻¹'
        (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
      have h0 : (Φ.toOpenPartialHomeomorph y.val.val).2 = 0 :=
        (Φ.mem_subvariety_iff y.val.val y.prop).mp hZ
      have hy' : ε < ‖(Φ.toOpenPartialHomeomorph y.val.val).2‖ := hy
      rw [h0, norm_zero] at hy'; linarith
    deRhamRelClass A_ε (localChartThomForm Φ hε0 hεr) (localChartThomForm_closed Φ hε0 hεr)
        (fun y hy e he hye ↦ localChartThomForm_vanish_of_norm_ge Φ hε0 hεr y (le_of_lt hy)
          e he hye) =
      targetRelThomClass η hη U_Φ A_ε hsub := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U_Φ A_ε hsub
  have hloc := localChartThomForm_relClass_eq Φ hε0 hεr
  dsimp only at hloc
  rw [← subvarietySmoothThomClass_restrict_chart η hη Φ] at hloc
  exact hloc

/-- **Relative Mayer–Vietoris Gluing Step on `W_new = W_prev' ⊔ V'`**:
given a closed form `Θ_new` on `W_new` vanishing on `A_mid` whose restrictions to `W_prev'` and
`V'` represent `targetRelThomClass`, and an intermediate product-ellipsoid annulus
`A_new ∩ O ⊆ A_ell ⊆ A_mid ∩ O` on `O = W_prev' ⊓ V' = Φ⁻¹(D_ov × E(a_small))`, concludes that
`deRhamRelClass A_new Θ_new = targetRelThomClass W_new A_new`! -/
private lemma gluedThomForms_relClass_eq_on_union {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC} (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (hp : p' + 1 ≤ d) {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ.r₁)
    {a_small ρ_ell : ℝ} (ha_pos : 0 < a_small) (ha_lt : a_small < Φ.r₂)
    (hρ_pos : 0 < ρ_ell) (hρ_lt : ρ_ell < a_small)
    (W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ.toOpenPartialHomeomorph.source ∧
        (Φ.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (A_new A_mid : Opens ((W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))))
    (hle : A_new ≤ A_mid)
    (hAmid_sub : (A_mid : Set (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))) ⊆
      Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ))
    (h1_ell : ∀ (y : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
      y.val ∈ (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) →
        y ∈ A_new → ρ_ell ^ 2 < complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2)
    (h2_ell : ∀ (y : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
      y.val ∈ (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) →
        ρ_ell ^ 2 < complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val).2 → y ∈ A_mid)
    (Θ_new : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * (p' + 1)))
    (hΘ_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfExtDeriv (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * (p' + 1))
        Θ_new = 0)
    (hΘ_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ y ∈ (A_mid : Set (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
        ∀ (e : OpenPartialHomeomorph
            (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
          (he : e ∈ atlas (Fin d → ℂ)
            (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
          y ∈ e.source → Θ_new.inChart e he (e y) = 0)
    (hresA : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let W_new : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η) := W_prev' ⊔ V'
      let fA : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_prev' W_new :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) le_sup_left
      ((SimplexFamilyMap.ofRealSmooth fA).pullbackRelativeHom ℂ
        (fun _ (h : _ ∈ fA.toFun ⁻¹' (A_mid : Set W_new)) ↦ h)).cohom (2 * (p' + 1))
          (deRhamRelClass (A_mid : Set W_new) Θ_new hΘ_cl hΘ_van) =
        targetRelThomClass η hη W_prev' (fA.toFun ⁻¹' (A_mid : Set W_new))
          (fun _ hy ↦ hAmid_sub hy))
    (hresB : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let W_new : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η) := W_prev' ⊔ V'
      let fB : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) V' W_new :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) le_sup_right
      ((SimplexFamilyMap.ofRealSmooth fB).pullbackRelativeHom ℂ
        (fun _ (h : _ ∈ fB.toFun ⁻¹' (A_mid : Set W_new)) ↦ h)).cohom (2 * (p' + 1))
          (deRhamRelClass (A_mid : Set W_new) Θ_new hΘ_cl hΘ_van) =
        targetRelThomClass η hη V' (fB.toFun ⁻¹' (A_mid : Set W_new))
          (fun _ hy ↦ hAmid_sub hy)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let W_new : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η) := W_prev' ⊔ V'
    deRhamRelClass (A_new : Set W_new) Θ_new hΘ_cl (fun y hy ↦ hΘ_van y (hle hy)) =
      targetRelThomClass η hη W_new (A_new : Set W_new) (fun _ hy ↦ hAmid_sub (hle hy)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  let _ := isManifold_real_infty (d - (p' + 1)) (Fin (d - (p' + 1)) → ℂ)
  intro W_new
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
    W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
    V'.isOpen.preimage continuous_subtypeVal⟩
  have hAB : U_A ⊔ U_B = ⊤ := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]; exact x.prop
  let A_ell : Set (U_A ⊓ U_B : Opens W_new) :=
    {y | ρ_ell ^ 2 < complexSqNorm (Φ.toOpenPartialHomeomorph y.val.val.val).2}
  have h1 : Subtype.val ⁻¹' (A_new : Set W_new) ⊆ A_ell :=
    fun y hy ↦ h1_ell y.val ⟨y.prop.1, y.prop.2⟩ hy
  have h2 : A_ell ⊆ Subtype.val ⁻¹' (A_mid : Set W_new) :=
    fun y hy ↦ h2_ell y.val ⟨y.prop.1, y.prop.2⟩ hy
  let E := (Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)
  let P : Opens (ULift.{u} E) :=
    ⟨{q | q.down.1 ∈ D_ov ∧ complexSqNorm q.down.2 < a_small ^ 2},
      ((hD_open.preimage continuous_fst).inter
        (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
          continuous_const)).preimage continuous_uliftDown⟩
  let A_P : Set P := {w | ρ_ell ^ 2 < complexSqNorm w.val.down.2}
  have hSubP : Subsingleton ((smoothSimplexFamily E P).RelativeCohomology ℂ A_P (2 * p' + 1)) :=
    productEllipsoidAnnulus_relativeCohomology_subsingleton.{u} (d := d) (p' := p') hD_open
      hρ_pos hρ_lt (by omega)
  let O_U : Opens U₀ := W_prev' ⊓ V'
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω_O := overlapULiftOpen.{u} Φ hp hD_open a_small
  let h_O := overlapFromULiftOpen.{u} Φ hp hD_open hD_sub ha_pos ha_lt O_U hOV_eq
  let h_O_inv := overlapToULiftOpen.{u} Φ hp hD_open a_small O_U hOV_eq
  let toOU : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens W_new) O_U :=
    opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
  let fromOU : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U (U_A ⊓ U_B : Opens W_new) :=
    opensOuterToNested (fun y ↦ Or.inl y.prop.1) (fun y ↦ ⟨y.prop.1, y.prop.2⟩)
  let ΩtoP : RealSmoothMap (Fin d → ℂ) E Ω_O P :=
    RealSmoothMap.ofULiftOpen (fun w ↦ ψ.symm w) (fun w ↦ w.prop)
      ((ψ.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn)
  let PtoΩ : RealSmoothMap E (Fin d → ℂ) P Ω_O :=
    RealSmoothMap.ofULiftOpen (fun q ↦ ψ q)
      (fun q ↦ by
        change (ψ.symm (ψ q.val.down)).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ q.val.down)).2 < _
        rw [ψ.symm_apply_apply]; exact q.prop)
      ((ψ.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn)
  let fToP : RealSmoothMap (Fin d → ℂ) E (U_A ⊓ U_B : Opens W_new) P :=
    ΩtoP.comp (h_O_inv.comp toOU)
  let gFromP : RealSmoothMap E (Fin d → ℂ) P (U_A ⊓ U_B : Opens W_new) :=
    fromOU.comp (h_O.comp PtoΩ)
  have hgf : ∀ x : (U_A ⊓ U_B : Opens W_new), gFromP.toFun (fToP.toFun x) = x := fun x ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    have h2x : PtoΩ.toFun (ΩtoP.toFun (h_O_inv.toFun (toOU.toFun x))) =
        h_O_inv.toFun (toOU.toFun x) := Subtype.ext (ULift.ext (ψ.apply_symm_apply _))
    change (h_O.toFun (PtoΩ.toFun (ΩtoP.toFun (h_O_inv.toFun (toOU.toFun x))))).val.val =
      x.val.val.val
    rw [h2x]
    have hsrc : x.val.val.val ∈ Φ.toOpenPartialHomeomorph.source := by
      have hm : x.val.val ∈ ((W_prev' ⊓ V' : Opens U₀) : Set U₀) := ⟨x.prop.1, x.prop.2⟩
      rw [hOV_eq] at hm; exact hm.1
    change Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph x.val.val.val))) =
      x.val.val.val
    rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv hsrc]
  have hf_maps : Set.MapsTo fToP.toFun A_ell A_P := fun x hx ↦ by
    change ρ_ell ^ 2 < complexSqNorm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph x.val.val.val))).2
    rw [ψ.symm_apply_apply]; exact hx
  have hg_maps : Set.MapsTo gFromP.toFun A_P A_ell := fun q hq ↦ by
    have htgt : q.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]
      refine ⟨hD_sub q.prop.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖q.val.down.2‖ ≤ Real.sqrt (complexSqNorm q.val.down.2) := norm_le_sqrt_complexSqNorm _
        _ < Real.sqrt (a_small ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg _) q.prop.2
        _ = a_small := Real.sqrt_sq ha_pos.le
        _ < Φ.r₂ := ha_lt
    change ρ_ell ^ 2 < complexSqNorm
      (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ q.val.down)))).2
    rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.right_inv htgt]; exact hq
  have hSubO : Subsingleton
      ((smoothSimplexFamily (Fin d → ℂ) (U_A ⊓ U_B : Opens W_new)).RelativeCohomology ℂ
        A_ell (2 * p' + 1)) := by
    have hcomp_id : ∀ x,
        ((SimplexFamilyMap.ofRealSmooth fToP).pullbackRelativeHom ℂ hf_maps).cohom (2 * p' + 1)
          (((SimplexFamilyMap.ofRealSmooth gFromP).pullbackRelativeHom ℂ hg_maps).cohom
            (2 * p' + 1) x) = x := fun x ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      exact congrArg z.val.val (Subtype.ext
        ((TopCat.toSSetObjEquiv (TopCat.of (U_A ⊓ U_B : Opens W_new))
          (op ⦋2 * p' + 1⦌)).injective (by ext1 t; exact hgf _)))
    exact (Function.LeftInverse.injective hcomp_id).subsingleton
  have hSubMid : Subsingleton
      (((smoothSimplexFamily (Fin d → ℂ) W_new).restrictOpens (U_A ⊓ U_B)).RelativeCohomology ℂ
        A_ell (2 * p' + 1)) :=
    (smoothRestrictOpensRelativeEquiv (U_A ⊓ U_B) A_ell (2 * p' + 1)).injective.subsingleton
  have hpull_side : ∀ (S : Opens U₀) (hS : S ≤ W_new)
      (U_S : Opens W_new) (hUS : ∀ x : U_S, x.val.val ∈ S)
      (hresS : ((SimplexFamilyMap.ofRealSmooth
          (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hS)).pullbackRelativeHom ℂ
          (fun _ (h : _ ∈ Set.inclusion hS ⁻¹' (A_mid : Set W_new)) ↦ h)).cohom (2 * (p' + 1))
            (deRhamRelClass (A_mid : Set W_new) Θ_new hΘ_cl hΘ_van) =
          targetRelThomClass η hη S (Set.inclusion hS ⁻¹' (A_mid : Set W_new))
            (fun _ hy ↦ hAmid_sub hy)),
      (smoothSimplexFamily (Fin d → ℂ) W_new).openPullbackRelative ℂ U_S
          (A_mid : Set W_new) (2 * (p' + 1))
          (deRhamRelClass (A_mid : Set W_new) Θ_new hΘ_cl hΘ_van) =
        (smoothSimplexFamily (Fin d → ℂ) W_new).openPullbackRelative ℂ U_S
          (A_mid : Set W_new) (2 * (p' + 1))
          (targetRelThomClass η hη W_new (A_mid : Set W_new) hAmid_sub) := by
    intro S hS U_S hUS hresS
    apply (smoothRestrictOpensRelativeEquiv U_S (Subtype.val ⁻¹' (A_mid : Set W_new))
      (2 * (p' + 1))).injective
    let eS_to : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_S S := opensNestedToOuter hUS
    have hmaps_eS : Set.MapsTo (SimplexFamilyMap.ofRealSmooth eS_to).toFun
        (Subtype.val ⁻¹' (A_mid : Set W_new))
        (Set.inclusion hS ⁻¹' (A_mid : Set W_new)) := fun _ h ↦ h
    have hfac : ∀ τ : (smoothSimplexFamily (Fin d → ℂ) W_new).RelativeCohomology ℂ
        (A_mid : Set W_new) (2 * (p' + 1)),
        smoothRestrictOpensRelativeEquiv U_S (Subtype.val ⁻¹' (A_mid : Set W_new)) (2 * (p' + 1))
          ((smoothSimplexFamily (Fin d → ℂ) W_new).openPullbackRelative ℂ U_S
            (A_mid : Set W_new) (2 * (p' + 1)) τ) =
        ((SimplexFamilyMap.ofRealSmooth eS_to).pullbackRelativeHom ℂ hmaps_eS).cohom (2 * (p' + 1))
          (((SimplexFamilyMap.ofRealSmooth
            (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hS)).pullbackRelativeHom ℂ
            (fun _ (h : _ ∈ Set.inclusion hS ⁻¹' (A_mid : Set W_new)) ↦ h)).cohom
            (2 * (p' + 1)) τ) := fun τ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
    have htr := targetRelThomClass_pullback_opensInclusion η hη hS
      (fun _ (h : _ ∈ Set.inclusion hS ⁻¹' (A_mid : Set W_new)) ↦ h)
      (fun _ hy ↦ hAmid_sub hy) hAmid_sub
    rw [hfac, hfac, hresS]
    exact congrArg _ htr.symm
  have hUA_eq := hpull_side W_prev' le_sup_left U_A (fun x ↦ x.prop) hresA
  have hUB_eq := hpull_side V' le_sup_right U_B (fun x ↦ x.prop) hresB
  have hmv := relativeOpenMV_mono_eq_of_factor_zero (smoothSimplexFamily (Fin d → ℂ) W_new) ℂ hAB
    hle (2 * p' + 1) A_ell h1 h2 hUA_eq hUB_eq
  change (smoothSimplexFamily (Fin d → ℂ) W_new).relativeMono ℂ hle (2 * (p' + 1)) _ =
    (smoothSimplexFamily (Fin d → ℂ) W_new).relativeMono ℂ hle (2 * (p' + 1)) _ at hmv
  have h1_mono : (smoothSimplexFamily (Fin d → ℂ) W_new).relativeMono ℂ hle (2 * (p' + 1))
      (deRhamRelClass (A_mid : Set W_new) Θ_new hΘ_cl hΘ_van) =
      deRhamRelClass (A_new : Set W_new) Θ_new hΘ_cl (fun y hy ↦ hΘ_van y (hle hy)) := rfl
  rw [h1_mono, targetRelThomClass_mono η hη W_new hle hAmid_sub] at hmv
  exact hmv

open Classical in
/-- Smoothness, support, and partition-of-unity properties of the inductive weights
`w_new = Fin.snoc (ρ_A * w_prev) ρ_B` on `W_new = W_prev' ⊔ V'`. -/
private lemma gluedThomForms_step_weights {d m : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    [T2Space M] {W_prev W_prev' V' : Opens M} (hW'_le : W_prev' ≤ W_prev)
    {U_chart : Fin (m + 1) → Opens M} (hV'_le : V' ≤ U_chart (Fin.last m))
    (w_prev : Fin m → W_prev → ℝ)
    (hwprev_cd : ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_prev, ContDiffOn ℝ ∞ (w_prev i ∘ e.symm) e.target)
    (hwprev_supp : ∀ i, tsupport (w_prev i) ⊆ Subtype.val ⁻¹' (U_chart i.castSucc : Set M))
    (hwprev_sum : ∀ x : W_prev, ∑ i : Fin m, w_prev i x = 1)
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens M) → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' : Set M))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' : Set M))
    (hρ_sum : ∀ x : (W_prev' ⊔ V' : Opens M), ρ_A x + ρ_B x = 1) :
    let W_new : Opens M := W_prev' ⊔ V'
    let w_cast : Fin m → W_new → ℝ := fun i x ↦
      if hx : x.val ∈ W_prev' then ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ else 0
    let w_new : Fin (m + 1) → W_new → ℝ := Fin.snoc w_cast ρ_B
    (∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_new, ContDiffOn ℝ ∞ (w_new i ∘ e.symm) e.target) ∧
    (∀ i, tsupport (w_new i) ⊆ Subtype.val ⁻¹' (U_chart i : Set M)) ∧
    (∀ x : W_new, ∑ i : Fin (m + 1), w_new i x = 1) := by
  intro W_new w_cast w_new
  let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set M),
    W_prev'.isOpen.preimage continuous_subtypeVal⟩
  have hwcast_cd : ∀ (i : Fin m), ∀ e ∈ atlas (Fin d → ℂ) W_new,
      ContDiffOn ℝ ∞ (w_cast i ∘ e.symm) e.target := fun i e he y hy ↦ by
    by_cases hyA : e.symm y ∈ tsupport ρ_A
    · have hyW' : (e.symm y).val ∈ W_prev' := hρA_supp hyA
      let yP : W_prev := ⟨(e.symm y).val, hW'_le hyW'⟩
      let eP := chartAt (Fin d → ℂ) yP
      let eM := chartAt (Fin d → ℂ) (e.symm y).val
      have htr_cd : ContDiffAt ℝ ∞ (eM ∘ (Subtype.val : W_new → M) ∘ e.symm) y := by
        have h1 : ContDiffOn ℝ ∞ (eM ∘ (Subtype.val : W_new → M) ∘ e.symm)
            (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' eM.source)) :=
          (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_new).contDiffOn_inCharts he
            (chart_mem_atlas _ (e.symm y).val)
        exact h1.contDiffAt ((e.isOpen_inter_preimage_symm (eM.open_source.preimage
          continuous_subtypeVal)).mem_nhds ⟨hy, mem_chart_source _ _⟩)
      have hwp_cd : ContDiffAt ℝ ∞ (w_prev i ∘ eP.symm) (eM (e.symm y).val) :=
        (hwprev_cd i eP (chart_mem_atlas _ yP)).contDiffAt
          (eP.open_target.mem_nhds (eP.map_source (mem_chart_source _ yP)))
      have hρ_cd : ContDiffAt ℝ ∞ (ρ_A ∘ e.symm) y :=
        (hρA_cd e he).contDiffAt (e.open_target.mem_nhds hy)
      have hev : (w_cast i ∘ e.symm) =ᶠ[𝓝 y]
          fun v ↦ (ρ_A ∘ e.symm) v * (w_prev i ∘ eP.symm) (eM (e.symm v).val) := by
        let U_loc : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' ((U_A : Set W_new) ∩
          Subtype.val ⁻¹' eM.source)
        have hU : IsOpen U_loc := e.isOpen_inter_preimage_symm (U_A.isOpen.inter
          (eM.open_source.preimage continuous_subtypeVal))
        filter_upwards [hU.mem_nhds ⟨hy, hyW', mem_chart_source _ _⟩] with v hv
        have hvW : (e.symm v).val ∈ W_prev' := hv.2.1
        change (if hx : (e.symm v).val ∈ W_prev' then
          ρ_A (e.symm v) * w_prev i ⟨(e.symm v).val, hW'_le hx⟩ else 0) = _
        simp only [hvW, ↓reduceDIte]
        congr 1; congr 1
        apply Subtype.ext
        have hvP_src : (⟨(e.symm v).val, hW'_le hvW⟩ : W_prev) ∈ eP.source := by
          change (⟨(e.symm v).val, hW'_le hvW⟩ : W_prev) ∈ (eM.subtypeRestr ⟨yP⟩).source
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hv.2.2
        have hsymP := eM.subtypeRestr_symm_apply ⟨yP⟩ (eP.map_source hvP_src)
        have hpt_eP : eP ⟨(e.symm v).val, hW'_le hvW⟩ = eM (e.symm v).val := rfl
        change (e.symm v).val = (Subtype.val ∘ (eM.subtypeRestr ⟨yP⟩).symm) (eM (e.symm v).val)
        rw [← hpt_eP, hsymP, hpt_eP, eM.left_inv hv.2.2]
      exact ((hρ_cd.mul (hwp_cd.comp y htr_cd)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport ρ_A)ᶜ) :=
        e.isOpen_inter_preimage_symm (isClosed_tsupport ρ_A).isOpen_compl
      have hev0 : (w_cast i ∘ e.symm) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hy, hyA⟩] with v hv
        dsimp only [Function.comp_apply, w_cast]
        split_ifs
        · rw [image_eq_zero_of_notMem_tsupport hv.2, zero_mul]
        · rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev0).contDiffWithinAt
  have hwcast_supp : ∀ i : Fin m, tsupport (w_cast i) ⊆
      Subtype.val ⁻¹' (U_chart i.castSucc : Set M) := fun i x hx ↦ by
    have hx_ρA : x ∈ tsupport ρ_A := closure_mono (fun y hy ↦ by
      rw [Function.mem_support] at hy; dsimp only [w_cast] at hy
      split_ifs at hy
      · exact left_ne_zero_of_mul hy
      · exact (hy rfl).elim) hx
    have hxW' : x.val ∈ W_prev' := hρA_supp hx_ρA
    have hx_wp : (⟨x.val, hW'_le hxW'⟩ : W_prev) ∈ tsupport (w_prev i) := by
      by_contra hnot
      let O_not : Set W_new := (U_A : Set W_new) ∩
        (fun t : W_new ↦ t.val) ⁻¹' (Subtype.val '' (tsupport (w_prev i))ᶜ)
      have hopen : IsOpen O_not :=
        U_A.isOpen.inter ((W_prev.isOpen.isOpenMap_subtypeVal _
          (isClosed_tsupport (w_prev i)).isOpen_compl).preimage continuous_subtypeVal)
      have hx_in : x ∈ O_not := ⟨hxW', ⟨⟨x.val, hW'_le hxW'⟩, hnot, rfl⟩⟩
      have hdisj : Disjoint O_not (Function.support (w_cast i)) :=
        Set.disjoint_left.mpr fun t ht hsupp ↦ by
          obtain ⟨u, hu_not, hu_eq⟩ := ht.2
          have htW' : t.val ∈ W_prev' := ht.1
          have h0 : w_prev i ⟨t.val, hW'_le htW'⟩ = 0 := by
            have hEqP : (⟨t.val, hW'_le htW'⟩ : W_prev) = u := Subtype.ext hu_eq.symm
            rw [hEqP]; exact image_eq_zero_of_notMem_tsupport hu_not
          rw [Function.mem_support] at hsupp; dsimp only [w_cast] at hsupp
          simp only [htW', ↓reduceDIte, h0, mul_zero, ne_eq, not_true_eq_false] at hsupp
      exact (mem_closure_iff_nhds.mp hx O_not (hopen.mem_nhds hx_in)).ne_empty
        (Set.disjoint_iff_inter_eq_empty.mp hdisj)
    exact hwprev_supp i hx_wp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [w_new, Fin.snoc_last] using hρB_cd
    · simpa only [w_new, Fin.snoc_castSucc] using hwcast_cd j
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [w_new, Fin.snoc_last] using hρB_supp.trans fun _ hx ↦ hV'_le hx
    · simpa only [w_new, Fin.snoc_castSucc] using hwcast_supp j
  · intro x
    rw [Fin.sum_univ_castSucc]
    simp only [w_new, Fin.snoc_castSucc, Fin.snoc_last]
    by_cases hx : x.val ∈ W_prev'
    · have hcast : ∀ i : Fin m, w_cast i x = ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ := fun i ↦ by
        dsimp only [w_cast]; simp only [hx, ↓reduceDIte]
      simp_rw [hcast, ← Finset.mul_sum, hwprev_sum ⟨x.val, hW'_le hx⟩, mul_one]
      exact hρ_sum x
    · have hρA0 : ρ_A x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hρA_supp h))
      have hcast0 : ∀ i : Fin m, w_cast i x = 0 := fun i ↦ by
        dsimp only [w_cast]; simp only [hx, ↓reduceDIte]
      simp_rw [hcast0, Finset.sum_const_zero, zero_add]
      linarith [hρ_sum x]

/-- Overlap `d ρ_B ∧ η_O` norm bound `O(ε^{1 - 2(p'+1)})` on any compact subset `K_O` of a chart
target `eW.target` lying in `U_A ⊓ U_B`. -/
private lemma gluedThomForms_step_overlap_bound {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ_last : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ_last.r₁)
    {a_small ε₀_new C_prim C_fib M_cyl : ℝ} (ha_pos : 0 < a_small) (ha_lt : a_small < Φ_last.r₂)
    (hCprim_pos : 0 < C_prim) (hCfib_pos : 0 < C_fib) (hMcyl_nn : 0 ≤ M_cyl)
    (W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ_last.toOpenPartialHomeomorph.source ∧
        (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (ρ_B : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hρB_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (eW : OpenPartialHomeomorph
      (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
    (heW : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      eW ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    {K_O : Set (Fin d → ℂ)} (hKO_comp : IsCompact K_O) (hKO_sub : K_O ⊆ eW.target)
    (hKO_O : ∀ x ∈ K_O,
      (eW.symm x).val ∈ (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (η_OU : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_new →
        RealCInfForm (Fin d → ℂ)
          (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * p' + 1))
    (hη_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
      let ψ := finSplitEquiv d (p' + 1) hp
      let O_U : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η) := W_prev' ⊓ V'
      let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
      let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) (w : Fin d → ℂ) (hw : w ∈ K_O),
        let u_w := (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).1
        let v_w := (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).2
        have hmem : ULift.up (ψ (u_w, v_w)) ∈ Ω_O := by
          have hO : (eW.symm w).val ∈ (O_U : Set _) := hKO_O w hw
          rw [hOV_eq] at hO
          change (ψ.symm (ψ (u_w, v_w))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u_w, v_w))).2 < _
          rw [ψ.symm_apply_apply]; exact ⟨hO.2.1, hO.2.2⟩
        let q : Ω_O := ⟨ULift.up (ψ (u_w, v_w)), hmem⟩
        ‖(realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
          (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
          C_prim * (C_fib * ε) * (M_cyl * ε ^ (-(2 * (p' + 1) : ℤ)))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
      W_prev'.isOpen.preimage continuous_subtypeVal⟩
    let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
      V'.isOpen.preimage continuous_subtypeVal⟩
    let incO : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens W_new)
        (W_prev' ⊓ V' : Opens U₀) := opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
    ∃ C_O ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) (x : Fin d → ℂ) (hx : x ∈ K_O),
      let xO : (U_A ⊓ U_B : Opens W_new) := ⟨eW.symm x, (hKO_O x hx).1, (hKO_O x hx).2⟩
      let eO := chartAt (Fin d → ℂ) xO
      ‖altDomCast (by omega : (0 + 1) + (2 * p' + 1) = 2 * (p' + 1))
        (altWedge
          (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
            (ρ_B (eW.symm y) : ℂ)) x)
          (((realCInfPullbackForm incO (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
              eO (chart_mem_atlas _ xO) (eO xO)).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) x)))‖ ≤
        C_O * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro U₀ W_new U_A U_B incO
  let O_U : Opens U₀ := W_prev' ⊓ V'
  let ψ := finSplitEquiv d (p' + 1) hp
  let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
  let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
  let h_O_inv := overlapToULiftOpen.{u} Φ_last hp hD_open a_small O_U hOV_eq
  have hloc_O : ∀ x ∈ K_O, ∃ r > 0, Metric.closedBall x r ⊆ eW.target ∧
      ∃ C_x ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) (w : Fin d → ℂ)
        (_hw : w ∈ Metric.closedBall x r) (hwO : w ∈ K_O),
        let xO : (U_A ⊓ U_B : Opens W_new) := ⟨eW.symm w, (hKO_O w hwO).1, (hKO_O w hwO).2⟩
        let eO := chartAt (Fin d → ℂ) xO
        ‖altDomCast (by omega : (0 + 1) + (2 * p' + 1) = 2 * (p' + 1))
          (altWedge
            (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
              (ρ_B (eW.symm y) : ℂ)) w)
            (((realCInfPullbackForm incO (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
                eO (chart_mem_atlas _ xO) (eO xO)).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) w)))‖ ≤
          C_x * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
    intro x hx
    let U_loc : Set (Fin d → ℂ) :=
      eW.target ∩ eW.symm ⁻¹' ((U_A ⊓ U_B : Opens W_new) : Set W_new)
    have hU_open : IsOpen U_loc :=
      eW.isOpen_inter_preimage_symm (U_A ⊓ U_B : Opens W_new).isOpen
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x
      ⟨hKO_sub hx, (hKO_O x hx).1, (hKO_O x hx).2⟩
    let r : ℝ := r₀ / 2
    have hcb : Metric.closedBall x r ⊆ U_loc :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    let φ_Ω : (Fin d → ℂ) → (Fin d → ℂ) :=
      fun w ↦ ψ (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val)
    have hφ_cd : ContDiffOn ℝ ∞ φ_Ω U_loc := by
      intro w hw
      let xO : (U_A ⊓ U_B : Opens W_new) := ⟨eW.symm w, hw.2⟩
      let q : Ω_O := h_O_inv.toFun (incO.toFun xO)
      have h1 := (h_O_inv.comp incO).contDiffOn_inCharts (chart_mem_atlas _ xO)
        (chart_mem_atlas _ q)
      have h2 := realChartTransition_contDiffOn heW (chart_mem_atlas _ xO.val)
      have h3 : ContDiffAt ℝ ∞ ((chartAt (Fin d → ℂ) xO.val) ∘ eW.symm) w :=
        h2.contDiffAt ((eW.symm.trans (chartAt (Fin d → ℂ) xO.val)).open_source.mem_nhds
          ⟨hw.1, by exact mem_chart_source (Fin d → ℂ) xO.val⟩)
      have h4 : ContDiffAt ℝ ∞
          ((chartAt (Fin d → ℂ) q) ∘ (h_O_inv.comp incO).toFun ∘ (chartAt (Fin d → ℂ) xO).symm)
          (chartAt (Fin d → ℂ) xO xO) :=
        h1.contDiffAt ((chartAt (Fin d → ℂ) xO).isOpen_inter_preimage_symm
          ((chartAt (Fin d → ℂ) q).open_source.preimage (h_O_inv.comp incO).continuous)
          |>.mem_nhds ⟨(chartAt _ xO).map_source (mem_chart_source _ xO), by
            change (h_O_inv.comp incO).toFun
              ((chartAt (Fin d → ℂ) xO).symm (chartAt (Fin d → ℂ) xO xO)) ∈
              (chartAt (Fin d → ℂ) q).source
            rw [(chartAt (Fin d → ℂ) xO).left_inv (mem_chart_source _ xO)]
            exact mem_chart_source _ q⟩)
      have hev : φ_Ω =ᶠ[𝓝 w]
          (((chartAt (Fin d → ℂ) q) ∘ (h_O_inv.comp incO).toFun ∘ (chartAt (Fin d → ℂ) xO).symm) ∘
            ((chartAt (Fin d → ℂ) xO.val) ∘ eW.symm)) := by
        filter_upwards [(eW.isOpen_inter_preimage_symm
          ((U_A ⊓ U_B : Opens W_new).isOpen.inter
            (chartAt (Fin d → ℂ) xO.val).open_source)).mem_nhds
          ⟨hw.1, hw.2, mem_chart_source (Fin d → ℂ) xO.val⟩] with v hv
        have hv22 : eW.symm v ∈ (chartAt (Fin d → ℂ) xO.val).source := hv.2.2
        have hvO : (⟨eW.symm v, hv.2.1⟩ : (U_A ⊓ U_B : Opens W_new)) ∈
            (chartAt (Fin d → ℂ) xO).source := by
          change (⟨eW.symm v, hv.2.1⟩ : (U_A ⊓ U_B : Opens W_new)) ∈
            ((chartAt (Fin d → ℂ) xO.val).subtypeRestr ⟨xO⟩).source
          rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hv22
        have hsym : (chartAt (Fin d → ℂ) xO).symm (chartAt (Fin d → ℂ) xO.val (eW.symm v)) =
            ⟨eW.symm v, hv.2.1⟩ := by
          apply Subtype.ext
          have htgt := (chartAt (Fin d → ℂ) xO).map_source hvO
          have hpt_v : chartAt (Fin d → ℂ) xO ⟨eW.symm v, hv.2.1⟩ =
              chartAt (Fin d → ℂ) xO.val (eW.symm v) := rfl
          change (Subtype.val ∘ ((chartAt (Fin d → ℂ) xO.val).subtypeRestr ⟨xO⟩).symm)
            (chartAt (Fin d → ℂ) xO.val (eW.symm v)) = eW.symm v
          rw [← hpt_v, (chartAt (Fin d → ℂ) xO.val).subtypeRestr_symm_apply ⟨xO⟩ htgt, hpt_v,
            (chartAt (Fin d → ℂ) xO.val).left_inv hv22]
        change ψ (Φ_last.toOpenPartialHomeomorph (eW.symm v).val.val) =
          ((h_O_inv.comp incO).toFun
            ((chartAt (Fin d → ℂ) xO).symm (chartAt (Fin d → ℂ) xO.val (eW.symm v)))).val.down
        rw [hsym]; rfl
      exact ((h4.comp w h3).congr_of_eventuallyEq hev).contDiffWithinAt
    have hDφ_cd : ContDiffOn ℝ ∞ (fderiv ℝ φ_Ω) U_loc :=
      hφ_cd.fderiv_of_isOpen hU_open (by simp)
    obtain ⟨B_d, hBd⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      ((hDφ_cd.continuousOn.mono hcb).norm)
    let c0 := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Fin d → ℂ) ℂ (Fin 0)
      ).toContinuousLinearMap
    have hgρ_cd : ContDiffOn ℝ ∞
        (fun y ↦ c0 (Complex.ofRealCLM ((ρ_B ∘ eW.symm) y))) eW.target :=
      (c0.comp Complex.ofRealCLM).contDiff.comp_contDiffOn (hρB_cd eW heW)
    have hDgρ_cd : ContDiffOn ℝ ∞
        (fderiv ℝ (fun y ↦ c0 (Complex.ofRealCLM ((ρ_B ∘ eW.symm) y)))) eW.target :=
      hgρ_cd.fderiv_of_isOpen eW.open_target (by simp)
    have hdρ_cont : ContinuousOn
        (fun y ↦ ‖extDeriv (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ)
          (Fin 0) (ρ_B (eW.symm z) : ℂ)) y‖) (Metric.closedBall x r) :=
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin d → ℂ) ℂ (n := 0)
        ).continuous.comp_continuousOn
        (hDgρ_cd.continuousOn.mono (hcb.trans Set.inter_subset_left))).norm
    obtain ⟨B_ρ, hBρ⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hdρ_cont
    let L_d : ℝ := max B_d 0
    let L_ρ : ℝ := max B_ρ 0
    have hLd_nn : 0 ≤ L_d := le_max_right _ _
    have hLρ_nn : 0 ≤ L_ρ := le_max_right _ _
    let C_w : ℝ := (Fintype.card (Equiv.Perm.ModSumCongr (Fin (0 + 1)) (Fin (2 * p' + 1))) : ℝ)
    refine ⟨r, half_pos hr₀_pos, hcb.trans Set.inter_subset_left,
      C_w * L_ρ * (C_prim * C_fib * M_cyl * L_d ^ (2 * p' + 1)), by positivity,
      fun ε hε0 hεlt w hw hwO ↦ ?_⟩
    intro xO eO
    let q : Ω_O := h_O_inv.toFun (incO.toFun xO)
    have hη_via_Ω : ((realCInfPullbackForm incO (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
        eO (chart_mem_atlas _ xO) (eO xO)).compContinuousLinearMap
          (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) w) =
        ((realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
          (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down).compContinuousLinearMap
          (fderiv ℝ φ_Ω w) := by
      have hpb_id : realCInfPullbackForm incO (2 * p' + 1) (η_OU ε hε0 hεlt) =
          realCInfPullbackForm (h_O_inv.comp incO) (2 * p' + 1)
            (realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)) := by
        rw [← realCInfPullbackForm_comp]
        have hmap : incO = h_O.comp (h_O_inv.comp incO) := by
          apply RealSmoothMap.ext; intro t
          have hsrc : t.val.val.val ∈ Φ_last.toOpenPartialHomeomorph.source := hV'_le_Φ t.prop.2
          apply Subtype.ext; apply Subtype.ext
          change t.val.val.val = Φ_last.toOpenPartialHomeomorph.symm
            (ψ.symm (ψ (Φ_last.toOpenPartialHomeomorph t.val.val.val)))
          rw [ψ.symm_apply_apply, Φ_last.toOpenPartialHomeomorph.left_inv hsrc]
        conv_lhs => rw [hmap]
      rw [hpb_id]
      have hxtgt : eO xO ∈ eO.target := eO.map_source (mem_chart_source _ xO)
      have hq_src :
          (h_O_inv.comp incO).toFun (eO.symm (eO xO)) ∈ (chartAt (Fin d → ℂ) q).source := by
        rw [eO.left_inv (mem_chart_source _ xO)]; exact mem_chart_source _ q
      rw [realCInfPullbackForm_inChart_of_mem (h_O_inv.comp incO) _ (chart_mem_atlas _ xO)
        (chart_mem_atlas _ q) hxtgt hq_src, eO.left_inv (mem_chart_source _ xO)]
      have hfd_eq : fderiv ℝ φ_Ω w =
          (fderiv ℝ (chartAt (Fin d → ℂ) q ∘ (h_O_inv.comp incO).toFun ∘ eO.symm)
            (eO xO)).comp (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) w) := by
        have hd1 : DifferentiableAt ℝ
            (chartAt (Fin d → ℂ) q ∘ (h_O_inv.comp incO).toFun ∘ eO.symm) (eO xO) :=
          (((h_O_inv.comp incO).contDiffOn_inCharts (chart_mem_atlas _ xO)
            (chart_mem_atlas _ q)).contDiffAt ((eO.isOpen_inter_preimage_symm
              ((chartAt _ q).open_source.preimage (h_O_inv.comp incO).continuous)
            ).mem_nhds ⟨hxtgt, hq_src⟩)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) w :=
          ((realChartTransition_contDiffOn heW (chart_mem_atlas _ xO.val)).contDiffAt
            ((eW.symm.trans (chartAt _ xO.val)).open_source.mem_nhds
              ⟨(hcb hw).1, by exact mem_chart_source (Fin d → ℂ) xO.val⟩)).differentiableAt
            (by simp)
        have hev : φ_Ω =ᶠ[𝓝 w]
            ((chartAt (Fin d → ℂ) q ∘ (h_O_inv.comp incO).toFun ∘ eO.symm) ∘
              (chartAt (Fin d → ℂ) xO.val ∘ eW.symm)) := by
          filter_upwards [(eW.isOpen_inter_preimage_symm
            ((U_A ⊓ U_B : Opens W_new).isOpen.inter
              (chartAt (Fin d → ℂ) xO.val).open_source)).mem_nhds
            ⟨(hcb hw).1, (hcb hw).2, mem_chart_source (Fin d → ℂ) xO.val⟩] with v hv
          have hv22 : eW.symm v ∈ (chartAt (Fin d → ℂ) xO.val).source := hv.2.2
          have hvO : (⟨eW.symm v, hv.2.1⟩ : (U_A ⊓ U_B : Opens W_new)) ∈ eO.source := by
            change (⟨eW.symm v, hv.2.1⟩ : (U_A ⊓ U_B : Opens W_new)) ∈
              ((chartAt (Fin d → ℂ) xO.val).subtypeRestr ⟨xO⟩).source
            rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hv22
          have hsym : eO.symm (chartAt (Fin d → ℂ) xO.val (eW.symm v)) =
              ⟨eW.symm v, hv.2.1⟩ := by
            apply Subtype.ext
            have hpt_v : eO ⟨eW.symm v, hv.2.1⟩ = chartAt (Fin d → ℂ) xO.val (eW.symm v) := rfl
            change (Subtype.val ∘ ((chartAt (Fin d → ℂ) xO.val).subtypeRestr ⟨xO⟩).symm)
              (chartAt (Fin d → ℂ) xO.val (eW.symm v)) = eW.symm v
            rw [← hpt_v, (chartAt (Fin d → ℂ) xO.val).subtypeRestr_symm_apply ⟨xO⟩
              (eO.map_source hvO), hpt_v, (chartAt (Fin d → ℂ) xO.val).left_inv hv22]
          change ψ (Φ_last.toOpenPartialHomeomorph (eW.symm v).val.val) =
            ((h_O_inv.comp incO).toFun (eO.symm (chartAt (Fin d → ℂ) xO.val (eW.symm v)))).val.down
          rw [hsym]; rfl
        have hpt_w : (chartAt (Fin d → ℂ) xO.val ∘ eW.symm) w = eO xO := rfl
        rw [hev.fderiv_eq, fderiv_comp w (by rwa [hpt_w]) hd2, hpt_w]
      rw [hfd_eq]; ext _; rfl
    rw [hη_via_Ω]
    have hη_norm : ‖(realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
        (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
        C_prim * C_fib * M_cyl * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
      have hzp : ε * ε ^ (-(2 * (p' + 1) : ℤ)) = ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hε0.ne', zpow_one]
      have hb := hη_bd ε hε0 hεlt w hwO
      have hq_eq : q = ⟨ULift.up (ψ ((Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).1,
          (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).2)), by
          have hO : (eW.symm w).val ∈ (O_U : Set _) := hKO_O w hwO
          rw [hOV_eq] at hO
          change (ψ.symm (ψ _)).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ _)).2 < _
          rw [ψ.symm_apply_apply]; exact ⟨hO.2.1, hO.2.2⟩⟩ := Subtype.ext (ULift.ext rfl)
      rw [hq_eq]
      exact hb.trans_eq (by
        calc C_prim * (C_fib * ε) * (M_cyl * ε ^ (-(2 * (p' + 1) : ℤ)))
            = C_prim * C_fib * M_cyl * (ε * ε ^ (-(2 * (p' + 1) : ℤ))) := by ring
          _ = C_prim * C_fib * M_cyl * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by rw [hzp])
    have hfd_le : ‖fderiv ℝ φ_Ω w‖ ≤ L_d :=
      (le_abs_self _).trans ((hBd w hw).trans (le_max_left _ _))
    have hcomp_le : ‖((realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
        (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down).compContinuousLinearMap
        (fderiv ℝ φ_Ω w)‖ ≤
        C_prim * C_fib * M_cyl * L_d ^ (2 * p' + 1) * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
      rw [ContinuousAlternatingMap.opNorm_le_iff (by positivity)]
      intro vs
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖((realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
              (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down) (fderiv ℝ φ_Ω w ∘ vs)‖
          ≤ ‖(realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
              (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ *
              ∏ i : Fin (2 * p' + 1), ‖fderiv ℝ φ_Ω w (vs i)‖ :=
            ContinuousAlternatingMap.le_opNorm _ _
        _ ≤ (C_prim * C_fib * M_cyl * ε ^ (1 - (2 * (p' + 1) : ℤ))) *
              ∏ i : Fin (2 * p' + 1), (L_d * ‖vs i‖) :=
            mul_le_mul hη_norm (by
              gcongr with i _
              exact (fderiv ℝ φ_Ω w).le_opNorm (vs i) |>.trans
                (mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _)))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = C_prim * C_fib * M_cyl * L_d ^ (2 * p' + 1) * ε ^ (1 - (2 * (p' + 1) : ℤ)) *
              ∏ i : Fin (2 * p' + 1), ‖vs i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
    have hdρ_le : ‖extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ)
        (Fin 0) (ρ_B (eW.symm y) : ℂ)) w‖ ≤ L_ρ :=
      (le_abs_self _).trans ((hBρ w hw).trans (le_max_left _ _))
    have hcast_norm : ∀ (ξ : (Fin d → ℂ) [⋀^Fin ((0 + 1) + (2 * p' + 1))]→L[ℝ] ℂ),
        ‖altDomCast (by omega : (0 + 1) + (2 * p' + 1) = 2 * (p' + 1)) ξ‖ ≤ ‖ξ‖ := fun ξ ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg ξ)]
      intro vs
      change ‖ξ (vs ∘ finCongr _)‖ ≤ _
      refine (ξ.le_opNorm _).trans_eq ?_
      congr 1
      exact Fintype.prod_equiv (finCongr (by omega : (0 + 1) + (2 * p' + 1) = 2 * (p' + 1)))
        _ _ fun _ ↦ rfl
    calc ‖altDomCast _ (altWedge _ _)‖
        ≤ ‖altWedge _ _‖ := hcast_norm _
      _ ≤ C_w * ‖extDeriv _ w‖ * ‖_‖ := altWedge_norm_le _ _
      _ ≤ C_w * L_ρ * (C_prim * C_fib * M_cyl * L_d ^ (2 * p' + 1) *
            ε ^ (1 - (2 * (p' + 1) : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdρ_le (by positivity)) hcomp_le
            (norm_nonneg _) (by positivity)
      _ = C_w * L_ρ * (C_prim * C_fib * M_cyl * L_d ^ (2 * p' + 1)) *
            ε ^ (1 - (2 * (p' + 1) : ℤ)) := by ring
  classical
  choose r hr_pos _ C_x hCx_nn hCx using hloc_O
  obtain ⟨t, ht⟩ := hKO_comp.elim_finite_subcover
    (fun x : K_O ↦ Metric.ball x.val (r x.val x.prop))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  refine ⟨∑ x ∈ t, C_x x.val x.prop, Finset.sum_nonneg fun x _ ↦ hCx_nn x.val x.prop,
    fun ε hε0 hεlt w hwO ↦ ?_⟩
  have hmem := ht hwO; simp only [Set.mem_iUnion] at hmem
  obtain ⟨x₀, hx₀t, hw_ball⟩ := hmem
  exact (hCx x₀.val x₀.prop ε hε0 hεlt w (Metric.ball_subset_closedBall hw_ball) hwO).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun x _ ↦ hCx_nn x.val x.prop) hx₀t) (zpow_nonneg hε0.le _))

open Classical in
/-- Pointwise chart identity matching `∑_i w_new i · θ_i` with
`ρ_A · (∑_{i < m} w_prev i · θ_i) + ρ_B · θ_last` on `W_new = W_prev' ⊔ V'`. -/
private lemma gluedThomForms_step_main_split {X : Scheme.{u}} {d p' m : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X}
    (Φ : Fin (m + 1) → Σ z : ComplexPoints toSpecC,
      HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le : V' ≤ chartOpenInSmoothLocus (Φ (Fin.last m)).2)
    (w_prev : Fin m → W_prev → ℝ)
    (hwprev_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_prev, ContDiffOn ℝ ∞ (w_prev i ∘ e.symm) e.target)
    (hwprev_supp : ∀ i, tsupport (w_prev i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set _))
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hρA_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' : Set _))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' : Set _))
    (w_new : Fin (m + 1) →
      (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hwnew_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (w_new i ∘ e.symm) e.target)
    (hwnew_supp : ∀ i, tsupport (w_new i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hw_last : ∀ x, w_new (Fin.last m) x = ρ_B x)
    (hw_cast : ∀ (i : Fin m) x, w_new i.castSucc x =
      if hx : x.val ∈ W_prev' then ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ else 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ∀ i, ε < (Φ i).2.r₂)
    (eW : OpenPartialHomeomorph
      (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
    (heW : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      eW ∈ atlas (Fin d → ℂ)
        (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    {x : Fin d → ℂ} (hxtgt : x ∈ eW.target) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
      W_prev'.isOpen.preimage continuous_subtypeVal⟩
    let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
      V'.isOpen.preimage continuous_subtypeVal⟩
    let incUA : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_A W_prev :=
      opensNestedToOuter (fun t ↦ hW'_le t.prop)
    let incUB : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_B
        (chartOpenInSmoothLocus (Φ (Fin.last m)).2) :=
      opensNestedToOuter (fun t ↦ hV'_le t.prop)
    (∑ i : Fin (m + 1),
      extendByZeroToM (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 : Set U₀),
        (chartOpenInSmoothLocus (Φ i).2).isOpen.preimage continuous_subtypeVal⟩)
        (w_new i) (hwnew_cd i) (hwnew_supp i)
        (realCInfPullbackForm (opensToChartOpenMap (Φ i).2 W_new _ Set.Subset.rfl) (2 * (p' + 1))
          (localChartThomForm (Φ i).2 hε0 (hεr i)))).inChart eW heW x =
      (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp
        (realCInfPullbackForm incUA (2 * (p' + 1))
          (∑ i : Fin m,
            extendByZeroToM
              (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
                (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩)
              (w_prev i) (hwprev_cd i) (hwprev_supp i)
              (realCInfPullbackForm (opensToChartOpenMap (Φ i.castSucc).2 W_prev _ Set.Subset.rfl)
                (2 * (p' + 1))
                (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i.castSucc)))))).inChart
        eW heW x +
      (extendByZeroToM (U := U_B) ρ_B hρB_cd hρB_supp
        (realCInfPullbackForm incUB (2 * (p' + 1))
          (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεr (Fin.last m))))).inChart eW heW x := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀ W_new U_A U_B incUA incUB
  have hsum_in : ∀ (M_t : Type u) [TopologicalSpace M_t] [ChartedSpace (Fin d → ℂ) M_t]
      [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M_t] (e_t : OpenPartialHomeomorph M_t (Fin d → ℂ))
      (he_t : e_t ∈ atlas (Fin d → ℂ) M_t) (pt : Fin d → ℂ)
      (s : Finset (Fin m)) (f : Fin m → RealCInfForm (Fin d → ℂ) M_t (2 * (p' + 1))),
      (∑ i ∈ s, f i).inChart e_t he_t pt = ∑ i ∈ s, (f i).inChart e_t he_t pt :=
    fun _ _ _ _ e_t he_t pt s f ↦ by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s' _ ihs =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (f a).inChart e_t he_t pt + (∑ i ∈ s', f i).inChart e_t he_t pt = _
        rw [ihs]
  rw [Fin.sum_univ_castSucc]
  change RealCInfForm.inChart (∑ i : Fin m, _) eW heW x + RealCInfForm.inChart _ eW heW x = _
  congr 1
  · rw [hsum_in, map_sum]
    have hext_sum : ∀ (s : Finset (Fin m))
        (f : Fin m → RealCInfForm (Fin d → ℂ) U_A (2 * (p' + 1))),
        (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp (∑ i ∈ s, f i)).inChart eW heW x =
          ∑ i ∈ s, (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp (f i)).inChart eW heW x :=
      fun s f ↦ by
        dsimp only [extendByZeroToM]; simp only [hxtgt, ↓reduceDIte]
        split_ifs
        · rw [hsum_in]; ext v
          simp only [ContinuousAlternatingMap.smul_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
        · simp
    rw [hext_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let UΦ_new : Opens W_new := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
      (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩
    let UΦ_prev : Opens W_prev :=
      ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
        (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩
    by_cases hxA : eW.symm x ∈ U_A
    · let β_prev_i : RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)) :=
        extendByZeroToM (U := UΦ_prev) (w_prev i) (hwprev_cd i) (hwprev_supp i)
          (realCInfPullbackForm (opensToChartOpenMap (Φ i.castSucc).2 W_prev UΦ_prev
            Set.Subset.rfl) (2 * (p' + 1)) (localChartThomForm (Φ i.castSucc).2 hε0
            (hεr i.castSucc)))
      change (extendByZeroToM (U := UΦ_new) (w_new i.castSucc) (hwnew_cd i.castSucc)
          (hwnew_supp i.castSucc) (realCInfPullbackForm (opensToChartOpenMap (Φ i.castSucc).2
            W_new UΦ_new Set.Subset.rfl) (2 * (p' + 1)) (localChartThomForm (Φ i.castSucc).2 hε0
            (hεr i.castSucc)))).inChart eW heW x =
        (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp
          (realCInfPullbackForm incUA (2 * (p' + 1)) β_prev_i)).inChart eW heW x
      by_cases hxΦ : (eW.symm x).val ∈ chartOpenInSmoothLocus (Φ i.castSucc).2
      · have hxΦ1 : eW.symm x ∈ UΦ_new := hxΦ
        have hxW' : (eW.symm x).val ∈ W_prev' := hxA
        dsimp only [extendByZeroToM]
        simp only [hxtgt, hxA, ↓reduceDIte, hw_cast, hxW']
        split_ifs with h_if
        · let yA : U_A := ⟨eW.symm x, hxA⟩
          let yP : W_prev := ⟨yA.val.val, hW'_le yA.prop⟩
          let y1 : UΦ_new := ⟨eW.symm x, hxΦ1⟩
          let y2 : UΦ_prev := ⟨yP, hxΦ⟩
          have hptA := realCInfPullbackForm_opensNestedToOuter_self (fun t : U_A ↦ hW'_le t.prop)
            β_prev_i yA
          have hpt1 := realCInfPullbackForm_opensNestedToOuter_self (fun t : UΦ_new ↦ t.prop)
            (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i.castSucc)) y1
          have hpt2 := realCInfPullbackForm_opensNestedToOuter_self (fun t : UΦ_prev ↦ t.prop)
            (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i.castSucc)) y2
          have hP_eval : β_prev_i.inChart
              (chartAt (Fin d → ℂ) yP) (chart_mem_atlas _ yP) (chartAt (Fin d → ℂ) yP yP) =
              (w_prev i yP : ℂ) • (realCInfPullbackForm
                (opensToChartOpenMap (Φ i.castSucc).2 W_prev UΦ_prev Set.Subset.rfl) (2 * (p' + 1))
                (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i.castSucc))).inChart
                (chartAt _ y2) (chart_mem_atlas _ y2) (chartAt _ y2 y2) := by
            dsimp only [β_prev_i, extendByZeroToM]
            have hPtgt : chartAt (Fin d → ℂ) yP yP ∈ (chartAt (Fin d → ℂ) yP).target :=
              (chartAt _ yP).map_source (mem_chart_source _ yP)
            have hPmem : yP ∈ UΦ_prev := hxΦ
            simp only [hPtgt, ↓reduceDIte, (chartAt _ yP).left_inv (mem_chart_source _ yP)]
            split_ifs
            have hev_id : (chartAt (Fin d → ℂ) yP ∘ (chartAt (Fin d → ℂ) yP).symm)
                =ᶠ[𝓝 (chartAt (Fin d → ℂ) yP yP)] _root_.id := by
              filter_upwards [(chartAt _ yP).open_target.mem_nhds hPtgt] with v hv
              exact (chartAt _ yP).right_inv hv
            rw [hev_id.fderiv_eq, fderiv_id]; ext _; rfl
          have heq_map1 : opensToChartOpenMap (Φ i.castSucc).2 W_new UΦ_new Set.Subset.rfl =
              opensNestedToOuter (fun t : UΦ_new ↦ t.prop) := RealSmoothMap.ext fun _ ↦ rfl
          have heq_map2 : opensToChartOpenMap (Φ i.castSucc).2 W_prev UΦ_prev Set.Subset.rfl =
              opensNestedToOuter (fun t : UΦ_prev ↦ t.prop) := RealSmoothMap.ext fun _ ↦ rfl
          change ((ρ_A (eW.symm x) * w_prev i yP : ℝ) : ℂ) •
              ((realCInfPullbackForm _ _ _).inChart (chartAt _ y1) (chart_mem_atlas _ y1)
                (chartAt _ y1 y1)).compContinuousLinearMap _ =
            (ρ_A (eW.symm x) : ℂ) •
              ((realCInfPullbackForm incUA _ β_prev_i).inChart (chartAt _ yA) (chart_mem_atlas _ yA)
                (chartAt _ yA yA)).compContinuousLinearMap _
          rw [hptA, hP_eval, heq_map1, heq_map2, hpt1, hpt2, Complex.ofReal_mul, mul_smul]
          ext _; rfl
        · exact absurd hxΦ1 h_if
      · have hnot1 : ¬ eW.symm x ∈ UΦ_new := hxΦ
        dsimp only [extendByZeroToM]; simp only [hxtgt, hxA, ↓reduceDIte]
        split_ifs with h_if
        · exact absurd h_if hnot1
        · let yA : U_A := ⟨eW.symm x, hxA⟩
          let yP : W_prev := ⟨yA.val.val, hW'_le yA.prop⟩
          have hptA := realCInfPullbackForm_opensNestedToOuter_self (fun t : U_A ↦ hW'_le t.prop)
            β_prev_i yA
          have h0 : β_prev_i.inChart (chartAt _ yP) (chart_mem_atlas _ yP)
              (chartAt _ yP yP) = 0 := by
            dsimp only [β_prev_i, extendByZeroToM]
            have hPtgt : chartAt (Fin d → ℂ) yP yP ∈ (chartAt (Fin d → ℂ) yP).target :=
              (chartAt _ yP).map_source (mem_chart_source _ yP)
            have hPnot : ¬ yP ∈ UΦ_prev := hxΦ
            simp only [hPtgt, ↓reduceDIte, (chartAt _ yP).left_inv (mem_chart_source _ yP)]
            split_ifs; rfl
          change 0 = (ρ_A (eW.symm x) : ℂ) •
            ((realCInfPullbackForm incUA _ β_prev_i).inChart (chartAt _ yA) (chart_mem_atlas _ yA)
              (chartAt _ yA yA)).compContinuousLinearMap _
          rw [hptA, h0]; ext _; simp
    · have hxW' : ¬ (eW.symm x).val ∈ W_prev' := hxA
      dsimp only [extendByZeroToM]
      simp only [hxtgt, hxA, ↓reduceDIte, hw_cast, hxW']
      split_ifs <;> simp
  · let UΦ_last : Opens W_new :=
      ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ (Fin.last m)).2 : Set U₀),
        (chartOpenInSmoothLocus (Φ (Fin.last m)).2).isOpen.preimage continuous_subtypeVal⟩
    by_cases hxB : eW.symm x ∈ U_B
    · have hxΦ : eW.symm x ∈ UΦ_last := hV'_le hxB
      dsimp only [extendByZeroToM]; simp only [hxtgt, hxB, ↓reduceDIte, hw_last]
      split_ifs with h_if
      · congr 1; congr 1
        let yB : U_B := ⟨eW.symm x, hxB⟩
        let y1 : UΦ_last := ⟨eW.symm x, hxΦ⟩
        have heq_map : opensToChartOpenMap (Φ (Fin.last m)).2 W_new UΦ_last Set.Subset.rfl =
            opensNestedToOuter (fun t : UΦ_last ↦ t.prop) := RealSmoothMap.ext fun _ ↦ rfl
        have hpt1 := realCInfPullbackForm_opensNestedToOuter_self (fun t : UΦ_last ↦ t.prop)
          (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεr (Fin.last m))) y1
        have hpt2 := realCInfPullbackForm_opensNestedToOuter_self (fun t : U_B ↦ hV'_le t.prop)
          (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεr (Fin.last m))) yB
        change (realCInfPullbackForm _ _ _).inChart (chartAt _ y1) (chart_mem_atlas _ y1)
            (chartAt _ y1 y1) =
          (realCInfPullbackForm incUB _ _).inChart (chartAt _ yB) (chart_mem_atlas _ yB)
            (chartAt _ yB yB)
        rw [heq_map, hpt1, hpt2]
      · exact absurd hxΦ h_if
    · have hρB0 : ρ_B (eW.symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxB (hρB_supp h))
      dsimp only [extendByZeroToM]; simp only [hxtgt, hxB, ↓reduceDIte, hw_last]
      split_ifs
      · simp [hρB0]
      · rfl

/-- Generic vanishing transfer: if `Θ_A, Θ_B` and `η_A, η_B` vanish on `{y | P y.val}` (open set),
then `Θ_new = ρ_A • (Θ_A - d η_A) + ρ_B • (Θ_B + d η_B)` also vanishes on `{y | P y}`. -/
private lemma glue_vanish_on_open {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {U_A U_B : Opens M} (ρ_A ρ_B : M → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ (U_A : Set M)) (hρB_supp : tsupport ρ_B ⊆ (U_B : Set M))
    (Θ_A : RealCInfForm (Fin d → ℂ) U_A (k + 1)) (Θ_B : RealCInfForm (Fin d → ℂ) U_B (k + 1))
    (η_A : RealCInfForm (Fin d → ℂ) U_A k) (η_B : RealCInfForm (Fin d → ℂ) U_B k)
    {S : Set M} (hS_open : IsOpen S)
    (hΘA : ∀ (y : U_A), y.val ∈ S → ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) U_A), y ∈ e.source → Θ_A.inChart e he (e y) = 0)
    (hΘB : ∀ (y : U_B), y.val ∈ S → ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) U_B), y ∈ e.source → Θ_B.inChart e he (e y) = 0)
    (hηA : ∀ (y : U_A), y.val ∈ S → ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) U_A), y ∈ e.source → η_A.inChart e he (e y) = 0)
    (hηB : ∀ (y : U_B), y.val ∈ S → ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) U_B), y ∈ e.source → η_B.inChart e he (e y) = 0)
    (y : M) (hy : y ∈ S) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (he : e ∈ atlas (Fin d → ℂ) M) (hye : y ∈ e.source) :
    (extendByZeroToM ρ_A hρA_cd hρA_supp (Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A k η_A) +
     extendByZeroToM ρ_B hρB_cd hρB_supp (Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B k η_B)
      ).inChart e he (e y) = 0 := by
  have hdη_van : ∀ (U : Opens M) (η_U : RealCInfForm (Fin d → ℂ) U k)
      (hvan : ∀ (q : U), q.val ∈ S → ∀ (eU : OpenPartialHomeomorph U (Fin d → ℂ))
        (heU : eU ∈ atlas (Fin d → ℂ) U), q ∈ eU.source → η_U.inChart eU heU (eU q) = 0)
      (q : U), q.val ∈ S →
      (realCInfExtDeriv (Fin d → ℂ) U k η_U).inChart (chartAt (Fin d → ℂ) q)
        (chart_mem_atlas _ q) (chartAt (Fin d → ℂ) q q) = 0 := fun U η_U hvan q hq ↦ by
    let eU := chartAt (Fin d → ℂ) q
    have hqtgt : eU q ∈ eU.target := eU.map_source (mem_chart_source _ q)
    rw [realCInfExtDeriv_inChart_of_mem η_U eU (chart_mem_atlas _ q) hqtgt]
    have hopen : IsOpen (eU.target ∩ eU.symm ⁻¹' (Subtype.val ⁻¹' S)) :=
      eU.isOpen_inter_preimage_symm (hS_open.preimage continuous_subtypeVal)
    have hev0 : η_U.inChart eU (chart_mem_atlas _ q) =ᶠ[𝓝 (eU q)] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds ⟨hqtgt, by
        change (eU.symm (eU q)).val ∈ S
        rw [eU.left_inv (mem_chart_source _ q)]; exact hq⟩] with v hv
      have hpt := hvan (eU.symm v) hv.2 eU (chart_mem_atlas _ q) (eU.map_target hv.1)
      rwa [eU.right_inv hv.1] at hpt
    dsimp only [extDeriv]; rw [hev0.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    ext _; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change (extendByZeroToM ρ_A hρA_cd hρA_supp _).inChart e he (e y) +
    (extendByZeroToM ρ_B hρB_cd hρB_supp _).inChart e he (e y) = 0
  have hwt : e y ∈ e.target := e.map_source hye
  have hA0 : (extendByZeroToM ρ_A hρA_cd hρA_supp
      (Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A k η_A)).inChart e he (e y) = 0 := by
    dsimp only [extendByZeroToM]; simp only [hwt, ↓reduceDIte]
    split_ifs with hyA
    · let yA : U_A := ⟨e.symm (e y), hyA⟩
      have hyA_S : yA.val ∈ S := by change e.symm (e y) ∈ S; rwa [e.left_inv hye]
      have hα0 : (Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A k η_A).inChart
          (chartAt _ yA) (chart_mem_atlas _ yA) (chartAt _ yA yA) = 0 := by
        change Θ_A.inChart _ _ _ - (realCInfExtDeriv _ U_A k η_A).inChart _ _ _ = 0
        rw [hΘA yA hyA_S _ (chart_mem_atlas _ yA) (mem_chart_source _ yA),
          hdη_van U_A η_A hηA yA hyA_S, sub_self]
      change (ρ_A (e.symm (e y)) : ℂ) • ((Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A k η_A).inChart
        (chartAt _ yA) (chart_mem_atlas _ yA) (chartAt _ yA yA)).compContinuousLinearMap _ = 0
      rw [hα0]; ext _; simp
    · rfl
  have hB0 : (extendByZeroToM ρ_B hρB_cd hρB_supp
      (Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B k η_B)).inChart e he (e y) = 0 := by
    dsimp only [extendByZeroToM]; simp only [hwt, ↓reduceDIte]
    split_ifs with hyB
    · let yB : U_B := ⟨e.symm (e y), hyB⟩
      have hyB_S : yB.val ∈ S := by change e.symm (e y) ∈ S; rwa [e.left_inv hye]
      have hα0 : (Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B k η_B).inChart
          (chartAt _ yB) (chart_mem_atlas _ yB) (chartAt _ yB yB) = 0 := by
        change Θ_B.inChart _ _ _ + (realCInfExtDeriv _ U_B k η_B).inChart _ _ _ = 0
        rw [hΘB yB hyB_S _ (chart_mem_atlas _ yB) (mem_chart_source _ yB),
          hdη_van U_B η_B hηB yB hyB_S, add_zero]
      change (ρ_B (e.symm (e y)) : ℂ) • ((Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B k η_B).inChart
        (chartAt _ yB) (chart_mem_atlas _ yB) (chartAt _ yB yB)).compContinuousLinearMap _ = 0
      rw [hα0]; ext _; simp
    · rfl
  rw [hA0, hB0, add_zero]

/-- Uniform `O(ε^{-2(p'+1)})` bound on the pullback difference `h_O^* Δ` over `K_u × E(a_small)`. -/
private lemma gluedThomForms_step_delta_bound {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} {z : ComplexPoints toSpecC}
    (Φ_last : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ_last.r₁)
    {a_small c₁ C_prev C_van ε₀_prev ε₀_new : ℝ} (ha_pos : 0 < a_small)
    (ha_lt : a_small < Φ_last.r₂)
    (hc₁_pos : 0 < c₁) (hCvan_gt1 : 1 < C_van) (hCvan_gt : C_prev / c₁ < C_van)
    (hε0new_le_prev : ε₀_new ≤ ε₀_prev) (hε0new_lt_r₂ : ε₀_new < Φ_last.r₂)
    (hε_half : ∀ ε, 0 < ε → ε < ε₀_new →
      4 * C_van * ε < a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1))
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ_last.toOpenPartialHomeomorph.source ∧
        (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (hV'_gauge_lo : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      c₁ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) ≤
        subvarietyGauge (d := d) e_proj η y)
    (Θ_prev : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_prev → RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev) (y : W_prev),
        C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
            y ∈ eP.source → (Θ_prev ε hε0 hεlt).inChart eP heP (eP y) = 0)
    (hΘprev_O_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev)
        (KP : Set (Fin d → ℂ)), IsCompact KP → KP ⊆ eP.target →
          ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new), ∀ y ∈ KP,
            ‖(Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)).inChart eP heP y‖ ≤
              M * ε ^ (-(2 * (p' + 1) : ℤ)))
    {K_u : Set (Fin (d - (p' + 1)) → ℂ)} (hKu_comp : IsCompact K_u) (hKu_sub : K_u ⊆ D_ov) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let O_U : Opens U₀ := W_prev' ⊓ V'
    let ψ := finSplitEquiv d (p' + 1) hp
    let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
    let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
    let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
    let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U (chartOpenInSmoothLocus Φ_last) :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
    ∃ M_cyl ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
      (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ K_u) (v : Fin (p' + 1) → ℂ)
      (hv : complexSqNorm v < a_small ^ 2),
      let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
        change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
        rw [ψ.symm_apply_apply]; exact ⟨hKu_sub hu, hv⟩⟩
      ‖(realCInfPullbackForm h_O (2 * (p' + 1))
        (realCInfPullbackForm incOU_prev (2 * (p' + 1))
          (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
         realCInfPullbackForm incOU_Φ (2 * (p' + 1))
          (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂)))).inChart
        (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
        M_cyl * ε ^ (-(2 * (p' + 1) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro U₀ O_U ψ Ω_O h_O incOU_prev incOU_Φ
  let E_half : Set (Fin (p' + 1) → ℂ) := {v | complexSqNorm v ≤ (a_small / 2) ^ 2}
  have hEhalf_comp : IsCompact E_half :=
    (isCompact_closedBall (0 : Fin (p' + 1) → ℂ) (a_small / 2)).of_isClosed_subset
      (isClosed_le (contDiff_complexSqNorm (p' + 1)).continuous continuous_const)
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖v‖ ≤ Real.sqrt (complexSqNorm v) := norm_le_sqrt_complexSqNorm v
          _ ≤ Real.sqrt ((a_small / 2) ^ 2) := Real.sqrt_le_sqrt hv
          _ = a_small / 2 := Real.sqrt_sq (half_pos ha_pos).le
  let K_cyl : Set (Fin d → ℂ) := ψ '' (K_u ×ˢ E_half)
  have hKcyl_comp : IsCompact K_cyl := (hKu_comp.prod hEhalf_comp).image ψ.continuous
  have hKcyl_Ω : ∀ w ∈ K_cyl, ULift.up w ∈ Ω_O := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < a_small ^ 2
    rw [ψ.symm_apply_apply]; exact ⟨hKu_sub hu, hv.trans_lt (by nlinarith)⟩
  by_cases hKcyl_ne : K_cyl.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hKcyl_ne
    let q₀ : Ω_O := ⟨ULift.up w₀, hKcyl_Ω w₀ hw₀⟩
    let eΩ := chartAt (Fin d → ℂ) q₀
    have hKcyl_tgt : K_cyl ⊆ eΩ.target := fun w hw ↦
      eΩ.map_source (x := ⟨ULift.up w, hKcyl_Ω w hw⟩) (by
        change (⟨ULift.up w, hKcyl_Ω w hw⟩ : Ω_O) ∈
          ((uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨q₀⟩).source
        rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial)
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_pullback_bound_on_compact (incOU_prev.comp h_O)
      (ε₀ := ε₀_new) (s := -(2 * (p' + 1) : ℤ))
      (fun ε hε0 hεlt ↦ Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      hΘprev_O_bd eΩ (chart_mem_atlas _ q₀) hKcyl_comp hKcyl_tgt
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_pullback_bound_on_compact (incOU_Φ.comp h_O)
      (ε₀ := ε₀_new) (s := -(2 * (p' + 1) : ℤ))
      (fun ε hε0 hεlt ↦ localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (fun eΦ heΦ KΦ hKΦ hKΦ_sub ↦ by
        obtain ⟨M, hM_nn, hM⟩ := exists_localChartThomForm_bound_on_chartOpen Φ_last
          eΦ heΦ KΦ hKΦ hKΦ_sub
        exact ⟨M, hM_nn, fun ε hε0 hεlt y hy ↦ hM ε hε0 (hεlt.trans hε0new_lt_r₂) y hy⟩)
      eΩ (chart_mem_atlas _ q₀) hKcyl_comp hKcyl_tgt
    refine ⟨M₁ + M₂, add_nonneg hM₁_nn hM₂_nn, fun ε hε0 hεlt u hu v hv ↦ ?_⟩
    intro q
    by_cases hv_half : complexSqNorm v ≤ (a_small / 2) ^ 2
    · have hψ_mem : ψ (u, v) ∈ K_cyl := ⟨(u, v), ⟨hu, hv_half⟩, rfl⟩
      have hchart_eq : ∀ (ξ : RealCInfForm (Fin d → ℂ) Ω_O (2 * (p' + 1))),
          ξ.inChart (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down =
          ξ.inChart eΩ (chart_mem_atlas _ q₀) (ψ (u, v)) := fun ξ ↦ by
        have hsym_val : ∀ (y : Fin d → ℂ) (hy : y ∈ eΩ.target), (eΩ.symm y).val.down = y :=
          fun y hy ↦ by
            have h1 : (eΩ.symm y).val = (uliftRealChart.{u} (Fin d → ℂ)).symm y :=
              (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr_symm_apply ⟨q₀⟩ hy
            rw [h1]; rfl
        have hsrc_tr : ψ (u, v) ∈ (eΩ.symm.trans (chartAt (Fin d → ℂ) q)).source :=
          ⟨hKcyl_tgt hψ_mem, by
            change eΩ.symm (ψ (u, v)) ∈ (chartAt (Fin d → ℂ) q).source
            have hsym : eΩ.symm (ψ (u, v)) = q :=
              Subtype.ext (ULift.ext (hsym_val (ψ (u, v)) (hKcyl_tgt hψ_mem)))
            rw [hsym]; exact mem_chart_source _ q⟩
        have hcompat := ξ.pullback_compat eΩ (chart_mem_atlas _ q₀)
          (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) (ψ (u, v)) hsrc_tr
        have hev : (eΩ.symm.trans (chartAt (Fin d → ℂ) q)) =ᶠ[𝓝 (ψ (u, v))] _root_.id := by
          filter_upwards [(eΩ.symm.trans (chartAt (Fin d → ℂ) q)).open_source.mem_nhds
            hsrc_tr] with y hy
          exact hsym_val y hy.1
        have hval_pt : (eΩ.symm.trans (chartAt (Fin d → ℂ) q)) (ψ (u, v)) = q.val.down :=
          hsym_val (ψ (u, v)) (hKcyl_tgt hψ_mem)
        rw [← hcompat, hev.fderiv_eq, fderiv_id, hval_pt]; ext _; rfl
      rw [hchart_eq, map_sub, ← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
      change ‖(realCInfPullbackForm (incOU_prev.comp h_O) _ _).inChart eΩ _ (ψ (u, v)) -
        (realCInfPullbackForm (incOU_Φ.comp h_O) _ _).inChart eΩ _ (ψ (u, v))‖ ≤ _
      calc ‖_ - _‖
          ≤ ‖(realCInfPullbackForm (incOU_prev.comp h_O) _ _).inChart eΩ _ (ψ (u, v))‖ +
            ‖(realCInfPullbackForm (incOU_Φ.comp h_O) _ _).inChart eΩ _ (ψ (u, v))‖ :=
          norm_sub_le _ _
        _ ≤ M₁ * ε ^ (-(2 * (p' + 1) : ℤ)) + M₂ * ε ^ (-(2 * (p' + 1) : ℤ)) :=
          add_le_add (hM₁ ε hε0 hεlt (ψ (u, v)) hψ_mem) (hM₂ ε hε0 hεlt (ψ (u, v)) hψ_mem)
        _ = (M₁ + M₂) * ε ^ (-(2 * (p' + 1) : ℤ)) := by ring
    · push Not at hv_half
      have hv_gt : C_van * ε < ‖v‖ := by
        have hsq : a_small / 2 < Real.sqrt (complexSqNorm v) := by
          rw [← Real.sqrt_sq (half_pos ha_pos).le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hv_half
        have hle := sqrt_complexSqNorm_le v
        have h3 := hε_half ε hε0 hεlt
        rw [lt_div_iff₀ (by positivity)] at h3
        nlinarith [norm_nonneg v, Real.sqrt_nonneg ((p' + 1 : ℕ) : ℝ)]
      have hy_v : (Φ_last.toOpenPartialHomeomorph (h_O.toFun q).val.val).2 = v := by
        have htgt : (u, v) ∈ Φ_last.toOpenPartialHomeomorph.target := by
          rw [Φ_last.target_eq]
          refine ⟨hD_sub_r₁ (hKu_sub hu), ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖v‖ ≤ Real.sqrt (complexSqNorm v) := norm_le_sqrt_complexSqNorm v
            _ < Real.sqrt (a_small ^ 2) := Real.sqrt_lt_sqrt (complexSqNorm_nonneg v) hv
            _ = a_small := Real.sqrt_sq ha_pos.le
            _ < Φ_last.r₂ := ha_lt
        change (Φ_last.toOpenPartialHomeomorph
          (Φ_last.toOpenPartialHomeomorph.symm (ψ.symm (ψ (u, v))))).2 = v
        rw [ψ.symm_apply_apply, Φ_last.toOpenPartialHomeomorph.right_inv htgt]
      have hΔ0 : (realCInfPullbackForm h_O (2 * (p' + 1))
          (realCInfPullbackForm incOU_prev (2 * (p' + 1))
            (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
           realCInfPullbackForm incOU_Φ (2 * (p' + 1))
            (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂)))).inChart
          (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down = 0 := by
        have hqtgt : q.val.down ∈ (chartAt (Fin d → ℂ) q).target :=
          (chartAt (Fin d → ℂ) q).map_source (mem_chart_source _ q)
        have hsym : (chartAt (Fin d → ℂ) q).symm q.val.down = q :=
          (chartAt (Fin d → ℂ) q).left_inv (mem_chart_source _ q)
        rw [realCInfPullbackForm_inChart_of_mem h_O _ (chart_mem_atlas _ q)
          (chart_mem_atlas _ (h_O.toFun q)) hqtgt (by rw [hsym]; exact mem_chart_source _ _),
          hsym]
        have hprev0 : (realCInfPullbackForm incOU_prev (2 * (p' + 1))
            (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))).inChart
            (chartAt _ (h_O.toFun q)) (chart_mem_atlas _ (h_O.toFun q))
            (chartAt _ (h_O.toFun q) (h_O.toFun q)) = 0 := by
          have hg : C_prev * ε < subvarietyGauge (d := d) e_proj η (h_O.toFun q).val := by
            have hc := (div_lt_iff₀ hc₁_pos).mp hCvan_gt
            have h2 := hV'_gauge_lo (h_O.toFun q).val (h_O.toFun q).prop.2
            have h3 := norm_le_sqrt_complexSqNorm
              (Φ_last.toOpenPartialHomeomorph (h_O.toFun q).val.val).2
            rw [hy_v] at h2 h3; nlinarith [mul_pos hc₁_pos hε0]
          let yP := incOU_prev.toFun (h_O.toFun q)
          have hy_src : incOU_prev.toFun ((chartAt (Fin d → ℂ) (h_O.toFun q)).symm
              (chartAt (Fin d → ℂ) (h_O.toFun q) (h_O.toFun q))) ∈
              (chartAt (Fin d → ℂ) yP).source := by
            rw [(chartAt _ _).left_inv (mem_chart_source _ _)]; exact mem_chart_source _ yP
          rw [realCInfPullbackForm_inChart_of_mem incOU_prev _ (chart_mem_atlas _ _)
            (chart_mem_atlas _ yP) ((chartAt _ _).map_source (mem_chart_source _ _)) hy_src,
            (chartAt _ _).left_inv (mem_chart_source _ _),
            hΘprev_van ε hε0 _ yP hg (chartAt _ yP) (chart_mem_atlas _ yP)
              (mem_chart_source _ yP)]
          ext _; rfl
        have hlast0 : (realCInfPullbackForm incOU_Φ (2 * (p' + 1))
            (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))).inChart
            (chartAt _ (h_O.toFun q)) (chart_mem_atlas _ (h_O.toFun q))
            (chartAt _ (h_O.toFun q) (h_O.toFun q)) = 0 := by
          have hge : ε ≤ ‖(Φ_last.toOpenPartialHomeomorph (h_O.toFun q).val.val).2‖ := by
            rw [hy_v]; nlinarith
          let yΦ := incOU_Φ.toFun (h_O.toFun q)
          have hy_src : incOU_Φ.toFun ((chartAt (Fin d → ℂ) (h_O.toFun q)).symm
              (chartAt (Fin d → ℂ) (h_O.toFun q) (h_O.toFun q))) ∈
              (chartAt (Fin d → ℂ) yΦ).source := by
            rw [(chartAt _ _).left_inv (mem_chart_source _ _)]; exact mem_chart_source _ yΦ
          rw [realCInfPullbackForm_inChart_of_mem incOU_Φ _ (chart_mem_atlas _ _)
            (chart_mem_atlas _ yΦ) ((chartAt _ _).map_source (mem_chart_source _ _)) hy_src,
            (chartAt _ _).left_inv (mem_chart_source _ _),
            localChartThomForm_vanish_of_norm_ge Φ_last hε0 _ yΦ hge (chartAt _ yΦ)
              (chart_mem_atlas _ yΦ) (mem_chart_source _ yΦ)]
          ext _; rfl
        change ((realCInfPullbackForm incOU_prev _ _).inChart _ _ _ -
          (realCInfPullbackForm incOU_Φ _ _).inChart _ _ _).compContinuousLinearMap _ = 0
        rw [hprev0, hlast0, sub_self]; ext _; rfl
      rw [hΔ0, norm_zero]
      exact mul_nonneg (add_nonneg hM₁_nn hM₂_nn) (zpow_nonneg hε0.le _)
  · refine ⟨0, le_rfl, fun _ _ _ u hu v _ ↦ ?_⟩
    exfalso; exact hKcyl_ne ⟨ψ (u, 0), (u, 0), ⟨hu, by
      change complexSqNorm (0 : Fin (p' + 1) → ℂ) ≤ _
      simp only [complexSqNorm, Pi.zero_apply, map_zero, Finset.sum_const_zero]
      positivity⟩, rfl⟩

/-- Single-`ε` overlap primitive helper for the inductive gluing step:
constructs `η_OU` on `O_U = W_prev' ⊓ V'` satisfying `d η_OU = Θ_prev|_O - θ_{Φ_last, ε}|_O`,
vanishing outside the ellipsoid radius `√(2(p'+1)) · C_fib · ε`, with the fiberwise Poincaré
bound `≤ C_prim · (C_fib · ε) · M_u`. -/
private lemma gluedThomForms_step_primitive {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC}
    (Φ_last : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ_last.r₁)
    {a_small c₁ C_prev C_van C_fib C_prim ε : ℝ} (ha_pos : 0 < a_small)
    (ha_lt : a_small < Φ_last.r₂) (hc₁_pos : 0 < c₁) (hCprev_pos : 0 < C_prev)
    (hCvan_gt1 : 1 < C_van)
    (hCvan_gt : C_prev / c₁ < C_van) (hCfib_eq : C_fib = 2 * C_van)
    (hε0 : 0 < ε) (hε_r₂ : ε < Φ_last.r₂)
    (ha_fib_lt : Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * (C_fib * ε) <
      a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1))
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ_last.toOpenPartialHomeomorph.source ∧
        (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (hV'_gauge_lo : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      c₁ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) ≤
        subvarietyGauge (d := d) e_proj η y)
    (Θ_prev_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfExtDeriv (Fin d → ℂ) W_prev (2 * (p' + 1)) Θ_prev_ε = 0)
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : W_prev), C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
          y ∈ eP.source → Θ_prev_ε.inChart eP heP (eP y) = 0)
    (hΘprev_cls : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let A_W : Set W_prev := {y | C_prev * ε < subvarietyGauge (d := d) e_proj η y.val}
      have hA_sub : A_W ⊆ Subtype.val ⁻¹'
          (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
        have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
          Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
        have hy' : C_prev * ε < subvarietyGauge (d := d) e_proj η y.val := hy
        rw [h0] at hy'; nlinarith
      deRhamRelClass A_W Θ_prev_ε hΘprev_cl hΘprev_van =
        targetRelThomClass η hη W_prev A_W hA_sub)
    (hprim : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
      let O_U := W_prev' ⊓ V'
      ∀ {ρ_van ρ_fib : ℝ}, 0 < ρ_van → ρ_van < ρ_fib →
        Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * ρ_fib <
          a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1) →
        ∀ (Δ : RealCInfForm (Fin d → ℂ) O_U (2 * (p' + 1)))
          (hΔ_cl : realCInfExtDeriv (Fin d → ℂ) O_U (2 * (p' + 1)) Δ = 0)
          (hΔ_van : ∀ (y : O_U), ρ_van < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ →
            ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
              y ∈ e.source → Δ.inChart e he (e y) = 0),
          (let A_ρ : Set O_U := Set.ofPred fun y : O_U ↦
            ρ_van < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖
           deRhamRelClass A_ρ Δ hΔ_cl hΔ_van = 0) →
          ∃ (η_OU : RealCInfForm (Fin d → ℂ) O_U (2 * p' + 1)),
            realCInfExtDeriv (Fin d → ℂ) O_U (2 * p' + 1) η_OU = Δ ∧
            (∀ (y : O_U), Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * ρ_fib ≤
                Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val.val).2) →
              ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
                y ∈ e.source → η_OU.inChart e he (e y) = 0) ∧
            (∀ (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ D_ov) (M_u : ℝ), 0 ≤ M_u →
              (∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
                let ψ := finSplitEquiv d (p' + 1) hp
                let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
                let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt
                  O_U hOV_eq
                let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
                  change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
                  rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
                ‖(realCInfPullbackForm h_O (2 * (p' + 1)) Δ).inChart
                  (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤ M_u) →
              ∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
                let ψ := finSplitEquiv d (p' + 1) hp
                let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
                let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt
                  O_U hOV_eq
                let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
                  change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
                  rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
                ‖(realCInfPullbackForm h_O (2 * p' + 1) η_OU).inChart
                  (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
                  C_prim * ρ_fib * M_u)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
    let O_U := W_prev' ⊓ V'
    let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
    let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U (chartOpenInSmoothLocus Φ_last) :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
    ∃ (η_OU : RealCInfForm (Fin d → ℂ) O_U (2 * p' + 1)),
      realCInfExtDeriv (Fin d → ℂ) O_U (2 * p' + 1) η_OU =
        realCInfPullbackForm incOU_prev (2 * (p' + 1)) Θ_prev_ε -
        realCInfPullbackForm incOU_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂) ∧
      (∀ (y : O_U), Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * (C_fib * ε) ≤
          Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val.val).2) →
        ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
          y ∈ e.source → η_OU.inChart e he (e y) = 0) ∧
      (∀ (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ D_ov) (M_u : ℝ), 0 ≤ M_u →
        (∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * (p' + 1))
            (realCInfPullbackForm incOU_prev (2 * (p' + 1)) Θ_prev_ε -
             realCInfPullbackForm incOU_Φ (2 * (p' + 1))
               (localChartThomForm Φ_last hε0 hε_r₂))).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤ M_u) →
        ∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} Φ_last hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * p' + 1) η_OU).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
            C_prim * (C_fib * ε) * M_u) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro O_U incOU_prev incOU_Φ
  have hCvan_pos : 0 < C_van := zero_lt_one.trans hCvan_gt1
  let Δ := realCInfPullbackForm incOU_prev (2 * (p' + 1)) Θ_prev_ε -
    realCInfPullbackForm incOU_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂)
  have hΔ_cl : realCInfExtDeriv (Fin d → ℂ) O_U (2 * (p' + 1)) Δ = 0 := by
    dsimp only [Δ]
    rw [map_sub, realCInfExtDeriv_pullbackForm, realCInfExtDeriv_pullbackForm,
      hΘprev_cl, localChartThomForm_closed Φ_last hε0 hε_r₂, map_zero, map_zero, sub_self]
  have hΔ_van_prev : ∀ (y : O_U), C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ →
      ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
        y ∈ e.source →
        (realCInfPullbackForm incOU_prev (2 * (p' + 1)) Θ_prev_ε).inChart e he (e y) = 0 :=
    fun y hy e he hye ↦ by
      have hg : C_prev * ε < subvarietyGauge (d := d) e_proj η y.val := by
        have hc := (div_lt_iff₀ hc₁_pos).mp hCvan_gt
        have h2 := hy.trans_le (norm_le_sqrt_complexSqNorm
          (Φ_last.toOpenPartialHomeomorph y.val.val).2)
        have h3 := hV'_gauge_lo y.val y.prop.2
        nlinarith
      let eP := chartAt (Fin d → ℂ) (incOU_prev.toFun y)
      rw [realCInfPullbackForm_inChart_of_mem incOU_prev _ he (chart_mem_atlas _ _)
        (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ _), e.left_inv hye,
        hΘprev_van (incOU_prev.toFun y) hg eP (chart_mem_atlas _ _) (mem_chart_source _ _)]
      ext _; rfl
  have hΔ_van_last : ∀ (y : O_U), C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ →
      ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
        y ∈ e.source →
        (realCInfPullbackForm incOU_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂)
          ).inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    have hgt : ε ≤ ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ := by nlinarith
    let eΦ := chartAt (Fin d → ℂ) (incOU_Φ.toFun y)
    rw [realCInfPullbackForm_inChart_of_mem incOU_Φ _ he (chart_mem_atlas _ _)
      (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ _), e.left_inv hye,
      localChartThomForm_vanish_of_norm_ge Φ_last hε0 hε_r₂ (incOU_Φ.toFun y) hgt eΦ
        (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl
  have hΔ_van : ∀ (y : O_U), C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ →
      ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
        y ∈ e.source → Δ.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    change (realCInfPullbackForm incOU_prev _ _).inChart e he (e y) -
      (realCInfPullbackForm incOU_Φ _ _).inChart e he (e y) = 0
    rw [hΔ_van_prev y hy e he hye, hΔ_van_last y hy e he hye, sub_self]
  have hΔ_rel0 :
      let A_ρ : Set O_U := Set.ofPred fun y : O_U ↦
        C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖
      deRhamRelClass A_ρ Δ hΔ_cl hΔ_van = 0 := by
    intro A_ρ
    have hsubA : A_ρ ⊆ Subtype.val ⁻¹'
        (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
      have h0 : (Φ_last.toOpenPartialHomeomorph y.val.val).2 = 0 :=
        (Φ_last.mem_subvariety_iff y.val.val (hV'_le_Φ y.prop.2)).mp hZ
      have hy' : C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ := hy
      rw [h0, norm_zero] at hy'; nlinarith
    have h1_cl : realCInfExtDeriv (Fin d → ℂ) O_U (2 * (p' + 1))
        (realCInfPullbackForm incOU_prev (2 * (p' + 1)) Θ_prev_ε) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, hΘprev_cl, map_zero]
    have h2_cl : realCInfExtDeriv (Fin d → ℂ) O_U (2 * (p' + 1))
        (realCInfPullbackForm incOU_Φ (2 * (p' + 1))
          (localChartThomForm Φ_last hε0 hε_r₂)) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, localChartThomForm_closed, map_zero]
    have hsub_cls : deRhamRelClass A_ρ Δ hΔ_cl hΔ_van =
        deRhamRelClass A_ρ _ h1_cl hΔ_van_prev - deRhamRelClass A_ρ _ h2_cl hΔ_van_last := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_sub]; congr 1; apply Subtype.ext; apply Subtype.ext
      change realCInfDeRhamCochainMap (Fin d → ℂ) O_U (2 * (p' + 1)) Δ =
        realCInfDeRhamCochainMap (Fin d → ℂ) O_U (2 * (p' + 1)) _ -
        realCInfDeRhamCochainMap (Fin d → ℂ) O_U (2 * (p' + 1)) _
      dsimp only [Δ]; rw [map_sub]
    rw [hsub_cls, sub_eq_zero]
    have hmaps1 : Set.MapsTo (Set.inclusion (inf_le_left.trans hW'_le : O_U ≤ W_prev)) A_ρ
        (Set.ofPred fun y : W_prev ↦ C_prev * ε < subvarietyGauge (d := d) e_proj η y.val) := by
      intro y hy
      have hc := (div_lt_iff₀ hc₁_pos).mp hCvan_gt
      have h2 := hy.trans_le (norm_le_sqrt_complexSqNorm
        (Φ_last.toOpenPartialHomeomorph y.val.val).2)
      have h3 := hV'_gauge_lo y.val y.prop.2
      change C_prev * ε < subvarietyGauge (d := d) e_proj η y.val; nlinarith
    have hmaps2 : Set.MapsTo (Set.inclusion (inf_le_right.trans hV'_le_Φ :
        O_U ≤ chartOpenInSmoothLocus Φ_last)) A_ρ
        (Set.ofPred fun y : chartOpenInSmoothLocus Φ_last ↦
          ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖) := fun y hy ↦ by
      change ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖
      have hy' : C_van * ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖ := hy; nlinarith
    have hEq1 : deRhamRelClass A_ρ _ h1_cl hΔ_van_prev =
        targetRelThomClass η hη O_U A_ρ hsubA := by
      rw [← deRhamRelClass_pullback incOU_prev hmaps1 Θ_prev_ε hΘprev_cl hΘprev_van
        h1_cl hΔ_van_prev, hΘprev_cls]
      exact targetRelThomClass_pullback_opensInclusion η hη (inf_le_left.trans hW'_le)
        hmaps1 hsubA _
    have hEq2 : deRhamRelClass A_ρ _ h2_cl hΔ_van_last =
        targetRelThomClass η hη O_U A_ρ hsubA := by
      rw [← deRhamRelClass_pullback incOU_Φ hmaps2 (localChartThomForm Φ_last hε0 hε_r₂)
        (localChartThomForm_closed Φ_last hε0 hε_r₂)
        (fun y hy e he hye ↦ localChartThomForm_vanish_of_norm_ge Φ_last hε0 hε_r₂ y (le_of_lt hy)
          e he hye) h2_cl hΔ_van_last,
        localChartThomForm_deRhamRelClass_eq η hη Φ_last hε0 hε_r₂]
      exact targetRelThomClass_pullback_opensInclusion η hη (inf_le_right.trans hV'_le_Φ)
        hmaps2 hsubA _
    rw [hEq1, hEq2]
  exact hprim (mul_pos hCvan_pos hε0) (by rw [hCfib_eq]; nlinarith) ha_fib_lt Δ hΔ_cl
    hΔ_van hΔ_rel0

/-- Single-`ε` relative Thom class helper for the inductive gluing step on `W_new = W_prev' ⊔ V'`.
Reduces `deRhamRelClass A_new Θ_new_ε = targetRelThomClass` to `gluedThomForms_relClass_eq_on_union`
using the gluing identities `Θ_new|_A = Θ_A - d η_A` and `Θ_new|_B = Θ_B + d η_B`. -/
private lemma gluedThomForms_step_relClass {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    {z : ComplexPoints toSpecC}
    (Φ_last : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) (hp : p' + 1 ≤ d)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ_last.r₁)
    {a_small c₁ c₂ C_prev C_mid C_new ε : ℝ} (ha_pos : 0 < a_small)
    (ha_lt : a_small < Φ_last.r₂) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hCprev_pos : 0 < C_prev) (hCmid_ge_prev : C_prev ≤ C_mid)
    (hCmid_gt_sq : c₂ * Real.sqrt ((p' + 1 : ℕ) : ℝ) < C_mid)
    (hCnew_gt_mid : C_mid < C_new) (hCnew_gt_ell : c₂ * (C_mid / c₁) < C_new)
    (hε0 : 0 < ε) (hε_r₂ : ε < Φ_last.r₂) (hρell_lt : (C_mid / c₁) * ε < a_small)
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ Φ_last.toOpenPartialHomeomorph.source ∧
        (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (hV'_gauge : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      c₁ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) ≤
        subvarietyGauge (d := d) e_proj η y ∧
      subvarietyGauge (d := d) e_proj η y ≤
        c₂ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2))
    (Θ_prev_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfExtDeriv (Fin d → ℂ) W_prev (2 * (p' + 1)) Θ_prev_ε = 0)
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : W_prev), C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
          y ∈ eP.source → Θ_prev_ε.inChart eP heP (eP y) = 0)
    (hΘprev_cls : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let A_W : Set W_prev := {y | C_prev * ε < subvarietyGauge (d := d) e_proj η y.val}
      have hA_sub : A_W ⊆ Subtype.val ⁻¹'
          (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
        have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
          Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
        have hy' : C_prev * ε < subvarietyGauge (d := d) e_proj η y.val := hy
        rw [h0] at hy'; nlinarith
      deRhamRelClass A_W Θ_prev_ε hΘprev_cl hΘprev_van =
        targetRelThomClass η hη W_prev A_W hA_sub)
    (Θ_new_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * (p' + 1)))
    (η_A : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
        W_prev'.isOpen.preimage continuous_subtypeVal⟩
      RealCInfForm (Fin d → ℂ) U_A (2 * p' + 1))
    (η_B : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
        V'.isOpen.preimage continuous_subtypeVal⟩
      RealCInfForm (Fin d → ℂ) U_B (2 * p' + 1))
    (hΘnew_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfExtDeriv (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * (p' + 1)) Θ_new_ε = 0)
    (hglue_A : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
        W_prev'.isOpen.preimage continuous_subtypeVal⟩
      realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A) (2 * (p' + 1))
          Θ_new_ε =
        realCInfPullbackForm (opensNestedToOuter (fun x : U_A ↦ hW'_le x.prop)) (2 * (p' + 1))
          Θ_prev_ε -
        realCInfExtDeriv (Fin d → ℂ) U_A (2 * p' + 1) η_A)
    (hglue_B : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
        V'.isOpen.preimage continuous_subtypeVal⟩
      realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B) (2 * (p' + 1))
          Θ_new_ε =
        realCInfPullbackForm (opensNestedToOuter (fun x : U_B ↦ hV'_le_Φ x.prop)) (2 * (p' + 1))
          (localChartThomForm Φ_last hε0 hε_r₂) +
        realCInfExtDeriv (Fin d → ℂ) U_B (2 * p' + 1) η_B)
    (hΘnew_van_mid : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
        C_mid * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (e : OpenPartialHomeomorph (W_prev' ⊔ V' :
              Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
            (he : e ∈ atlas (Fin d → ℂ) _),
            y ∈ e.source → Θ_new_ε.inChart e he (e y) = 0)
    (hηA_van_mid : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
        W_prev'.isOpen.preimage continuous_subtypeVal⟩
      ∀ (y : U_A), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
        ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_A),
          y ∈ e.source → η_A.inChart e he (e y) = 0)
    (hηB_van_mid : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      let W_new : Opens U₀ := W_prev' ⊔ V'
      let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
        V'.isOpen.preimage continuous_subtypeVal⟩
      ∀ (y : U_B), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
        ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_B),
          y ∈ e.source → η_B.inChart e he (e y) = 0) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    let A_W : Set W_new := {y | C_new * ε < subvarietyGauge (d := d) e_proj η y.val}
    have hA_sub : A_W ⊆ Subtype.val ⁻¹'
        (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
      have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
        Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
      have hy' : C_new * ε < subvarietyGauge (d := d) e_proj η y.val := hy
      have hCnew_pos : 0 < C_new := (hCprev_pos.trans_le hCmid_ge_prev).trans hCnew_gt_mid
      rw [h0] at hy'; nlinarith
    deRhamRelClass A_W Θ_new_ε hΘnew_cl
        (fun y hy e he hye ↦ hΘnew_van_mid y
          ((mul_lt_mul_of_pos_right hCnew_gt_mid hε0).trans hy) e he hye) =
      targetRelThomClass η hη W_new A_W hA_sub := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀ W_new A_W hA_sub
  have hCmid_pos : 0 < C_mid := hCprev_pos.trans_le hCmid_ge_prev
  let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
    W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
    V'.isOpen.preimage continuous_subtypeVal⟩
  let A_new_op : Opens W_new :=
    ⟨A_W, isOpen_lt continuous_const
      ((subvarietyGauge_continuous (d := d) e_proj η).comp continuous_subtypeVal)⟩
  let A_mid_op : Opens W_new :=
    ⟨{y | C_mid * ε < subvarietyGauge (d := d) e_proj η y.val},
      isOpen_lt continuous_const
        ((subvarietyGauge_continuous (d := d) e_proj η).comp continuous_subtypeVal)⟩
  have hle_A : A_new_op ≤ A_mid_op := fun y hy ↦
    (mul_lt_mul_of_pos_right hCnew_gt_mid hε0).trans hy
  have hAmid_sub : (A_mid_op : Set W_new) ⊆
      Subtype.val ⁻¹' (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
    have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
      Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
    have hy' : C_mid * ε < subvarietyGauge (d := d) e_proj η y.val := hy
    rw [h0] at hy'; nlinarith
  let ρ_ell : ℝ := (C_mid / c₁) * ε
  have hρell_pos : 0 < ρ_ell := by dsimp only [ρ_ell]; positivity
  refine gluedThomForms_relClass_eq_on_union η hη Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt
    hρell_pos hρell_lt W_prev' V' hOV_eq A_new_op A_mid_op hle_A hAmid_sub
    (fun y hyO hyA ↦ ?_) (fun y hyO hy_ell ↦ ?_) Θ_new_ε hΘnew_cl hΘnew_van_mid ?_ ?_
  · have h1 := (hV'_gauge y.val hyO.2).2
    have hyA' : C_new * ε < subvarietyGauge (d := d) e_proj η y.val := hyA
    have h2 : c₂ * ρ_ell < c₂ * Real.sqrt (complexSqNorm
        (Φ_last.toOpenPartialHomeomorph y.val.val).2) := by
      have : c₂ * ρ_ell < C_new * ε := by
        dsimp only [ρ_ell]; rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hCnew_gt_ell hε0
      linarith
    have h3 := (mul_lt_mul_iff_right₀ hc₂_pos).mp h2
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (complexSqNorm
      (Φ_last.toOpenPartialHomeomorph y.val.val).2)]) h3
    rwa [Real.sq_sqrt (complexSqNorm_nonneg _)] at hsq
  · have h1 := (hV'_gauge y.val hyO.2).1
    have h2 : ρ_ell < Real.sqrt (complexSqNorm
        (Φ_last.toOpenPartialHomeomorph y.val.val).2) := by
      rw [← Real.sqrt_sq hρell_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hy_ell
    have h3 := (mul_lt_mul_iff_right₀ hc₁_pos).mpr h2
    have h4 : c₁ * ρ_ell = C_mid * ε := by dsimp only [ρ_ell]; field_simp [hc₁_pos.ne']
    change C_mid * ε < subvarietyGauge (d := d) e_proj η y.val; linarith
  · dsimp only
    let fA : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_prev' W_new :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) le_sup_left
    let toUA : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_prev' U_A :=
      opensOuterToNested (fun x ↦ Or.inl x.prop) (fun x ↦ x.prop)
    have hfacA : fA = (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A).comp toUA :=
      RealSmoothMap.ext fun _ ↦ rfl
    have hpb_eq : realCInfPullbackForm fA (2 * (p' + 1)) Θ_new_ε =
        realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hW'_le)
          (2 * (p' + 1)) Θ_prev_ε -
        realCInfExtDeriv (Fin d → ℂ) W_prev' (2 * p' + 1)
          (realCInfPullbackForm toUA (2 * p' + 1) η_A) := by
      rw [hfacA, realCInfPullbackForm_comp, hglue_A, map_sub, ← realCInfPullbackForm_comp]
      refine congrArg₂ (· - ·) ?_ ?_
      · exact congrArg (fun g ↦ realCInfPullbackForm g (2 * (p' + 1)) Θ_prev_ε)
          (RealSmoothMap.ext fun _ ↦ rfl)
      · change realCInfPullbackForm toUA (2 * p' + 1 + 1) _ = _
        rw [← realCInfExtDeriv_pullbackForm]
    let A_W' : Set W_prev' := fA.toFun ⁻¹' (A_mid_op : Set W_new)
    have hcl_pb : realCInfExtDeriv (Fin d → ℂ) W_prev' (2 * (p' + 1))
        (realCInfPullbackForm fA (2 * (p' + 1)) Θ_new_ε) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, hΘnew_cl, map_zero]
    have hvan_pb : ∀ y ∈ A_W', ∀ (e : OpenPartialHomeomorph W_prev' (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) W_prev'), y ∈ e.source →
          (realCInfPullbackForm fA (2 * (p' + 1)) Θ_new_ε).inChart e he (e y) = 0 :=
      fun y hy e he hye ↦ by
        rw [realCInfPullbackForm_inChart_of_mem fA _ he (chart_mem_atlas _ _)
          (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ _),
          e.left_inv hye, hΘnew_van_mid (fA.toFun y) hy (chartAt _ _)
            (chart_mem_atlas _ _) (mem_chart_source _ _)]
        ext _; rfl
    have hcl_p : realCInfExtDeriv (Fin d → ℂ) W_prev' (2 * (p' + 1))
        (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hW'_le)
          (2 * (p' + 1)) Θ_prev_ε) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, hΘprev_cl, map_zero]
    have hmapsP : Set.MapsTo (Set.inclusion hW'_le) A_W'
        (Set.ofPred fun y : W_prev ↦ C_prev * ε < subvarietyGauge (d := d) e_proj η y.val) := by
      intro y hy
      have := mul_le_mul_of_nonneg_right hCmid_ge_prev hε0.le
      have hy' : C_mid * ε < subvarietyGauge (d := d) e_proj η y.val := hy
      change C_prev * ε < subvarietyGauge (d := d) e_proj η y.val; linarith
    have hvan_p : ∀ y ∈ A_W', ∀ (e : OpenPartialHomeomorph W_prev' (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) W_prev'), y ∈ e.source →
          (realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hW'_le)
            (2 * (p' + 1)) Θ_prev_ε).inChart e he (e y) = 0 := fun y hy e he hye ↦ by
      let yP : W_prev := ⟨y.val, hW'_le y.prop⟩
      rw [realCInfPullbackForm_inChart_of_mem _ _ he (chart_mem_atlas _ yP)
        (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yP), e.left_inv hye]
      change (Θ_prev_ε.inChart (chartAt _ yP) (chart_mem_atlas _ yP)
        (chartAt _ yP yP)).compContinuousLinearMap _ = 0
      rw [hΘprev_van yP (hmapsP hy) (chartAt _ yP) (chart_mem_atlas _ yP) (mem_chart_source _ yP)]
      ext _; rfl
    rw [deRhamRelClass_pullback fA (fun _ h ↦ h) _ _ _ hcl_pb hvan_pb,
      deRhamRelClass_eq_of_sub_eq_extDeriv A_W' _ _ hcl_pb hvan_pb hcl_p hvan_p
        (-realCInfPullbackForm toUA (2 * p' + 1) η_A)
        (by rw [hpb_eq, map_neg]; abel)
        (fun y hy e he hye ↦ by
          let yA := toUA.toFun y
          change -((realCInfPullbackForm toUA (2 * p' + 1) η_A).inChart e he (e y)) = 0
          rw [realCInfPullbackForm_inChart_of_mem toUA _ he (chart_mem_atlas _ yA)
            (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yA),
            e.left_inv hye, hηA_van_mid yA hy (chartAt _ yA) (chart_mem_atlas _ yA)
              (mem_chart_source _ yA)]
          ext _; simp),
      ← deRhamRelClass_pullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hW'_le)
        hmapsP Θ_prev_ε hΘprev_cl hΘprev_van hcl_p hvan_p,
      hΘprev_cls]
    exact targetRelThomClass_pullback_opensInclusion η hη hW'_le hmapsP _ _
  · dsimp only
    let fB : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) V' W_new :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) le_sup_right
    let toUB : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) V' U_B :=
      opensOuterToNested (fun x ↦ Or.inr x.prop) (fun x ↦ x.prop)
    have hfacB : fB = (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B).comp toUB :=
      RealSmoothMap.ext fun _ ↦ rfl
    let incV_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) V' (chartOpenInSmoothLocus Φ_last) :=
      RealSmoothMap.opensInclusion (E := Fin d → ℂ) hV'_le_Φ
    have hpb_eq : realCInfPullbackForm fB (2 * (p' + 1)) Θ_new_ε =
        realCInfPullbackForm incV_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂) +
        realCInfExtDeriv (Fin d → ℂ) V' (2 * p' + 1)
          (realCInfPullbackForm toUB (2 * p' + 1) η_B) := by
      rw [hfacB, realCInfPullbackForm_comp, hglue_B, map_add, ← realCInfPullbackForm_comp]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact congrArg (fun g ↦ realCInfPullbackForm g (2 * (p' + 1))
          (localChartThomForm Φ_last hε0 hε_r₂)) (RealSmoothMap.ext fun _ ↦ rfl)
      · change realCInfPullbackForm toUB (2 * p' + 1 + 1) _ = _
        rw [← realCInfExtDeriv_pullbackForm]
    let A_V' : Set V' := fB.toFun ⁻¹' (A_mid_op : Set W_new)
    have hcl_pb : realCInfExtDeriv (Fin d → ℂ) V' (2 * (p' + 1))
        (realCInfPullbackForm fB (2 * (p' + 1)) Θ_new_ε) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, hΘnew_cl, map_zero]
    have hvan_pb : ∀ y ∈ A_V', ∀ (e : OpenPartialHomeomorph V' (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) V'), y ∈ e.source →
          (realCInfPullbackForm fB (2 * (p' + 1)) Θ_new_ε).inChart e he (e y) = 0 :=
      fun y hy e he hye ↦ by
        rw [realCInfPullbackForm_inChart_of_mem fB _ he (chart_mem_atlas _ _)
          (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ _),
          e.left_inv hye, hΘnew_van_mid (fB.toFun y) hy (chartAt _ _)
            (chart_mem_atlas _ _) (mem_chart_source _ _)]
        ext _; rfl
    have hcl_l : realCInfExtDeriv (Fin d → ℂ) V' (2 * (p' + 1))
        (realCInfPullbackForm incV_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂)) = 0 := by
      rw [realCInfExtDeriv_pullbackForm, localChartThomForm_closed, map_zero]
    have hmapsL : Set.MapsTo (Set.inclusion hV'_le_Φ) A_V'
        (Set.ofPred fun y : chartOpenInSmoothLocus Φ_last ↦
          ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖) := fun y hy ↦ by
      have h1 := (hV'_gauge y.val y.prop).2
      have h2 := sqrt_complexSqNorm_le (Φ_last.toOpenPartialHomeomorph y.val.val).2
      have hy' : C_mid * ε < subvarietyGauge (d := d) e_proj η y.val := hy
      have hsq1_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hcm := mul_lt_mul_of_pos_right hCmid_gt_sq hε0
      change ε < ‖(Φ_last.toOpenPartialHomeomorph y.val.val).2‖
      exact (mul_lt_mul_iff_right₀ (mul_pos hc₂_pos hsq1_pos)).mp (by nlinarith)
    have hvan_l : ∀ y ∈ A_V', ∀ (e : OpenPartialHomeomorph V' (Fin d → ℂ))
        (he : e ∈ atlas (Fin d → ℂ) V'), y ∈ e.source →
          (realCInfPullbackForm incV_Φ (2 * (p' + 1))
            (localChartThomForm Φ_last hε0 hε_r₂)).inChart e he (e y) = 0 :=
      fun y hy e he hye ↦ by
        let yΦ := incV_Φ.toFun y
        rw [realCInfPullbackForm_inChart_of_mem incV_Φ _ he (chart_mem_atlas _ yΦ)
          (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yΦ),
          e.left_inv hye, localChartThomForm_vanish_of_norm_ge Φ_last hε0 hε_r₂ yΦ
            (le_of_lt (hmapsL hy)) (chartAt _ yΦ) (chart_mem_atlas _ yΦ)
            (mem_chart_source _ yΦ)]
        ext _; rfl
    rw [deRhamRelClass_pullback fB (fun _ h ↦ h) _ _ _ hcl_pb hvan_pb,
      deRhamRelClass_eq_of_sub_eq_extDeriv A_V' _ _ hcl_pb hvan_pb hcl_l hvan_l
        (realCInfPullbackForm toUB (2 * p' + 1) η_B)
        (by rw [hpb_eq]; abel)
        (fun y hy e he hye ↦ by
          let yB := toUB.toFun y
          rw [realCInfPullbackForm_inChart_of_mem toUB _ he (chart_mem_atlas _ yB)
            (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yB),
            e.left_inv hye, hηB_van_mid yB hy (chartAt _ yB) (chart_mem_atlas _ yB)
              (mem_chart_source _ yB)]
          ext _; rfl),
      ← deRhamRelClass_pullback incV_Φ hmapsL (localChartThomForm Φ_last hε0 hε_r₂)
        (localChartThomForm_closed Φ_last hε0 hε_r₂)
        (fun y hy e he hye ↦ localChartThomForm_vanish_of_norm_ge Φ_last hε0 hε_r₂ y (le_of_lt hy)
          e he hye) hcl_l hvan_l,
      localChartThomForm_deRhamRelClass_eq η hη Φ_last hε0 hε_r₂]
    dsimp only [incV_Φ]
    exact targetRelThomClass_pullback_opensInclusion η hη hV'_le_Φ hmapsL _ _

/-- Left-side glued primitive `η_A = ρ_B · η_O` on `U_A ⊆ W_prev' ⊔ V'`. -/
private noncomputable def gluedStepηA {d p' : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W_prev' V' : Opens M} (ρ_B : (W_prev' ⊔ V' : Opens M) → ℝ)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' : Set M))
    (η_OU : RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' : Opens M) (2 * p' + 1)) :
    RealCInfForm (Fin d → ℂ)
      (⟨Subtype.val ⁻¹' (W_prev' : Set M),
        W_prev'.isOpen.preimage continuous_subtypeVal⟩ : Opens (W_prev' ⊔ V' : Opens M))
      (2 * p' + 1) :=
  let U_A : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (W_prev' : Set M), W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (V' : Set M), V'.isOpen.preimage continuous_subtypeVal⟩
  let incO : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M))
      (W_prev' ⊓ V' : Opens M) := opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
  extendByZeroToLeft (U := U_A) (V := U_B) ρ_B hρB_cd hρB_supp
    (realCInfPullbackForm incO (2 * p' + 1) η_OU)

/-- Right-side glued primitive `η_B = ρ_A · swap^*(η_O)` on `U_B ⊆ W_prev' ⊔ V'`. -/
private noncomputable def gluedStepηB {d p' : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W_prev' V' : Opens M} (ρ_A : (W_prev' ⊔ V' : Opens M) → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' : Set M))
    (η_OU : RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' : Opens M) (2 * p' + 1)) :
    RealCInfForm (Fin d → ℂ)
      (⟨Subtype.val ⁻¹' (V' : Set M),
        V'.isOpen.preimage continuous_subtypeVal⟩ : Opens (W_prev' ⊔ V' : Opens M))
      (2 * p' + 1) :=
  let U_A : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (W_prev' : Set M), W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (V' : Set M), V'.isOpen.preimage continuous_subtypeVal⟩
  let incO : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M))
      (W_prev' ⊓ V' : Opens M) := opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
  let swap : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_B ⊓ U_A : Opens (W_prev' ⊔ V' : Opens M))
      (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M)) :=
    RealSmoothMap.opensInclusion (E := Fin d → ℂ) (le_inf inf_le_right inf_le_left)
  extendByZeroToLeft (U := U_B) (V := U_A) ρ_A hρA_cd hρA_supp
    (realCInfPullbackForm swap (2 * p' + 1) (realCInfPullbackForm incO (2 * p' + 1) η_OU))

/-- Glued closed `2(p'+1)`-form `Θ_new` on `W_prev' ⊔ V'` built from `Θ_prev`, `Θ_last`, and `η_OU`.
Using a dedicated `def` prevents `whnf` unfolding explosions across step lemmas. -/
private noncomputable def gluedStepΘ {d p' : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W_prev W_prev' V' W_last : Opens M} (hW'_le : W_prev' ≤ W_prev) (hV'_le : V' ≤ W_last)
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens M) → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' : Set M))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' : Set M))
    (Θ_prev : RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (Θ_last : RealCInfForm (Fin d → ℂ) W_last (2 * (p' + 1)))
    (η_OU : RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' : Opens M) (2 * p' + 1)) :
    RealCInfForm (Fin d → ℂ) (W_prev' ⊔ V' : Opens M) (2 * (p' + 1)) :=
  let U_A : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (W_prev' : Set M), W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens (W_prev' ⊔ V' : Opens M) :=
    ⟨Subtype.val ⁻¹' (V' : Set M), V'.isOpen.preimage continuous_subtypeVal⟩
  let Θ_A := realCInfPullbackForm (opensNestedToOuter (fun x : U_A ↦ hW'_le x.prop))
    (2 * (p' + 1)) Θ_prev
  let Θ_B := realCInfPullbackForm (opensNestedToOuter (fun x : U_B ↦ hV'_le x.prop))
    (2 * (p' + 1)) Θ_last
  extendByZeroToM ρ_A hρA_cd hρA_supp
    (Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A (2 * p' + 1)
      (gluedStepηA ρ_B hρB_cd hρB_supp η_OU)) +
  extendByZeroToM ρ_B hρB_cd hρB_supp
    (Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B (2 * p' + 1)
      (gluedStepηB ρ_A hρA_cd hρA_supp η_OU))

/-- Wrapper around `glue_two_closed_forms_on_union` directly formulated for `gluedStepΘ`. -/
private lemma gluedStep_glue {d p' : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℝ, Fin d → ℂ)) ∞ M]
    {W_prev W_prev' V' W_last : Opens M} (hW'_le : W_prev' ≤ W_prev) (hV'_le : V' ≤ W_last)
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens M) → ℝ)
    (hρA_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M),
      ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' : Set M))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' : Set M))
    (hρ_sum : ∀ x, ρ_A x + ρ_B x = 1)
    (Θ_prev : RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (Θ_last : RealCInfForm (Fin d → ℂ) W_last (2 * (p' + 1)))
    (hΘprev_cl : realCInfExtDeriv (Fin d → ℂ) W_prev (2 * (p' + 1)) Θ_prev = 0)
    (hΘlast_cl : realCInfExtDeriv (Fin d → ℂ) W_last (2 * (p' + 1)) Θ_last = 0)
    (η_OU : RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' : Opens M) (2 * p' + 1))
    (hηOU_d : realCInfExtDeriv (Fin d → ℂ) (W_prev' ⊓ V' : Opens M) (2 * p' + 1) η_OU =
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_left.trans hW'_le : W_prev' ⊓ V' ≤ W_prev)) (2 * (p' + 1)) Θ_prev -
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_right.trans hV'_le : W_prev' ⊓ V' ≤ W_last)) (2 * (p' + 1)) Θ_last) :
    let U_A : Opens (W_prev' ⊔ V' : Opens M) :=
      ⟨Subtype.val ⁻¹' (W_prev' : Set M), W_prev'.isOpen.preimage continuous_subtypeVal⟩
    let U_B : Opens (W_prev' ⊔ V' : Opens M) :=
      ⟨Subtype.val ⁻¹' (V' : Set M), V'.isOpen.preimage continuous_subtypeVal⟩
    let Θ_A := realCInfPullbackForm (opensNestedToOuter (fun x : U_A ↦ hW'_le x.prop))
      (2 * (p' + 1)) Θ_prev
    let Θ_B := realCInfPullbackForm (opensNestedToOuter (fun x : U_B ↦ hV'_le x.prop))
      (2 * (p' + 1)) Θ_last
    let η_O := realCInfPullbackForm
      (opensNestedToOuter (V := (W_prev' ⊓ V' : Opens M))
        (fun x : (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M)) ↦ ⟨x.prop.1, x.prop.2⟩))
      (2 * p' + 1) η_OU
    let Θ_new := gluedStepΘ hW'_le hV'_le ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      Θ_prev Θ_last η_OU
    realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A) (2 * (p' + 1)) Θ_new =
      Θ_A - realCInfExtDeriv (Fin d → ℂ) U_A (2 * p' + 1) (gluedStepηA ρ_B hρB_cd hρB_supp η_OU) ∧
    realCInfPullbackForm (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B) (2 * (p' + 1)) Θ_new =
      Θ_B + realCInfExtDeriv (Fin d → ℂ) U_B (2 * p' + 1) (gluedStepηB ρ_A hρA_cd hρA_supp η_OU) ∧
    realCInfExtDeriv (Fin d → ℂ) (W_prev' ⊔ V' : Opens M) (2 * (p' + 1)) Θ_new = 0 ∧
    (∀ (e : OpenPartialHomeomorph (W_prev' ⊔ V' : Opens M) (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' : Opens M))
      (w : Fin d → ℂ) (_hw : w ∈ e.target),
      (e.symm w ∉ tsupport ρ_B →
        Θ_new.inChart e he w = (extendByZeroToM ρ_A hρA_cd hρA_supp Θ_A).inChart e he w) ∧
      (e.symm w ∉ tsupport ρ_A →
        Θ_new.inChart e he w = (extendByZeroToM ρ_B hρB_cd hρB_supp Θ_B).inChart e he w) ∧
      (∀ hO : e.symm w ∈ (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M)),
        let xO : (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M)) := ⟨e.symm w, hO⟩
        let eO := chartAt (Fin d → ℂ) xO
        Θ_new.inChart e he w =
          (extendByZeroToM ρ_A hρA_cd hρA_supp Θ_A).inChart e he w +
          (extendByZeroToM ρ_B hρB_cd hρB_supp Θ_B).inChart e he w -
          altDomCast (by omega : (0 + 1) + (2 * p' + 1) = (2 * p' + 1) + 1)
            (altWedge
              (extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0)
                (ρ_B (e.symm y) : ℂ)) w)
              ((η_O.inChart eO (chart_mem_atlas _ xO) (eO xO)).compContinuousLinearMap
                (fderiv ℝ (chartAt (Fin d → ℂ) xO.val ∘ e.symm) w))))) := by
  intro U_A U_B Θ_A Θ_B η_O Θ_new
  have hAB : U_A ⊔ U_B = ⊤ := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]; exact x.prop
  exact glue_two_closed_forms_on_union (k := 2 * p' + 1) hAB ρ_A ρ_B hρA_cd hρB_cd hρA_supp
    hρB_supp hρ_sum Θ_A Θ_B
    (by
      change realCInfExtDeriv (Fin d → ℂ) U_A (2 * (p' + 1)) Θ_A = 0
      dsimp only [Θ_A]; rw [realCInfExtDeriv_pullbackForm, hΘprev_cl, map_zero])
    (by
      change realCInfExtDeriv (Fin d → ℂ) U_B (2 * (p' + 1)) Θ_B = 0
      dsimp only [Θ_B]; rw [realCInfExtDeriv_pullbackForm, hΘlast_cl, map_zero])
    η_O
    (by
      let incO : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M))
          (W_prev' ⊓ V' : Opens M) := opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
      change realCInfExtDeriv (Fin d → ℂ) (U_A ⊓ U_B : Opens (W_prev' ⊔ V' : Opens M))
          (2 * p' + 1) (realCInfPullbackForm incO (2 * p' + 1) η_OU) =
        realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
          (inf_le_left : U_A ⊓ U_B ≤ U_A)) (2 * (p' + 1)) Θ_A -
        realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
          (inf_le_right : U_A ⊓ U_B ≤ U_B)) (2 * (p' + 1)) Θ_B
      dsimp only [Θ_A, Θ_B]
      rw [realCInfExtDeriv_pullbackForm, hηOU_d, map_sub]
      change realCInfPullbackForm incO (2 * (p' + 1)) _ -
          realCInfPullbackForm incO (2 * (p' + 1)) _ = _
      rw [← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp,
        ← realCInfPullbackForm_comp, ← realCInfPullbackForm_comp]
      have hL : (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
          (inf_le_left.trans hW'_le : W_prev' ⊓ V' ≤ W_prev)).comp incO =
          (opensNestedToOuter (fun x : U_A ↦ hW'_le x.prop)).comp
          (RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left : U_A ⊓ U_B ≤ U_A)) :=
        RealSmoothMap.ext fun _ ↦ rfl
      have hR : (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
          (inf_le_right.trans hV'_le : W_prev' ⊓ V' ≤ W_last)).comp incO =
          (opensNestedToOuter (fun x : U_B ↦ hV'_le x.prop)).comp
          (RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right : U_A ⊓ U_B ≤ U_B)) :=
        RealSmoothMap.ext fun _ ↦ rfl
      rw [hL, hR])

open Classical in
/-- Compact-set `O(ε^{1 - 2(p'+1)})` remainder bound helper for the inductive gluing step on
`W_new = W_prev' ⊔ V'`. Combines the pulled-back induction-hypothesis remainder on `U_A` with the
overlap `d ρ_B ∧ η_O` bound from `gluedThomForms_step_delta_bound` and
`gluedThomForms_step_overlap_bound`. -/
private lemma gluedThomForms_step_rem_bound {X : Scheme.{u}} {d p' m : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hp : p' + 1 ≤ d)
    (Φ : Fin (m + 1) → Σ z : ComplexPoints toSpecC,
      HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) (Φ (Fin.last m)).2.r₁)
    {a_small c₁ C_prev C_van C_fib C_prim ε₀_prev ε₀_new : ℝ} (ha_pos : 0 < a_small)
    (ha_lt : a_small < (Φ (Fin.last m)).2.r₂) (hc₁_pos : 0 < c₁) (hCvan_gt1 : 1 < C_van)
    (hCvan_gt : C_prev / c₁ < C_van) (hCprim_pos : 0 < C_prim) (hCfib_pos : 0 < C_fib)
    (hε0new_le_prev : ε₀_new ≤ ε₀_prev) (hε0new_le_one : ε₀_new ≤ 1)
    (hε0new_lt_r₂ : ε₀_new < (Φ (Fin.last m)).2.r₂)
    (hε0prev_r₂ : ∀ i : Fin m, ε₀_prev < (Φ i.castSucc).2.r₂)
    (hε_half : ∀ ε, 0 < ε → ε < ε₀_new →
      4 * C_van * ε < a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1))
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus (Φ (Fin.last m)).2)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ (Φ (Fin.last m)).2.toOpenPartialHomeomorph.source ∧
        ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (hV'_gauge_lo : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      c₁ * Real.sqrt (complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).2) ≤
        subvarietyGauge (d := d) e_proj η y)
    (w_prev : Fin m → W_prev → ℝ)
    (hwprev_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_prev, ContDiffOn ℝ ∞ (w_prev i ∘ e.symm) e.target)
    (hwprev_supp : ∀ i, tsupport (w_prev i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hρA_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (w_new : Fin (m + 1) → (W_prev' ⊔ V' :
      Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hwnew_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (w_new i ∘ e.symm) e.target)
    (hwnew_supp : ∀ i, tsupport (w_new i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hw_last : ∀ x, w_new (Fin.last m) x = ρ_B x)
    (hw_cast : ∀ (i : Fin m) (x : (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
      w_new i.castSucc x =
        if hx : x.val ∈ W_prev' then ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ else 0)
    (Θ_prev : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_prev → RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev) (y : W_prev),
        C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
            y ∈ eP.source → (Θ_prev ε hε0 hεlt).inChart eP heP (eP y) = 0)
    (hRprev_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev)
        (KP : Set (Fin d → ℂ)), IsCompact KP → KP ⊆ eP.target →
          ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev)
            (hεr : ∀ i : Fin m, ε < (Φ i.castSucc).2.r₂),
            let R : RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)) :=
              Θ_prev ε hε0 hεlt - ∑ i : Fin m,
                extendByZeroToM
                  (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
                    (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage
                      continuous_subtypeVal⟩)
                  (w_prev i) (hwprev_cd i) (hwprev_supp i)
                  (realCInfPullbackForm
                    (opensToChartOpenMap (Φ i.castSucc).2 W_prev _ Set.Subset.rfl) (2 * (p' + 1))
                    (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i)))
            ∀ x ∈ KP, ‖R.inChart eP heP x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ)))
    (η_OU : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_new →
        RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' :
          Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * p' + 1))
    (hηOU_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
      let O_U := W_prev' ⊓ V'
      let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
      let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U
          (chartOpenInSmoothLocus (Φ (Fin.last m)).2) :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
        (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ D_ov) (M_u : ℝ), 0 ≤ M_u →
        (∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open hD_sub_r₁
            ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * (p' + 1))
            (realCInfPullbackForm incOU_prev (2 * (p' + 1))
              (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
             realCInfPullbackForm incOU_Φ (2 * (p' + 1))
              (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεlt.trans hε0new_lt_r₂)))).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤ M_u) →
        ∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open hD_sub_r₁
            ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
            C_prim * (C_fib * ε) * M_u)
    (hρ_sum : ∀ x : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
      ρ_A x + ρ_B x = 1)
    (hΘprev_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev),
        realCInfExtDeriv (Fin d → ℂ) W_prev (2 * (p' + 1)) (Θ_prev ε hε0 hεlt) = 0)
    (hηOU_d : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let O_U := W_prev' ⊓ V'
      let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
      let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U
          (chartOpenInSmoothLocus (Φ (Fin.last m)).2) :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
        realCInfExtDeriv (Fin d → ℂ) O_U (2 * p' + 1) (η_OU ε hε0 hεlt) =
          realCInfPullbackForm incOU_prev (2 * (p' + 1))
            (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
          realCInfPullbackForm incOU_Φ (2 * (p' + 1))
            (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεlt.trans hε0new_lt_r₂)))
    (eW : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      OpenPartialHomeomorph (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
    (heW : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      eW ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    {K : Set (Fin d → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ eW.target) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
      (hεr : ∀ i : Fin (m + 1), ε < (Φ i).2.r₂),
      let Θ_new_ε := gluedStepΘ hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
        (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
        (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεlt.trans hε0new_lt_r₂))
        (η_OU ε hε0 hεlt)
      let R : RealCInfForm (Fin d → ℂ) W_new (2 * (p' + 1)) :=
        Θ_new_ε - ∑ i : Fin (m + 1),
          extendByZeroToM
            (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 : Set U₀),
              (chartOpenInSmoothLocus (Φ i).2).isOpen.preimage continuous_subtypeVal⟩)
            (w_new i) (hwnew_cd i) (hwnew_supp i)
            (realCInfPullbackForm
              (opensToChartOpenMap (Φ i).2 W_new _ Set.Subset.rfl) (2 * (p' + 1))
              (localChartThomForm (Φ i).2 hε0 (hεr i)))
      ∀ x ∈ K, ‖R.inChart eW heW x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro U₀ W_new
  let Φ_last := (Φ (Fin.last m)).2
  let O_U : Opens U₀ := W_prev' ⊓ V'
  let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
    W_prev'.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
    V'.isOpen.preimage continuous_subtypeVal⟩
  let incUA_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_A W_prev :=
    opensNestedToOuter (fun x ↦ hW'_le x.prop)
  let incUB_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_B (chartOpenInSmoothLocus Φ_last) :=
    opensNestedToOuter (fun x ↦ hV'_le_Φ x.prop)
  let prev_sum : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
      RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)) := fun ε hε0 hεlt ↦
    ∑ i : Fin m,
      extendByZeroToM
        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩)
        (w_prev i) (hwprev_cd i) (hwprev_supp i)
        (realCInfPullbackForm (opensToChartOpenMap (Φ i.castSucc).2 W_prev _ Set.Subset.rfl)
          (2 * (p' + 1))
          (localChartThomForm (Φ i.castSucc).2 hε0
            ((hεlt.trans_le hε0new_le_prev).trans (hε0prev_r₂ i))))
  let R_prev_form : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
      RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)) := fun ε hε0 hεlt ↦
    Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev) - prev_sum ε hε0 hεlt
  obtain ⟨C_A, hCA_nn, hCA⟩ := exists_extendByZeroToM_bound_on_compact (U := U_A)
    ρ_A hρA_cd hρA_supp (ε₀ := ε₀_new) (s := 1 - (2 * (p' + 1) : ℤ))
    (fun ε hε0 hεlt ↦ realCInfPullbackForm incUA_prev (2 * (p' + 1)) (R_prev_form ε hε0 hεlt))
    (fun eU heU KU hKU hKU_sub ↦ exists_pullback_bound_on_compact incUA_prev
      (ε₀ := ε₀_new) (s := 1 - (2 * (p' + 1) : ℤ)) R_prev_form
      (fun eP heP KP hKP hKP_sub ↦ by
        obtain ⟨C, hC_nn, hC⟩ := hRprev_bd eP heP KP hKP hKP_sub
        exact ⟨C, hC_nn, fun ε hε0 hεlt x hx ↦
          hC ε hε0 (hεlt.trans_le hε0new_le_prev)
            (fun i ↦ (hεlt.trans_le hε0new_le_prev).trans (hε0prev_r₂ i)) x hx⟩)
      eU heU hKU hKU_sub)
    eW heW hK hK_sub
  let K_O : Set (Fin d → ℂ) := K ∩ eW.symm ⁻¹' (tsupport ρ_A ∩ tsupport ρ_B)
  have hKO_comp : IsCompact K_O :=
    hK.of_isClosed_subset
      ((eW.continuousOn_invFun.mono hK_sub).preimage_isClosed_of_isClosed hK.isClosed
        ((isClosed_tsupport ρ_A).inter (isClosed_tsupport ρ_B)))
      Set.inter_subset_left
  have hKO_O : ∀ x ∈ K_O, (eW.symm x).val ∈ O_U :=
    fun _ hx ↦ ⟨hρA_supp hx.2.1, hρB_supp hx.2.2⟩
  let K_u : Set (Fin (d - (p' + 1)) → ℂ) :=
    (fun x ↦ (Φ_last.toOpenPartialHomeomorph (eW.symm x).val.val).1) '' K_O
  have hKu_comp : IsCompact K_u := hKO_comp.image_of_continuousOn
    (continuous_fst.comp_continuousOn
      (Φ_last.toOpenPartialHomeomorph.continuousOn_toFun.comp
        (continuous_subtypeVal.comp_continuousOn (continuous_subtypeVal.comp_continuousOn
          (eW.continuousOn_invFun.mono (Set.inter_subset_left.trans hK_sub))))
        fun x hx ↦ hV'_le_Φ (hKO_O x hx).2))
  have hKu_sub : K_u ⊆ D_ov := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (eW.symm x).val ∈ (O_U : Set U₀) := hKO_O x hx
    rw [hOV_eq] at hmem; exact hmem.2.1
  have hΘprev_O_bd : ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ))
      (heP : eP ∈ atlas (Fin d → ℂ) W_prev) (KP : Set (Fin d → ℂ)),
      IsCompact KP → KP ⊆ eP.target →
        ∃ M ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new), ∀ y ∈ KP,
          ‖(Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)).inChart eP heP y‖ ≤
            M * ε ^ (-(2 * (p' + 1) : ℤ)) := fun eP heP KP hKP hKP_sub ↦ by
    obtain ⟨C_r, hCr_nn, hCr⟩ := hRprev_bd eP heP KP hKP hKP_sub
    have hmain_i : ∀ i : Fin m, ∃ M_i ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
        ∀ y ∈ KP,
          ‖(extendByZeroToM
            (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
              (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩)
            (w_prev i) (hwprev_cd i) (hwprev_supp i)
            (realCInfPullbackForm (opensToChartOpenMap (Φ i.castSucc).2 W_prev _ Set.Subset.rfl)
              (2 * (p' + 1)) (localChartThomForm (Φ i.castSucc).2 hε0
                ((hεlt.trans_le hε0new_le_prev).trans (hε0prev_r₂ i))))).inChart eP heP y‖ ≤
            M_i * ε ^ (-(2 * (p' + 1) : ℤ)) := fun i ↦ by
      let UΦi : Opens W_prev :=
        ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage continuous_subtypeVal⟩
      obtain ⟨M_i, hMi_nn, hMi⟩ := exists_localChartThomForm_bound_on_compact (Φ i.castSucc).2
        W_prev UΦi Set.Subset.rfl (w_prev i) (hwprev_cd i) (hwprev_supp i) eP heP hKP hKP_sub
      exact ⟨M_i, hMi_nn, fun ε hε0 hεlt y hy ↦
        hMi ε hε0 ((hεlt.trans_le hε0new_le_prev).trans (hε0prev_r₂ i)) y hy⟩
    choose M_i hMi_nn hMi using hmain_i
    refine ⟨C_r + ∑ i : Fin m, M_i i, add_nonneg hCr_nn (Finset.sum_nonneg fun i _ ↦ hMi_nn i),
      fun ε hε0 hεlt y hy ↦ ?_⟩
    have hpow_le : ε ^ (1 - (2 * (p' + 1) : ℤ)) ≤ ε ^ (-(2 * (p' + 1) : ℤ)) :=
      zpow_le_zpow_right_of_le_one₀ hε0 (hεlt.trans_le hε0new_le_one).le (by omega)
    have hR_le : ‖(R_prev_form ε hε0 hεlt).inChart eP heP y‖ ≤
        C_r * ε ^ (-(2 * (p' + 1) : ℤ)) :=
      (hCr ε hε0 (hεlt.trans_le hε0new_le_prev)
        (fun i ↦ (hεlt.trans_le hε0new_le_prev).trans (hε0prev_r₂ i)) y hy).trans
        (mul_le_mul_of_nonneg_left hpow_le hCr_nn)
    have hsum_in : ∀ (s : Finset (Fin m))
        (f : Fin m → RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1))),
        (∑ i ∈ s, f i).inChart eP heP y = ∑ i ∈ s, (f i).inChart eP heP y := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s' _ ihs =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (f a).inChart eP heP y + (∑ i ∈ s', f i).inChart eP heP y = _; rw [ihs]
    have hS_le : ‖(prev_sum ε hε0 hεlt).inChart eP heP y‖ ≤
        (∑ i : Fin m, M_i i) * ε ^ (-(2 * (p' + 1) : ℤ)) := by
      dsimp only [prev_sum]; rw [hsum_in, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hMi i ε hε0 hεlt y hy)
    have hsplit : (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)).inChart eP heP y =
        (R_prev_form ε hε0 hεlt).inChart eP heP y + (prev_sum ε hε0 hεlt).inChart eP heP y := by
      change _ = ((Θ_prev ε hε0 _).inChart eP heP y - (prev_sum ε hε0 hεlt).inChart eP heP y) + _
      abel
    rw [hsplit]
    calc ‖(R_prev_form ε hε0 hεlt).inChart eP heP y + (prev_sum ε hε0 hεlt).inChart eP heP y‖
        ≤ ‖(R_prev_form ε hε0 hεlt).inChart eP heP y‖ +
            ‖(prev_sum ε hε0 hεlt).inChart eP heP y‖ := norm_add_le _ _
      _ ≤ C_r * ε ^ (-(2 * (p' + 1) : ℤ)) +
            (∑ i : Fin m, M_i i) * ε ^ (-(2 * (p' + 1) : ℤ)) := add_le_add hR_le hS_le
      _ = (C_r + ∑ i : Fin m, M_i i) * ε ^ (-(2 * (p' + 1) : ℤ)) := by rw [add_mul]
  obtain ⟨M_cyl, hMcyl_nn, hMcyl⟩ := gluedThomForms_step_delta_bound e_proj Φ_last hp hD_open
    hD_sub_r₁ ha_pos ha_lt hc₁_pos hCvan_gt1 hCvan_gt hε0new_le_prev hε0new_lt_r₂ hε_half
    W_prev W_prev' V' hW'_le hV'_le_Φ hOV_eq hV'_gauge_lo Θ_prev hΘprev_van hΘprev_O_bd
    hKu_comp hKu_sub
  obtain ⟨C_O, hCO_nn, hCO⟩ := gluedThomForms_step_overlap_bound Φ_last hp hD_open hD_sub_r₁
    ha_pos ha_lt hCprim_pos hCfib_pos hMcyl_nn W_prev' V' hV'_le_Φ hOV_eq ρ_B hρB_cd
    eW heW hKO_comp (Set.inter_subset_left.trans hK_sub) hKO_O η_OU
    (fun ε hε0 hεlt w hw ↦ by
      have huw_Ku : (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).1 ∈ K_u := ⟨w, hw, rfl⟩
      have hvw_a : complexSqNorm (Φ_last.toOpenPartialHomeomorph (eW.symm w).val.val).2 <
          a_small ^ 2 := by
        have hO : (eW.symm w).val ∈ (O_U : Set U₀) := hKO_O w hw
        rw [hOV_eq] at hO; exact hO.2.2
      exact hηOU_bd ε hε0 hεlt _ (hKu_sub huw_Ku)
        (M_cyl * ε ^ (-(2 * (p' + 1) : ℤ))) (mul_nonneg hMcyl_nn (zpow_nonneg hε0.le _))
        (fun v hv ↦ hMcyl ε hε0 hεlt _ huw_Ku v hv) _ hvw_a)
  refine ⟨C_A + C_O, add_nonneg hCA_nn hCO_nn, fun ε hε0 hεlt hεr ↦ ?_⟩
  intro Θ_new_ε R x hx
  have hxtgt : x ∈ eW.target := hK_sub hx
  have hglue_ε := gluedStep_glue hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp hρ_sum
    (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
    (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
    (hΘprev_cl ε hε0 (hεlt.trans_le hε0new_le_prev))
    (localChartThomForm_closed Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
    (η_OU ε hε0 hεlt) (hηOU_d ε hε0 hεlt)
  have hcases := hglue_ε.2.2.2 eW heW x hxtgt
  let Θ_A_ε := realCInfPullbackForm incUA_prev (2 * (p' + 1))
    (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
  let Θ_B_ε := realCInfPullbackForm incUB_Φ (2 * (p' + 1))
    (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
  let S_A_ε := realCInfPullbackForm incUA_prev (2 * (p' + 1)) (prev_sum ε hε0 hεlt)
  have hR_split : R.inChart eW heW x =
      Θ_new_ε.inChart eW heW x -
      (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp S_A_ε).inChart eW heW x -
      (extendByZeroToM (U := U_B) ρ_B hρB_cd hρB_supp Θ_B_ε).inChart eW heW x := by
    have hsp := gluedThomForms_step_main_split Φ W_prev W_prev' V' hW'_le hV'_le_Φ
      w_prev hwprev_cd hwprev_supp ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      w_new hwnew_cd hwnew_supp hw_last hw_cast hε0 hεr eW heW hxtgt
    change Θ_new_ε.inChart eW heW x - RealCInfForm.inChart (∑ i : Fin (m + 1), _) eW heW x = _
    rw [hsp]; abel
  have hsub_A : (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp Θ_A_ε).inChart eW heW x -
      (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp S_A_ε).inChart eW heW x =
      (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp
        (realCInfPullbackForm incUA_prev (2 * (p' + 1)) (R_prev_form ε hε0 hεlt))).inChart
        eW heW x := by
    dsimp only [extendByZeroToM]; simp only [hxtgt, ↓reduceDIte]
    split_ifs
    · dsimp only [Θ_A_ε, S_A_ε, R_prev_form]; rw [map_sub]; ext v; simp [mul_sub]
    · simp
  by_cases hxnotB : eW.symm x ∉ tsupport ρ_B
  · have hB0 : (extendByZeroToM (U := U_B) ρ_B hρB_cd hρB_supp Θ_B_ε).inChart eW heW x = 0 := by
      have hρ0 : ρ_B (eW.symm x) = 0 := image_eq_zero_of_notMem_tsupport hxnotB
      dsimp only [extendByZeroToM]; simp only [hxtgt, ↓reduceDIte]; split_ifs <;> simp [hρ0]
    rw [hR_split, hcases.1 hxnotB, hB0, sub_zero, hsub_A]
    exact (hCA ε hε0 hεlt x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCO_nn) (zpow_nonneg hε0.le _))
  · by_cases hxnotA : eW.symm x ∉ tsupport ρ_A
    · have hA0 : (extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp S_A_ε).inChart eW heW x = 0 := by
        have hρ0 : ρ_A (eW.symm x) = 0 := image_eq_zero_of_notMem_tsupport hxnotA
        dsimp only [extendByZeroToM]; simp only [hxtgt, ↓reduceDIte]; split_ifs <;> simp [hρ0]
      rw [hR_split, hcases.2.1 hxnotA, hA0, sub_zero, sub_self, norm_zero]
      exact mul_nonneg (add_nonneg hCA_nn hCO_nn) (zpow_nonneg hε0.le _)
    · push Not at hxnotA hxnotB
      have hxO : x ∈ K_O := ⟨hx, hxnotA, hxnotB⟩
      have hmemO : eW.symm x ∈ (U_A ⊓ U_B : Opens W_new) := ⟨(hKO_O x hxO).1, (hKO_O x hxO).2⟩
      rw [hR_split, hcases.2.2 hmemO]
      have halg : ∀ (a b c dw : (Fin d → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ),
          (a + b - dw) - c - b = (a - c) - dw := fun _ _ _ _ ↦ by abel
      rw [halg, hsub_A]
      calc ‖(extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp _).inChart eW heW x - _‖
          ≤ ‖(extendByZeroToM (U := U_A) ρ_A hρA_cd hρA_supp _).inChart eW heW x‖ + ‖_‖ :=
            norm_sub_le _ _
        _ ≤ C_A * ε ^ (1 - (2 * (p' + 1) : ℤ)) + C_O * ε ^ (1 - (2 * (p' + 1) : ℤ)) :=
            add_le_add (hCA ε hε0 hεlt x hx) (hCO ε hε0 hεlt x hxO)
        _ = (C_A + C_O) * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by ring

/-- Each closed tangential disc `Φ⁻¹(closedBall 0 r₁ × {0})` inside `U₀` is compact and lies in
`subvarietyComplexPoints toSpecC η`. -/
private lemma gluedThomForms_chart_disc_compact {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] {η : X} {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z) {r₁ : ℝ} (hr₁ : r₁ < Φ.r₁) :
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let L : Set U₀ := Subtype.val ⁻¹' (Φ.toOpenPartialHomeomorph.symm ''
      (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁ ×ˢ {(0 : Fin (p' + 1) → ℂ)}))
    IsCompact L ∧ ∀ y : U₀, y ∈ L → y.val ∈ subvarietyComplexPoints toSpecC η := by
  intro U₀ L
  constructor
  · let C_i : Set ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)) :=
      Metric.closedBall 0 r₁ ×ˢ {(0 : Fin (p' + 1) → ℂ)}
    have hCi_sub : C_i ⊆ Φ.toOpenPartialHomeomorph.target := fun q hq ↦ by
      rw [Φ.target_eq]
      exact ⟨Metric.closedBall_subset_ball hr₁ hq.1,
        by rw [Set.mem_singleton_iff.mp hq.2]; exact Metric.mem_ball_self Φ.hr₂⟩
    let g_i : C_i → U₀ := fun q ↦ ⟨Φ.toOpenPartialHomeomorph.symm q.val,
      Set.disjoint_left.mp Φ.disjoint_sing
        (Φ.toOpenPartialHomeomorph.map_target (hCi_sub q.prop))⟩
    have hgi_cont : Continuous g_i := Continuous.subtype_mk
      ((Φ.toOpenPartialHomeomorph.continuousOn_invFun.mono hCi_sub).comp_continuous
        continuous_subtypeVal fun q ↦ q.prop) _
    have : CompactSpace C_i := isCompact_iff_compactSpace.mp
      ((isCompact_closedBall 0 r₁).prod isCompact_singleton)
    have hEq : L = Set.range g_i := by
      ext y; constructor
      · rintro ⟨q, hq, hEq⟩; exact ⟨⟨q, hq⟩, Subtype.ext hEq⟩
      · rintro ⟨⟨q, hq⟩, rfl⟩; exact ⟨q, hq, rfl⟩
    rw [hEq]; exact isCompact_range hgi_cont
  · rintro y ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
    have hv0 : v = 0 := hv; subst hv0
    have htgt : (u, (0 : Fin (p' + 1) → ℂ)) ∈ Φ.toOpenPartialHomeomorph.target := by
      rw [Φ.target_eq]
      exact ⟨Metric.closedBall_subset_ball hr₁ hu, Metric.mem_ball_self Φ.hr₂⟩
    have hsrc : y.val ∈ Φ.toOpenPartialHomeomorph.source :=
      hEq ▸ Φ.toOpenPartialHomeomorph.map_target htgt
    refine (Φ.mem_subvariety_iff y.val hsrc).mpr ?_
    rw [← hEq, Φ.toOpenPartialHomeomorph.right_inv htgt]

/-- Single-`ε` vanishing helper on `{C_mid * ε < subvarietyGauge}` for `η_A`, `η_B`, and `Θ_new`. -/
private lemma gluedThomForms_step_van_mid {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} {z : ComplexPoints toSpecC}
    (Φ_last : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {c₂ C_prev C_fib C_mid ε : ℝ} (hc₂_pos : 0 < c₂) (hCmid_ge_prev : C_prev ≤ C_mid)
    (hCmid_gt_fib : c₂ * Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * C_fib < C_mid)
    (hCmid_gt_sq1 : c₂ * Real.sqrt ((p' + 1 : ℕ) : ℝ) < C_mid)
    (hε0 : 0 < ε) (hε_r₂ : ε < Φ_last.r₂)
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last)
    (hV'_gauge_hi : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      subvarietyGauge (d := d) e_proj η y ≤
        c₂ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2))
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hρA_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (Θ_prev_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : W_prev), C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
          y ∈ eP.source → Θ_prev_ε.inChart eP heP (eP y) = 0)
    (η_OU_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * p' + 1))
    (hηOU_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
        Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * (C_fib * ε) ≤
          Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val.val).2) →
          ∀ (e : OpenPartialHomeomorph (W_prev' ⊓ V' :
              Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
            (he : e ∈ atlas (Fin d → ℂ) _),
            y ∈ e.source → η_OU_ε.inChart e he (e y) = 0) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
      W_prev'.isOpen.preimage continuous_subtypeVal⟩
    let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
      V'.isOpen.preimage continuous_subtypeVal⟩
    let η_A := gluedStepηA ρ_B hρB_cd hρB_supp η_OU_ε
    let η_B := gluedStepηB ρ_A hρA_cd hρA_supp η_OU_ε
    let Θ_new := gluedStepΘ hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      Θ_prev_ε (localChartThomForm Φ_last hε0 hε_r₂) η_OU_ε
    (∀ (y : U_A), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_A),
        y ∈ e.source → η_A.inChart e he (e y) = 0) ∧
    (∀ (y : U_B), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_B),
        y ∈ e.source → η_B.inChart e he (e y) = 0) ∧
    (∀ (y : W_new), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val →
      ∀ (e : OpenPartialHomeomorph W_new (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) W_new),
        y ∈ e.source → Θ_new.inChart e he (e y) = 0) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀ W_new U_A U_B η_A η_B Θ_new
  let O_U : Opens U₀ := W_prev' ⊓ V'
  let incUA_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_A W_prev :=
    opensNestedToOuter (fun x ↦ hW'_le x.prop)
  let incUB_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) U_B (chartOpenInSmoothLocus Φ_last) :=
    opensNestedToOuter (fun x ↦ hV'_le_Φ x.prop)
  let incO_to_OU : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) (U_A ⊓ U_B : Opens W_new)
      O_U := opensNestedToOuter (fun x ↦ ⟨x.prop.1, x.prop.2⟩)
  let swap : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ)
      (U_B ⊓ U_A : Opens W_new) (U_A ⊓ U_B : Opens W_new) :=
    RealSmoothMap.opensInclusion (E := Fin d → ℂ) (le_inf inf_le_right inf_le_left)
  let η_O := realCInfPullbackForm incO_to_OU (2 * p' + 1) η_OU_ε
  let Θ_A := realCInfPullbackForm incUA_prev (2 * (p' + 1)) Θ_prev_ε
  let Θ_B := realCInfPullbackForm incUB_Φ (2 * (p' + 1)) (localChartThomForm Φ_last hε0 hε_r₂)
  have hηOU_van_mid : ∀ (y : O_U), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val →
      ∀ (e : OpenPartialHomeomorph O_U (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) O_U),
        y ∈ e.source → η_OU_ε.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    have h1 := hV'_gauge_hi y.val y.prop.2
    have h2 : c₂ * (Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * (C_fib * ε)) <
        c₂ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val.val).2) := by
      have := mul_lt_mul_of_pos_right hCmid_gt_fib hε0; linarith
    exact hηOU_van y ((mul_lt_mul_iff_right₀ hc₂_pos).mp h2).le e he hye
  have hηA_van_mid : ∀ (y : U_A), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_A),
        y ∈ e.source → η_A.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    dsimp only [η_A, gluedStepηA, extendByZeroToLeft]
    simp only [e.map_source hye, ↓reduceDIte]
    split_ifs with hyB
    · let xO : (U_A ⊓ U_B : Opens W_new) := ⟨(e.symm (e y)).val, (e.symm (e y)).prop, hyB⟩
      let yO : O_U := incO_to_OU.toFun xO
      have hyO_g : C_mid * ε < subvarietyGauge (d := d) e_proj η yO.val := by
        change C_mid * ε < subvarietyGauge (d := d) e_proj η (e.symm (e y)).val.val
        rwa [e.left_inv hye]
      have hηO_pt : η_O.inChart (chartAt (Fin d → ℂ) xO) (chart_mem_atlas _ xO)
          (chartAt (Fin d → ℂ) xO xO) = 0 := by
        dsimp only [η_O]
        rw [realCInfPullbackForm_inChart_of_mem incO_to_OU _ (chart_mem_atlas _ xO)
          (chart_mem_atlas _ yO) ((chartAt _ xO).map_source (mem_chart_source _ xO))
          (by rw [(chartAt _ xO).left_inv (mem_chart_source _ xO)]; exact mem_chart_source _ yO),
          (chartAt _ xO).left_inv (mem_chart_source _ xO),
          hηOU_van_mid yO hyO_g (chartAt _ yO) (chart_mem_atlas _ yO) (mem_chart_source _ yO)]
        ext _; rfl
      change (ρ_B (e.symm (e y)).val : ℂ) • (η_O.inChart (chartAt (Fin d → ℂ) xO)
        (chart_mem_atlas _ xO) (chartAt (Fin d → ℂ) xO xO)).compContinuousLinearMap _ = 0
      rw [hηO_pt]; ext _; simp
    · rfl
  have hηB_van_mid : ∀ (y : U_B), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_B),
        y ∈ e.source → η_B.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    dsimp only [η_B, gluedStepηB, extendByZeroToLeft]
    simp only [e.map_source hye, ↓reduceDIte]
    split_ifs with hyA
    · let xBA : (U_B ⊓ U_A : Opens W_new) := ⟨(e.symm (e y)).val, (e.symm (e y)).prop, hyA⟩
      let yO : O_U := (incO_to_OU.comp swap).toFun xBA
      have hyO_g : C_mid * ε < subvarietyGauge (d := d) e_proj η yO.val := by
        change C_mid * ε < subvarietyGauge (d := d) e_proj η (e.symm (e y)).val.val
        rwa [e.left_inv hye]
      have hηO_pt : (realCInfPullbackForm swap (2 * p' + 1) η_O).inChart
          (chartAt (Fin d → ℂ) xBA) (chart_mem_atlas _ xBA) (chartAt (Fin d → ℂ) xBA xBA) = 0 := by
        dsimp only [η_O]; rw [← realCInfPullbackForm_comp]
        rw [realCInfPullbackForm_inChart_of_mem (incO_to_OU.comp swap) _ (chart_mem_atlas _ xBA)
          (chart_mem_atlas _ yO) ((chartAt _ xBA).map_source (mem_chart_source _ xBA))
          (by rw [(chartAt _ xBA).left_inv (mem_chart_source _ xBA)]; exact mem_chart_source _ yO),
          (chartAt _ xBA).left_inv (mem_chart_source _ xBA),
          hηOU_van_mid yO hyO_g (chartAt _ yO) (chart_mem_atlas _ yO) (mem_chart_source _ yO)]
        ext _; rfl
      change (ρ_A (e.symm (e y)).val : ℂ) • ((realCInfPullbackForm swap (2 * p' + 1) η_O).inChart
        (chartAt (Fin d → ℂ) xBA) (chart_mem_atlas _ xBA)
        (chartAt (Fin d → ℂ) xBA xBA)).compContinuousLinearMap _ = 0
      rw [hηO_pt]; ext _; simp
    · rfl
  have hΘA_van_mid : ∀ (y : U_A), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_A (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_A),
        y ∈ e.source → Θ_A.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    have hg : C_prev * ε < subvarietyGauge (d := d) e_proj η y.val.val := by
      have := mul_le_mul_of_nonneg_right hCmid_ge_prev hε0.le; linarith
    let yP := incUA_prev.toFun y
    dsimp only [Θ_A]
    rw [realCInfPullbackForm_inChart_of_mem incUA_prev _ he (chart_mem_atlas _ yP)
      (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yP), e.left_inv hye,
      hΘprev_van yP hg (chartAt _ yP) (chart_mem_atlas _ yP) (mem_chart_source _ yP)]
    ext _; rfl
  have hΘB_van_mid : ∀ (y : U_B), C_mid * ε < subvarietyGauge (d := d) e_proj η y.val.val →
      ∀ (e : OpenPartialHomeomorph U_B (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) U_B),
        y ∈ e.source → Θ_B.inChart e he (e y) = 0 := fun y hy e he hye ↦ by
    have h1 := hV'_gauge_hi y.val.val y.prop
    have h2 := sqrt_complexSqNorm_le (Φ_last.toOpenPartialHomeomorph y.val.val.val).2
    have hsq1_pos : 0 < Real.sqrt ((p' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hcm := mul_lt_mul_of_pos_right hCmid_gt_sq1 hε0
    have hεle : ε ≤ ‖(Φ_last.toOpenPartialHomeomorph y.val.val.val).2‖ :=
      ((mul_lt_mul_iff_right₀ (mul_pos hc₂_pos hsq1_pos)).mp (by nlinarith)).le
    let yΦ := incUB_Φ.toFun y
    dsimp only [Θ_B]
    rw [realCInfPullbackForm_inChart_of_mem incUB_Φ _ he (chart_mem_atlas _ yΦ)
      (e.map_source hye) (by rw [e.left_inv hye]; exact mem_chart_source _ yΦ), e.left_inv hye,
      localChartThomForm_vanish_of_norm_ge Φ_last hε0 hε_r₂ yΦ hεle
        (chartAt _ yΦ) (chart_mem_atlas _ yΦ) (mem_chart_source _ yΦ)]
    ext _; rfl
  exact ⟨hηA_van_mid, hηB_van_mid, fun y hy e he hye ↦
    glue_vanish_on_open (k := 2 * p' + 1) ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      Θ_A Θ_B η_A η_B
      (isOpen_lt continuous_const
        ((subvarietyGauge_continuous (d := d) e_proj η).comp continuous_subtypeVal))
      hΘA_van_mid hΘB_van_mid hηA_van_mid hηB_van_mid y hy e he hye⟩

open Classical in
/-- Final assembly helper for the inductive gluing step `m → m + 1`: takes `W_prev, W_prev', V'`
and all step data as free parameters (preventing `isDefEq` unfolding of `V'` inside
`exists_gluedThomForms_of_chartList`) and bundles `Θ_new` with closedness, vanishing, relative
Thom class, and compact `O(ε^{1 - 2(p'+1)})` remainder bound. -/
private lemma gluedThomForms_succ_assemble {X : Scheme.{u}} {d p' m : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞)) (hp : p' + 1 ≤ d)
    (Φ : Fin (m + 1) → Σ z : ComplexPoints toSpecC,
      HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    {D_ov : Set (Fin (d - (p' + 1)) → ℂ)} (hD_open : IsOpen D_ov)
    (hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) (Φ (Fin.last m)).2.r₁)
    {a_small c₁ c₂ C_prev C_van C_fib C_mid C_new C_prim ε₀_prev ε₀_new : ℝ}
    (ha_pos : 0 < a_small) (ha_lt : a_small < (Φ (Fin.last m)).2.r₂)
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hCprev_pos : 0 < C_prev) (hCvan_gt1 : 1 < C_van)
    (hCvan_gt : C_prev / c₁ < C_van) (hCprim_pos : 0 < C_prim) (hCfib_pos : 0 < C_fib)
    (hCmid_ge_prev : C_prev ≤ C_mid)
    (hCmid_gt_fib : c₂ * Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * C_fib < C_mid)
    (hCmid_gt_sq1 : c₂ * Real.sqrt ((p' + 1 : ℕ) : ℝ) < C_mid)
    (hCnew_gt_mid : C_mid < C_new) (hCnew_gt_ell : c₂ * (C_mid / c₁) < C_new)
    (hε0new_le_prev : ε₀_new ≤ ε₀_prev) (hε0new_le_one : ε₀_new ≤ 1)
    (hε0new_lt_r₂ : ε₀_new < (Φ (Fin.last m)).2.r₂)
    (hε0prev_r₂ : ∀ i : Fin m, ε₀_prev < (Φ i.castSucc).2.r₂)
    (hε_half : ∀ ε, 0 < ε → ε < ε₀_new →
      4 * C_van * ε < a_small / (Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1))
    (hρell_lt : ∀ ε, 0 < ε → ε < ε₀_new → (C_mid / c₁) * ε < a_small)
    (W_prev W_prev' V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hW'_le : W_prev' ≤ W_prev) (hV'_le_Φ : V' ≤ chartOpenInSmoothLocus (Φ (Fin.last m)).2)
    (hOV_eq : ((W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)) =
      {y | y.val ∈ (Φ (Fin.last m)).2.toOpenPartialHomeomorph.source ∧
        ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).1 ∈ D_ov ∧
        complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).2 < a_small ^ 2})
    (hV'_gauge : ∀ y : subvarietySmoothAmbientOpen (d := d) toSpecC η, y ∈ V' →
      c₁ * Real.sqrt (complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).2) ≤
        subvarietyGauge (d := d) e_proj η y ∧
      subvarietyGauge (d := d) e_proj η y ≤
        c₂ * Real.sqrt (complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val).2))
    (w_prev : Fin m → W_prev → ℝ)
    (hwprev_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_prev, ContDiffOn ℝ ∞ (w_prev i ∘ e.symm) e.target)
    (hwprev_supp : ∀ i, tsupport (w_prev i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (ρ_A ρ_B : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hρA_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_A ∘ e.symm) e.target)
    (hρB_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (ρ_B ∘ e.symm) e.target)
    (hρA_supp : tsupport ρ_A ⊆ Subtype.val ⁻¹' (W_prev' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hρB_supp : tsupport ρ_B ⊆ Subtype.val ⁻¹' (V' :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hρ_sum : ∀ x : (W_prev' ⊔ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
      ρ_A x + ρ_B x = 1)
    (w_new : Fin (m + 1) → (W_prev' ⊔ V' :
      Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) → ℝ)
    (hwnew_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)),
        ContDiffOn ℝ ∞ (w_new i ∘ e.symm) e.target)
    (hwnew_supp : ∀ i, tsupport (w_new i) ⊆
      Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hw_last : ∀ x, w_new (Fin.last m) x = ρ_B x)
    (hw_cast : ∀ (i : Fin m) (x : (W_prev' ⊔ V' :
        Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
      w_new i.castSucc x =
        if hx : x.val ∈ W_prev' then ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ else 0)
    (Θ_prev : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_prev → RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)))
    (hΘprev_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev),
        realCInfExtDeriv (Fin d → ℂ) W_prev (2 * (p' + 1)) (Θ_prev ε hε0 hεlt) = 0)
    (hΘprev_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev) (y : W_prev),
        C_prev * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev),
            y ∈ eP.source → (Θ_prev ε hε0 hεlt).inChart eP heP (eP y) = 0)
    (hΘprev_cls : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev),
        let A_W : Set W_prev := {y | C_prev * ε < subvarietyGauge (d := d) e_proj η y.val}
        have hA_sub : A_W ⊆ Subtype.val ⁻¹'
            (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
          have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
            Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
          have hy' : C_prev * ε < subvarietyGauge (d := d) e_proj η y.val := hy
          rw [h0] at hy'; nlinarith
        deRhamRelClass A_W (Θ_prev ε hε0 hεlt) (hΘprev_cl ε hε0 hεlt) (hΘprev_van ε hε0 hεlt) =
          targetRelThomClass η hη W_prev A_W hA_sub)
    (hRprev_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
      ∀ (eP : OpenPartialHomeomorph W_prev (Fin d → ℂ)) (heP : eP ∈ atlas (Fin d → ℂ) W_prev)
        (KP : Set (Fin d → ℂ)), IsCompact KP → KP ⊆ eP.target →
          ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_prev)
            (hεr : ∀ i : Fin m, ε < (Φ i.castSucc).2.r₂),
            let R : RealCInfForm (Fin d → ℂ) W_prev (2 * (p' + 1)) :=
              Θ_prev ε hε0 hεlt - ∑ i : Fin m,
                extendByZeroToM
                  (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i.castSucc).2 : Set U₀),
                    (chartOpenInSmoothLocus (Φ i.castSucc).2).isOpen.preimage
                      continuous_subtypeVal⟩)
                  (w_prev i) (hwprev_cd i) (hwprev_supp i)
                  (realCInfPullbackForm
                    (opensToChartOpenMap (Φ i.castSucc).2 W_prev _ Set.Subset.rfl) (2 * (p' + 1))
                    (localChartThomForm (Φ i.castSucc).2 hε0 (hεr i)))
            ∀ x ∈ KP, ‖R.inChart eP heP x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ)))
    (η_OU : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀_new →
        RealCInfForm (Fin d → ℂ) (W_prev' ⊓ V' :
          Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (2 * p' + 1))
    (hηOU_d : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let O_U := W_prev' ⊓ V'
      let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
      let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U
          (chartOpenInSmoothLocus (Φ (Fin.last m)).2) :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
        realCInfExtDeriv (Fin d → ℂ) O_U (2 * p' + 1) (η_OU ε hε0 hεlt) =
          realCInfPullbackForm incOU_prev (2 * (p' + 1))
            (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
          realCInfPullbackForm incOU_Φ (2 * (p' + 1))
            (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεlt.trans hε0new_lt_r₂)))
    (hηOU_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
        (y : (W_prev' ⊓ V' : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))),
        Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ) * (C_fib * ε) ≤
          Real.sqrt (complexSqNorm ((Φ (Fin.last m)).2.toOpenPartialHomeomorph y.val.val).2) →
          ∀ (e : OpenPartialHomeomorph (W_prev' ⊓ V' :
              Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η)) (Fin d → ℂ))
            (he : e ∈ atlas (Fin d → ℂ) _),
            y ∈ e.source → (η_OU ε hε0 hεlt).inChart e he (e y) = 0)
    (hηOU_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      letI := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
      let O_U := W_prev' ⊓ V'
      let incOU_prev : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U W_prev :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_left.trans hW'_le)
      let incOU_Φ : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) O_U
          (chartOpenInSmoothLocus (Φ (Fin.last m)).2) :=
        RealSmoothMap.opensInclusion (E := Fin d → ℂ) (inf_le_right.trans hV'_le_Φ)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
        (u : Fin (d - (p' + 1)) → ℂ) (hu : u ∈ D_ov) (M_u : ℝ), 0 ≤ M_u →
        (∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open hD_sub_r₁
            ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * (p' + 1))
            (realCInfPullbackForm incOU_prev (2 * (p' + 1))
              (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev)) -
             realCInfPullbackForm incOU_Φ (2 * (p' + 1))
              (localChartThomForm (Φ (Fin.last m)).2 hε0 (hεlt.trans hε0new_lt_r₂)))).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤ M_u) →
        ∀ (v : Fin (p' + 1) → ℂ) (hv : complexSqNorm v < a_small ^ 2),
          let ψ := finSplitEquiv d (p' + 1) hp
          let Ω_O := overlapULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open a_small
          let h_O := overlapFromULiftOpen.{u} (Φ (Fin.last m)).2 hp hD_open hD_sub_r₁
            ha_pos ha_lt O_U hOV_eq
          let q : Ω_O := ⟨ULift.up (ψ (u, v)), by
            change (ψ.symm (ψ (u, v))).1 ∈ D_ov ∧ complexSqNorm (ψ.symm (ψ (u, v))).2 < _
            rw [ψ.symm_apply_apply]; exact ⟨hu, hv⟩⟩
          ‖(realCInfPullbackForm h_O (2 * p' + 1) (η_OU ε hε0 hεlt)).inChart
            (chartAt (Fin d → ℂ) q) (chart_mem_atlas _ q) q.val.down‖ ≤
            C_prim * (C_fib * ε) * M_u) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let W_new : Opens U₀ := W_prev' ⊔ V'
    ∃ (Θ : ∀ (ε : ℝ), 0 < ε → ε < ε₀_new → RealCInfForm (Fin d → ℂ) W_new (2 * (p' + 1)))
      (hΘ_cl : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
        realCInfExtDeriv (Fin d → ℂ) W_new (2 * (p' + 1)) (Θ ε hε0 hεlt) = 0)
      (hΘ_van : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) (y : W_new),
        C_new * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eW : OpenPartialHomeomorph W_new (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_new),
            y ∈ eW.source → (Θ ε hε0 hεlt).inChart eW heW (eW y) = 0),
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
        let A_W : Set W_new := {y | C_new * ε < subvarietyGauge (d := d) e_proj η y.val}
        have hA_sub : A_W ⊆ Subtype.val ⁻¹'
            (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
          have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
            Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
          have hy' : C_new * ε < subvarietyGauge (d := d) e_proj η y.val := hy
          have hCnew_pos : 0 < C_new := (hCprev_pos.trans_le hCmid_ge_prev).trans hCnew_gt_mid
          rw [h0] at hy'; nlinarith
        deRhamRelClass A_W (Θ ε hε0 hεlt) (hΘ_cl ε hε0 hεlt) (hΘ_van ε hε0 hεlt) =
          targetRelThomClass η hη W_new A_W hA_sub) ∧
      (∀ (eW : OpenPartialHomeomorph W_new (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_new)
        (K : Set (Fin d → ℂ)), IsCompact K → K ⊆ eW.target →
          ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new)
            (hεr : ∀ i, ε < (Φ i).2.r₂),
            let R : RealCInfForm (Fin d → ℂ) W_new (2 * (p' + 1)) :=
              Θ ε hε0 hεlt - ∑ i : Fin (m + 1),
                extendByZeroToM
                  (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 : Set U₀),
                    (chartOpenInSmoothLocus (Φ i).2).isOpen.preimage continuous_subtypeVal⟩)
                  (w_new i) (hwnew_cd i) (hwnew_supp i)
                  (realCInfPullbackForm
                    (opensToChartOpenMap (Φ i).2 W_new _ Set.Subset.rfl) (2 * (p' + 1))
                    (localChartThomForm (Φ i).2 hε0 (hεr i)))
            ∀ x ∈ K, ‖R.inChart eW heW x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀ W_new
  let Φ_last := (Φ (Fin.last m)).2
  let Θ_new : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
      RealCInfForm (Fin d → ℂ) W_new (2 * (p' + 1)) :=
    fun ε hε0 hεlt ↦ gluedStepΘ hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (η_OU ε hε0 hεlt)
  have hΘnew_cl : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new),
      realCInfExtDeriv (Fin d → ℂ) W_new (2 * (p' + 1)) (Θ_new ε hε0 hεlt) = 0 :=
    fun ε hε0 hεlt ↦ (gluedStep_glue hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      hρ_sum (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (hΘprev_cl ε hε0 (hεlt.trans_le hε0new_le_prev))
      (localChartThomForm_closed Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (η_OU ε hε0 hεlt) (hηOU_d ε hε0 hεlt)).2.2.1
  have hΘnew_van : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) (y : W_new),
      C_new * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eW : OpenPartialHomeomorph W_new (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_new),
          y ∈ eW.source → (Θ_new ε hε0 hεlt).inChart eW heW (eW y) = 0 :=
    fun ε hε0 hεlt y hy e he hye ↦ by
      obtain ⟨_, _, hΘ_v⟩ := gluedThomForms_step_van_mid e_proj Φ_last hc₂_pos hCmid_ge_prev
        hCmid_gt_fib hCmid_gt_sq1 hε0 (hεlt.trans hε0new_lt_r₂) W_prev W_prev' V' hW'_le hV'_le_Φ
        (fun z hz ↦ (hV'_gauge z hz).2) ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
        (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
        (hΘprev_van ε hε0 (hεlt.trans_le hε0new_le_prev))
        (η_OU ε hε0 hεlt) (hηOU_van ε hε0 hεlt)
      exact hΘ_v y ((mul_lt_mul_of_pos_right hCnew_gt_mid hε0).trans hy) e he hye
  refine ⟨Θ_new, hΘnew_cl, hΘnew_van, ?_, ?_⟩
  · intro ε hε0 hεlt
    obtain ⟨hA_g, hB_g, hcl_g, _⟩ := gluedStep_glue hW'_le hV'_le_Φ ρ_A ρ_B hρA_cd hρB_cd
      hρA_supp hρB_supp hρ_sum (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      (localChartThomForm Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (hΘprev_cl ε hε0 (hεlt.trans_le hε0new_le_prev))
      (localChartThomForm_closed Φ_last hε0 (hεlt.trans hε0new_lt_r₂))
      (η_OU ε hε0 hεlt) (hηOU_d ε hε0 hεlt)
    obtain ⟨hηA_v, hηB_v, hΘ_v⟩ := gluedThomForms_step_van_mid e_proj Φ_last hc₂_pos hCmid_ge_prev
      hCmid_gt_fib hCmid_gt_sq1 hε0 (hεlt.trans hε0new_lt_r₂) W_prev W_prev' V' hW'_le hV'_le_Φ
      (fun z hz ↦ (hV'_gauge z hz).2) ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      (hΘprev_van ε hε0 (hεlt.trans_le hε0new_le_prev))
      (η_OU ε hε0 hεlt) (hηOU_van ε hε0 hεlt)
    exact gluedThomForms_step_relClass e_proj hη Φ_last hp hD_open hD_sub_r₁
      ha_pos ha_lt hc₁_pos hc₂_pos hCprev_pos hCmid_ge_prev hCmid_gt_sq1 hCnew_gt_mid
      hCnew_gt_ell hε0 (hεlt.trans hε0new_lt_r₂) (hρell_lt ε hε0 hεlt)
      W_prev W_prev' V' hW'_le hV'_le_Φ hOV_eq hV'_gauge
      (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
      (hΘprev_cl ε hε0 (hεlt.trans_le hε0new_le_prev))
      (hΘprev_van ε hε0 (hεlt.trans_le hε0new_le_prev))
      (hΘprev_cls ε hε0 (hεlt.trans_le hε0new_le_prev))
      (Θ_new ε hε0 hεlt)
      (gluedStepηA ρ_B hρB_cd hρB_supp (η_OU ε hε0 hεlt))
      (gluedStepηB ρ_A hρA_cd hρA_supp (η_OU ε hε0 hεlt))
      hcl_g hA_g hB_g hΘ_v hηA_v hηB_v
  · intro eW heW K hK hK_sub
    exact gluedThomForms_step_rem_bound e_proj hp Φ hD_open hD_sub_r₁
      ha_pos ha_lt hc₁_pos hCvan_gt1 hCvan_gt hCprim_pos hCfib_pos hε0new_le_prev
      hε0new_le_one hε0new_lt_r₂ hε0prev_r₂ hε_half
      W_prev W_prev' V' hW'_le hV'_le_Φ hOV_eq (fun y hy ↦ (hV'_gauge y hy).1)
      w_prev hwprev_cd hwprev_supp ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp
      w_new hwnew_cd hwnew_supp hw_last hw_cast Θ_prev hΘprev_van hRprev_bd η_OU hηOU_bd
      hρ_sum hΘprev_cl hηOU_d eW heW hK hK_sub

open Classical in
/-- **Inductive Finite-Chart Glued Thom-Form Family (`exists_gluedThomForms_of_chartList`)**:
given any finite family of holomorphic submanifold charts `Φ_0, ..., Φ_{m-1}` on `Z_reg(ℂ)` with
inner tangential radii `0 < r₁ i < (Φ i).2.r₁`, constructs an open neighborhood `W` of the union of
the tangential compact discs `L_i`, a smooth partition of unity `w_0, ..., w_{m-1}` on `W`
subordinate to `{U_{Φ_i}}`, and a family of closed `2(p' + 1)`-forms `Θ ε` on `W` vanishing for
`C_supp * ε < δ_Z`, representing `subvarietySmoothThomClass|_W`, and splitting as
`Θ ε = ∑_i w_i · θ_{Φ_i, ε} + R ε` with `R ε = O(ε^{1 - 2(p' + 1)})` on every compact! -/
private lemma exists_gluedThomForms_of_chartList {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    ∀ (m : ℕ)
      (Φ : Fin m → Σ z : ComplexPoints toSpecC, HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
      (r₁ : Fin m → ℝ),
      (∀ i, 0 < r₁ i ∧ r₁ i < (Φ i).2.r₁) →
      ∃ (W : Opens U₀) (C_supp : ℝ) (hC_pos : 0 < C_supp) (ε₀ : ℝ),
        (∀ i : Fin m, Subtype.val ⁻¹' ((Φ i).2.toOpenPartialHomeomorph.symm ''
            (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) (r₁ i) ×ˢ
              {(0 : Fin (p' + 1) → ℂ)})) ⊆ (W : Set U₀)) ∧
        0 < ε₀ ∧ (∀ i : Fin m, ε₀ < (Φ i).2.r₂) ∧
        ∃ (w : Fin m → W → ℝ)
          (hw_cd : ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W, ContDiffOn ℝ ∞ (w i ∘ e.symm) e.target)
          (hw_supp : ∀ i, tsupport (w i) ⊆
            Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 : Set U₀)),
          (∀ x : W, ∑ i : Fin m, w i x = 1) ∧
          ∃ (Θ : ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) W (2 * (p' + 1)))
            (hΘ_cl : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀),
              realCInfExtDeriv (Fin d → ℂ) W (2 * (p' + 1)) (Θ ε hε0 hεlt) = 0)
            (hΘ_van : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀) (y : W),
              C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
                ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W),
                  y ∈ eW.source → (Θ ε hε0 hεlt).inChart eW heW (eW y) = 0),
            (∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀),
              let A_W : Set W := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
              have hA_sub : A_W ⊆ Subtype.val ⁻¹'
                  (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
                have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
                  Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
                have hy' : C_supp * ε < subvarietyGauge (d := d) e_proj η y.val := hy
                rw [h0] at hy'; nlinarith
              deRhamRelClass A_W (Θ ε hε0 hεlt) (hΘ_cl ε hε0 hεlt) (hΘ_van ε hε0 hεlt) =
                targetRelThomClass η hη W A_W hA_sub) ∧
            (∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W)
              (K : Set (Fin d → ℂ)), IsCompact K → K ⊆ eW.target →
                ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀)
                  (hεr : ∀ i, ε < (Φ i).2.r₂),
                  let R : RealCInfForm (Fin d → ℂ) W (2 * (p' + 1)) :=
                    Θ ε hε0 hεlt - ∑ i : Fin m,
                      extendByZeroToM
                        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ i).2 : Set U₀),
                          (chartOpenInSmoothLocus (Φ i).2).isOpen.preimage continuous_subtypeVal⟩)
                        (w i) (hw_cd i) (hw_supp i)
                        (realCInfPullbackForm
                          (opensToChartOpenMap (Φ i).2 W _ Set.Subset.rfl) (2 * (p' + 1))
                          (localChartThomForm (Φ i).2 hε0 (hεr i)))
                  ∀ x ∈ K, ‖R.inChart eW heW x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro U₀ m
  have hp : p' + 1 ≤ d :=
    (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
  induction m with
  | zero =>
    intro Φ r₁ _
    refine ⟨⊥, 1, one_pos, 1, fun i ↦ Fin.elim0 i, one_pos, fun i ↦ Fin.elim0 i,
      Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun x ↦ x.prop.elim,
      fun _ _ _ ↦ 0, fun _ _ _ ↦ map_zero _, fun _ _ _ y _ _ _ _ ↦ y.prop.elim,
      fun ε hε0 _ ↦ ?_, fun eW _ K _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ x _ ↦ (eW.symm x).prop.elim⟩⟩
    have huniv : Set.ofPred (fun y : (⊥ : Opens U₀) ↦
        1 * ε < subvarietyGauge (d := d) e_proj η y.val) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ y.prop.elim
    have : Subsingleton ((smoothSimplexFamily (Fin d → ℂ) (⊥ : Opens U₀)).RelativeCohomology ℂ
        (Set.ofPred fun y : (⊥ : Opens U₀) ↦ 1 * ε < subvarietyGauge (d := d) e_proj η y.val)
        (2 * (p' + 1))) := by
      rw [huniv]
      exact (smoothSimplexFamily (Fin d → ℂ) (⊥ : Opens U₀)).relativeCohomology_subsingleton_univ
        ℂ (2 * (p' + 1))
    exact Subsingleton.elim _ _
  | succ m ih =>
    intro Φ r₁ hr₁
    let Φ_prev : Fin m → Σ z : ComplexPoints toSpecC,
        HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z := fun i ↦ Φ i.castSucc
    let r₁_prev : Fin m → ℝ := fun i ↦ r₁ i.castSucc
    let Φ_last := (Φ (Fin.last m)).2
    let r₁_last : ℝ := r₁ (Fin.last m)
    obtain ⟨W_prev, C_prev, hCprev_pos, ε₀_prev, hL_prev, hε0prev_pos, hε0prev_r₂,
      w_prev, hwprev_cd, hwprev_supp, hwprev_sum, Θ_prev, hΘprev_cl, hΘprev_van, hΘprev_cls,
      hRprev_bd⟩ := ih Φ_prev r₁_prev (fun i ↦ hr₁ i.castSucc)
    let L_chart : ∀ (i : Fin m), Set U₀ := fun i ↦
      Subtype.val ⁻¹' ((Φ_prev i).2.toOpenPartialHomeomorph.symm ''
        (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) (r₁_prev i) ×ˢ
          {(0 : Fin (p' + 1) → ℂ)}))
    have hLchart_comp : ∀ i : Fin m, IsCompact (L_chart i) := fun i ↦
      (gluedThomForms_chart_disc_compact (Φ_prev i).2 (hr₁ i.castSucc).2).1
    have hLchart_Z : ∀ (i : Fin m) (y : U₀), y ∈ L_chart i →
        y.val ∈ subvarietyComplexPoints toSpecC η := fun i ↦
      (gluedThomForms_chart_disc_compact (Φ_prev i).2 (hr₁ i.castSucc).2).2
    let r₁_mid : ℝ := (r₁_last + Φ_last.r₁) / 2
    have hr₁_mid_gt : r₁_last < r₁_mid := by dsimp only [r₁_mid]; linarith [(hr₁ (Fin.last m)).2]
    have hr₁_mid_lt : r₁_mid < Φ_last.r₁ := by dsimp only [r₁_mid]; linarith [(hr₁ (Fin.last m)).2]
    have hr₁_mid_pos : 0 < r₁_mid := (hr₁ (Fin.last m)).1.trans hr₁_mid_gt
    obtain ⟨W_prev', a_small, D_ov, hW'_le, hLprev_W', ha_pos, ha_lt, hD_open, hD_sub, hOV_eq⟩ :=
      exists_productOverlap_shrinking (isCompact_iUnion hLchart_comp)
        (fun y hy ↦ by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy; exact hLchart_Z i y hi)
        W_prev (Set.iUnion_subset hL_prev) Φ_last (hr₁ (Fin.last m)).1 (hr₁ (Fin.last m)).2
    let V' : Opens U₀ :=
      ⟨{y | y.val ∈ Φ_last.toOpenPartialHomeomorph.source ∧
        (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ Metric.ball 0 r₁_mid ∧
        complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2 < a_small ^ 2},
        ((Φ_last.toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
          Φ_last.toOpenPartialHomeomorph.open_source
          ((Metric.isOpen_ball.preimage continuous_fst).inter
            (isOpen_lt ((contDiff_complexSqNorm (p' + 1)).continuous.comp continuous_snd)
              continuous_const)))).preimage continuous_subtypeVal⟩
    have hV'_le_Φ : V' ≤ chartOpenInSmoothLocus Φ_last := fun _ hy ↦ hy.1
    obtain ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, hbiLip⟩ :=
      subvariety_infDist_biLipschitz_inChart e_proj Φ_last hr₁_mid_pos hr₁_mid_lt ha_pos ha_lt
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
    have hV'_gauge : ∀ y : U₀, y ∈ V' →
        c₁ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) ≤
          subvarietyGauge (d := d) e_proj η y ∧
        subvarietyGauge (d := d) e_proj η y ≤
          c₂ * Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) := fun y hy ↦ by
      have hu : (Φ_last.toOpenPartialHomeomorph y.val).1 ∈ Metric.closedBall 0 r₁_mid :=
        Metric.ball_subset_closedBall hy.2.1
      have hv : (Φ_last.toOpenPartialHomeomorph y.val).2 ∈ Metric.closedBall 0 a_small := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖(Φ_last.toOpenPartialHomeomorph y.val).2‖
            ≤ Real.sqrt (complexSqNorm (Φ_last.toOpenPartialHomeomorph y.val).2) :=
              norm_le_sqrt_complexSqNorm _
          _ ≤ Real.sqrt (a_small ^ 2) := Real.sqrt_le_sqrt hy.2.2.le
          _ = a_small := Real.sqrt_sq ha_pos.le
      have h := hbiLip _ _ hu hv
      rwa [Φ_last.toOpenPartialHomeomorph.left_inv hy.1] at h
    let W_new : Opens U₀ := W_prev' ⊔ V'
    let U_A : Opens W_new := ⟨Subtype.val ⁻¹' (W_prev' : Set U₀),
      W_prev'.isOpen.preimage continuous_subtypeVal⟩
    let U_B : Opens W_new := ⟨Subtype.val ⁻¹' (V' : Set U₀),
      V'.isOpen.preimage continuous_subtypeVal⟩
    have hAB : U_A ⊔ U_B = ⊤ := by
      apply Opens.ext; ext x
      simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]; exact x.prop
    have : SigmaCompactSpace W_new := sigmaCompactSpace_opens_ambient η W_new
    obtain ⟨ρ_A, ρ_B, hρA_cd, hρB_cd, hρA_supp, hρB_supp, hρ_sum⟩ :=
      exists_two_smooth_partition_of_unity (E := Fin d → ℂ) hAB
    let O_U : Opens U₀ := W_prev' ⊓ V'
    have hD_sub_r₁ : D_ov ⊆ Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) Φ_last.r₁ :=
      hD_sub.trans (Metric.ball_subset_ball hr₁_mid_lt.le)
    obtain ⟨C_prim, hCprim_pos, hprim⟩ :=
      exists_overlap_primitive_inChart Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt O_U hOV_eq
    let C_van : ℝ := max (C_prev / c₁) 1 + 1
    let C_fib : ℝ := 2 * C_van
    let sq2 : ℝ := Real.sqrt ((2 * (p' + 1) : ℕ) : ℝ)
    let sq1 : ℝ := Real.sqrt ((p' + 1 : ℕ) : ℝ)
    let C_mid : ℝ := max C_prev (c₂ * sq2 * C_fib + c₂ * sq1 + 1)
    let C_new : ℝ := c₂ * (C_mid / c₁) + 1
    have hCvan_gt1 : 1 < C_van := by dsimp only [C_van]; linarith [le_max_right (C_prev / c₁) 1]
    have hCvan_pos : 0 < C_van := zero_lt_one.trans hCvan_gt1
    have hCvan_gt : C_prev / c₁ < C_van := by
      dsimp only [C_van]; linarith [le_max_left (C_prev / c₁) 1]
    have hCfib_pos : 0 < C_fib := by dsimp only [C_fib]; linarith
    have hsq2_pos : 0 < sq2 := Real.sqrt_pos.mpr (by positivity)
    have hsq1_pos : 0 < sq1 := Real.sqrt_pos.mpr (by positivity)
    have hCmid_ge_prev : C_prev ≤ C_mid := le_max_left _ _
    have hCmid_gt : c₂ * sq2 * C_fib + c₂ * sq1 < C_mid := by
      dsimp only [C_mid]; linarith [le_max_right C_prev (c₂ * sq2 * C_fib + c₂ * sq1 + 1)]
    have hCmid_pos : 0 < C_mid := hCprev_pos.trans_le hCmid_ge_prev
    have hCnew_gt_mid : C_mid < C_new := by
      have h1 : C_mid ≤ c₂ * (C_mid / c₁) := by
        rw [mul_div_assoc', le_div_iff₀ hc₁_pos]; nlinarith
      dsimp only [C_new]; linarith
    have hCnew_pos : 0 < C_new := hCmid_pos.trans hCnew_gt_mid
    let b1 : ℝ := (a_small / (sq1 + 1)) / (2 * sq2 * C_fib)
    let b2 : ℝ := a_small / (2 * (C_mid / c₁))
    have hb1_pos : 0 < b1 := by dsimp only [b1]; positivity
    have hb2_pos : 0 < b2 := by dsimp only [b2]; positivity
    let ε₀_new : ℝ := min (min ε₀_prev 1) (min (Φ_last.r₂ / 2) (min b1 b2))
    have hε0new_pos : 0 < ε₀_new :=
      lt_min (lt_min hε0prev_pos one_pos) (lt_min (half_pos Φ_last.hr₂) (lt_min hb1_pos hb2_pos))
    have hε0new_le_prev : ε₀_new ≤ ε₀_prev := (min_le_left _ _).trans (min_le_left _ _)
    have hε0new_le_one : ε₀_new ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε0new_lt_r₂ : ε₀_new < Φ_last.r₂ :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self Φ_last.hr₂)
    have hε0new_le_b1 : ε₀_new ≤ b1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε0new_le_b2 : ε₀_new ≤ b2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hwnew_cd, hwnew_supp, hwnew_sum⟩ := gluedThomForms_step_weights
      (U_chart := fun i ↦ chartOpenInSmoothLocus (Φ i).2) hW'_le hV'_le_Φ w_prev hwprev_cd
      hwprev_supp hwprev_sum ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp hρ_sum
    let w_cast : Fin m → W_new → ℝ := fun i x ↦
      if hx : x.val ∈ W_prev' then ρ_A x * w_prev i ⟨x.val, hW'_le hx⟩ else 0
    let w_new : Fin (m + 1) → W_new → ℝ := Fin.snoc w_cast ρ_B
    have hstep_ex := fun (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀_new) ↦
      gluedThomForms_step_primitive e_proj hη Φ_last hp hD_open hD_sub_r₁ ha_pos ha_lt hc₁_pos
        hCprev_pos hCvan_gt1 hCvan_gt rfl hε0 (hεlt.trans hε0new_lt_r₂)
        (by
          have h1 : ε < b1 := hεlt.trans_le hε0new_le_b1
          have h2 : (2 * sq2 * C_fib) * ε < a_small / (sq1 + 1) := by
            rwa [← lt_div_iff₀' (by positivity)]
          nlinarith [mul_pos (mul_pos hsq2_pos hCfib_pos) hε0])
        W_prev W_prev' V' hW'_le hV'_le_Φ hOV_eq (fun y hy ↦ (hV'_gauge y hy).1)
        (Θ_prev ε hε0 (hεlt.trans_le hε0new_le_prev))
        (hΘprev_cl ε hε0 (hεlt.trans_le hε0new_le_prev))
        (hΘprev_van ε hε0 (hεlt.trans_le hε0new_le_prev))
        (hΘprev_cls ε hε0 (hεlt.trans_le hε0new_le_prev)) hprim
    choose η_OU hηOU_d hηOU_van hηOU_bd using hstep_ex
    obtain ⟨Θ_new, hΘnew_cl, hΘnew_van, hΘnew_cls, hRnew_bd⟩ := gluedThomForms_succ_assemble e_proj
      hη hp Φ hD_open hD_sub_r₁ ha_pos ha_lt hc₁_pos hc₂_pos hCprev_pos hCvan_gt1 hCvan_gt
      hCprim_pos hCfib_pos hCmid_ge_prev (by nlinarith [mul_pos hc₂_pos hsq1_pos])
      (by nlinarith [mul_pos (mul_pos hc₂_pos hsq2_pos) hCfib_pos])
      hCnew_gt_mid (by dsimp only [C_new]; linarith) hε0new_le_prev hε0new_le_one hε0new_lt_r₂
      hε0prev_r₂
      (fun ε hε0 hεlt ↦ by
        have hb : ε < b1 := hεlt.trans_le hε0new_le_b1
        have h2 : (2 * sq2 * C_fib) * ε < a_small / (sq1 + 1) := by
          rwa [← lt_div_iff₀' (by positivity)]
        have hsq2_ge1 : 1 ≤ sq2 := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; norm_cast; omega
        have h1 : 4 * C_van * ε ≤ 2 * sq2 * C_fib * ε := by
          dsimp only [C_fib]; nlinarith [mul_pos hCvan_pos hε0]
        linarith)
      (fun ε hε0 hεlt ↦ by
        have h1 : ε < b2 := hεlt.trans_le hε0new_le_b2
        have h2 : (2 * (C_mid / c₁)) * ε < a_small := by rwa [← lt_div_iff₀' (by positivity)]
        linarith [mul_pos (div_pos hCmid_pos hc₁_pos) hε0])
      W_prev W_prev' V' hW'_le hV'_le_Φ hOV_eq hV'_gauge
      w_prev hwprev_cd hwprev_supp ρ_A ρ_B hρA_cd hρB_cd hρA_supp hρB_supp hρ_sum
      w_new hwnew_cd hwnew_supp (fun _ ↦ by simp [w_new]) (fun _ _ ↦ by simp [w_new, w_cast])
      Θ_prev hΘprev_cl hΘprev_van hΘprev_cls hRprev_bd η_OU hηOU_d hηOU_van hηOU_bd
    refine ⟨W_new, C_new, hCnew_pos, ε₀_new, ?_, hε0new_pos, ?_, w_new, hwnew_cd, hwnew_supp,
      hwnew_sum, Θ_new, hΘnew_cl, hΘnew_van, hΘnew_cls, hRnew_bd⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rintro y ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
        have hv0 : v = 0 := hv; subst hv0
        have htgt : (u, (0 : Fin (p' + 1) → ℂ)) ∈ Φ_last.toOpenPartialHomeomorph.target := by
          rw [Φ_last.target_eq]
          exact ⟨Metric.closedBall_subset_ball (hr₁ (Fin.last m)).2 hu,
            Metric.mem_ball_self Φ_last.hr₂⟩
        have hsrc : y.val ∈ Φ_last.toOpenPartialHomeomorph.source :=
          hEq ▸ Φ_last.toOpenPartialHomeomorph.map_target htgt
        have hΦy : Φ_last.toOpenPartialHomeomorph y.val = (u, 0) := by
          rw [← hEq, Φ_last.toOpenPartialHomeomorph.right_inv htgt]
        right
        refine ⟨hsrc, by rw [hΦy]; exact Metric.closedBall_subset_ball hr₁_mid_gt hu, ?_⟩
        rw [hΦy]; simp only [complexSqNorm, Pi.zero_apply, map_zero, Finset.sum_const_zero]
        exact sq_pos_of_pos ha_pos
      · exact (Set.subset_iUnion L_chart j).trans (hLprev_W'.trans (le_sup_left : W_prev' ≤ W_new))
    · intro i
      exact Fin.lastCases hε0new_lt_r₂ (fun j ↦ hε0new_le_prev.trans_lt (hε0prev_r₂ j)) i

/-- Helper: smooth real-scalar multiplication of a `CompactCInfForm` by a globally `C^∞` function
`f : M → ℝ`, supported inside `K ∩ tsupport f`. -/
private noncomputable def compactCInfMulReal {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (f : M → ℝ)
    (hf : letI := isManifold_real_infty d M
      ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (f ∘ e.symm) e.target)
    (β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M k) :
    letI := isManifold_real_infty d M
    CompactCInfForm (Fin d → ℂ) M k :=
  letI := isManifold_real_infty d M
  let K := Classical.choose β.prop
  have hK : IsCompact K := (Classical.choose_spec β.prop).1
  have hβ : ∀ x ∉ K, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (he : e ∈ atlas (Fin d → ℂ) M),
      x ∈ e.source → β.val.inChart e he (e x) = 0 := (Classical.choose_spec β.prop).2
  have hα_van : ∀ (e' : OpenPartialHomeomorph M (Fin d → ℂ)) (he' : e' ∈ atlas (Fin d → ℂ) M)
      (w : Fin d → ℂ), w ∈ e'.target → e'.symm w ∉ K →
      ((cinfFormEquivReal d M k).symm β.val).inChart e' he' w = 0 :=
    fun e' he' w hw hnot ↦ CompactCInfForm.vanish_inChart hβ e' he' hw hnot
  let α : RealCInfForm (Fin d → ℂ) M k :=
    cinfFormEquivReal d M k (compactCInfSmul f Set.univ K isOpen_univ hK (Set.subset_univ K)
      (fun e he ↦ (hf e he).mono Set.inter_subset_left)
      ((cinfFormEquivReal d M k).symm β.val) hα_van)
  ⟨α, ⟨K ∩ tsupport f, hK.inter_right (isClosed_tsupport f), fun x hx e he hxe ↦ by
    have hwt : e x ∈ e.target := e.map_source hxe
    have hsym : e.symm (e x) = x := e.left_inv hxe
    change (compactCInfSmul f Set.univ K isOpen_univ hK (Set.subset_univ K)
      (fun e' he' ↦ (hf e' he').mono Set.inter_subset_left)
      ((cinfFormEquivReal d M k).symm β.val) hα_van).inChart e he (e x) = 0
    rw [compactCInfSmul_inChart_of_mem hwt, hsym]
    by_cases hxK : x ∈ K
    · have hnf : x ∉ tsupport f := fun hf' ↦ hx ⟨hxK, hf'⟩
      rw [image_eq_zero_of_notMem_tsupport hnf, Complex.ofReal_zero, zero_smul]
    · change (f x : ℂ) • β.val.inChart e he (e x) = 0
      rw [hβ x hxK e he hxe, smul_zero]⟩⟩

private lemma compactCInfMulReal_inChart_of_mem {d k : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (f : M → ℝ)
    (hf : letI := isManifold_real_infty d M
      ∀ e ∈ atlas (Fin d → ℂ) M, ContDiffOn ℝ ∞ (f ∘ e.symm) e.target)
    (β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M k)
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : e ∈ atlas (Fin d → ℂ) M)
    {w : Fin d → ℂ} (hw : w ∈ e.target) :
    letI := isManifold_real_infty d M
    (compactCInfMulReal f hf β).val.inChart e he w =
      (f (e.symm w) : ℂ) • β.val.inChart e he w := by
  let _ := isManifold_real_infty d M
  have hα_van : ∀ (e' : OpenPartialHomeomorph M (Fin d → ℂ)) (he' : e' ∈ atlas (Fin d → ℂ) M)
      (w' : Fin d → ℂ), w' ∈ e'.target → e'.symm w' ∉ Classical.choose β.prop →
      ((cinfFormEquivReal d M k).symm β.val).inChart e' he' w' = 0 :=
    fun e' he' w' hw' hnot ↦
      CompactCInfForm.vanish_inChart (Classical.choose_spec β.prop).2 e' he' hw' hnot
  change (compactCInfSmul f Set.univ (Classical.choose β.prop) isOpen_univ
    (Classical.choose_spec β.prop).1 (Set.subset_univ _)
    (fun e' he' ↦ (hf e' he').mono Set.inter_subset_left)
    ((cinfFormEquivReal d M k).symm β.val) hα_van).inChart e he w = _
  exact compactCInfSmul_inChart_of_mem hw

/-- Degree cast on compactly supported `C^∞` de Rham cohomology along `a = b`. -/
def compactCInfDeRhamCast {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] :
    letI := isManifold_real_infty d M
    CompactCInfDeRhamCohomology (Fin d → ℂ) M a ≃ₗ[ℂ]
      CompactCInfDeRhamCohomology (Fin d → ℂ) M b :=
  letI := isManifold_real_infty d M
  h ▸ LinearEquiv.refl ℂ (CompactCInfDeRhamCohomology (Fin d → ℂ) M a)

private lemma compactCInfDeRhamCast_mkClass {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M]
    (β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M a)
    (hβ : letI := isManifold_real_infty d M; compactCInfExtDeriv (Fin d → ℂ) M a β = 0)
    (hβ' : letI := isManifold_real_infty d M
      compactCInfExtDeriv (Fin d → ℂ) M b (compactCInfCastDeg h β) = 0) :
    letI := isManifold_real_infty d M
    compactCInfDeRhamCast h (compactCInfDeRhamClass β hβ) =
      compactCInfDeRhamClass (compactCInfCastDeg h β) hβ' := by
  let _ := isManifold_real_infty d M
  subst h
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (realCInfCastDeg_rfl β.val).symm))

private lemma compactCInfCastDeg_add {d a b : ℕ} (h : a = b) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M]
    (α β : letI := isManifold_real_infty d M; CompactCInfForm (Fin d → ℂ) M a) :
    letI := isManifold_real_infty d M
    compactCInfCastDeg h (α + β) = compactCInfCastDeg h α + compactCInfCastDeg h β :=
  (compactCInfCastDeg h).toLinearMap.map_add α β

private lemma compactCInfCastDeg_sum {d a b : ℕ} {ι : Type*} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ω M]
    [T2Space M] (h : a = b) (s : Finset ι)
    (f : letI := isManifold_real_infty d M; ι → CompactCInfForm (Fin d → ℂ) M a) :
    letI := isManifold_real_infty d M
    compactCInfCastDeg h (∑ i ∈ s, f i) = ∑ i ∈ s, compactCInfCastDeg h (f i) := by
  let _ := isManifold_real_infty d M
  induction s using Finset.cons_induction with
  | empty => exact (compactCInfCastDeg h).toLinearMap.map_zero
  | cons x s' _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, compactCInfCastDeg_add, ih]

private lemma altDomCast_norm_le {n a b : ℕ} (h : a = b)
    (f : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) :
    ‖altDomCast h f‖ ≤ ‖f‖ := by
  subst h; exact le_rfl

/-- Helper: `altDomCast` of `altWedge` commutes with `altDomCast` on the second factor. -/
private lemma altDomCast_altWedge_altDomCast {n a b c m : ℕ} (hbc : b = c) (hab : a + b = m)
    (hac : a + c = m) (α : (Fin n → ℂ) [⋀^Fin a]→L[ℝ] ℂ) (β : (Fin n → ℂ) [⋀^Fin b]→L[ℝ] ℂ) :
    altDomCast hac (altWedge α (altDomCast hbc β)) = altDomCast hab (altWedge α β) := by
  subst hbc; subst hab; rfl

open scoped Pointwise in
/-- **Tubular Remainder Decay Lemma (`compactManifoldIntegral_remainder_tendsto_zero`)**:
for a compactly supported `(2(d-(p'+1)))`-form `γ_W` on `W : Opens U₀` whose compact support lies
inside `W ∩ U_Φ`, and a family `R ε` of `2(p'+1)`-forms on `W` vanishing for
`C_supp * ε < subvarietyGauge` and bounded by `O(ε^{1 - 2(p'+1)})` on every compact in charts of
`W`, `∫_W R ε ∧ γ_W → 0` as `ε → 0⁺`! -/
private lemma compactManifoldIntegral_remainder_tendsto_zero {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hp : p' + 1 ≤ d) {z : ComplexPoints toSpecC}
    (Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (W : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    {C_supp ε₀ : ℝ} (hC_pos : 0 < C_supp) (hε₀_pos : 0 < ε₀)
    (R : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) W (2 * (p' + 1)))
    {K_γ : Set W}
    (hR_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀) (y : W), y ∈ K_γ →
        C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W),
            y ∈ eW.source → (R ε hε0 hεlt).inChart eW heW (eW y) = 0)
    (hR_bd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W)
        (K : Set (Fin d → ℂ)), IsCompact K → K ⊆ eW.target →
          ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ x ∈ K,
            ‖(R ε hε0 hεlt).inChart eW heW x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ)))
    (γ_W : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) W (2 * (d - (p' + 1))))
    (hKγ_comp : IsCompact K_γ)
    (hKγ_sub : K_γ ⊆ Subtype.val ⁻¹' (chartOpenInSmoothLocus Φ :
      Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (hγ_supp : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ y ∉ K_γ, ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W),
        y ∈ eW.source → γ_W.val.inChart eW heW (eW y) = 0) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    ∀ δ > 0, ∃ ε₁ > 0, ∃ hε₁_le : ε₁ ≤ ε₀, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₁),
      ‖compactManifoldIntegral d W
          (compactCInfCastDeg (by omega : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d)
            (compactCInfWedgeRight d W (2 * (p' + 1)) (2 * (d - (p' + 1)))
              (R ε hε0 (hεlt.trans_le hε₁_le)) γ_W))‖ ≤ δ := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := isManifold_real_infty d (ULift.{u} (Fin d → ℂ))
  intro δ hδ
  have hcast : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d := by omega
  let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
  let U_Φ := chartOpenInSmoothLocus Φ
  by_cases hKne : K_γ.Nonempty
  · let ψ := finSplitEquiv d (p' + 1) hp
    let Ω := submanifoldChartULiftOpen.{u} Φ hp
    let h_Φ := submanifoldChartFromULiftOpen.{u} Φ hp
    let h_Φ_inv := submanifoldChartToULiftOpen.{u} Φ hp
    have hleft : ∀ w : Ω, h_Φ_inv.toFun (h_Φ.toFun w) = w := fun w ↦ by
      have htgt : ψ.symm w.val.down ∈ Φ.toOpenPartialHomeomorph.target := by
        rw [Φ.target_eq]; exact w.prop
      apply Subtype.ext; apply ULift.ext
      change ψ (Φ.toOpenPartialHomeomorph (Φ.toOpenPartialHomeomorph.symm (ψ.symm w.val.down))) =
        w.val.down
      rw [Φ.toOpenPartialHomeomorph.right_inv htgt, ψ.apply_symm_apply]
    have hright : ∀ y : U_Φ, h_Φ.toFun (h_Φ_inv.toFun y) = y := fun y ↦ by
      apply Subtype.ext; apply Subtype.ext
      change Φ.toOpenPartialHomeomorph.symm (ψ.symm (ψ (Φ.toOpenPartialHomeomorph y.val.val))) =
        y.val.val
      rw [ψ.symm_apply_apply, Φ.toOpenPartialHomeomorph.left_inv y.prop]
    let w₀ : Ω := ⟨ULift.up 0, (mem_submanifoldChartULiftOpen_iff Φ hp _).mpr (by
      rw [map_zero]; exact ⟨Metric.mem_ball_self Φ.hr₁, Metric.mem_ball_self Φ.hr₂⟩)⟩
    let eΩ := chartAt (Fin d → ℂ) w₀
    have heΩ : eΩ ∈ atlas (Fin d → ℂ) Ω := chart_mem_atlas _ w₀
    have heΩ_src : ∀ w : Ω, w ∈ eΩ.source := fun _ ↦ by
      rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl,
        OpenPartialHomeomorph.subtypeRestr_source]
      exact Set.mem_univ _
    have heΩ_tgt : eΩ.target = ULift.up ⁻¹' (Ω : Set (ULift.{u} (Fin d → ℂ))) :=
      Set.ext fun _ ↦ by
        rw [show eΩ = (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩ from rfl]
        simp [OpenPartialHomeomorph.subtypeRestr, uliftRealChart]; rfl
    let K_U₀ : Set U₀ := Subtype.val '' K_γ
    have hKU₀_comp : IsCompact K_U₀ := hKγ_comp.image continuous_subtypeVal
    have hKU₀_W : K_U₀ ⊆ (W : Set U₀) := by rintro _ ⟨y, _, rfl⟩; exact y.prop
    have hKU₀_Φ : K_U₀ ⊆ (U_Φ : Set U₀) := by rintro _ ⟨y, hy, rfl⟩; exact hKγ_sub hy
    let K_UΦ : Set U_Φ := Subtype.val ⁻¹' K_U₀
    have hKUΦ_comp : IsCompact K_UΦ := isCompact_preimage_opens U_Φ hKU₀_comp hKU₀_Φ
    let K_Ω : Set (Fin d → ℂ) := (fun w : Ω ↦ w.val.down) '' (h_Φ_inv.toFun '' K_UΦ)
    have hKΩ_comp : IsCompact K_Ω :=
      (hKUΦ_comp.image h_Φ_inv.continuous).image (continuous_uliftDown.comp continuous_subtypeVal)
    have hKΩ_ne : K_Ω.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hKne
      exact ⟨(h_Φ_inv.toFun ⟨y₀.val, hKγ_sub hy₀⟩).val.down,
        h_Φ_inv.toFun ⟨y₀.val, hKγ_sub hy₀⟩, ⟨⟨y₀.val, hKγ_sub hy₀⟩, ⟨y₀, hy₀, rfl⟩, rfl⟩, rfl⟩
    have hKΩ_tgt : K_Ω ⊆ eΩ.target := by
      rw [heΩ_tgt]; rintro _ ⟨w, _, rfl⟩; exact w.prop
    let Ω_int : Opens Ω := ⟨(fun w : Ω ↦ (h_Φ.toFun w).val) ⁻¹' (W : Set U₀),
      W.isOpen.preimage (continuous_subtypeVal.comp h_Φ.continuous)⟩
    have hKΩ_int : ∀ w ∈ K_Ω, eΩ.symm w ∈ Ω_int := by
      rintro w ⟨wΩ, ⟨yΦ, ⟨yW, hyW, hyEq⟩, rfl⟩, rfl⟩
      have hsym : eΩ.symm (h_Φ_inv.toFun yΦ).val.down = h_Φ_inv.toFun yΦ := by
        change eΩ.symm (eΩ (h_Φ_inv.toFun yΦ)) = _; exact eΩ.left_inv (heΩ_src _)
      change (h_Φ.toFun (eΩ.symm (h_Φ_inv.toFun yΦ).val.down)).val ∈ W
      rw [hsym, hright]; exact hyEq ▸ yW.prop
    obtain ⟨w₁, hw₁⟩ := hKΩ_ne
    let q₁ : Ω_int := ⟨eΩ.symm w₁, hKΩ_int w₁ hw₁⟩
    let e_int := chartAt (Fin d → ℂ) q₁
    have he_int : e_int ∈ atlas (Fin d → ℂ) Ω_int := chart_mem_atlas _ q₁
    have hKΩ_int_tgt : K_Ω ⊆ e_int.target := fun w hw ↦ by
      have heq : e_int ⟨eΩ.symm w, hKΩ_int w hw⟩ = w := eΩ.right_inv (hKΩ_tgt hw)
      rw [← heq]
      exact e_int.map_source (by
        change (⟨eΩ.symm w, hKΩ_int w hw⟩ : Ω_int) ∈
          (((uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr ⟨w₀⟩).subtypeRestr ⟨q₁⟩).source
        rw [OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.subtypeRestr_source]
        trivial)
    let h_int_W : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) Ω_int W :=
      RealSmoothMap.ofLocalChart (fun q : Ω_int ↦ ⟨(h_Φ.toFun q.val).val, q.prop⟩)
        (Continuous.subtype_mk (continuous_subtypeVal.comp
          (h_Φ.continuous.comp continuous_subtypeVal)) _) fun q ↦ by
        let yΦ := h_Φ.toFun q.val
        let yW : W := ⟨yΦ.val, q.prop⟩
        let e₁ := chartAt (Fin d → ℂ) q
        let e₂ := chartAt (Fin d → ℂ) yW
        refine ⟨e₁, chart_mem_atlas _ q, e₂, chart_mem_atlas _ yW,
          mem_chart_source _ q, mem_chart_source _ yW, ?_⟩
        have hcdOn := h_Φ.contDiffOn_inCharts (chart_mem_atlas _ q.val) (chart_mem_atlas _ yΦ)
        have hopen : IsOpen ((chartAt (Fin d → ℂ) q.val).target ∩
            (chartAt (Fin d → ℂ) q.val).symm ⁻¹'
              (h_Φ.toFun ⁻¹' (chartAt (Fin d → ℂ) yΦ).source)) :=
          (chartAt (Fin d → ℂ) q.val).isOpen_inter_preimage_symm
            ((chartAt (Fin d → ℂ) yΦ).open_source.preimage h_Φ.continuous)
        have hmem : chartAt (Fin d → ℂ) q.val q.val ∈
            (chartAt (Fin d → ℂ) q.val).target ∩
            (chartAt (Fin d → ℂ) q.val).symm ⁻¹'
              (h_Φ.toFun ⁻¹' (chartAt (Fin d → ℂ) yΦ).source) :=
          ⟨(chartAt (Fin d → ℂ) q.val).map_source (mem_chart_source (Fin d → ℂ) q.val), by
            change h_Φ.toFun ((chartAt (Fin d → ℂ) q.val).symm (chartAt (Fin d → ℂ) q.val q.val)) ∈
              (chartAt (Fin d → ℂ) yΦ).source
            rw [(chartAt (Fin d → ℂ) q.val).left_inv (mem_chart_source (Fin d → ℂ) q.val)]
            exact mem_chart_source (Fin d → ℂ) yΦ⟩
        have hcd' : ContDiffAt ℝ ∞ (chartAt (Fin d → ℂ) yΦ ∘ h_Φ.toFun ∘
            (chartAt (Fin d → ℂ) q.val).symm) (chartAt (Fin d → ℂ) q.val q.val) :=
          hcdOn.contDiffAt (hopen.mem_nhds hmem)
        have hev : (e₂ ∘ (fun t : Ω_int ↦ (⟨(h_Φ.toFun t.val).val, t.prop⟩ : W)) ∘ e₁.symm)
            =ᶠ[𝓝 (e₁ q)]
              (chartAt (Fin d → ℂ) yΦ ∘ h_Φ.toFun ∘ (chartAt (Fin d → ℂ) q.val).symm) := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ q))] with v hv
          have h1s : (e₁.symm v).val = (chartAt (Fin d → ℂ) q.val).symm v :=
            (chartAt (Fin d → ℂ) q.val).subtypeRestr_symm_apply ⟨q⟩ hv
          change chartAt (Fin d → ℂ) yΦ.val.val (h_Φ.toFun (e₁.symm v).val).val.val =
            chartAt (Fin d → ℂ) yΦ.val.val (h_Φ.toFun ((chartAt (Fin d → ℂ) q.val).symm v)).val.val
          rw [h1s]
        exact hcd'.congr_of_eventuallyEq hev
    obtain ⟨M_R, hMR_nn, hMR⟩ := exists_pullback_bound_on_compact h_int_W (ε₀ := ε₀)
      (s := 1 - (2 * (p' + 1) : ℤ)) R hR_bd e_int he_int hKΩ_comp hKΩ_int_tgt
    have hγ_cont : ContinuousOn (fun w ↦ ‖(realCInfPullbackForm h_int_W (2 * (d - (p' + 1)))
        γ_W.val).inChart e_int he_int w‖) K_Ω :=
      ((realCInfPullbackForm h_int_W (2 * (d - (p' + 1))) γ_W.val).contDiffOn e_int
        he_int).continuousOn.norm.mono hKΩ_int_tgt
    obtain ⟨M_γ_raw, hMγ_raw⟩ := hKΩ_comp.exists_bound_of_continuousOn hγ_cont
    let M_γ : ℝ := max M_γ_raw 0
    have hMγ_nn : 0 ≤ M_γ := le_max_right _ _
    have hMγ : ∀ w ∈ K_Ω, ‖(realCInfPullbackForm h_int_W (2 * (d - (p' + 1)))
        γ_W.val).inChart e_int he_int w‖ ≤ M_γ := fun w hw ↦ by
      have h1 := hMγ_raw w hw
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := hKΩ_comp.exists_isMaxOn ⟨w₁, hw₁⟩
      ((continuous_norm.comp (continuous_fst.comp ψ.symm.continuous)).continuousOn)
    obtain ⟨v_max, hv_max_mem, hv_max⟩ := hKΩ_comp.exists_isMaxOn ⟨w₁, hw₁⟩
      ((continuous_norm.comp (continuous_snd.comp ψ.symm.continuous)).continuousOn)
    have hu_lt : ‖(ψ.symm u_max).1‖ < Φ.r₁ := by
      have hm := (mem_submanifoldChartULiftOpen_iff Φ hp _).mp (heΩ_tgt ▸ hKΩ_tgt hu_max_mem)
      simpa [Metric.mem_ball, dist_zero_right] using hm.1
    have hv_lt : ‖(ψ.symm v_max).2‖ < Φ.r₂ := by
      have hm := (mem_submanifoldChartULiftOpen_iff Φ hp _).mp (heΩ_tgt ▸ hKΩ_tgt hv_max_mem)
      simpa [Metric.mem_ball, dist_zero_right] using hm.2
    let r₁' : ℝ := (‖(ψ.symm u_max).1‖ + Φ.r₁) / 2
    let r₂' : ℝ := (‖(ψ.symm v_max).2‖ + Φ.r₂) / 2
    have hr₁'_pos : 0 < r₁' := by dsimp only [r₁']; linarith [norm_nonneg (ψ.symm u_max).1, Φ.hr₁]
    have hr₁'_lt : r₁' < Φ.r₁ := by dsimp only [r₁']; linarith
    have hr₂'_pos : 0 < r₂' := by dsimp only [r₂']; linarith [norm_nonneg (ψ.symm v_max).2, Φ.hr₂]
    have hr₂'_lt : r₂' < Φ.r₂ := by dsimp only [r₂']; linarith
    obtain ⟨c₁, _, hc₁_pos, _, hbiLip⟩ :=
      subvariety_infDist_biLipschitz_inChart e_proj Φ hr₁'_pos hr₁'_lt hr₂'_pos hr₂'_lt
    let C_card : ℝ := (Fintype.card (Equiv.Perm.ModSumCongr
      (Fin (2 * (p' + 1))) (Fin (2 * (d - (p' + 1))))) : ℝ)
    let C_basis : ℝ := ∏ i : Fin (2 * d), ‖stdRealBasis d i‖
    let V_u : ℝ := (volume (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁')).toReal
    let V_v : ℝ := (volume (Metric.closedBall (0 : Fin (p' + 1) → ℂ) 1)).toReal
    let K_tot : ℝ := C_card * M_R * M_γ * C_basis * V_u * (C_supp / c₁) ^ (2 * (p' + 1)) * V_v
    have hKtot_nn : 0 ≤ K_tot := by
      dsimp only [K_tot, C_card, C_basis, V_u, V_v]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) hMR_nn) hMγ_nn)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) ENNReal.toReal_nonneg)
        (pow_nonneg (div_pos hC_pos hc₁_pos).le _)) ENNReal.toReal_nonneg
    let ε₁ : ℝ := min ε₀ (δ / (K_tot + 1))
    have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (div_pos hδ (by linarith))
    refine ⟨ε₁, hε₁_pos, min_le_left _ _, fun ε hε0 hεlt ↦ ?_⟩
    have hεlt₀ : ε < ε₀ := hεlt.trans_le (min_le_left _ _)
    let ω_W : CompactCInfForm (Fin d → ℂ) W (2 * d) :=
      compactCInfCastDeg hcast (compactCInfWedgeRight d W (2 * (p' + 1)) (2 * (d - (p' + 1)))
        (R ε hε0 hεlt₀) γ_W)
    have hωW_supp : ∀ y ∉ K_γ, ∀ (eW : OpenPartialHomeomorph W (Fin d → ℂ))
        (heW : eW ∈ atlas (Fin d → ℂ) W), y ∈ eW.source → ω_W.val.inChart eW heW (eW y) = 0 :=
      fun y hy eW heW hyeW ↦ by
        change altDomCast hcast (altWedge ((R ε hε0 hεlt₀).inChart eW heW (eW y))
          (γ_W.val.inChart eW heW (eW y))) = 0
        rw [hγ_supp y hy eW heW hyeW, altWedge_zero_right_form, map_zero]
    let ω_U₀ : CompactCInfForm (Fin d → ℂ) U₀ (2 * d) :=
      compactCInfExtendByZeroForm (Fin d → ℂ) W (2 * d) ω_W
    have hωU₀_supp : ∀ y ∉ K_U₀, ∀ (eU : OpenPartialHomeomorph U₀ (Fin d → ℂ))
        (heU : eU ∈ atlas (Fin d → ℂ) U₀), y ∈ eU.source → ω_U₀.val.inChart eU heU (eU y) = 0 :=
      fun y hy eU heU hyeU ↦
        compactCInfExtendByZeroForm_vanish_of_notMem_image W ω_W hωW_supp heU
          (eU.map_source hyeU) (by rwa [eU.left_inv hyeU])
    let ω_Φ : CompactCInfForm (Fin d → ℂ) U_Φ (2 * d) :=
      restrictCompactCInfForm U_Φ ω_U₀.val hKU₀_comp hKU₀_Φ hωU₀_supp
    have hI_eq_Φ : compactManifoldIntegral d W ω_W = compactManifoldIntegral d U_Φ ω_Φ := by
      rw [← compactManifoldIntegral_extendByZero W ω_W,
        ← compactManifoldIntegral_extendByZero U_Φ ω_Φ]
      congr 1; exact Subtype.ext (extendByZero_restrictCompactCInfForm U_Φ ω_U₀.val hKU₀_comp
        hKU₀_Φ hωU₀_supp).symm
    have hI_eq_Ω := compactManifoldIntegral_pullback_eq_of_biholomorphism h_Φ h_Φ_inv hleft hright
      (submanifoldChartFromULiftOpen_holo Φ hp) ω_Φ
    let ω_Ω : CompactCInfForm (Fin d → ℂ) Ω (2 * d) := ⟨realCInfPullbackForm h_Φ (2 * d) ω_Φ.val,
      ⟨h_Φ_inv.toFun '' K_UΦ, hKUΦ_comp.image h_Φ_inv.continuous, fun q hq e₁ he₁ hq₁ ↦ by
        have hnot : h_Φ.toFun q ∉ K_UΦ := fun hm ↦ hq ⟨h_Φ.toFun q, hm, hleft q⟩
        let e₂ := chartAt (Fin d → ℂ) (h_Φ.toFun q)
        have hsym : e₁.symm (e₁ q) = q := e₁.left_inv hq₁
        rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val he₁ (chart_mem_atlas _ _)
          (e₁.map_source hq₁) (by rw [hsym]; exact mem_chart_source _ _)]
        have h0 : ω_Φ.val.inChart e₂ (chart_mem_atlas _ _) (e₂ (h_Φ.toFun q)) = 0 := by
          dsimp only [ω_Φ, restrictCompactCInfForm]
          rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
            (chart_mem_atlas _ _) (chart_mem_atlas _ (h_Φ.toFun q).val)
            (e₂.map_source (mem_chart_source _ _))
            (by rw [e₂.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
            e₂.left_inv (mem_chart_source _ _)]
          dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
          rw [hωU₀_supp (h_Φ.toFun q).val hnot (chartAt _ _) (chart_mem_atlas _ _)
            (mem_chart_source _ _)]
          ext _; rfl
        change (ω_Φ.val.inChart e₂ (chart_mem_atlas _ _)
          (e₂ (h_Φ.toFun (e₁.symm (e₁ q))))).compContinuousLinearMap _ = 0
        rw [hsym, h0]; ext _; rfl⟩⟩
    have hI_chart : compactManifoldIntegral d W ω_W =
        ∫ w in eΩ.target, (realCInfPullbackForm h_Φ (2 * d) ω_Φ.val).inChart eΩ heΩ w
          (stdRealBasis d) := by
      rw [hI_eq_Φ, ← hI_eq_Ω]
      exact compactManifoldIntegral_eq_chartIntegral_of_support_subset heΩ ω_Ω
        (hKUΦ_comp.image h_Φ_inv.continuous) (fun q _ ↦ heΩ_src q) (fun e' he' w hw hnot ↦ by
          have hnot' : h_Φ.toFun (e'.symm w) ∉ K_UΦ := fun hm ↦ hnot ⟨_, hm, hleft _⟩
          have hsrc : e'.symm w ∈ e'.source := e'.map_target hw
          have hr := e'.right_inv hw
          rw [← hr]
          have hsym : e'.symm (e' (e'.symm w)) = e'.symm w := e'.left_inv hsrc
          let e₂ := chartAt (Fin d → ℂ) (h_Φ.toFun (e'.symm w))
          rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val he' (chart_mem_atlas _ _)
            (e'.map_source hsrc) (by rw [hsym]; exact mem_chart_source _ _)]
          have h0Φ : ω_Φ.val.inChart e₂ (chart_mem_atlas _ _) (e₂ (h_Φ.toFun (e'.symm w))) = 0 := by
            dsimp only [ω_Φ, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
              (chart_mem_atlas _ _) (chart_mem_atlas _ (h_Φ.toFun (e'.symm w)).val)
              (e₂.map_source (mem_chart_source _ _))
              (by rw [e₂.left_inv (mem_chart_source _ _)]; exact mem_chart_source _ _),
              e₂.left_inv (mem_chart_source _ _)]
            dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
            rw [hωU₀_supp (h_Φ.toFun (e'.symm w)).val hnot' (chartAt _ _) (chart_mem_atlas _ _)
              (mem_chart_source _ _)]
            ext _; rfl
          change (ω_Φ.val.inChart e₂ (chart_mem_atlas _ _)
            (e₂ (h_Φ.toFun (e'.symm (e' (e'.symm w)))))).compContinuousLinearMap _ = 0
          rw [hsym, h0Φ]; ext _; rfl)
    let S_ε : Set (Fin d → ℂ) := ψ '' (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁' ×ˢ
      Metric.closedBall (0 : Fin (p' + 1) → ℂ) ((C_supp / c₁) * ε))
    have hSε_meas : MeasurableSet S_ε :=
      ((isCompact_closedBall 0 r₁').prod (isCompact_closedBall 0 _)).image
        ψ.continuous |>.isClosed.measurableSet
    have hSε_vol : volume S_ε =
        volume (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁') *
        (ENNReal.ofReal (((C_supp / c₁) * ε) ^ (2 * (p' + 1))) *
          volume (Metric.closedBall (0 : Fin (p' + 1) → ℂ) 1)) := by
      have hmp := finSplitEquiv_measurePreserving d (p' + 1) hp
      have himg : S_ε = ψ.symm ⁻¹' (Metric.closedBall 0 r₁' ×ˢ
          Metric.closedBall 0 ((C_supp / c₁) * ε)) := by
        ext w; simp only [S_ε, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨q, hq, hEq⟩ ↦ by rwa [← hEq, ψ.symm_apply_apply],
          fun hq ↦ ⟨ψ.symm w, hq, ψ.apply_symm_apply w⟩⟩
      have hpre : volume S_ε =
          volume (Metric.closedBall (0 : Fin (d - (p' + 1)) → ℂ) r₁' ×ˢ
            Metric.closedBall (0 : Fin (p' + 1) → ℂ) ((C_supp / c₁) * ε)) := by
        rw [himg]
        exact (MeasureTheory.MeasurePreserving.symm ψ.toHomeomorph.toMeasurableEquiv
          hmp).measure_preimage
          ((Metric.isClosed_closedBall.prod
            Metric.isClosed_closedBall).measurableSet.nullMeasurableSet)
      rw [hpre, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      congr 1
      have hsm : Metric.closedBall (0 : Fin (p' + 1) → ℂ) ((C_supp / c₁) * ε) =
          ((C_supp / c₁) * ε) • Metric.closedBall (0 : Fin (p' + 1) → ℂ) 1 := by
        rw [smul_closedBall ((C_supp / c₁) * ε) (0 : Fin (p' + 1) → ℂ) zero_le_one, smul_zero,
          Real.norm_of_nonneg (mul_pos (div_pos hC_pos hc₁_pos) hε0).le, mul_one]
      have hfr : Module.finrank ℝ (Fin (p' + 1) → ℂ) = 2 * (p' + 1) := by
        rw [Module.finrank_pi_fintype ℝ]
        simp [Complex.finrank_real_complex, mul_comm]
      rw [hsm, MeasureTheory.Measure.addHaar_smul, hfr,
        abs_of_nonneg (pow_nonneg (mul_pos (div_pos hC_pos hc₁_pos) hε0).le _)]
    have hSε_fin : volume S_ε < ⊤ := by
      rw [hSε_vol]
      exact ENNReal.mul_lt_top (isCompact_closedBall 0 r₁').measure_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall 0 1).measure_lt_top)
    let f_ε : (Fin d → ℂ) → ℂ := fun w ↦
      (realCInfPullbackForm h_Φ (2 * d) ω_Φ.val).inChart eΩ heΩ w (stdRealBasis d)
    have hfε_zero_out : ∀ w, w ∉ eΩ.target ∩ S_ε → f_ε w = 0 := fun w hw ↦ by
      by_cases hwt : w ∈ eΩ.target
      · by_cases hwK : w ∈ K_Ω
        · have hw_notS : w ∉ S_ε := fun hS ↦ hw ⟨hwt, hS⟩
          have hu_le : ‖(ψ.symm w).1‖ ≤ r₁' := by
            have h1 : ‖(ψ.symm w).1‖ ≤ ‖(ψ.symm u_max).1‖ := hu_max hwK
            dsimp only [r₁']; linarith
          have hv_le : ‖(ψ.symm w).2‖ ≤ r₂' := by
            have h1 : ‖(ψ.symm w).2‖ ≤ ‖(ψ.symm v_max).2‖ := hv_max hwK
            dsimp only [r₂']; linarith
          have hv_gt : (C_supp / c₁) * ε < ‖(ψ.symm w).2‖ := by
            by_contra hle; push Not at hle
            exact hw_notS ⟨ψ.symm w, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩, ψ.apply_symm_apply w⟩
          have hgauge_gt : C_supp * ε <
              subvarietyGauge (d := d) e_proj η (h_Φ.toFun (eΩ.symm w)).val := by
            have hbl := (hbiLip (ψ.symm w).1 (ψ.symm w).2
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le)
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le)).1
            have hpt : (h_Φ.toFun (eΩ.symm w)).val.val =
                Φ.toOpenPartialHomeomorph.symm (ψ.symm w) := by
              change Φ.toOpenPartialHomeomorph.symm (ψ.symm (eΩ.symm w).val.down) = _
              have hr : (eΩ.symm w).val.down = w := eΩ.right_inv hwt
              rw [hr]
            have hsq := norm_le_sqrt_complexSqNorm (ψ.symm w).2
            have hsc : C_supp * ε < c₁ * ‖(ψ.symm w).2‖ := by
              have := mul_lt_mul_of_pos_left hv_gt hc₁_pos
              rwa [← mul_assoc, mul_div_cancel₀ _ hc₁_pos.ne'] at this
            change C_supp * ε < Metric.infDist (smoothProjectiveEuclideanEmbed e_proj
              (h_Φ.toFun (eΩ.symm w)).val.val) _
            rw [hpt]; nlinarith
          let yW : W := ⟨(h_Φ.toFun (eΩ.symm w)).val, hKΩ_int w hwK⟩
          have hyW_mem : yW ∈ K_γ := by
            rcases hwK with ⟨_, ⟨yΦ, ⟨y', hy', hy'Eq⟩, rfl⟩, hwEq⟩
            have hsym : eΩ.symm w = h_Φ_inv.toFun yΦ := by
              rw [← hwEq]; change eΩ.symm (eΩ (h_Φ_inv.toFun yΦ)) = _; exact eΩ.left_inv (heΩ_src _)
            have hval : yW.val = y'.val := by
              change (h_Φ.toFun (eΩ.symm w)).val = y'.val
              rw [hsym, hright]; exact hy'Eq.symm
            exact (Subtype.ext hval : yW = y') ▸ hy'
          have hR0 := hR_van ε hε0 hεlt₀ yW hyW_mem hgauge_gt (chartAt _ yW) (chart_mem_atlas _ yW)
            (mem_chart_source _ yW)
          have hωW0 : ω_W.val.inChart (chartAt _ yW) (chart_mem_atlas _ yW)
              (chartAt _ yW yW) = 0 := by
            change altDomCast hcast (altWedge ((R ε hε0 hεlt₀).inChart (chartAt _ yW)
              (chart_mem_atlas _ yW) (chartAt _ yW yW)) _) = 0
            rw [hR0, altWedge_zero_left_form, map_zero]
          have hωΦ0 : ω_Φ.val.inChart (chartAt _ (h_Φ.toFun (eΩ.symm w)))
              (chart_mem_atlas _ _) (chartAt _ (h_Φ.toFun (eΩ.symm w)) (h_Φ.toFun (eΩ.symm w))) =
              0 := by
            let yΦ := h_Φ.toFun (eΩ.symm w)
            let eΦ := chartAt (Fin d → ℂ) yΦ
            let eU := chartAt (Fin d → ℂ) yΦ.val
            dsimp only [ω_Φ, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
            have h0U : ω_U₀.val.inChart eU (chart_mem_atlas _ yΦ.val) (eU yΦ.val) = 0 := by
              rw [compactCInfExtendByZeroForm_inChart_of_mem W ω_W (chart_mem_atlas _ yΦ.val)
                (eU.map_source (mem_chart_source _ yΦ.val))
                (by rw [eU.left_inv (mem_chart_source _ yΦ.val)]; exact hKΩ_int w hwK)]
              dsimp only
              let yW' : W := ⟨eU.symm (eU yΦ.val), by
                rw [eU.left_inv (mem_chart_source _ yΦ.val)]; exact hKΩ_int w hwK⟩
              have heq_y : yW' = yW := Subtype.ext (eU.left_inv (mem_chart_source _ yΦ.val))
              have hch : ω_W.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
                  (chartAt (Fin d → ℂ) yW' yW') = 0 := by
                rw [heq_y]; exact hωW0
              change (ω_W.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
                (chartAt (Fin d → ℂ) yW' yW')).compContinuousLinearMap _ = 0
              rw [hch]; ext _; rfl
            rw [h0U]; ext _; rfl
          dsimp only [f_ε]
          rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val heΩ
            (chart_mem_atlas _ (h_Φ.toFun (eΩ.symm w))) hwt (mem_chart_source _ _), hωΦ0]
          rfl
        · have hnot : h_Φ.toFun (eΩ.symm w) ∉ K_UΦ := fun hm ↦
            hwK ⟨h_Φ_inv.toFun (h_Φ.toFun (eΩ.symm w)), ⟨_, hm, rfl⟩, by
              rw [hleft]; exact eΩ.right_inv hwt⟩
          let yΦ := h_Φ.toFun (eΩ.symm w)
          let eΦ := chartAt (Fin d → ℂ) yΦ
          dsimp only [f_ε]
          rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val heΩ (chart_mem_atlas _ yΦ) hwt
            (mem_chart_source _ yΦ)]
          have h0Φ : ω_Φ.val.inChart eΦ (chart_mem_atlas _ yΦ) (eΦ yΦ) = 0 := by
            dsimp only [ω_Φ, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
            rw [hωU₀_supp yΦ.val hnot (chartAt _ _) (chart_mem_atlas _ _) (mem_chart_source _ _)]
            ext _; rfl
          rw [h0Φ]; rfl
      · dsimp only [f_ε]
        rw [(realCInfPullbackForm h_Φ (2 * d) ω_Φ.val).zero_outside eΩ heΩ w hwt]; rfl
    have hpt_bd : ∀ w ∈ eΩ.target ∩ S_ε,
        ‖f_ε w‖ ≤ (C_card * M_R * M_γ * C_basis) * ε ^ (1 - (2 * (p' + 1) : ℤ)) := fun w hw ↦ by
      by_cases hwK : w ∈ K_Ω
      · have hwt : w ∈ eΩ.target := hw.1
        have hw_int : w ∈ e_int.target := hKΩ_int_tgt hwK
        have hinc_eq : (realCInfPullbackForm h_Φ (2 * d) ω_Φ.val).inChart eΩ heΩ w =
            (realCInfPullbackForm h_int_W (2 * d) ω_W.val).inChart e_int he_int w := by
          let q : Ω_int := ⟨eΩ.symm w, hKΩ_int w hwK⟩
          have heq_sym : e_int.symm w = q := by
            apply Subtype.ext; apply Subtype.ext; apply ULift.ext
            have h1 : (e_int.symm w).val = (chartAt (Fin d → ℂ) q₁.val).symm w :=
              (chartAt (Fin d → ℂ) q₁.val).subtypeRestr_symm_apply ⟨q₁⟩ hw_int
            have h2 : (eΩ.symm w).val = (uliftRealChart.{u} (Fin d → ℂ)).symm w :=
              (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr_symm_apply ⟨w₀⟩ hwt
            have h3 : ((chartAt (Fin d → ℂ) q₁.val).symm w).val =
                (uliftRealChart.{u} (Fin d → ℂ)).symm w :=
              (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr_symm_apply ⟨q₁.val⟩ hw_int.1
            rw [h1, h3, h2]
          let yΦ := h_Φ.toFun (eΩ.symm w)
          let yW : W := h_int_W.toFun q
          let eΦ := chartAt (Fin d → ℂ) yΦ
          let eU := chartAt (Fin d → ℂ) yΦ.val
          let eW := chartAt (Fin d → ℂ) yW
          rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val heΩ (chart_mem_atlas _ yΦ) hwt
            (mem_chart_source _ yΦ),
            realCInfPullbackForm_inChart_of_mem h_int_W ω_W.val he_int (chart_mem_atlas _ yW)
              hw_int (by rw [heq_sym]; exact mem_chart_source _ yW), heq_sym]
          have hωΦ_eq : ω_Φ.val.inChart eΦ (chart_mem_atlas _ yΦ) (eΦ yΦ) =
              ω_W.val.inChart eW (chart_mem_atlas _ yW) (eW yW) := by
            dsimp only [ω_Φ, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
            rw [compactCInfExtendByZeroForm_inChart_of_mem W ω_W (chart_mem_atlas _ yΦ.val)
                (eU.map_source (mem_chart_source _ yΦ.val))
                (by rw [eU.left_inv (mem_chart_source _ yΦ.val)]; exact hKΩ_int w hwK)]
            dsimp only
            have hev1 : (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_Φ).toFun ∘
                eΦ.symm) =ᶠ[𝓝 (eΦ yΦ)] _root_.id := by
              filter_upwards [eΦ.open_target.mem_nhds (eΦ.map_source (mem_chart_source _ yΦ))]
                with v hv
              have hs : (eΦ.symm v).val = eU.symm v := eU.subtypeRestr_symm_apply ⟨yΦ⟩ hv
              change eU (eΦ.symm v).val = v; rw [hs, eU.right_inv hv.1]
            have hev2 : (chartAt (Fin d → ℂ) yΦ.val ∘ eU.symm) =ᶠ[𝓝 (eU yΦ.val)] _root_.id := by
              filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source _ yΦ.val))]
                with v hv
              exact eU.right_inv hv
            let yW' : W := ⟨eU.symm (eU yΦ.val), by
              rw [eU.left_inv (mem_chart_source _ yΦ.val)]; exact hKΩ_int w hwK⟩
            have heq_yW : yW' = yW := Subtype.ext (eU.left_inv (mem_chart_source _ yΦ.val))
            have hptW : ω_W.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
                (chartAt (Fin d → ℂ) yW' yW') =
                ω_W.val.inChart eW (chart_mem_atlas _ yW) (eW yW) := by
              rw [heq_yW]
            have heq_ch : chartAt (Fin d → ℂ) yW'.val = chartAt (Fin d → ℂ) yΦ.val := by
              rw [congrArg Subtype.val heq_yW]; rfl
            change ((ω_W.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
              (chartAt (Fin d → ℂ) yW' yW')).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) yW'.val ∘ eU.symm)
                (eU yΦ.val))).compContinuousLinearMap
              (fderiv ℝ (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_Φ).toFun ∘ eΦ.symm)
                (eΦ yΦ)) = _
            rw [hptW, heq_ch, hev1.fderiv_eq, hev2.fderiv_eq, fderiv_id, fderiv_id]; ext _; rfl
          have hev_tr : (eΦ ∘ h_Φ.toFun ∘ eΩ.symm) =ᶠ[𝓝 w] (eW ∘ h_int_W.toFun ∘ e_int.symm) := by
            filter_upwards [e_int.open_target.mem_nhds hw_int] with v hv
            have h1 : (e_int.symm v).val = (chartAt (Fin d → ℂ) q₁.val).symm v :=
              (chartAt (Fin d → ℂ) q₁.val).subtypeRestr_symm_apply ⟨q₁⟩ hv
            have h3 : ((chartAt (Fin d → ℂ) q₁.val).symm v).val =
                (uliftRealChart.{u} (Fin d → ℂ)).symm v :=
              (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr_symm_apply ⟨q₁.val⟩ hv.1
            have hvΩ : v ∈ eΩ.target := by
              rw [heΩ_tgt]
              change ULift.up v ∈ Ω
              have hval : ((e_int.symm v).val).val = ULift.up v := by rw [h1, h3]; rfl
              rw [← hval]; exact (e_int.symm v).val.prop
            have hsym_v : (e_int.symm v).val = eΩ.symm v := by
              apply Subtype.ext; apply ULift.ext
              have h2 : (eΩ.symm v).val = (uliftRealChart.{u} (Fin d → ℂ)).symm v :=
                (uliftRealChart.{u} (Fin d → ℂ)).subtypeRestr_symm_apply ⟨w₀⟩ hvΩ
              rw [h1, h3, h2]
            change chartAt (Fin d → ℂ) yΦ.val.val (h_Φ.toFun (eΩ.symm v)).val.val =
              chartAt (Fin d → ℂ) yΦ.val.val (h_Φ.toFun (e_int.symm v).val).val.val
            rw [hsym_v]
          rw [hωΦ_eq, hev_tr.fderiv_eq]
        have hpb_w : (realCInfPullbackForm h_int_W (2 * d) ω_W.val).inChart e_int he_int w =
            altDomCast hcast (altWedge
              ((realCInfPullbackForm h_int_W (2 * (p' + 1)) (R ε hε0 hεlt₀)).inChart e_int
                he_int w)
              ((realCInfPullbackForm h_int_W (2 * (d - (p' + 1))) γ_W.val).inChart e_int
                he_int w)) := by
          let yW := h_int_W.toFun (e_int.symm w)
          rw [realCInfPullbackForm_inChart_of_mem h_int_W ω_W.val he_int (chart_mem_atlas _ yW)
            hw_int (mem_chart_source _ yW),
            realCInfPullbackForm_inChart_of_mem h_int_W (R ε hε0 hεlt₀) he_int
              (chart_mem_atlas _ yW) hw_int (mem_chart_source _ yW),
            realCInfPullbackForm_inChart_of_mem h_int_W γ_W.val he_int (chart_mem_atlas _ yW)
              hw_int (mem_chart_source _ yW)]
          ext v
          change (altDomCast hcast (altWedge ((R ε hε0 hεlt₀).inChart (chartAt _ yW) _ _)
            (γ_W.val.inChart (chartAt _ yW) _ _)))
            (fderiv ℝ (chartAt (Fin d → ℂ) yW ∘ h_int_W.toFun ∘ e_int.symm) w ∘ v) = _
          rw [altDomCast_apply, altDomCast_apply, Function.comp_assoc,
            ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
            altWedge_compContinuousLinearMap]
        dsimp only [f_ε]; rw [hinc_eq, hpb_w]
        calc ‖(altDomCast hcast (altWedge _ _)) (stdRealBasis d)‖
            ≤ ‖altDomCast hcast (altWedge
                ((realCInfPullbackForm h_int_W (2 * (p' + 1)) (R ε hε0 hεlt₀)).inChart e_int
                  he_int w)
                ((realCInfPullbackForm h_int_W (2 * (d - (p' + 1))) γ_W.val).inChart e_int
                  he_int w))‖ * C_basis :=
              ContinuousAlternatingMap.le_opNorm _ (stdRealBasis d)
          _ ≤ ‖altWedge
                ((realCInfPullbackForm h_int_W (2 * (p' + 1)) (R ε hε0 hεlt₀)).inChart e_int
                  he_int w)
                ((realCInfPullbackForm h_int_W (2 * (d - (p' + 1))) γ_W.val).inChart e_int
                  he_int w)‖ * C_basis :=
              mul_le_mul_of_nonneg_right (altDomCast_norm_le hcast _)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ ≤ (C_card * ‖(realCInfPullbackForm h_int_W (2 * (p' + 1)) (R ε hε0 hεlt₀)).inChart
                e_int he_int w‖ *
              ‖(realCInfPullbackForm h_int_W (2 * (d - (p' + 1))) γ_W.val).inChart e_int
                he_int w‖) * C_basis :=
              mul_le_mul_of_nonneg_right (altWedge_norm_le _ _)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ ≤ (C_card * (M_R * ε ^ (1 - (2 * (p' + 1) : ℤ))) * M_γ) * C_basis := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
                (hMR ε hε0 hεlt₀ w hwK) (Nat.cast_nonneg _)) (hMγ w hwK) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hMR_nn (zpow_nonneg hε0.le _))))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = (C_card * M_R * M_γ * C_basis) * ε ^ (1 - (2 * (p' + 1) : ℤ)) := by ring
      · have hnot : h_Φ.toFun (eΩ.symm w) ∉ K_UΦ := fun hm ↦
          hwK ⟨h_Φ_inv.toFun (h_Φ.toFun (eΩ.symm w)), ⟨_, hm, rfl⟩, by
            rw [hleft]; exact eΩ.right_inv hw.1⟩
        let yΦ := h_Φ.toFun (eΩ.symm w)
        let eΦ := chartAt (Fin d → ℂ) yΦ
        have hf0 : f_ε w = 0 := by
          dsimp only [f_ε]
          rw [realCInfPullbackForm_inChart_of_mem h_Φ ω_Φ.val heΩ (chart_mem_atlas _ yΦ) hw.1
            (mem_chart_source _ yΦ)]
          have h0Φ : ω_Φ.val.inChart eΦ (chart_mem_atlas _ yΦ) (eΦ yΦ) = 0 := by
            dsimp only [ω_Φ, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_Φ) ω_U₀.val
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
            rw [hωU₀_supp yΦ.val hnot (chartAt _ _) (chart_mem_atlas _ _) (mem_chart_source _ _)]
            ext _; rfl
          rw [h0Φ]; rfl
        rw [hf0, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMR_nn) hMγ_nn)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (zpow_nonneg hε0.le _)
    have hint_eq : (∫ w in eΩ.target, f_ε w) = ∫ w in eΩ.target ∩ S_ε, f_ε w :=
      MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        eΩ.open_target.measurableSet.nullMeasurableSet Set.inter_subset_left
        (Filter.Eventually.of_forall fun w hw ↦ hfε_zero_out w hw.2)
    have hvol_le : (volume (eΩ.target ∩ S_ε)).toReal ≤
        V_u * ((C_supp / c₁) * ε) ^ (2 * (p' + 1)) * V_v := by
      have h1 : volume (eΩ.target ∩ S_ε) ≤ volume S_ε := measure_mono Set.inter_subset_right
      have h2 := ENNReal.toReal_mono hSε_fin.ne h1
      rw [hSε_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (mul_pos (div_pos hC_pos hc₁_pos) hε0).le _)] at h2
      linarith
    have hpow_mul : ε ^ (1 - (2 * (p' + 1) : ℤ)) * ε ^ (2 * (p' + 1)) = ε := by
      rw [← zpow_natCast ε (2 * (p' + 1)), ← zpow_add₀ hε0.ne']
      have : (1 - (2 * (p' + 1) : ℤ)) + ((2 * (p' + 1) : ℕ) : ℤ) = 1 := by omega
      rw [this, zpow_one]
    rw [hI_chart, hint_eq]
    calc ‖∫ w in eΩ.target ∩ S_ε, f_ε w‖
        ≤ ((C_card * M_R * M_γ * C_basis) * ε ^ (1 - (2 * (p' + 1) : ℤ))) *
            (volume (eΩ.target ∩ S_ε)).toReal :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const
            ((measure_mono Set.inter_subset_right).trans_lt hSε_fin) hpt_bd
      _ ≤ ((C_card * M_R * M_γ * C_basis) * ε ^ (1 - (2 * (p' + 1) : ℤ))) *
            (V_u * ((C_supp / c₁) * ε) ^ (2 * (p' + 1)) * V_v) :=
          mul_le_mul_of_nonneg_left hvol_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Nat.cast_nonneg _) hMR_nn) hMγ_nn) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (zpow_nonneg hε0.le _))
      _ = K_tot * (ε ^ (1 - (2 * (p' + 1) : ℤ)) * ε ^ (2 * (p' + 1))) := by
          dsimp only [K_tot]; rw [mul_pow]; ring
      _ = K_tot * ε := by rw [hpow_mul]
      _ ≤ K_tot * (δ / (K_tot + 1)) :=
          mul_le_mul_of_nonneg_left (hεlt.trans_le (min_le_right _ _)).le hKtot_nn
      _ = δ * (K_tot / (K_tot + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
      _ = δ := mul_one δ
  · refine ⟨ε₀, hε₀_pos, le_rfl, fun ε hε0 hεlt ↦ ?_⟩
    have h0 : compactCInfCastDeg hcast (compactCInfWedgeRight d W (2 * (p' + 1))
        (2 * (d - (p' + 1))) (R ε hε0 hεlt) γ_W) = 0 := by
      apply Subtype.ext; apply RealCInfForm.ext; intro eW heW x
      by_cases hx : x ∈ eW.target
      · have hnot : eW.symm x ∉ K_γ := fun hm ↦ hKne ⟨_, hm⟩
        have hsrc : eW.symm x ∈ eW.source := eW.map_target hx
        have hγ0 := hγ_supp (eW.symm x) hnot eW heW hsrc
        rw [eW.right_inv hx] at hγ0
        change altDomCast hcast (altWedge ((R ε hε0 hεlt).inChart eW heW x)
          (γ_W.val.inChart eW heW x)) = 0
        rw [hγ0, altWedge_zero_right_form, map_zero]
      · exact (compactCInfCastDeg hcast _).val.zero_outside eW heW x hx
    rw [h0, map_zero, norm_zero]; exact hδ.le

/-- **Zero-Extension Outside Tubular Neighborhood (`gluedThomForms_extend_zero_far`)**:
given a closed `2(p'+1)`-form `Θ_ε` on `W_m : Opens U₀` vanishing on
`{C_supp * ε < subvarietyGauge}` and representing `targetRelThomClass η hη W_m`, extends it by `0`
to `N_ε := W_m ⊔ {C_supp * ε < subvarietyGauge}` with unchanged relative Thom class. -/
private lemma gluedThomForms_extend_zero_far {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    (W_m : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    {C_supp ε : ℝ} (hC_pos : 0 < C_supp) (hε0 : 0 < ε)
    (Θ_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)))
    (hΘ_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfExtDeriv (Fin d → ℂ) W_m (2 * (p' + 1)) Θ_ε = 0)
    (hΘ_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (y : W_m), C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_m),
          y ∈ eW.source → Θ_ε.inChart eW heW (eW y) = 0)
    (hΘ_cls : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      let A_W : Set W_m := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
      have hA_sub : A_W ⊆ Subtype.val ⁻¹'
          (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
        have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
          Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
        have hy' : C_supp * ε < subvarietyGauge (d := d) e_proj η y.val := hy
        rw [h0] at hy'; nlinarith
      deRhamRelClass A_W Θ_ε hΘ_cl hΘ_van = targetRelThomClass η hη W_m A_W hA_sub) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    let O_far : Opens U₀ := ⟨{y | C_supp * ε < subvarietyGauge (d := d) e_proj η y},
      isOpen_lt continuous_const (subvarietyGauge_continuous (d := d) e_proj η)⟩
    let N_ε : Opens U₀ := W_m ⊔ O_far
    ∃ (Θ_ext : RealCInfForm (Fin d → ℂ) N_ε (2 * (p' + 1)))
      (hΘext_cl : realCInfExtDeriv (Fin d → ℂ) N_ε (2 * (p' + 1)) Θ_ext = 0)
      (hΘext_van : ∀ (y : N_ε), C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eN : OpenPartialHomeomorph N_ε (Fin d → ℂ)) (heN : eN ∈ atlas (Fin d → ℂ) N_ε),
          y ∈ eN.source → Θ_ext.inChart eN heN (eN y) = 0),
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (le_sup_left : W_m ≤ N_ε)) (2 * (p' + 1)) Θ_ext = Θ_ε ∧
      (let A_N : Set N_ε := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
       have hAN_sub : A_N ⊆ Subtype.val ⁻¹'
           (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
         have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
           Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
         have hy' : C_supp * ε < subvarietyGauge (d := d) e_proj η y.val := hy
         rw [h0] at hy'; nlinarith
       deRhamRelClass A_N Θ_ext hΘext_cl hΘext_van = targetRelThomClass η hη N_ε A_N hAN_sub) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀ O_far N_ε
  let U_A : Opens N_ε := ⟨Subtype.val ⁻¹' (W_m : Set U₀),
    W_m.isOpen.preimage continuous_subtypeVal⟩
  let U_B : Opens N_ε := ⟨Subtype.val ⁻¹' (O_far : Set U₀),
    O_far.isOpen.preimage continuous_subtypeVal⟩
  have hAB : U_A ⊔ U_B = ⊤ := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]; exact x.prop
  have : SigmaCompactSpace N_ε := sigmaCompactSpace_opens_ambient η N_ε
  obtain ⟨ρ_A, ρ_B, hρA_cd, hρB_cd, hρA_supp, hρB_supp, hρ_sum⟩ :=
    exists_two_smooth_partition_of_unity (E := Fin d → ℂ) hAB
  let Θ_ext := gluedStepΘ (p' := p') (le_refl W_m) (le_refl O_far) ρ_A ρ_B hρA_cd hρB_cd
    hρA_supp hρB_supp Θ_ε 0 0
  have hη_d : realCInfExtDeriv (Fin d → ℂ) (W_m ⊓ O_far : Opens U₀) (2 * p' + 1) 0 =
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_left : W_m ⊓ O_far ≤ W_m)) (2 * (p' + 1)) Θ_ε -
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
        (inf_le_right : W_m ⊓ O_far ≤ O_far)) (2 * (p' + 1)) 0 := by
    rw [map_zero, map_zero, sub_zero]
    symm; apply RealCInfForm.ext; intro e he w
    by_cases hw : w ∈ e.target
    · let yO := e.symm w
      let yW : W_m := ⟨yO.val, yO.prop.1⟩
      rw [realCInfPullbackForm_inChart_of_mem _ Θ_ε he (chart_mem_atlas _ yW) hw
        (mem_chart_source _ yW)]
      have h0 := hΘ_van yW yO.prop.2 (chartAt _ yW) (chart_mem_atlas _ yW) (mem_chart_source _ yW)
      change (Θ_ε.inChart (chartAt _ yW) (chart_mem_atlas _ yW)
        (chartAt _ yW yW)).compContinuousLinearMap _ = 0
      rw [h0]; ext _; rfl
    · exact (realCInfPullbackForm _ _ _).zero_outside e he w hw
  obtain ⟨hA_g, hB_g, hcl_g, _⟩ := gluedStep_glue (le_refl W_m) (le_refl O_far) ρ_A ρ_B
    hρA_cd hρB_cd hρA_supp hρB_supp hρ_sum Θ_ε 0 hΘ_cl (map_zero _) 0 hη_d
  have hηA0 : gluedStepηA (p' := p') ρ_B hρB_cd hρB_supp (0 : RealCInfForm _ _ _) = 0 := by
    apply RealCInfForm.ext; intro e he w
    dsimp only [gluedStepηA, extendByZeroToLeft]
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceDIte]; split_ifs
      · rw [map_zero]
        change (_ : ℂ) • (0 : (Fin d → ℂ) [⋀^Fin (2 * p' + 1)]→L[ℝ] ℂ).compContinuousLinearMap _ =
          0
        ext _; simp
      · rfl
    · simp only [hw, ↓reduceDIte]; rfl
  have hηB0 : gluedStepηB (p' := p') ρ_A hρA_cd hρA_supp (0 : RealCInfForm _ _ _) = 0 := by
    apply RealCInfForm.ext; intro e he w
    dsimp only [gluedStepηB, extendByZeroToLeft]
    by_cases hw : w ∈ e.target
    · simp only [hw, ↓reduceDIte]; split_ifs
      · rw [map_zero, map_zero]
        change (_ : ℂ) • (0 : (Fin d → ℂ) [⋀^Fin (2 * p' + 1)]→L[ℝ] ℂ).compContinuousLinearMap _ =
          0
        ext _; simp
      · rfl
    · simp only [hw, ↓reduceDIte]; rfl
  rw [hηA0, map_zero, sub_zero] at hA_g
  rw [hηB0, map_zero, map_zero, zero_add] at hB_g
  have hres_W : realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
      (le_sup_left : W_m ≤ N_ε)) (2 * (p' + 1)) Θ_ext = Θ_ε := by
    let toUA : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_m U_A :=
      opensOuterToNested (fun x ↦ Or.inl x.prop) (fun x ↦ x.prop)
    have hfac : RealSmoothMap.opensInclusion (E := Fin d → ℂ) (le_sup_left : W_m ≤ N_ε) =
        (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_A).comp toUA :=
      RealSmoothMap.ext fun _ ↦ rfl
    rw [hfac, realCInfPullbackForm_comp, hA_g, ← realCInfPullbackForm_comp]
    have hid : (opensNestedToOuter (fun x : U_A ↦ (le_refl W_m) x.prop)).comp toUA =
        RealSmoothMap.id (Fin d → ℂ) W_m := RealSmoothMap.ext fun _ ↦ rfl
    rw [hid, realCInfPullbackForm_id]
  have hΘext_van : ∀ (y : N_ε), C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
      ∀ (eN : OpenPartialHomeomorph N_ε (Fin d → ℂ)) (heN : eN ∈ atlas (Fin d → ℂ) N_ε),
        y ∈ eN.source → Θ_ext.inChart eN heN (eN y) = 0 := fun y hy eN heN hyeN ↦ by
    let yB : U_B := ⟨y, hy⟩
    let eB := chartAt (Fin d → ℂ) yB
    have hpb := realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal U_B) Θ_ext
      (chart_mem_atlas _ yB) heN (eB.map_source (mem_chart_source _ yB))
      (by rw [eB.left_inv (mem_chart_source _ yB)]; exact hyeN)
    rw [hB_g] at hpb
    have h0 : (Θ_ext.inChart eN heN (eN y)).compContinuousLinearMap
        (fderiv ℝ (eN ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B).toFun ∘ eB.symm)
          (eB yB)) = 0 := by
      have h1 : (Θ_ext.inChart eN heN (eN ((RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ)
          U_B).toFun (eB.symm (eB yB))))).compContinuousLinearMap
          (fderiv ℝ (eN ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B).toFun ∘ eB.symm)
            (eB yB)) = 0 := by
        change _ = (0 : RealCInfForm (Fin d → ℂ) U_B (2 * (p' + 1))).inChart eB
          (chart_mem_atlas _ yB) (eB yB)
        rw [← hpb]
      rwa [eB.left_inv (mem_chart_source _ yB)] at h1
    have hev : (eN ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) U_B).toFun ∘ eB.symm)
        =ᶠ[𝓝 (eB yB)] (eN ∘ (chartAt (Fin d → ℂ) y).symm) := by
      filter_upwards [eB.open_target.mem_nhds (eB.map_source (mem_chart_source _ yB))] with v hv
      have hs : (eB.symm v).val = (chartAt (Fin d → ℂ) y).symm v :=
        (chartAt (Fin d → ℂ) y).subtypeRestr_symm_apply ⟨yB⟩ hv
      change eN (eB.symm v).val = eN ((chartAt (Fin d → ℂ) y).symm v); rw [hs]
    have hinv : (eN ∘ (chartAt (Fin d → ℂ) y).symm) =ᶠ[𝓝 (eB yB)]
        ((chartAt (Fin d → ℂ) y).symm.trans eN) := by
      filter_upwards [(chartAt (Fin d → ℂ) y).open_target.mem_nhds
        ((chartAt (Fin d → ℂ) y).map_source (mem_chart_source _ y))] with _ _; rfl
    have hcompat := Θ_ext.pullback_compat (chartAt (Fin d → ℂ) y) (chart_mem_atlas _ y) eN heN
      (chartAt (Fin d → ℂ) y y) ⟨(chartAt _ y).map_source (mem_chart_source _ y), by
        change (chartAt _ y).symm (chartAt _ y y) ∈ eN.source
        rw [(chartAt _ y).left_inv (mem_chart_source _ y)]; exact hyeN⟩
    have hpt_e : ((chartAt (Fin d → ℂ) y).symm.trans eN) (chartAt (Fin d → ℂ) y y) = eN y := by
      change eN ((chartAt (Fin d → ℂ) y).symm (chartAt (Fin d → ℂ) y y)) = eN y
      rw [(chartAt _ y).left_inv (mem_chart_source _ y)]
    have hy0 : Θ_ext.inChart (chartAt (Fin d → ℂ) y) (chart_mem_atlas _ y)
        (chartAt (Fin d → ℂ) y y) = 0 := by
      rw [← hcompat, hpt_e]
      change (Θ_ext.inChart eN heN (eN y)).compContinuousLinearMap
        (fderiv ℝ ((chartAt (Fin d → ℂ) y).symm.trans eN) (eB yB)) = 0
      rw [← hinv.fderiv_eq, ← hev.fderiv_eq]; exact h0
    have hcompat2 := Θ_ext.pullback_compat eN heN (chartAt (Fin d → ℂ) y) (chart_mem_atlas _ y)
      (eN y) ⟨eN.map_source hyeN, by simp [eN.left_inv hyeN]⟩
    have hpt2 : (eN.symm.trans (chartAt (Fin d → ℂ) y)) (eN y) = chartAt (Fin d → ℂ) y y := by
      change chartAt (Fin d → ℂ) y (eN.symm (eN y)) = chartAt (Fin d → ℂ) y y
      rw [eN.left_inv hyeN]
    rw [← hcompat2, hpt2, hy0]; ext _; rfl
  refine ⟨Θ_ext, hcl_g, hΘext_van, hres_W, ?_⟩
  intro A_N hAN_sub
  let A_op : Opens N_ε := U_B
  have hss : Subsingleton (((smoothSimplexFamily (Fin d → ℂ) N_ε).restrictOpens
      (U_A ⊓ U_B : Opens N_ε)).RelativeCohomology ℂ (Subtype.val ⁻¹' (A_op : Set N_ε))
      (2 * p' + 1)) := by
    have huniv : (Subtype.val ⁻¹' (A_op : Set N_ε) : Set (U_A ⊓ U_B : Opens N_ε)) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ y.prop.2
    rw [huniv]
    exact ((smoothSimplexFamily (Fin d → ℂ) N_ε).restrictOpens
      (U_A ⊓ U_B : Opens N_ε)).relativeCohomology_subsingleton_univ ℂ (2 * p' + 1)
  have hEqA : (smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_A A_N (2 * (p' + 1))
        (deRhamRelClass A_N Θ_ext hcl_g hΘext_van) =
      (smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_A A_N (2 * (p' + 1))
        (targetRelThomClass η hη N_ε A_N hAN_sub) := by
    let eUA := opensOuterToNested (d := d) (W := N_ε) (V := W_m) (A := U_A)
      (fun x ↦ Or.inl x.prop) (fun x ↦ x.prop)
    let eUA_inv := opensNestedToOuter (d := d) (W := N_ε) (V := W_m) (A := U_A)
      (fun x ↦ x.prop)
    let A_W : Set W_m := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
    have hmaps_in : Set.MapsTo eUA.toFun A_W (Subtype.val ⁻¹' A_N) := fun _ h ↦ h
    have hmaps_out : Set.MapsTo eUA_inv.toFun (Subtype.val ⁻¹' A_N) A_W := fun _ h ↦ h
    have hpull_id : ∀ c : ((smoothSimplexFamily (Fin d → ℂ) N_ε).restrictOpens U_A
        ).RelativeCohomology ℂ (Subtype.val ⁻¹' A_N) (2 * (p' + 1)),
        ((SimplexFamilyMap.ofRealSmooth eUA_inv).pullbackRelativeHom ℂ hmaps_out).cohom _
          (((SimplexFamilyMap.ofRealSmooth eUA).pullbackRelativeHom ℂ hmaps_in).cohom _
            (smoothRestrictOpensRelativeEquiv (E := Fin d → ℂ) U_A (Subtype.val ⁻¹' A_N)
              (2 * (p' + 1)) c)) =
          smoothRestrictOpensRelativeEquiv (E := Fin d → ℂ) U_A (Subtype.val ⁻¹' A_N)
            (2 * (p' + 1)) c := fun c ↦ by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
        (smoothRestrictOpensRelativeEquiv (E := Fin d → ℂ) U_A (Subtype.val ⁻¹' A_N)
          (2 * (p' + 1)) c)
      rw [← hz]; rfl
    apply (smoothRestrictOpensRelativeEquiv (E := Fin d → ℂ) U_A (Subtype.val ⁻¹' A_N)
      (2 * (p' + 1))).injective
    have hpull_l := hpull_id ((smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_A
      A_N (2 * (p' + 1)) (deRhamRelClass A_N Θ_ext hcl_g hΘext_van))
    have hpull_r := hpull_id ((smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_A
      A_N (2 * (p' + 1)) (targetRelThomClass η hη N_ε A_N hAN_sub))
    rw [← hpull_l, ← hpull_r]
    refine congrArg (((SimplexFamilyMap.ofRealSmooth eUA_inv).pullbackRelativeHom ℂ
      hmaps_out).cohom (2 * (p' + 1))) ?_
    have hstep1 : ∀ c : (smoothSimplexFamily (Fin d → ℂ) N_ε).RelativeCohomology ℂ A_N
        (2 * (p' + 1)),
        ((SimplexFamilyMap.ofRealSmooth eUA).pullbackRelativeHom ℂ hmaps_in).cohom (2 * (p' + 1))
          (smoothRestrictOpensRelativeEquiv (E := Fin d → ℂ) U_A (Subtype.val ⁻¹' A_N)
            (2 * (p' + 1))
            ((smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_A A_N
              (2 * (p' + 1)) c)) =
        ((SimplexFamilyMap.ofRealSmooth (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
          (le_sup_left : W_m ≤ N_ε))).pullbackRelativeHom ℂ (fun _ h ↦ h)).cohom (2 * (p' + 1))
          c := fun c ↦ by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ c
      rw [← hz]; rfl
    rw [hstep1, hstep1, deRhamRelClass_pullback (RealSmoothMap.opensInclusion (E := Fin d → ℂ)
      (le_sup_left : W_m ≤ N_ε)) (fun _ h ↦ h) Θ_ext hcl_g hΘext_van
      (by rw [hres_W]; exact hΘ_cl) (by rw [hres_W]; exact hΘ_van)]
    have hre : deRhamRelClass A_W (realCInfPullbackForm (RealSmoothMap.opensInclusion
        (E := Fin d → ℂ) (le_sup_left : W_m ≤ N_ε)) (2 * (p' + 1)) Θ_ext)
        (by rw [hres_W]; exact hΘ_cl) (by rw [hres_W]; exact hΘ_van) =
        deRhamRelClass A_W Θ_ε hΘ_cl hΘ_van := by
      congr 1
    rw [hre, hΘ_cls]
    exact (targetRelThomClass_pullback_opensInclusion η hη (le_sup_left : W_m ≤ N_ε)
      (fun _ h ↦ h) _ hAN_sub).symm
  have hEqB : (smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_B A_N (2 * (p' + 1))
        (deRhamRelClass A_N Θ_ext hcl_g hΘext_van) =
      (smoothSimplexFamily (Fin d → ℂ) N_ε).openPullbackRelative ℂ U_B A_N (2 * (p' + 1))
        (targetRelThomClass η hη N_ε A_N hAN_sub) := by
    have huniv : (Subtype.val ⁻¹' A_N : Set U_B) = Set.univ := Set.eq_univ_of_forall fun y ↦ y.prop
    have : Subsingleton (((smoothSimplexFamily (Fin d → ℂ) N_ε).restrictOpens
        U_B).RelativeCohomology ℂ (Subtype.val ⁻¹' A_N) (2 * (p' + 1))) := by
      rw [huniv]
      exact ((smoothSimplexFamily (Fin d → ℂ) N_ε).restrictOpens
        U_B).relativeCohomology_subsingleton_univ ℂ (2 * (p' + 1))
    exact Subsingleton.elim _ _
  have hres := relativeOpenMV_mono_eq_of_factor_zero (smoothSimplexFamily (Fin d → ℂ) N_ε) ℂ hAB
    (le_refl A_op) (2 * p' + 1) (Subtype.val ⁻¹' (A_op : Set N_ε)) Set.Subset.rfl Set.Subset.rfl
    (hMid := hss) hEqA hEqB
  have hmono_id : ∀ c : (smoothSimplexFamily (Fin d → ℂ) N_ε).RelativeCohomology ℂ A_N
      (2 * (p' + 1)),
      (smoothSimplexFamily (Fin d → ℂ) N_ε).relativeMono ℂ (le_refl A_op) (2 * p' + 1 + 1) c =
        c := fun c ↦ by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ c
    rw [← hz]; rfl
  exact (hmono_id _).symm.trans (hres.trans (hmono_id _))

/-- Helper: pointwise equality of extended top forms on `M` comparing the `W_cvx` pairing integrand
`(inc^* Θ_ext) ∧ β_cvx` with the `W_m` pairing integrand `Θ_ε ∧ β_W`. Extracted from
`gluedThomForms_pairing_eq_on_W` to keep elaboration fast and heartbeat-light. -/
private lemma gluedThomForms_pairing_extForm_eq {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hp : p' + 1 ≤ d)
    (W_m : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (W_cvx : Opens (ComplexPoints toSpecC))
    (N_ε : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hWcvx_U₀ : (W_cvx : Set (ComplexPoints toSpecC)) ⊆
      (subvarietySmoothAmbientOpen (d := d) toSpecC η : Set (ComplexPoints toSpecC)))
    (hWm_Nε : W_m ≤ N_ε)
    (inc_cvx_Nε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_cvx N_ε)
    (hinc_val : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ x : W_cvx, (inc_cvx_Nε.toFun x).val.val = x.val)
    {C_supp ε : ℝ}
    (Θ_ε : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)))
    (Θ_ext : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      RealCInfForm (Fin d → ℂ) N_ε (2 * (p' + 1)))
    (hΘext_W : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      realCInfPullbackForm (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWm_Nε)
        (2 * (p' + 1)) Θ_ext = Θ_ε)
    (hΘ_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ y : W_m, C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_m),
          y ∈ eW.source → Θ_ε.inChart eW heW (eW y) = 0)
    (hΘext_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ y : N_ε, C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eN : OpenPartialHomeomorph N_ε (Fin d → ℂ)) (heN : eN ∈ atlas (Fin d → ℂ) N_ε),
          y ∈ eN.source → Θ_ext.inChart eN heN (eN y) = 0)
    (K_β : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    (hKM_W : Subtype.val '' K_β ⊆ (W_cvx : Set (ComplexPoints toSpecC)))
    (hδfar_lt : ∀ y ∈ K_β \ (W_m : Set _), C_supp * ε < subvarietyGauge (d := d) e_proj η y)
    (β₀ : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η)
        (2 * (d - (p' + 1))))
    (β_cvx : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) W_cvx (2 * d - 2 * (p' + 1)))
    (β_W : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))))
    (hβ_cvx_eq : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (xW : W_cvx) (yU : subvarietySmoothAmbientOpen (d := d) toSpecC η), xW.val = yU.val →
        β_cvx.val.inChart (chartAt (Fin d → ℂ) xW) (chart_mem_atlas _ xW) (chartAt _ xW xW) =
          altDomCast (by omega : 2 * (d - (p' + 1)) = 2 * d - 2 * (p' + 1))
            (β₀.val.inChart (chartAt (Fin d → ℂ) yU) (chart_mem_atlas _ yU) (chartAt _ yU yU)))
    (hβ_W_eq : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ yW : W_m, yW.val ∈ K_β → subvarietyGauge (d := d) e_proj η yW.val ≤ C_supp * ε →
        β_W.val.inChart (chartAt (Fin d → ℂ) yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) =
          β₀.val.inChart (chartAt (Fin d → ℂ) yW.val) (chart_mem_atlas _ yW.val)
            (chartAt _ yW.val yW.val))
    (hβ_cvx_zero : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ xW : W_cvx, xW.val ∉ Subtype.val '' K_β →
        β_cvx.val.inChart (chartAt (Fin d → ℂ) xW) (chart_mem_atlas _ xW) (chartAt _ xW xW) = 0)
    (hβ_W_zero : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ yW : W_m, yW.val ∉ K_β →
        β_W.val.inChart (chartAt (Fin d → ℂ) yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) = 0) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    compactCInfExtendByZeroForm (Fin d → ℂ) W_cvx (2 * d)
        (compactCInfCastDeg (Nat.add_sub_of_le (by omega : 2 * (p' + 1) ≤ 2 * d))
          (compactCInfWedgeRight d W_cvx (2 * (p' + 1)) (2 * d - 2 * (p' + 1))
            (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext) β_cvx)) =
      compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * d)
        (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * d)
          (compactCInfCastDeg (by omega : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d)
            (compactCInfWedgeRight d W_m (2 * (p' + 1)) (2 * (d - (p' + 1))) Θ_ε β_W))) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀
  let M := ComplexPoints toSpecC
  have hdeg_eq : 2 * (d - (p' + 1)) = 2 * d - 2 * (p' + 1) := by omega
  have hcast : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d := by omega
  let K_M : Set M := Subtype.val '' K_β
  apply Subtype.ext; apply RealCInfForm.ext; intro eM heM w
  by_cases hw : w ∈ eM.target
  · by_cases hxK : eM.symm w ∈ K_M
    · have hxWcvx : eM.symm w ∈ W_cvx := hKM_W hxK
      have hxU₀ : eM.symm w ∈ U₀ := hWcvx_U₀ hxWcvx
      let xW : W_cvx := ⟨eM.symm w, hxWcvx⟩
      let yU : U₀ := ⟨eM.symm w, hxU₀⟩
      have hyK : yU ∈ K_β := by
        obtain ⟨y, hy, hEq⟩ := hxK; exact (Subtype.ext hEq : y = yU) ▸ hy
      let yNε : N_ε := inc_cvx_Nε.toFun xW
      have hyNε_val : yNε.val = yU := Subtype.ext (hinc_val xW)
      rw [compactCInfExtendByZeroForm_inChart_of_mem W_cvx _ heM hw hxWcvx,
        compactCInfExtendByZeroForm_inChart_of_mem U₀ _ heM hw hxU₀]
      dsimp only
      congr 1
      by_cases hyW : yU ∈ W_m
      · let yW : W_m := ⟨yU, hyW⟩
        have hLHS_in : (compactCInfCastDeg (Nat.add_sub_of_le (by omega))
            (compactCInfWedgeRight d W_cvx (2 * (p' + 1)) (2 * d - 2 * (p' + 1))
              (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext) β_cvx)).val.inChart
            (chartAt (Fin d → ℂ) xW) (chart_mem_atlas _ xW) (chartAt (Fin d → ℂ) xW xW) =
          (compactCInfCastDeg hcast
            (compactCInfWedgeRight d W_m (2 * (p' + 1)) (2 * (d - (p' + 1)))
              Θ_ε β_W)).val.inChart (chartAt _ yW) (chart_mem_atlas _ yW)
            (chartAt _ yW yW) := by
          let eWcvx := chartAt (Fin d → ℂ) xW
          let eNε := chartAt (Fin d → ℂ) yNε
          let eWm := chartAt (Fin d → ℂ) yW
          have hinc_yW : (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWm_Nε).toFun yW = yNε :=
            Subtype.ext hyNε_val.symm
          have hΘ_pt : (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext).inChart
              eWcvx (chart_mem_atlas _ xW) (eWcvx xW) =
              Θ_ε.inChart eWm (chart_mem_atlas _ yW) (eWm yW) := by
            rw [← hΘext_W]
            rw [realCInfPullbackForm_inChart_of_mem inc_cvx_Nε Θ_ext (chart_mem_atlas _ xW)
              (chart_mem_atlas _ yNε) (eWcvx.map_source (mem_chart_source _ xW))
              (by rw [eWcvx.left_inv (mem_chart_source _ xW)]; exact mem_chart_source _ yNε),
              eWcvx.left_inv (mem_chart_source _ xW),
              realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensInclusion hWm_Nε) Θ_ext
                (chart_mem_atlas _ yW) (chart_mem_atlas _ yNε)
                (eWm.map_source (mem_chart_source _ yW))
                (by
                  rw [eWm.left_inv (mem_chart_source _ yW), hinc_yW]
                  exact mem_chart_source _ yNε),
              eWm.left_inv (mem_chart_source _ yW), hinc_yW]
            have hval_eq : yNε.val.val = xW.val := hinc_val xW
            have hev1 : (eNε ∘ inc_cvx_Nε.toFun ∘ eWcvx.symm) =ᶠ[𝓝 (eWcvx xW)] _root_.id := by
              filter_upwards [eWcvx.open_target.mem_nhds (eWcvx.map_source (mem_chart_source _ xW))]
                with v hv
              have hs : (eWcvx.symm v).val = (chartAt (Fin d → ℂ) xW.val).symm v :=
                (chartAt (Fin d → ℂ) xW.val).subtypeRestr_symm_apply ⟨xW⟩ hv
              change chartAt (Fin d → ℂ) yNε.val.val (inc_cvx_Nε.toFun (eWcvx.symm v)).val.val = v
              rw [hval_eq, hinc_val, hs]; exact (chartAt (Fin d → ℂ) xW.val).right_inv hv.1
            have hev2 : (eNε ∘ (RealSmoothMap.opensInclusion (E := Fin d → ℂ) hWm_Nε).toFun ∘
                eWm.symm) =ᶠ[𝓝 (eWm yW)] _root_.id := by
              filter_upwards [eWm.open_target.mem_nhds (eWm.map_source (mem_chart_source _ yW))]
                with v hv
              have h1 : (eWm.symm v).val = (chartAt (Fin d → ℂ) yU).symm v :=
                (chartAt (Fin d → ℂ) yU).subtypeRestr_symm_apply ⟨yW⟩ hv
              have h2 : ((chartAt (Fin d → ℂ) yU).symm v).val =
                  (chartAt (Fin d → ℂ) xW.val).symm v :=
                (chartAt (Fin d → ℂ) xW.val).subtypeRestr_symm_apply ⟨yU⟩ hv.1
              change chartAt (Fin d → ℂ) yNε.val.val (eWm.symm v).val.val = v
              rw [hval_eq, h1, h2]; exact (chartAt (Fin d → ℂ) xW.val).right_inv hv.1.1
            change (Θ_ext.inChart eNε _ (eNε yNε)).compContinuousLinearMap _ =
              (Θ_ext.inChart eNε _ (eNε yNε)).compContinuousLinearMap _
            rw [hev1.fderiv_eq, hev2.fderiv_eq, fderiv_id, fderiv_id]
          by_cases hg : C_supp * ε < subvarietyGauge (d := d) e_proj η yU
          · have hΘ0 := hΘ_van yW hg eWm (chart_mem_atlas _ yW) (mem_chart_source _ yW)
            change altDomCast (Nat.add_sub_of_le (by omega)) (altWedge
                ((realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext).inChart eWcvx
                  (chart_mem_atlas _ xW) (eWcvx xW))
                (β_cvx.val.inChart eWcvx (chart_mem_atlas _ xW) (eWcvx xW))) =
              altDomCast hcast (altWedge
                (Θ_ε.inChart eWm (chart_mem_atlas _ yW) (eWm yW))
                (β_W.val.inChart eWm (chart_mem_atlas _ yW) (eWm yW)))
            rw [hΘ_pt, hΘ0, altWedge_zero_left_form, altWedge_zero_left_form, map_zero, map_zero]
          · push Not at hg
            have hβ_pt : β_cvx.val.inChart eWcvx (chart_mem_atlas _ xW) (eWcvx xW) =
                altDomCast hdeg_eq (β_W.val.inChart eWm (chart_mem_atlas _ yW) (eWm yW)) := by
              rw [hβ_cvx_eq xW yU rfl, hβ_W_eq yW hyK hg]
            change altDomCast (Nat.add_sub_of_le (by omega)) (altWedge
                ((realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext).inChart eWcvx
                  (chart_mem_atlas _ xW) (eWcvx xW))
                (β_cvx.val.inChart eWcvx (chart_mem_atlas _ xW) (eWcvx xW))) =
              altDomCast hcast (altWedge
                (Θ_ε.inChart eWm (chart_mem_atlas _ yW) (eWm yW))
                (β_W.val.inChart eWm (chart_mem_atlas _ yW) (eWm yW)))
            rw [hΘ_pt, hβ_pt]
            exact altDomCast_altWedge_altDomCast hdeg_eq hcast _ _ _
        have hR_in : (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * d)
            (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
              (2 * (d - (p' + 1))) Θ_ε β_W))).val.inChart
            (chartAt _ yU) (chart_mem_atlas _ yU) (chartAt _ yU yU) =
            (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
              (2 * (d - (p' + 1))) Θ_ε β_W)).val.inChart
              (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) := by
          let eU := chartAt (Fin d → ℂ) yU
          rw [compactCInfExtendByZeroForm_inChart_of_mem W_m _ (chart_mem_atlas _ yU)
            (eU.map_source (mem_chart_source _ yU))
            (by rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW)]
          dsimp only
          let yW' : W_m := ⟨eU.symm (eU yU), by
            rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW⟩
          have heq_yW : yW' = yW := Subtype.ext (eU.left_inv (mem_chart_source _ yU))
          have hev : (chartAt (Fin d → ℂ) yU ∘ eU.symm) =ᶠ[𝓝 (eU yU)] _root_.id := by
            filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source _ yU))]
              with v hv
            exact eU.right_inv hv
          let γW : CompactCInfForm (Fin d → ℂ) W_m (2 * d) :=
            compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
              (2 * (d - (p' + 1))) Θ_ε β_W)
          have hptW : γW.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
              (chartAt (Fin d → ℂ) yW' yW') =
              γW.val.inChart (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) := by
            rw [heq_yW]
          have heq_ch : chartAt (Fin d → ℂ) yW'.val = chartAt (Fin d → ℂ) yU := by
            rw [congrArg Subtype.val heq_yW]
          change (γW.val.inChart (chartAt (Fin d → ℂ) yW') (chart_mem_atlas _ yW')
            (chartAt (Fin d → ℂ) yW' yW')).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) yW'.val ∘ eU.symm) (eU yU)) = _
          rw [hptW, heq_ch, hev.fderiv_eq, fderiv_id]; ext _; rfl
        exact hLHS_in.trans hR_in.symm
      · have hg : C_supp * ε < subvarietyGauge (d := d) e_proj η yNε.val := by
          rw [hyNε_val]; exact hδfar_lt yU ⟨hyK, hyW⟩
        have hLHS0 : (compactCInfCastDeg (Nat.add_sub_of_le (by omega))
            (compactCInfWedgeRight d W_cvx (2 * (p' + 1)) (2 * d - 2 * (p' + 1))
              (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext) β_cvx)).val.inChart
            (chartAt (Fin d → ℂ) xW) (chart_mem_atlas _ xW) (chartAt (Fin d → ℂ) xW xW) = 0 := by
          let eWcvx := chartAt (Fin d → ℂ) xW
          let eNε := chartAt (Fin d → ℂ) yNε
          change altDomCast (Nat.add_sub_of_le (by omega)) (altWedge
            ((realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext).inChart eWcvx
              (chart_mem_atlas _ xW) (eWcvx xW))
            (β_cvx.val.inChart eWcvx (chart_mem_atlas _ xW) (eWcvx xW))) = 0
          rw [realCInfPullbackForm_inChart_of_mem inc_cvx_Nε Θ_ext (chart_mem_atlas _ xW)
            (chart_mem_atlas _ yNε) (eWcvx.map_source (mem_chart_source _ xW))
            (by rw [eWcvx.left_inv (mem_chart_source _ xW)]; exact mem_chart_source _ yNε),
            eWcvx.left_inv (mem_chart_source _ xW),
            hΘext_van yNε hg eNε (chart_mem_atlas _ yNε) (mem_chart_source _ yNε)]
          have h0c : (0 : (Fin d → ℂ) [⋀^Fin (2 * (p' + 1))]→L[ℝ] ℂ).compContinuousLinearMap
              (fderiv ℝ (eNε ∘ inc_cvx_Nε.toFun ∘ eWcvx.symm) (eWcvx xW)) = 0 := by ext _; rfl
          rw [h0c, altWedge_zero_left_form, map_zero]
        have hRHS0 : (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * d)
            (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
              (2 * (d - (p' + 1))) Θ_ε β_W))).val.inChart
            (chartAt _ yU) (chart_mem_atlas _ yU) (chartAt _ yU yU) = 0 := by
          let eU := chartAt (Fin d → ℂ) yU
          exact compactCInfExtendByZeroForm_inChart_of_notMem W_m _ (chart_mem_atlas _ yU)
            (by rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW)
        exact hLHS0.trans hRHS0.symm
    · let γL : CompactCInfForm (Fin d → ℂ) W_cvx (2 * d) :=
        compactCInfCastDeg (Nat.add_sub_of_le (by omega : 2 * (p' + 1) ≤ 2 * d))
          (compactCInfWedgeRight d W_cvx (2 * (p' + 1)) (2 * d - 2 * (p' + 1))
            (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext) β_cvx)
      let γR : CompactCInfForm (Fin d → ℂ) U₀ (2 * d) :=
        compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * d)
          (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
            (2 * (d - (p' + 1))) Θ_ε β_W))
      have hL0 : (compactCInfExtendByZeroForm (Fin d → ℂ) W_cvx (2 * d) γL).val.inChart eM heM w =
          0 := by
        by_cases hxW : eM.symm w ∈ W_cvx
        · rw [compactCInfExtendByZeroForm_inChart_of_mem W_cvx γL heM hw hxW]
          let xW : W_cvx := ⟨eM.symm w, hxW⟩
          let eWcvx := chartAt (Fin d → ℂ) xW
          change (altDomCast (Nat.add_sub_of_le (by omega)) (altWedge _
            (β_cvx.val.inChart eWcvx (chart_mem_atlas _ xW) (eWcvx xW)))
            ).compContinuousLinearMap _ = 0
          rw [hβ_cvx_zero xW hxK, altWedge_zero_right_form, map_zero]; ext _; rfl
        · exact compactCInfExtendByZeroForm_inChart_of_notMem W_cvx γL heM hxW
      have hR0 : (compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * d) γR).val.inChart eM heM w =
          0 := by
        by_cases hxU₀ : eM.symm w ∈ U₀
        · rw [compactCInfExtendByZeroForm_inChart_of_mem U₀ γR heM hw hxU₀]
          let yU : U₀ := ⟨eM.symm w, hxU₀⟩
          let eU := chartAt (Fin d → ℂ) yU
          have hnotK : yU ∉ K_β := fun hm ↦ hxK ⟨yU, hm, rfl⟩
          have hR0_pt : γR.val.inChart eU (chart_mem_atlas _ yU) (eU yU) = 0 := by
            by_cases hyW : yU ∈ W_m
            · change (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * d) _).val.inChart
                eU (chart_mem_atlas _ yU) (eU yU) = 0
              rw [compactCInfExtendByZeroForm_inChart_of_mem W_m _ (chart_mem_atlas _ yU)
                (eU.map_source (mem_chart_source _ yU))
                (by rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW)]
              let yW : W_m := ⟨eU.symm (eU yU), by
                rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW⟩
              let eWm := chartAt (Fin d → ℂ) yW
              have hnotKyW : yW.val ∉ K_β := by
                have h1 : yW.val = yU := eU.left_inv (mem_chart_source _ yU)
                rwa [h1]
              change (altDomCast hcast (altWedge _
                (β_W.val.inChart eWm (chart_mem_atlas _ yW) (eWm yW)))
                ).compContinuousLinearMap _ = 0
              rw [hβ_W_zero yW hnotKyW, altWedge_zero_right_form, map_zero]; ext _; rfl
            · exact compactCInfExtendByZeroForm_inChart_of_notMem W_m _ (chart_mem_atlas _ yU)
                (by rw [eU.left_inv (mem_chart_source _ yU)]; exact hyW)
          change (γR.val.inChart eU (chart_mem_atlas _ yU) (eU yU)).compContinuousLinearMap _ = 0
          rw [hR0_pt]; ext _; rfl
        · exact compactCInfExtendByZeroForm_inChart_of_notMem U₀ γR heM hxU₀
      exact hL0.trans hR0.symm
  · rw [(compactCInfExtendByZeroForm _ W_cvx _ _).val.zero_outside eM heM w hw,
      (compactCInfExtendByZeroForm _ U₀ _ _).val.zero_outside eM heM w hw]

/-- **Fixed-Cutoff Pairing Transfer (`gluedThomForms_pairing_eq_on_W`)**:
given a glued Thom-form family `(W_m, C_supp, ε₀, Θ)` covering `K_β ∩ Z_pts` for a closed
compactly supported `(2(d-(p'+1)))`-form `β₀` on `U₀`, constructs a fixed `ε`-independent cutoff
`β_W` on `W_m` with `ι_{Z_reg}^* (ext₀ β_W) = ι_{Z_reg}^* β₀` and a threshold `ε_cut > 0` such that
for ALL `0 < ε < ε_cut`, `⟨cl_{p'+1}([Z]), [ext₀ β₀]⟩_X = ∫_{W_m} Θ ε ∧ β_W`! -/
private lemma gluedThomForms_pairing_eq_on_W {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X} (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞)) (hp : p' + 1 ≤ d)
    (W_m : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    {C_supp ε₀ : ℝ} (hC_pos : 0 < C_supp) (hε₀_pos : 0 < ε₀)
    (Θ : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)))
    (hΘ_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀),
        realCInfExtDeriv (Fin d → ℂ) W_m (2 * (p' + 1)) (Θ ε hε0 hεlt) = 0)
    (hΘ_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀) (y : W_m),
        C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_m),
            y ∈ eW.source → (Θ ε hε0 hεlt).inChart eW heW (eW y) = 0)
    (hΘ_cls : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀),
        let A_W : Set W_m := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
        have hA_sub : A_W ⊆ Subtype.val ⁻¹'
            (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
          have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
            Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
          have hy' : C_supp * ε < subvarietyGauge (d := d) e_proj η y.val := hy
          rw [h0] at hy'; nlinarith
        deRhamRelClass A_W (Θ ε hε0 hεlt) (hΘ_cl ε hε0 hεlt) (hΘ_van ε hε0 hεlt) =
          targetRelThomClass η hη W_m A_W hA_sub)
    (β₀ : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfForm (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η)
        (2 * (d - (p' + 1))))
    (hβ₀_cl : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      compactCInfExtDeriv (Fin d → ℂ) (subvarietySmoothAmbientOpen (d := d) toSpecC η)
        (2 * (d - (p' + 1))) β₀ = 0)
    {K_β : Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)}
    (hKβ_comp : IsCompact K_β)
    (hβ₀_supp : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ y ∉ K_β, ∀ (eU : OpenPartialHomeomorph (subvarietySmoothAmbientOpen (d := d) toSpecC η)
        (Fin d → ℂ)) (heU : eU ∈ atlas (Fin d → ℂ) _),
        y ∈ eU.source → β₀.val.inChart eU heU (eU y) = 0)
    (hKZ_sub : K_β ∩ Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η) ⊆ (W_m : Set _)) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
    letI := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
    letI := isManifold_real_infty (d - (p' + 1))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let M := ComplexPoints toSpecC
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    ∃ (β_W : CompactCInfForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))))
      (ε_cut : ℝ) (_hεcut_pos : 0 < ε_cut) (hεcut_le : ε_cut ≤ ε₀),
      subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
          (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) β_W) =
        subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1))) β₀ ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε_cut),
        deRhamPoincarePairing d M (by omega : 2 * (p' + 1) ≤ 2 * d)
            ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * (p' + 1))).symm
              (complexificationMap _ (irreducibleCycleClass (d := d) (p := p' + 1)
                (toSpecC := toSpecC) η hη)))
            ((cinfDeRhamEquivReal d M (2 * d - 2 * (p' + 1))).symm
              (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * (p' + 1))
                (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1))
                  (compactCInfDeRhamClass (k := 2 * d - 2 * (p' + 1))
                    (compactCInfCastDeg (by omega) β₀)
                    (by
                      apply Subtype.ext; apply RealCInfForm.ext; intro e he w
                      change (realCInfExtDeriv _ U₀ _
                        (realCInfCastDeg (by omega) β₀.val)).inChart e he w = 0
                      rw [realCInfExtDeriv_castDeg]
                      change altDomCast _ ((compactCInfExtDeriv _ U₀ _ β₀).val.inChart e he w) = 0
                      rw [hβ₀_cl]; exact map_zero _))))) =
          compactManifoldIntegral d W_m
            (compactCInfCastDeg (by omega : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d)
              (compactCInfWedgeRight d W_m (2 * (p' + 1)) (2 * (d - (p' + 1)))
                (Θ ε hε0 (hεlt.trans_le hεcut_le)) β_W)) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
  let _ := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
  let _ := isManifold_real_infty (d - (p' + 1))
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro M U₀
  have hdeg_eq : 2 * (d - (p' + 1)) = 2 * d - 2 * (p' + 1) := by omega
  have hcast : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d := by omega
  let K_far : Set U₀ := K_β \ (W_m : Set U₀)
  have hKfar_comp : IsCompact K_far := hKβ_comp.diff W_m.isOpen
  have hZne : (subvarietyComplexPoints toSpecC η).Nonempty := by
    let _ : SmoothOfRelativeDimension (d - (p' + 1))
        ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyToSpecC toSpecC η) :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).2.1
    have _ : Nonempty (subvarietySmoothLocus (toSpecC := toSpecC) η).toScheme :=
      let ⟨z, hz⟩ := subvarietySmoothLocus_nonempty (toSpecC := toSpecC) η; ⟨⟨z, hz⟩⟩
    obtain ⟨z⟩ := nonempty_complexPoints_of_smooth
      ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyToSpecC toSpecC η)
      (d := d - (p' + 1))
    refine ⟨ComplexPoints.map
      ((subvarietySmoothLocus (toSpecC := toSpecC) η).ι ≫ subvarietyIncl η)
      (by rw [Category.assoc]; rfl) z, ?_⟩
    rw [subvarietyComplexPoints_eq_preimage, Set.mem_preimage, ← range_subvarietyIncl η]
    exact Set.mem_range_self _
  have hδ_ex : ∃ δ_far > 0, ∀ y ∈ K_far, δ_far < subvarietyGauge (d := d) e_proj η y := by
    by_cases hne : K_far.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hKfar_comp.exists_isMinOn hne
        (subvarietyGauge_continuous (d := d) e_proj η).continuousOn
      have hnotZ : y₀.val ∉ subvarietyComplexPoints toSpecC η := fun hZ ↦
        hy₀.2 (hKZ_sub ⟨hy₀.1, hZ⟩)
      have hpos : 0 < subvarietyGauge (d := d) e_proj η y₀ :=
        subvarietyGauge_pos_of_notMem e_proj η hZne hnotZ
      exact ⟨subvarietyGauge (d := d) e_proj η y₀ / 2, half_pos hpos, fun y hy ↦ by
        have h1 : subvarietyGauge (d := d) e_proj η y₀ ≤ subvarietyGauge (d := d) e_proj η y :=
          hmin hy
        linarith⟩
    · exact ⟨1, one_pos, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩
  obtain ⟨δ_far, hδfar_pos, hδfar_lt⟩ := hδ_ex
  let O_far_q : Opens U₀ := ⟨{y | δ_far / 4 < subvarietyGauge (d := d) e_proj η y},
    isOpen_lt continuous_const (subvarietyGauge_continuous (d := d) e_proj η)⟩
  let N_open : Opens U₀ := W_m ⊔ O_far_q
  have hKβ_N : K_β ⊆ (N_open : Set U₀) := fun y hy ↦ by
    by_cases hyW : y ∈ W_m
    · exact Or.inl hyW
    · exact Or.inr (by have := hδfar_lt y ⟨hy, hyW⟩; change δ_far / 4 < _; linarith)
  let U_NW : Opens N_open := ⟨Subtype.val ⁻¹' (W_m : Set U₀),
    W_m.isOpen.preimage continuous_subtypeVal⟩
  let U_NF : Opens N_open := ⟨Subtype.val ⁻¹' (O_far_q : Set U₀),
    O_far_q.isOpen.preimage continuous_subtypeVal⟩
  have hNcov : U_NW ⊔ U_NF = ⊤ := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]; exact x.prop
  have : SigmaCompactSpace N_open := sigmaCompactSpace_opens_ambient η N_open
  obtain ⟨χ_W, χ_far, hχW_cd, _, hχW_supp, hχfar_supp, hχ_sum⟩ :=
    exists_two_smooth_partition_of_unity (E := Fin d → ℂ) hNcov
  have hχW_one : ∀ y : N_open, subvarietyGauge (d := d) e_proj η y.val ≤ δ_far / 4 →
      χ_W y = 1 := fun y hy ↦ by
    have hnot : y ∉ tsupport χ_far := fun hmem ↦ by
      have hgt : δ_far / 4 < subvarietyGauge (d := d) e_proj η y.val := hχfar_supp hmem
      linarith
    have h0 : χ_far y = 0 := image_eq_zero_of_notMem_tsupport hnot
    linarith [hχ_sum y]
  let β_N : CompactCInfForm (Fin d → ℂ) N_open (2 * (d - (p' + 1))) :=
    restrictCompactCInfForm N_open β₀.val hKβ_comp hKβ_N hβ₀_supp
  let χβ_N : CompactCInfForm (Fin d → ℂ) N_open (2 * (d - (p' + 1))) :=
    compactCInfMulReal χ_W hχW_cd β_N
  let K_NW : Set N_open := (Subtype.val ⁻¹' K_β) ∩ tsupport χ_W
  have hKNW_comp : IsCompact K_NW :=
    (isCompact_preimage_opens N_open hKβ_comp hKβ_N).inter_right (isClosed_tsupport χ_W)
  have hKNW_sub : K_NW ⊆ (U_NW : Set N_open) := Set.inter_subset_right.trans hχW_supp
  have hχβN_supp : ∀ y ∉ K_NW, ∀ (eN : OpenPartialHomeomorph N_open (Fin d → ℂ))
      (heN : eN ∈ atlas (Fin d → ℂ) N_open), y ∈ eN.source → χβ_N.val.inChart eN heN (eN y) = 0 :=
    fun y hy eN heN hyeN ↦ by
      rw [compactCInfMulReal_inChart_of_mem χ_W hχW_cd β_N heN (eN.map_source hyeN),
        eN.left_inv hyeN]
      by_cases hyK : y.val ∈ K_β
      · have hnot : y ∉ tsupport χ_W := fun hm ↦ hy ⟨hyK, hm⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_smul]
      · have h0 : β_N.val.inChart eN heN (eN y) = 0 := by
          dsimp only [β_N, restrictCompactCInfForm]
          rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal N_open) β₀.val
            heN (chart_mem_atlas _ y.val) (eN.map_source hyeN)
            (by rw [eN.left_inv hyeN]; exact mem_chart_source _ y.val), eN.left_inv hyeN]
          change (β₀.val.inChart (chartAt _ y.val) (chart_mem_atlas _ y.val)
            (chartAt _ y.val y.val)).compContinuousLinearMap _ = 0
          rw [hβ₀_supp y.val hyK (chartAt _ _) (chart_mem_atlas _ _) (mem_chart_source _ _)]
          ext _; rfl
        rw [h0, smul_zero]
  let χβ_U₀ : CompactCInfForm (Fin d → ℂ) U₀ (2 * (d - (p' + 1))) :=
    compactCInfExtendByZeroForm (Fin d → ℂ) N_open (2 * (d - (p' + 1))) χβ_N
  let K_W_U₀ : Set U₀ := Subtype.val '' K_NW
  have hKWU₀_comp : IsCompact K_W_U₀ := hKNW_comp.image continuous_subtypeVal
  have hKWU₀_sub : K_W_U₀ ⊆ (W_m : Set U₀) := by rintro _ ⟨y, hy, rfl⟩; exact hKNW_sub hy
  have hχβU₀_supp : ∀ y ∉ K_W_U₀, ∀ (eU : OpenPartialHomeomorph U₀ (Fin d → ℂ))
      (heU : eU ∈ atlas (Fin d → ℂ) U₀), y ∈ eU.source → χβ_U₀.val.inChart eU heU (eU y) = 0 :=
    fun y hy eU heU hyeU ↦
      compactCInfExtendByZeroForm_vanish_of_notMem_image N_open χβ_N hχβN_supp heU
        (eU.map_source hyeU) (by rwa [eU.left_inv hyeU])
  let β_W : CompactCInfForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) :=
    restrictCompactCInfForm W_m χβ_U₀.val hKWU₀_comp hKWU₀_sub hχβU₀_supp
  have hβW_ext : compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) β_W = χβ_U₀ :=
    Subtype.ext (extendByZero_restrictCompactCInfForm W_m χβ_U₀.val hKWU₀_comp hKWU₀_sub
      hχβU₀_supp)
  have hZ_pull : subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
        (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) β_W) =
      subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1))) β₀ := by
    rw [hβW_ext]
    apply Subtype.ext; apply RealCInfForm.ext; intro eZ heZ w
    change (realCInfPullbackForm (subvarietySmoothInclusion (d := d) (p := p' + 1) η hη)
      (2 * (d - (p' + 1))) χβ_U₀.val).inChart eZ heZ w =
      (realCInfPullbackForm (subvarietySmoothInclusion (d := d) (p := p' + 1) η hη)
      (2 * (d - (p' + 1))) β₀.val).inChart eZ heZ w
    by_cases hw : w ∈ eZ.target
    · let z₀ := eZ.symm w
      let y₀ : U₀ := (subvarietySmoothInclusion (d := d) (p := p' + 1) η hη).toFun z₀
      let eU := chartAt (Fin d → ℂ) y₀
      rw [realCInfPullbackForm_inChart_of_mem _ χβ_U₀.val heZ (chart_mem_atlas _ y₀) hw
        (mem_chart_source _ y₀),
        realCInfPullbackForm_inChart_of_mem _ β₀.val heZ (chart_mem_atlas _ y₀) hw
        (mem_chart_source _ y₀)]
      congr 1
      by_cases hyK : y₀ ∈ K_β
      · have hyN : y₀ ∈ N_open := hKβ_N hyK
        let yN : N_open := ⟨y₀, hyN⟩
        have hχ1 : χ_W yN = 1 := hχW_one yN (by
          have h0 : subvarietyGauge (d := d) e_proj η y₀ = 0 :=
            Metric.infDist_zero_of_mem ⟨y₀.val, z₀.prop.1, rfl⟩
          rw [h0]; positivity)
        have heq_in : χβ_U₀.val.inChart eU (chart_mem_atlas _ y₀) (eU y₀) =
            β₀.val.inChart eU (chart_mem_atlas _ y₀) (eU y₀) := by
          rw [compactCInfExtendByZeroForm_inChart_of_mem N_open χβ_N (chart_mem_atlas _ y₀)
            (eU.map_source (mem_chart_source _ y₀))
            (by rw [eU.left_inv (mem_chart_source _ y₀)]; exact hyN)]
          dsimp only
          let yN' : N_open := ⟨eU.symm (eU y₀), by
            rw [eU.left_inv (mem_chart_source _ y₀)]; exact hyN⟩
          have hyN'_eq : yN' = yN := Subtype.ext (eU.left_inv (mem_chart_source _ y₀))
          let eN := chartAt (Fin d → ℂ) yN'
          change (χβ_N.val.inChart eN (chart_mem_atlas _ yN') (eN yN')).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) (eU y₀)) = _
          rw [compactCInfMulReal_inChart_of_mem χ_W hχW_cd β_N (chart_mem_atlas _ yN')
            (eN.map_source (mem_chart_source _ yN')), eN.left_inv (mem_chart_source _ yN'),
            show χ_W yN' = 1 by rw [hyN'_eq]; exact hχ1, Complex.ofReal_one, one_smul]
          dsimp only [β_N, restrictCompactCInfForm]
          rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal N_open) β₀.val
            (chart_mem_atlas _ yN') (chart_mem_atlas _ y₀)
            (eN.map_source (mem_chart_source _ yN'))
            (by rw [eN.left_inv (mem_chart_source _ yN'), hyN'_eq]; exact mem_chart_source _ y₀),
            eN.left_inv (mem_chart_source _ yN')]
          have hval_yN' : (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun yN' = y₀ :=
            congrArg Subtype.val hyN'_eq
          rw [hval_yN']
          have hev1 : (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun ∘
              eN.symm) =ᶠ[𝓝 (eN yN')] _root_.id := by
            filter_upwards [eN.open_target.mem_nhds (eN.map_source (mem_chart_source _ yN'))]
              with v hv
            have hs : (eN.symm v).val = (chartAt (Fin d → ℂ) yN'.val).symm v :=
              (chartAt (Fin d → ℂ) yN'.val).subtypeRestr_symm_apply ⟨yN'⟩ hv
            have heU_eq : chartAt (Fin d → ℂ) yN'.val = eU := by rw [hyN'_eq]
            change eU (eN.symm v).val = v; rw [hs, heU_eq, eU.right_inv (heU_eq ▸ hv.1)]
          have hev2 : (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) =ᶠ[𝓝 (eU y₀)] _root_.id := by
            filter_upwards [eU.open_target.mem_nhds (eU.map_source (mem_chart_source _ y₀))]
              with v hv
            have heU_eq : chartAt (Fin d → ℂ) yN'.val = eU := by rw [hyN'_eq]
            rw [heU_eq]; exact eU.right_inv hv
          change ((β₀.val.inChart eU (chart_mem_atlas _ y₀) (eU y₀)).compContinuousLinearMap
            (fderiv ℝ (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun ∘
              eN.symm) (eN yN'))).compContinuousLinearMap
            (fderiv ℝ (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) (eU y₀)) = _
          rw [hev1.fderiv_eq, fderiv_id, hev2.fderiv_eq, fderiv_id]; ext _; rfl
        exact heq_in
      · have hnotKW : y₀ ∉ K_W_U₀ := by
          rintro ⟨yN, hyN, hEq⟩; exact hyK (hEq ▸ hyN.1)
        rw [hχβU₀_supp y₀ hnotKW eU (chart_mem_atlas _ y₀) (mem_chart_source _ y₀),
          hβ₀_supp y₀ hyK eU (chart_mem_atlas _ y₀) (mem_chart_source _ y₀)]
    · rw [(realCInfPullbackForm _ _ χβ_U₀.val).zero_outside eZ heZ w hw,
        (realCInfPullbackForm _ _ β₀.val).zero_outside eZ heZ w hw]
  let K_M : Set M := Subtype.val '' K_β
  have hKM_comp : IsCompact K_M := hKβ_comp.image continuous_subtypeVal
  let N_M : Opens M := ⟨Subtype.val '' (N_open : Set U₀),
    U₀.isOpen.isOpenMap_subtypeVal _ N_open.isOpen⟩
  have hNM_le_U₀ : N_M ≤ U₀ := by rintro _ ⟨y, _, rfl⟩; exact y.prop
  have hKM_NM : K_M ⊆ (N_M : Set M) := by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hKβ_N hy, rfl⟩
  obtain ⟨r, B, hKM_W, hW_NM, hcc⟩ :=
    exists_finiteChartConvexUnion_of_isCompact_subset (d := d) (toSpecC := toSpecC)
      N_M hKM_comp hKM_NM
  let W_cvx : Opens M := Finset.univ.sup B
  have hWcvx_U₀ : W_cvx ≤ U₀ := hW_NM.trans hNM_le_U₀
  have hgoodW : IsGoodCover (Fin d → ℂ) r (fun i : Fin r ↦
      (⟨Subtype.val ⁻¹' (B i : Set M),
        (B i).isOpen.preimage continuous_subtypeVal⟩ : Opens W_cvx)) :=
    isGoodCover_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have : SigmaCompactSpace W_cvx :=
    sigmaCompactSpace_of_isChartConvexGoodCover (isChartConvexGoodCover_finset_sup B hcc)
  have hbijW := realCInfDeRhamToSmoothSingular_bijective_of_goodCover hgoodW (2 * (p' + 1))
  let ε_cut : ℝ := min ε₀ (δ_far / (4 * C_supp))
  have hεcut_pos : 0 < ε_cut := lt_min hε₀_pos (div_pos hδfar_pos (by positivity))
  refine ⟨β_W, ε_cut, hεcut_pos, min_le_left _ _, hZ_pull, fun ε hε0 hεlt ↦ ?_⟩
  have hεlt₀ : ε < ε₀ := hεlt.trans_le (min_le_left _ _)
  have hCε_lt : C_supp * ε < δ_far / 4 := by
    have h1 : ε < δ_far / (4 * C_supp) := hεlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨Θ_ext, hΘext_cl, hΘext_van, hΘext_W, hΘext_cls⟩ :=
    gluedThomForms_extend_zero_far e_proj hη W_m hC_pos hε0 (Θ ε hε0 hεlt₀)
      (hΘ_cl ε hε0 hεlt₀) (hΘ_van ε hε0 hεlt₀) (hΘ_cls ε hε0 hεlt₀)
  let O_far_ε : Opens U₀ := ⟨{y | C_supp * ε < subvarietyGauge (d := d) e_proj η y},
    isOpen_lt continuous_const (subvarietyGauge_continuous (d := d) e_proj η)⟩
  let N_ε : Opens U₀ := W_m ⊔ O_far_ε
  have hNopen_le_Nε : N_open ≤ N_ε := sup_le_sup_left (fun y hy ↦ by
    have hy' : δ_far / 4 < subvarietyGauge (d := d) e_proj η y := hy
    change C_supp * ε < subvarietyGauge (d := d) e_proj η y; linarith) W_m
  let inc_f : W_cvx → N_ε := fun x ↦ ⟨⟨x.val, hWcvx_U₀ x.prop⟩,
    hNopen_le_Nε (by
      obtain ⟨y, hy, hEq⟩ := hW_NM x.prop
      exact (show y = ⟨x.val, hWcvx_U₀ x.prop⟩ from Subtype.ext hEq) ▸ hy)⟩
  let inc_cvx_Nε : RealSmoothMap (Fin d → ℂ) (Fin d → ℂ) W_cvx N_ε :=
    RealSmoothMap.ofLocalChart inc_f
      (by exact (continuous_subtypeVal.subtype_mk _).subtype_mk _) fun x ↦ by
        let y : N_ε := inc_f x
        let e₁ := chartAt (Fin d → ℂ) x
        let e₂ := chartAt (Fin d → ℂ) y
        refine ⟨e₁, chart_mem_atlas _ x, e₂, chart_mem_atlas _ y,
          mem_chart_source _ x, mem_chart_source _ y, ?_⟩
        have hev : (e₂ ∘ inc_f ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] _root_.id := by
          filter_upwards [e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ x))]
            with v hv
          have h1s : (e₁.symm v).val = (chartAt (Fin d → ℂ) x.val).symm v :=
            (chartAt (Fin d → ℂ) x.val).subtypeRestr_symm_apply ⟨x⟩ hv
          change chartAt (Fin d → ℂ) x.val (e₁.symm v).val = v
          rw [h1s]; exact (chartAt (Fin d → ℂ) x.val).right_inv hv.1
        exact contDiffAt_id.congr_of_eventuallyEq hev
  let x_X : CInfDeRhamCohomology d M (2 * (p' + 1)) :=
    (smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * (p' + 1))).symm
      (complexificationMap _ (irreducibleCycleClass (d := d) (p := p' + 1)
        (toSpecC := toSpecC) η hη))
  have hxW_eq :
      realCInfDeRhamPullback (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_cvx) (2 * (p' + 1))
          (cinfDeRhamEquivReal d M (2 * (p' + 1)) x_X) =
        realCInfDeRhamPullback inc_cvx_Nε (2 * (p' + 1)) (realCInfDeRhamClass Θ_ext hΘext_cl) := by
    apply hbijW.1
    rw [irreducibleCycleClass_smoothSingular_restrict_eq (d := d) (p := p' + 1)
      (toSpecC := toSpecC) η hη W_cvx hWcvx_U₀,
      realCInfDeRhamToSmoothSingular_pullback inc_cvx_Nε (realCInfDeRhamClass Θ_ext hΘext_cl)]
    let A_N : Set N_ε := {y | C_supp * ε < subvarietyGauge (d := d) e_proj η y.val}
    have hAN_sub : A_N ⊆ Subtype.val ⁻¹'
        (Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)ᶜ) := fun y hy hZ ↦ by
      have h0 : subvarietyGauge (d := d) e_proj η y.val = 0 :=
        Metric.infDist_zero_of_mem ⟨y.val.val, hZ, rfl⟩
      have hy' : C_supp * ε < subvarietyGauge (d := d) e_proj η y.val := hy
      rw [h0] at hy'; nlinarith
    have habs_ext : realCInfDeRhamToSmoothSingular (Fin d → ℂ) N_ε (2 * (p' + 1))
          (realCInfDeRhamClass Θ_ext hΘext_cl) =
        ((smoothSimplexFamily (Fin d → ℂ) N_ε).relativePairSES ℂ A_N).i.cohom (2 * (p' + 1))
          (deRhamRelClass A_N Θ_ext hΘext_cl hΘext_van) := rfl
    rw [habs_ext, hΘext_cls]
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (subvarietySmoothThomClass (d := d) (p := p' + 1) (toSpecC := toSpecC) η hη)
    dsimp only [targetRelThomClass]; rw [← hz]
    rfl
  let β₀_c : CompactCInfForm (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1)) :=
    compactCInfCastDeg hdeg_eq β₀
  have hβ₀c_cl : compactCInfExtDeriv (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1)) β₀_c = 0 := by
    apply Subtype.ext; apply RealCInfForm.ext; intro e he w
    change (realCInfExtDeriv _ U₀ _ (realCInfCastDeg hdeg_eq β₀.val)).inChart e he w = 0
    rw [realCInfExtDeriv_castDeg]
    change altDomCast _ ((compactCInfExtDeriv _ U₀ _ β₀).val.inChart e he w) = 0
    rw [hβ₀_cl]; exact map_zero _
  let β_M : CompactCInfForm (Fin d → ℂ) M (2 * d - 2 * (p' + 1)) :=
    compactCInfExtendByZeroForm (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1)) β₀_c
  have hβM_supp : ∀ x ∉ K_M, ∀ (e : OpenPartialHomeomorph M (Fin d → ℂ))
      (he : e ∈ atlas (Fin d → ℂ) M), x ∈ e.source → β_M.val.inChart e he (e x) = 0 :=
    fun x hx e he hxe ↦
      compactCInfExtendByZeroForm_vanish_of_notMem_image U₀ β₀_c
        (fun y hy eU heU hyeU ↦ by
          change altDomCast hdeg_eq (β₀.val.inChart eU heU (eU y)) = 0
          rw [hβ₀_supp y hy eU heU hyeU, map_zero])
        he (e.map_source hxe) (by rwa [e.left_inv hxe])
  let β_cvx : CompactCInfForm (Fin d → ℂ) W_cvx (2 * d - 2 * (p' + 1)) :=
    restrictCompactCInfForm W_cvx β_M.val hKM_comp hKM_W hβM_supp
  have hβcvx_ext : compactCInfExtendByZeroForm (Fin d → ℂ) W_cvx (2 * d - 2 * (p' + 1)) β_cvx =
      β_M :=
    Subtype.ext (extendByZero_restrictCompactCInfForm W_cvx β_M.val hKM_comp hKM_W hβM_supp)
  have hβcvx_cl : compactCInfExtDeriv (Fin d → ℂ) W_cvx (2 * d - 2 * (p' + 1)) β_cvx = 0 := by
    apply compactCInfExtendByZeroForm_injective W_cvx (2 * d - 2 * (p' + 1) + 1)
    rw [← compactCInfExtDeriv_extendByZeroForm, hβcvx_ext, map_zero]
    dsimp only [β_M]
    rw [compactCInfExtDeriv_extendByZeroForm, hβ₀c_cl, map_zero]
  rw [← compactDeRhamPoincarePairing_eq_deRhamPoincarePairing_of_compact
    (by omega : 2 * (p' + 1) ≤ 2 * d)]
  have hcls_eq : compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1))
        (compactCInfDeRhamClass β₀_c hβ₀c_cl) =
      compactCInfExtendByZero (Fin d → ℂ) W_cvx (2 * d - 2 * (p' + 1))
        (compactCInfDeRhamClass β_cvx hβcvx_cl) := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; exact hβcvx_ext.symm
  rw [hcls_eq, compactDeRhamPoincarePairing_extendByZero (by omega : 2 * (p' + 1) ≤ 2 * d)
    W_cvx x_X (compactCInfDeRhamClass β_cvx hβcvx_cl), hxW_eq]
  change realCompactDeRhamPoincarePairingEq d W_cvx (Nat.add_sub_of_le (by omega))
      (realCInfDeRhamClass (realCInfPullbackForm inc_cvx_Nε (2 * (p' + 1)) Θ_ext)
        (by rw [realCInfExtDeriv_pullbackForm, hΘext_cl, map_zero]))
      (compactCInfDeRhamClass β_cvx hβcvx_cl) = _
  rw [realCompactDeRhamPoincarePairingEq_mkClass]
  rw [← compactManifoldIntegral_extendByZero W_cvx, ← compactManifoldIntegral_extendByZero W_m,
    ← compactManifoldIntegral_extendByZero U₀]
  congr 1
  refine gluedThomForms_pairing_extForm_eq e_proj hp W_m W_cvx N_ε hWcvx_U₀
    (le_sup_left : W_m ≤ N_ε) inc_cvx_Nε (fun _ ↦ rfl) (Θ ε hε0 hεlt₀) Θ_ext hΘext_W
    (hΘ_van ε hε0 hεlt₀) hΘext_van K_β hKM_W
    (fun y hy ↦ by have := hδfar_lt y hy; linarith) β₀ β_cvx β_W ?_ ?_ ?_ ?_
  · intro xW yU hxy
    let eWcvx := chartAt (Fin d → ℂ) xW
    let eU := chartAt (Fin d → ℂ) yU
    let eM0 := chartAt (Fin d → ℂ) xW.val
    dsimp only [β_cvx, restrictCompactCInfForm, β_M]
    rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal W_cvx) _
      (chart_mem_atlas _ xW) (chart_mem_atlas _ xW.val)
      (eWcvx.map_source (mem_chart_source _ xW))
      (by rw [eWcvx.left_inv (mem_chart_source _ xW)]; exact mem_chart_source _ xW.val),
      eWcvx.left_inv (mem_chart_source _ xW)]
    dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
    rw [compactCInfExtendByZeroForm_inChart_of_mem U₀ β₀_c (chart_mem_atlas _ xW.val)
        (eM0.map_source (mem_chart_source _ xW.val))
        (by rw [eM0.left_inv (mem_chart_source _ xW.val), hxy]; exact yU.prop)]
    dsimp only
    let yU' : U₀ := ⟨eM0.symm (eM0 xW.val), by
      rw [eM0.left_inv (mem_chart_source _ xW.val), hxy]; exact yU.prop⟩
    have heq_yU : yU' = yU := Subtype.ext ((eM0.left_inv (mem_chart_source _ xW.val)).trans hxy)
    have hev1 : (eM0 ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_cvx).toFun ∘
        eWcvx.symm) =ᶠ[𝓝 (eWcvx xW)] _root_.id := by
      filter_upwards [eWcvx.open_target.mem_nhds
        (eWcvx.map_source (mem_chart_source _ xW))] with v hv
      have hs : (eWcvx.symm v).val = eM0.symm v := eM0.subtypeRestr_symm_apply ⟨xW⟩ hv
      change eM0 (eWcvx.symm v).val = v; rw [hs, eM0.right_inv hv.1]
    have hev2 : (eM0 ∘ eM0.symm) =ᶠ[𝓝 (eM0 xW.val)] _root_.id := by
      filter_upwards [eM0.open_target.mem_nhds
        (eM0.map_source (mem_chart_source _ xW.val))] with v hv
      exact eM0.right_inv hv
    have hpt0 : β₀_c.val.inChart (chartAt (Fin d → ℂ) yU') (chart_mem_atlas _ yU')
        (chartAt (Fin d → ℂ) yU' yU') =
        altDomCast hdeg_eq (β₀.val.inChart eU (chart_mem_atlas _ yU) (eU yU)) := by
      rw [heq_yU]; rfl
    have heq_ch : chartAt (Fin d → ℂ) yU'.val = eM0 := by
      rw [congrArg Subtype.val heq_yU, ← hxy]
    change ((β₀_c.val.inChart (chartAt (Fin d → ℂ) yU') (chart_mem_atlas _ yU')
      (chartAt (Fin d → ℂ) yU' yU')).compContinuousLinearMap
      (fderiv ℝ (chartAt (Fin d → ℂ) yU'.val ∘ eM0.symm)
        (eM0 xW.val))).compContinuousLinearMap
      (fderiv ℝ (eM0 ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_cvx).toFun ∘
        eWcvx.symm) (eWcvx xW)) = _
    rw [hpt0, heq_ch, hev1.fderiv_eq, hev2.fderiv_eq, fderiv_id, fderiv_id]; ext _; rfl
  · intro yW hyK hg
    let yU := yW.val
    let eWm := chartAt (Fin d → ℂ) yW
    let eU := chartAt (Fin d → ℂ) yU
    have hχ1 : χ_W ⟨yU, hKβ_N hyK⟩ = 1 := hχW_one ⟨yU, hKβ_N hyK⟩ (hg.trans hCε_lt.le)
    dsimp only [β_W, restrictCompactCInfForm, χβ_U₀]
    rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal W_m) _
      (chart_mem_atlas _ yW) (chart_mem_atlas _ yU)
      (eWm.map_source (mem_chart_source _ yW))
      (by rw [eWm.left_inv (mem_chart_source _ yW)]; exact mem_chart_source _ yU),
      eWm.left_inv (mem_chart_source _ yW)]
    dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
    rw [compactCInfExtendByZeroForm_inChart_of_mem N_open χβ_N (chart_mem_atlas _ yU)
        (eU.map_source (mem_chart_source _ yU))
        (by rw [eU.left_inv (mem_chart_source _ yU)]; exact hKβ_N hyK)]
    dsimp only
    let yN' : N_open := ⟨eU.symm (eU yU), by
      rw [eU.left_inv (mem_chart_source _ yU)]; exact hKβ_N hyK⟩
    have hyN'_eq : yN' = ⟨yU, hKβ_N hyK⟩ := Subtype.ext (eU.left_inv (mem_chart_source _ yU))
    let eN := chartAt (Fin d → ℂ) yN'
    change ((χβ_N.val.inChart eN (chart_mem_atlas _ yN')
      (eN yN')).compContinuousLinearMap
      (fderiv ℝ (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) (eU yU))
      ).compContinuousLinearMap
      (fderiv ℝ (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_m).toFun ∘
        eWm.symm) (eWm yW)) = _
    rw [compactCInfMulReal_inChart_of_mem χ_W hχW_cd β_N (chart_mem_atlas _ yN')
      (eN.map_source (mem_chart_source _ yN')), eN.left_inv (mem_chart_source _ yN'),
      show χ_W yN' = 1 by rw [hyN'_eq]; exact hχ1, Complex.ofReal_one, one_smul]
    dsimp only [β_N, restrictCompactCInfForm]
    rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal N_open)
      β₀.val (chart_mem_atlas _ yN') (chart_mem_atlas _ yU)
      (eN.map_source (mem_chart_source _ yN'))
      (by
        rw [eN.left_inv (mem_chart_source _ yN'), hyN'_eq]
        exact mem_chart_source _ yU),
      eN.left_inv (mem_chart_source _ yN')]
    have hval_yN' : (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun yN' =
        yU := congrArg Subtype.val hyN'_eq
    rw [hval_yN']
    have hev1 : (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun ∘
        eN.symm) =ᶠ[𝓝 (eN yN')] _root_.id := by
      filter_upwards [eN.open_target.mem_nhds
        (eN.map_source (mem_chart_source _ yN'))] with v hv
      have hs : (eN.symm v).val = (chartAt (Fin d → ℂ) yN'.val).symm v :=
        (chartAt (Fin d → ℂ) yN'.val).subtypeRestr_symm_apply ⟨yN'⟩ hv
      have heU_eq : chartAt (Fin d → ℂ) yN'.val = eU := by rw [hyN'_eq]
      change eU (eN.symm v).val = v; rw [hs, heU_eq, eU.right_inv (heU_eq ▸ hv.1)]
    have hev2 : (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) =ᶠ[𝓝 (eU yU)] _root_.id := by
      filter_upwards [eU.open_target.mem_nhds
        (eU.map_source (mem_chart_source _ yU))] with v hv
      have heU_eq : chartAt (Fin d → ℂ) yN'.val = eU := by rw [hyN'_eq]
      rw [heU_eq]; exact eU.right_inv hv
    have hev3 : (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_m).toFun ∘
        eWm.symm) =ᶠ[𝓝 (eWm yW)] _root_.id := by
      filter_upwards [eWm.open_target.mem_nhds
        (eWm.map_source (mem_chart_source _ yW))] with v hv
      have hs : (eWm.symm v).val = eU.symm v := eU.subtypeRestr_symm_apply ⟨yW⟩ hv
      change eU (eWm.symm v).val = v; rw [hs, eU.right_inv hv.1]
    change (((β₀.val.inChart eU (chart_mem_atlas _ yU) (eU yU)).compContinuousLinearMap
      (fderiv ℝ (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) N_open).toFun ∘
        eN.symm) (eN yN'))).compContinuousLinearMap
      (fderiv ℝ (chartAt (Fin d → ℂ) yN'.val ∘ eU.symm) (eU yU))
      ).compContinuousLinearMap
      (fderiv ℝ (eU ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) W_m).toFun ∘
        eWm.symm) (eWm yW)) = _
    rw [hev1.fderiv_eq, hev2.fderiv_eq, hev3.fderiv_eq, fderiv_id, fderiv_id, fderiv_id]
    ext _; rfl
  · intro xW hxK
    let eWcvx := chartAt (Fin d → ℂ) xW
    dsimp only [β_cvx, restrictCompactCInfForm]
    rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal W_cvx) β_M.val
      (chart_mem_atlas _ xW) (chart_mem_atlas _ xW.val)
      (eWcvx.map_source (mem_chart_source _ xW))
      (by rw [eWcvx.left_inv (mem_chart_source _ xW)]; exact mem_chart_source _ xW.val),
      eWcvx.left_inv (mem_chart_source _ xW)]
    dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
    rw [hβM_supp xW.val hxK (chartAt _ _) (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl
  · intro yW hnotK
    let eWm := chartAt (Fin d → ℂ) yW
    have hnotKW : yW.val ∉ K_W_U₀ := by
      rintro ⟨yN, hyN, hEq⟩
      exact hnotK (hEq ▸ hyN.1)
    dsimp only [β_W, restrictCompactCInfForm]
    rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal W_m)
      χβ_U₀.val (chart_mem_atlas _ yW) (chart_mem_atlas _ yW.val)
      (eWm.map_source (mem_chart_source _ yW))
      (by rw [eWm.left_inv (mem_chart_source _ yW)]; exact mem_chart_source _ yW.val),
      eWm.left_inv (mem_chart_source _ yW)]
    dsimp only [RealSmoothMap.opensSubtypeVal, RealSmoothMap.ofLocalChart]
    rw [hχβU₀_supp yW.val hnotKW (chartAt _ _) (chart_mem_atlas _ _) (mem_chart_source _ _)]
    ext _; rfl

/-- Helper: uniform gauge vanishing constant `C_R` for the glued remainder form `R_form` on a
compact subset `K_W ⊆ W_m`! Extracted from `irreducibleCycleClass_pairing_compactSupport_succ`
to keep elaboration fast and heartbeat-light. -/
private lemma gluedThomForms_rem_vanish {X : Scheme.{u}} {d p' m : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (e_proj : ProjectiveEmbedding toSpecC)
    {η : X}
    (Φ_list : Fin m → Σ z : ComplexPoints toSpecC,
      HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z)
    (W_m : Opens (subvarietySmoothAmbientOpen (d := d) toSpecC η))
    {C_supp ε₀ : ℝ} (hC_pos : 0 < C_supp) (hε₀_r₂ : ∀ i, ε₀ < (Φ_list i).2.r₂)
    (w : Fin m → W_m → ℝ)
    (hw_cd : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ i, ∀ e ∈ atlas (Fin d → ℂ) W_m, ContDiffOn ℝ ∞ (w i ∘ e.symm) e.target)
    (hw_supp : ∀ i, tsupport (w i) ⊆ Subtype.val ⁻¹'
      (chartOpenInSmoothLocus (Φ_list i).2 :
        Set (subvarietySmoothAmbientOpen (d := d) toSpecC η)))
    (Θ : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ), 0 < ε → ε < ε₀ → RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)))
    (hΘ_van : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀) (y : W_m),
        C_supp * ε < subvarietyGauge (d := d) e_proj η y.val →
          ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_m),
            y ∈ eW.source → (Θ ε hε0 hεlt).inChart eW heW (eW y) = 0)
    {K_W : Set W_m} (hKW_comp : IsCompact K_W) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    ∃ C_R > 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀) (y : W_m),
      y ∈ K_W → C_R * ε < subvarietyGauge (d := d) e_proj η y.val →
        ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ)) (heW : eW ∈ atlas (Fin d → ℂ) W_m),
          y ∈ eW.source →
            (Θ ε hε0 hεlt - ∑ i : Fin m,
              extendByZeroToM
                (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀),
                  (chartOpenInSmoothLocus (Φ_list i).2).isOpen.preimage continuous_subtypeVal⟩)
                (w i) (hw_cd i) (hw_supp i)
                (realCInfPullbackForm (opensToChartOpenMap (Φ_list i).2 W_m _ Set.Subset.rfl)
                  (2 * (p' + 1)) (localChartThomForm (Φ_list i).2 hε0
                    (hεlt.trans (hε₀_r₂ i))))).inChart eW heW (eW y) = 0 := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  intro U₀
  let K_i : Fin m → Set W_m := fun i ↦ K_W ∩ tsupport (w i)
  have hKi_comp : ∀ i, IsCompact (K_i i) := fun i ↦ hKW_comp.inter_right (isClosed_tsupport (w i))
  have hKi_sub : ∀ i, K_i i ⊆ Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀) :=
    fun i ↦ Set.inter_subset_right.trans (hw_supp i)
  have hbi_i : ∀ i : Fin m, ∃ c₂_i > 0, ∀ y ∈ K_i i,
      subvarietyGauge (d := d) e_proj η y.val ≤
        c₂_i * Real.sqrt (complexSqNorm ((Φ_list i).2.toOpenPartialHomeomorph y.val.val).2) := by
    intro i
    by_cases hne : (K_i i).Nonempty
    · let img_i : Set ((Fin (d - (p' + 1)) → ℂ) × (Fin (p' + 1) → ℂ)) :=
        (fun y : W_m ↦ (Φ_list i).2.toOpenPartialHomeomorph y.val.val) '' K_i i
      have himg_comp : IsCompact img_i := (hKi_comp i).image_of_continuousOn
        ((Φ_list i).2.toOpenPartialHomeomorph.continuousOn_toFun.comp
          (continuous_subtypeVal.comp continuous_subtypeVal).continuousOn fun y hy ↦ hKi_sub i hy)
      have himg_ne : img_i.Nonempty := hne.image _
      obtain ⟨q₁, hq₁, hmax₁⟩ := himg_comp.exists_isMaxOn himg_ne
        (continuous_norm.comp continuous_fst).continuousOn
      obtain ⟨q₂, hq₂, hmax₂⟩ := himg_comp.exists_isMaxOn himg_ne
        (continuous_norm.comp continuous_snd).continuousOn
      have hq₁_lt : ‖q₁.1‖ < (Φ_list i).2.r₁ := by
        obtain ⟨y, hy, rfl⟩ := hq₁
        have ht := (Φ_list i).2.toOpenPartialHomeomorph.map_source (hKi_sub i hy)
        rw [(Φ_list i).2.target_eq] at ht
        exact mem_ball_zero_iff.mp ht.1
      have hq₂_lt : ‖q₂.2‖ < (Φ_list i).2.r₂ := by
        obtain ⟨y, hy, rfl⟩ := hq₂
        have ht := (Φ_list i).2.toOpenPartialHomeomorph.map_source (hKi_sub i hy)
        rw [(Φ_list i).2.target_eq] at ht
        exact mem_ball_zero_iff.mp ht.2
      let r1i : ℝ := (‖q₁.1‖ + (Φ_list i).2.r₁) / 2
      let r2i : ℝ := (‖q₂.2‖ + (Φ_list i).2.r₂) / 2
      have hr1i_pos : 0 < r1i := by
        dsimp only [r1i]; linarith [norm_nonneg q₁.1, (Φ_list i).2.hr₁]
      have hr1i_lt : r1i < (Φ_list i).2.r₁ := by dsimp only [r1i]; linarith
      have hr2i_pos : 0 < r2i := by
        dsimp only [r2i]; linarith [norm_nonneg q₂.2, (Φ_list i).2.hr₂]
      have hr2i_lt : r2i < (Φ_list i).2.r₂ := by dsimp only [r2i]; linarith
      obtain ⟨c1i, c2i, hc1i, hc12i, hbl⟩ := subvariety_infDist_biLipschitz_inChart e_proj
        (Φ_list i).2 hr1i_pos hr1i_lt hr2i_pos hr2i_lt
      refine ⟨c2i, hc1i.trans_le hc12i, fun y hy ↦ ?_⟩
      have h1 : ‖((Φ_list i).2.toOpenPartialHomeomorph y.val.val).1‖ ≤ r1i := by
        have hm : ‖((Φ_list i).2.toOpenPartialHomeomorph y.val.val).1‖ ≤ ‖q₁.1‖ :=
          hmax₁ ⟨y, hy, rfl⟩
        dsimp only [r1i]; linarith
      have h2 : ‖((Φ_list i).2.toOpenPartialHomeomorph y.val.val).2‖ ≤ r2i := by
        have hm : ‖((Φ_list i).2.toOpenPartialHomeomorph y.val.val).2‖ ≤ ‖q₂.2‖ :=
          hmax₂ ⟨y, hy, rfl⟩
        dsimp only [r2i]; linarith
      have hres := (hbl _ _ (mem_closedBall_zero_iff.mpr h1)
        (mem_closedBall_zero_iff.mpr h2)).2
      rwa [(Φ_list i).2.toOpenPartialHomeomorph.left_inv (hKi_sub i hy)] at hres
    · exact ⟨1, one_pos, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩
  choose c₂ hc₂_pos hc₂_le using hbi_i
  let C_R : ℝ := max C_supp (∑ j : Fin m, c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1)
  have hCR_pos : 0 < C_R := lt_of_lt_of_le hC_pos (le_max_left _ _)
  refine ⟨C_R, hCR_pos, fun ε hε0 hεlt y hyKW hgauge eW heW hyeW ↦ ?_⟩
  have hΘ0 : (Θ ε hε0 hεlt).inChart eW heW (eW y) = 0 :=
    hΘ_van ε hε0 hεlt y (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le)
      hgauge) eW heW hyeW
  have hsum_in : ∀ (s : Finset (Fin m))
      (f : Fin m → RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1))),
      (∑ j ∈ s, f j).inChart eW heW (eW y) = ∑ j ∈ s, (f j).inChart eW heW (eW y) := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s' _ ihs =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (f a).inChart eW heW (eW y) + (∑ j ∈ s', f j).inChart eW heW (eW y) = _; rw [ihs]
  have hmain_j0 : ∀ j : Fin m,
      (extendByZeroToM
        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list j).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ_list j).2).isOpen.preimage continuous_subtypeVal⟩)
        (w j) (hw_cd j) (hw_supp j)
        (realCInfPullbackForm (opensToChartOpenMap (Φ_list j).2 W_m _ Set.Subset.rfl)
          (2 * (p' + 1)) (localChartThomForm (Φ_list j).2 hε0 (hεlt.trans (hε₀_r₂ j))))
      ).inChart eW heW (eW y) = 0 := fun j ↦ by
    dsimp only [extendByZeroToM]
    have hwt : eW y ∈ eW.target := eW.map_source hyeW
    simp only [hwt, ↓reduceDIte, eW.left_inv hyeW]
    split_ifs with hyU
    · rw [eW.left_inv hyeW] at hyU
      by_cases hySupp : y ∈ tsupport (w j)
      · have hyKj : y ∈ K_i j := ⟨hyKW, hySupp⟩
        have hle1 := hc₂_le j y hyKj
        have hsq_le := sqrt_complexSqNorm_le ((Φ_list j).2.toOpenPartialHomeomorph y.val.val).2
        have hc2_le_CR : c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) ≤ C_R := by
          have hsum_ge : c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) ≤
              ∑ k : Fin m, c₂ k * Real.sqrt ((p' + 1 : ℕ) : ℝ) :=
            Finset.single_le_sum (fun k _ ↦ mul_nonneg (hc₂_pos k).le (Real.sqrt_nonneg _))
              (Finset.mem_univ j)
          exact (by linarith : _ ≤ ∑ k : Fin m, c₂ k * Real.sqrt ((p' + 1 : ℕ) : ℝ) + 1).trans
            (le_max_right _ _)
        have hge : ε ≤ ‖((Φ_list j).2.toOpenPartialHomeomorph y.val.val).2‖ := by
          have h1 : c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) * ε <
              c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) *
                ‖((Φ_list j).2.toOpenPartialHomeomorph y.val.val).2‖ := by
            have h2 : c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) * ε ≤ C_R * ε :=
              mul_le_mul_of_nonneg_right hc2_le_CR hε0.le
            have h3 : subvarietyGauge (d := d) e_proj η y.val ≤
                c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) *
                  ‖((Φ_list j).2.toOpenPartialHomeomorph y.val.val).2‖ := by
              calc subvarietyGauge (d := d) e_proj η y.val
                  ≤ c₂ j * Real.sqrt (complexSqNorm _) := hle1
                _ ≤ c₂ j * (Real.sqrt ((p' + 1 : ℕ) : ℝ) * ‖_‖) :=
                    mul_le_mul_of_nonneg_left hsq_le (hc₂_pos j).le
                _ = _ := by ring
            linarith
          have hpos : 0 < c₂ j * Real.sqrt ((p' + 1 : ℕ) : ℝ) :=
            mul_pos (hc₂_pos j) (Real.sqrt_pos.mpr (by positivity))
          exact (lt_of_mul_lt_mul_left h1 hpos.le).le
        have hloc0 := localChartThomForm_vanish_of_norm_ge (Φ_list j).2 hε0
          (hεlt.trans (hε₀_r₂ j)) ⟨y.val, hyU⟩ hge (chartAt _ _) (chart_mem_atlas _ _)
          (mem_chart_source _ _)
        let UΦj : Opens W_m :=
          ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list j).2 : Set U₀),
            (chartOpenInSmoothLocus (Φ_list j).2).isOpen.preimage continuous_subtypeVal⟩
        let yU : UΦj := ⟨y, hyU⟩
        have hpb0 : (realCInfPullbackForm
            (opensToChartOpenMap (Φ_list j).2 W_m UΦj Set.Subset.rfl)
            (2 * (p' + 1)) (localChartThomForm (Φ_list j).2 hε0 (hεlt.trans (hε₀_r₂ j)))).inChart
            (chartAt _ yU) (chart_mem_atlas _ yU) (chartAt _ yU yU) = 0 := by
          rw [realCInfPullbackForm_inChart_of_mem _ _ (chart_mem_atlas _ yU)
            (chart_mem_atlas _ (⟨y.val, hyU⟩ : chartOpenInSmoothLocus (Φ_list j).2))
            ((chartAt _ yU).map_source (mem_chart_source _ yU))
            (by rw [(chartAt _ yU).left_inv (mem_chart_source _ yU)]; exact mem_chart_source _ _),
            (chartAt _ yU).left_inv (mem_chart_source _ yU)]
          dsimp only [opensToChartOpenMap, RealSmoothMap.ofLocalChart]
          rw [hloc0]; ext _; rfl
        change (w j y : ℂ) • ((realCInfPullbackForm _ _ _).inChart (chartAt _ yU)
          (chart_mem_atlas _ yU) (chartAt _ yU yU)).compContinuousLinearMap _ = 0
        rw [hpb0]; ext _; simp
      · rw [image_eq_zero_of_notMem_tsupport hySupp, Complex.ofReal_zero, zero_smul]
    · rfl
  change (Θ ε hε0 hεlt).inChart eW heW (eW y) -
    RealCInfForm.inChart (∑ j : Fin m,
      extendByZeroToM
        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list j).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ_list j).2).isOpen.preimage continuous_subtypeVal⟩)
        (w j) (hw_cd j) (hw_supp j)
        (realCInfPullbackForm (opensToChartOpenMap (Φ_list j).2 W_m _ Set.Subset.rfl)
          (2 * (p' + 1)) (localChartThomForm (Φ_list j).2 hε0 (hεlt.trans (hε₀_r₂ j)))))
      eW heW (eW y) = 0
  rw [hΘ0, hsum_in, Finset.sum_eq_zero (fun j _ ↦ hmain_j0 j), sub_self]

/-- **Exact Compact-Support Pairing Identity (`p = p' + 1 ≥ 1` Case)**:
for every irreducible closed subvariety `Z = closure {η}` of codimension `p' + 1 ≥ 1` in a smooth
complex projective variety `X / Spec ℂ` of dimension `d`, and every compactly supported cohomology
class `β ∈ H^{2(d - (p' + 1))}_{c,dR}(U₀, ℂ)` on `U₀ = X(ℂ) \ Z_sing(ℂ)`,
`⟨cl_{p'+1}([Z]), [ext₀ β]⟩_X = ∫_{Z_reg} ι_{Z_reg}^* β`! -/
theorem irreducibleCycleClass_pairing_compactSupport_succ {X : Scheme.{u}} {d p' : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [hproj : IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = ((p' + 1 : ℕ) : ℕ∞))
    (β : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfDeRhamCohomology (Fin d → ℂ)
        (subvarietySmoothAmbientOpen (d := d) toSpecC η) (2 * (d - (p' + 1)))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
    letI := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
    letI := isManifold_real_infty (d - (p' + 1))
      (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let M := ComplexPoints toSpecC
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    have hp : p' + 1 ≤ d :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
    deRhamPoincarePairing d M (by omega : 2 * (p' + 1) ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * (p' + 1))).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := p' + 1)
            (toSpecC := toSpecC) η hη)))
        ((cinfDeRhamEquivReal d M (2 * d - 2 * (p' + 1))).symm
          (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * (p' + 1))
            (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * (p' + 1))
              (compactCInfDeRhamCast (by omega : 2 * (d - (p' + 1)) = 2 * d - 2 * (p' + 1)) β)))) =
      compactDeRhamTraceTop (d - (p' + 1)) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactCohom η hη (2 * (d - (p' + 1))) β) := by
  let _ := smoothProjectiveChartedSpace d toSpecC
  let _ := smoothProjectiveIsManifold d toSpecC
  let _ := isManifold_real_infty d (ComplexPoints toSpecC)
  let _ := subvarietySmoothChartedSpace d (p' + 1) toSpecC η hη
  let _ := subvarietySmoothIsManifold d (p' + 1) toSpecC η hη
  let _ := isManifold_real_infty (d - (p' + 1))
    (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
  intro M U₀ hp
  have hdeg_eq : 2 * (d - (p' + 1)) = 2 * d - 2 * (p' + 1) := by omega
  have hcast : 2 * (p' + 1) + 2 * (d - (p' + 1)) = 2 * d := by omega
  let e_proj : ProjectiveEmbedding toSpecC := Classical.choice hproj.exists_closedImmersion
  obtain ⟨⟨β₀, hβ₀_cl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  let β₀' : CompactCInfForm (Fin d → ℂ) U₀ (2 * (d - (p' + 1))) := β₀
  obtain ⟨K_β, hKβ_comp, hβ₀_supp⟩ := β₀'.prop
  let K_Z : Set U₀ := K_β ∩ Subtype.val ⁻¹' (subvarietyComplexPoints toSpecC η)
  have hKZ_comp : IsCompact K_Z :=
    hKβ_comp.inter_right ((isClosed_subvarietyComplexPoints (toSpecC := toSpecC) η).preimage
      continuous_subtypeVal)
  -- Cover `K_Z` by finitely many tangential closed discs of holomorphic submanifold charts:
  have hchart_at : ∀ y : K_Z, ∃ Φ : HolomorphicSubmanifoldChart d (p' + 1) toSpecC η y.val.val,
      True := fun y ↦ by
    obtain ⟨Φ⟩ := exists_holomorphicSubmanifoldChart_subvariety (d := d) (p := p' + 1) η hη
      y.val.val ⟨y.prop.2, y.val.prop⟩
    exact ⟨Φ, trivial⟩
  choose Φ_pt _ using hchart_at
  let O_pt : K_Z → Set U₀ := fun y ↦
    Subtype.val ⁻¹' ((Φ_pt y).toOpenPartialHomeomorph.source ∩
      (Φ_pt y).toOpenPartialHomeomorph ⁻¹'
        (Metric.ball 0 ((Φ_pt y).r₁ / 2) ×ˢ Set.univ))
  have hOpt_open : ∀ y : K_Z, IsOpen (O_pt y) := fun y ↦
    ((Φ_pt y).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      (Φ_pt y).toOpenPartialHomeomorph.open_source
      (Metric.isOpen_ball.prod isOpen_univ)).preimage continuous_subtypeVal
  have hKZ_cov : K_Z ⊆ ⋃ y : K_Z, O_pt y := fun y hy ↦ by
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (Φ_pt ⟨y, hy⟩).mem_source, ?_⟩
    change (Φ_pt ⟨y, hy⟩).toOpenPartialHomeomorph y.val ∈
      Metric.ball (0 : Fin (d - (p' + 1)) → ℂ) ((Φ_pt ⟨y, hy⟩).r₁ / 2) ×ˢ Set.univ
    rw [(Φ_pt ⟨y, hy⟩).map_base]
    exact ⟨Metric.mem_ball_self (half_pos (Φ_pt ⟨y, hy⟩).hr₁), trivial⟩
  obtain ⟨t_fin, ht_cov⟩ := hKZ_comp.elim_finite_subcover O_pt hOpt_open hKZ_cov
  let eq_fin : Fin t_fin.card ≃ t_fin := (Finset.equivFin t_fin).symm
  let m : ℕ := t_fin.card
  let Φ_list : Fin m → Σ z : ComplexPoints toSpecC,
      HolomorphicSubmanifoldChart d (p' + 1) toSpecC η z :=
    fun i ↦ ⟨(eq_fin i).val.val.val, Φ_pt (eq_fin i).val⟩
  let r₁_list : Fin m → ℝ := fun i ↦ (Φ_list i).2.r₁ / 2
  have hr₁_list : ∀ i : Fin m, 0 < r₁_list i ∧ r₁_list i < (Φ_list i).2.r₁ := fun i ↦
    ⟨half_pos (Φ_list i).2.hr₁, half_lt_self (Φ_list i).2.hr₁⟩
  obtain ⟨W_m, C_supp, hC_pos, ε₀, hL_W, hε₀_pos, hε₀_r₂, w, hw_cd, hw_supp, hw_sum,
    Θ, hΘ_cl, hΘ_van, hΘ_cls, hR_bd⟩ :=
    exists_gluedThomForms_of_chartList e_proj hη m Φ_list r₁_list hr₁_list
  have hKZ_Wm : K_Z ⊆ (W_m : Set U₀) := fun y hy ↦ by
    obtain ⟨y₀, hy₀t, hyO⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    let i : Fin m := eq_fin.symm ⟨y₀, hy₀t⟩
    have hi_eq : (eq_fin i).val = y₀ := congrArg Subtype.val (eq_fin.apply_symm_apply ⟨y₀, hy₀t⟩)
    refine hL_W i ?_
    have hsrc : y.val ∈ (Φ_list i).2.toOpenPartialHomeomorph.source := by
      dsimp only [Φ_list]; rw [hi_eq]; exact hyO.1
    have hΦ2 : ((Φ_list i).2.toOpenPartialHomeomorph y.val).2 = 0 :=
      ((Φ_list i).2.mem_subvariety_iff y.val hsrc).mp hy.2
    have hΦ1 : ((Φ_list i).2.toOpenPartialHomeomorph y.val).1 ∈
        Metric.closedBall 0 (r₁_list i) := by
      apply Metric.ball_subset_closedBall
      dsimp only [r₁_list, Φ_list]; rw [hi_eq]; exact hyO.2.1
    refine ⟨((Φ_list i).2.toOpenPartialHomeomorph y.val), ⟨hΦ1, hΦ2⟩,
      (Φ_list i).2.toOpenPartialHomeomorph.left_inv hsrc⟩
  obtain ⟨β_W, ε_cut, hεcut_pos, hεcut_le, hZ_pull, hLHS_eq⟩ :=
    gluedThomForms_pairing_eq_on_W e_proj hη hp W_m hC_pos hε₀_pos Θ hΘ_cl hΘ_van hΘ_cls
      β₀' hβ₀_cl hKβ_comp hβ₀_supp hKZ_Wm
  -- Rewrite LHS & RHS as fixed `ℂ` values and prove `‖LHS - RHS‖ ≤ δ` for every `δ > 0`:
  have hβ₀'_cl : compactCInfExtDeriv (Fin d → ℂ) U₀ (2 * (d - (p' + 1))) β₀' = 0 := hβ₀_cl
  have hcohomCast :
      compactCInfDeRhamCast hdeg_eq (Submodule.Quotient.mk ⟨β₀, hβ₀_cl⟩) =
      compactCInfDeRhamClass (k := 2 * d - 2 * (p' + 1)) (compactCInfCastDeg hdeg_eq β₀')
        (by
          apply Subtype.ext; apply RealCInfForm.ext; intro e he w_pt
          change (realCInfExtDeriv _ U₀ _ (realCInfCastDeg hdeg_eq β₀'.val)).inChart e he w_pt = 0
          rw [realCInfExtDeriv_castDeg]
          change altDomCast _ ((compactCInfExtDeriv _ U₀ _ β₀').val.inChart e he w_pt) = 0
          rw [hβ₀'_cl]; exact map_zero _) :=
    compactCInfDeRhamCast_mkClass hdeg_eq β₀' hβ₀'_cl _
  rw [hcohomCast]
  have hRHS_eq : compactDeRhamTraceTop (d - (p' + 1))
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactCohom η hη (2 * (d - (p' + 1)))
          (Submodule.Quotient.mk ⟨β₀, hβ₀_cl⟩)) =
      compactManifoldIntegral (d - (p' + 1))
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
          (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) β_W)) := by
    rw [hZ_pull]; rfl
  rw [hRHS_eq]
  -- Prepare the `m` compactly supported chart forms `γ_i := (w_i · β_W)|_{U_{Φ_i}}`:
  obtain ⟨K_W, hKW_comp, hβW_supp⟩ := β_W.prop
  let wβ : Fin m → CompactCInfForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) :=
    fun i ↦ compactCInfMulReal (w i) (hw_cd i) β_W
  have hwβ_sum : ∑ i : Fin m, wβ i = β_W := by
    apply Subtype.ext; apply RealCInfForm.ext; intro eW heW x
    by_cases hx : x ∈ eW.target
    · have hsum_in : ∀ (s : Finset (Fin m))
          (f : Fin m → CompactCInfForm (Fin d → ℂ) W_m (2 * (d - (p' + 1)))),
          (∑ i ∈ s, f i).val.inChart eW heW x = ∑ i ∈ s, (f i).val.inChart eW heW x := fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s' _ ihs =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f a).val.inChart eW heW x + (∑ i ∈ s', f i).val.inChart eW heW x = _; rw [ihs]
      rw [hsum_in]
      have hterm : ∀ i : Fin m, (wβ i).val.inChart eW heW x =
          (w i (eW.symm x) : ℂ) • β_W.val.inChart eW heW x := fun i ↦
        compactCInfMulReal_inChart_of_mem (w i) (hw_cd i) β_W heW hx
      simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hw_sum (eW.symm x),
        Complex.ofReal_one, one_smul]
    · rw [(∑ i : Fin m, wβ i).val.zero_outside eW heW x hx, β_W.val.zero_outside eW heW x hx]
  let K_i : Fin m → Set W_m := fun i ↦ K_W ∩ tsupport (w i)
  have hKi_comp : ∀ i, IsCompact (K_i i) := fun i ↦ hKW_comp.inter_right (isClosed_tsupport (w i))
  have hKi_sub : ∀ i, K_i i ⊆ Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀) :=
    fun i ↦ Set.inter_subset_right.trans (hw_supp i)
  have hwβ_supp : ∀ i, ∀ y ∉ K_i i, ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ))
      (heW : eW ∈ atlas (Fin d → ℂ) W_m), y ∈ eW.source → (wβ i).val.inChart eW heW (eW y) = 0 :=
    fun i y hy eW heW hyeW ↦ by
      rw [compactCInfMulReal_inChart_of_mem (w i) (hw_cd i) β_W heW (eW.map_source hyeW),
        eW.left_inv hyeW]
      by_cases hyK : y ∈ K_W
      · have hnot : y ∉ tsupport (w i) := fun hm ↦ hy ⟨hyK, hm⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_smul]
      · rw [hβW_supp y hyK eW heW hyeW, smul_zero]
  let γ_i : ∀ i : Fin m, CompactCInfForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
      (2 * (d - (p' + 1))) := fun i ↦
    restrictCompactCInfForm (chartOpenInSmoothLocus (Φ_list i).2)
      (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) (wβ i)).val
      ((hKi_comp i).image continuous_subtypeVal)
      (by rintro _ ⟨y, hy, rfl⟩; exact hKi_sub i hy)
      (fun y hy eU heU hyeU ↦
        compactCInfExtendByZeroForm_vanish_of_notMem_image W_m (wβ i) (hwβ_supp i) heU
          (eU.map_source hyeU) (by rwa [eU.left_inv hyeU]))
  have hγi_ext : ∀ i : Fin m,
      compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
        (2 * (d - (p' + 1))) (γ_i i) =
      compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) (wβ i) := fun i ↦
    Subtype.ext (extendByZero_restrictCompactCInfForm _ _ _ _ _)
  have hRHS_sum :
      compactManifoldIntegral (d - (p' + 1))
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
          (compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1))) β_W)) =
      ∑ i : Fin m, compactManifoldIntegral (d - (p' + 1))
        (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
          (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
            (2 * (d - (p' + 1))) (γ_i i))) := by
    rw [← hwβ_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hγi_ext i]
  have hmain_int : ∀ (i : Fin m) (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε_cut),
      let hεr : ε < (Φ_list i).2.r₂ := (hεlt.trans_le hεcut_le).trans (hε₀_r₂ i)
      let main_i : RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)) :=
        extendByZeroToM
          (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀),
            (chartOpenInSmoothLocus (Φ_list i).2).isOpen.preimage continuous_subtypeVal⟩)
          (w i) (hw_cd i) (hw_supp i)
          (realCInfPullbackForm (opensToChartOpenMap (Φ_list i).2 W_m _ Set.Subset.rfl)
            (2 * (p' + 1)) (localChartThomForm (Φ_list i).2 hε0 hεr))
      compactManifoldIntegral d W_m
          (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
            (2 * (d - (p' + 1))) main_i β_W)) =
        compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
          (compactCInfCastDeg hcast (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2)
            (2 * (p' + 1)) (2 * (d - (p' + 1))) (localChartThomForm (Φ_list i).2 hε0 hεr)
            (γ_i i))) := fun i ε hε0 hεlt ↦ by
    intro hεr main_i
    rw [← compactManifoldIntegral_extendByZero W_m,
      ← compactManifoldIntegral_extendByZero (chartOpenInSmoothLocus (Φ_list i).2)]
    congr 1; apply Subtype.ext; apply RealCInfForm.ext; intro eU heU x
    by_cases hx : x ∈ eU.target
    · by_cases hxW : eU.symm x ∈ W_m
      · by_cases hxΦ : eU.symm x ∈ chartOpenInSmoothLocus (Φ_list i).2
        · let yW : W_m := ⟨eU.symm x, hxW⟩
          let yΦ : chartOpenInSmoothLocus (Φ_list i).2 := ⟨eU.symm x, hxΦ⟩
          let UΦi : Opens W_m := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀),
            (chartOpenInSmoothLocus (Φ_list i).2).isOpen.preimage continuous_subtypeVal⟩
          let yUΦ : UΦi := ⟨yW, hxΦ⟩
          rw [compactCInfExtendByZeroForm_inChart_of_mem W_m _ heU hx hxW,
            compactCInfExtendByZeroForm_inChart_of_mem (chartOpenInSmoothLocus (Φ_list i).2) _
              heU hx hxΦ]
          change ((compactCInfCastDeg hcast _).val.inChart (chartAt _ yW) (chart_mem_atlas _ yW)
            (chartAt _ yW yW)).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) (eU.symm x) ∘ eU.symm) x) =
            ((compactCInfCastDeg hcast _).val.inChart (chartAt _ yΦ) (chart_mem_atlas _ yΦ)
              (chartAt _ yΦ yΦ)).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) (eU.symm x) ∘ eU.symm) x)
          congr 1
          have hmain_pt : main_i.inChart (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) =
              (w i yW : ℂ) • (localChartThomForm (Φ_list i).2 hε0 hεr).inChart (chartAt _ yΦ)
                (chart_mem_atlas _ yΦ) (chartAt _ yΦ yΦ) := by
            dsimp only [main_i, extendByZeroToM]
            have hWt : chartAt (Fin d → ℂ) yW yW ∈ (chartAt (Fin d → ℂ) yW).target :=
              (chartAt _ yW).map_source (mem_chart_source _ yW)
            simp only [hWt, ↓reduceDIte, (chartAt _ yW).left_inv (mem_chart_source _ yW)]
            split_ifs with hmem
            · have hev_id : (chartAt (Fin d → ℂ) yW ∘ (chartAt (Fin d → ℂ) yW).symm)
                  =ᶠ[𝓝 (chartAt (Fin d → ℂ) yW yW)] _root_.id := by
                filter_upwards [(chartAt _ yW).open_target.mem_nhds hWt] with v hv
                exact (chartAt _ yW).right_inv hv
              have heq_m : opensToChartOpenMap (Φ_list i).2 W_m UΦi Set.Subset.rfl =
                  opensNestedToOuter (fun t : UΦi ↦ t.prop) := RealSmoothMap.ext fun _ ↦ rfl
              have hpt := realCInfPullbackForm_opensNestedToOuter_self (fun t : UΦi ↦ t.prop)
                (localChartThomForm (Φ_list i).2 hε0 hεr) yUΦ
              change (w i yW : ℂ) • ((realCInfPullbackForm _ _ _).inChart (chartAt _ yUΦ)
                (chart_mem_atlas _ yUΦ) (chartAt _ yUΦ yUΦ)).compContinuousLinearMap
                (fderiv ℝ (chartAt (Fin d → ℂ) yW ∘ (chartAt (Fin d → ℂ) yW).symm)
                  (chartAt (Fin d → ℂ) yW yW)) = _
              rw [heq_m, hpt, hev_id.fderiv_eq, fderiv_id]; ext _; rfl
            · rw [(chartAt _ yW).left_inv (mem_chart_source _ yW)] at hmem
              exact (hmem hxΦ).elim
          have hγ_pt : (γ_i i).val.inChart (chartAt _ yΦ) (chart_mem_atlas _ yΦ)
              (chartAt _ yΦ yΦ) =
              (w i yW : ℂ) • β_W.val.inChart (chartAt _ yW) (chart_mem_atlas _ yW)
                (chartAt _ yW yW) := by
            let eΦ := chartAt (Fin d → ℂ) yΦ
            let eU0 := chartAt (Fin d → ℂ) yΦ.val
            dsimp only [γ_i, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal _) _
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            change ((compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1)))
              (wβ i)).val.inChart eU0 (chart_mem_atlas _ yΦ.val)
              (eU0 yΦ.val)).compContinuousLinearMap _ = _
            rw [compactCInfExtendByZeroForm_inChart_of_mem W_m (wβ i) (chart_mem_atlas _ yΦ.val)
                (eU0.map_source (mem_chart_source _ yΦ.val))
                (by rw [eU0.left_inv (mem_chart_source _ yΦ.val)]; exact hxW)]
            dsimp only
            let yW' : W_m := ⟨eU0.symm (eU0 yΦ.val), by
              rw [eU0.left_inv (mem_chart_source _ yΦ.val)]; exact hxW⟩
            have hyW'_eq : yW' = yW := Subtype.ext (eU0.left_inv (mem_chart_source _ yΦ.val))
            let eW' := chartAt (Fin d → ℂ) yW'
            change (((wβ i).val.inChart eW' (chart_mem_atlas _ yW')
              (eW' yW')).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) yW'.val ∘ eU0.symm) (eU0 yΦ.val))
              ).compContinuousLinearMap
              (fderiv ℝ (eU0 ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) _).toFun ∘
                eΦ.symm) (eΦ yΦ)) = _
            rw [compactCInfMulReal_inChart_of_mem (w i) (hw_cd i) β_W (chart_mem_atlas _ yW')
              (eW'.map_source (mem_chart_source _ yW')), eW'.left_inv (mem_chart_source _ yW'),
              show w i yW' = w i yW by rw [hyW'_eq]]
            have hev1 : (eU0 ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ)
                (chartOpenInSmoothLocus (Φ_list i).2)).toFun ∘ eΦ.symm)
                =ᶠ[𝓝 (eΦ yΦ)] _root_.id := by
              filter_upwards [eΦ.open_target.mem_nhds (eΦ.map_source (mem_chart_source _ yΦ))]
                with v hv
              have hs : (eΦ.symm v).val = eU0.symm v := eU0.subtypeRestr_symm_apply ⟨yΦ⟩ hv
              change eU0 (eΦ.symm v).val = v; rw [hs, eU0.right_inv hv.1]
            have hev2 : (chartAt (Fin d → ℂ) yW'.val ∘ eU0.symm) =ᶠ[𝓝 (eU0 yΦ.val)] _root_.id := by
              filter_upwards [eU0.open_target.mem_nhds (eU0.map_source (mem_chart_source _ yΦ.val))]
                with v hv
              have heq_ch : chartAt (Fin d → ℂ) yW'.val = eU0 := by rw [hyW'_eq]
              rw [heq_ch]; exact eU0.right_inv hv
            have hptβ : β_W.val.inChart eW' (chart_mem_atlas _ yW') (eW' yW') =
                β_W.val.inChart (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW) := by
              dsimp only [eW']; rw [hyW'_eq]
            change (((w i yW : ℂ) • β_W.val.inChart eW' _ (eW' yW')).compContinuousLinearMap
              (fderiv ℝ (chartAt (Fin d → ℂ) yW'.val ∘ eU0.symm) (eU0 yΦ.val))
              ).compContinuousLinearMap
              (fderiv ℝ (eU0 ∘ (RealSmoothMap.opensSubtypeVal (E := Fin d → ℂ) _).toFun ∘
                eΦ.symm) (eΦ yΦ)) = _
            rw [hptβ, hev1.fderiv_eq, hev2.fderiv_eq, fderiv_id, fderiv_id]; ext _; rfl
          change altDomCast hcast (altWedge
              (main_i.inChart (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW))
              (β_W.val.inChart (chartAt _ yW) (chart_mem_atlas _ yW) (chartAt _ yW yW))) =
            altDomCast hcast (altWedge
              ((localChartThomForm (Φ_list i).2 hε0 hεr).inChart (chartAt _ yΦ)
                (chart_mem_atlas _ yΦ) (chartAt _ yΦ yΦ))
              ((γ_i i).val.inChart (chartAt _ yΦ) (chart_mem_atlas _ yΦ) (chartAt _ yΦ yΦ)))
          rw [hmain_pt, hγ_pt, altWedge_smul_left, altWedge_smul_right]
        · rw [compactCInfExtendByZeroForm_inChart_of_mem W_m _ heU hx hxW,
            compactCInfExtendByZeroForm_inChart_of_notMem (chartOpenInSmoothLocus (Φ_list i).2) _
              heU hxΦ]
          let yW : W_m := ⟨eU.symm x, hxW⟩
          let eW := chartAt (Fin d → ℂ) yW
          have hm0 : main_i.inChart eW (chart_mem_atlas _ yW) (eW yW) = 0 := by
            dsimp only [main_i, extendByZeroToM]
            simp only [eW.map_source (mem_chart_source _ yW), ↓reduceDIte,
              eW.left_inv (mem_chart_source _ yW)]
            split_ifs with hmem
            · rw [eW.left_inv (mem_chart_source _ yW)] at hmem
              exact (hxΦ hmem).elim
            · rfl
          change (altDomCast hcast (altWedge (main_i.inChart eW (chart_mem_atlas _ yW) (eW yW))
            (β_W.val.inChart eW (chart_mem_atlas _ yW) (eW yW)))).compContinuousLinearMap _ = 0
          rw [hm0, altWedge_zero_left_form, map_zero]; ext _; rfl
      · rw [compactCInfExtendByZeroForm_inChart_of_notMem W_m _ heU hxW]
        by_cases hxΦ : eU.symm x ∈ chartOpenInSmoothLocus (Φ_list i).2
        · rw [compactCInfExtendByZeroForm_inChart_of_mem (chartOpenInSmoothLocus (Φ_list i).2) _
            heU hx hxΦ]
          let yΦ : chartOpenInSmoothLocus (Φ_list i).2 := ⟨eU.symm x, hxΦ⟩
          let eΦ := chartAt (Fin d → ℂ) yΦ
          have hγ0 : (γ_i i).val.inChart eΦ (chart_mem_atlas _ yΦ) (eΦ yΦ) = 0 := by
            dsimp only [γ_i, restrictCompactCInfForm]
            rw [realCInfPullbackForm_inChart_of_mem (RealSmoothMap.opensSubtypeVal _) _
              (chart_mem_atlas _ yΦ) (chart_mem_atlas _ yΦ.val)
              (eΦ.map_source (mem_chart_source _ yΦ))
              (by rw [eΦ.left_inv (mem_chart_source _ yΦ)]; exact mem_chart_source _ yΦ.val),
              eΦ.left_inv (mem_chart_source _ yΦ)]
            change ((compactCInfExtendByZeroForm (Fin d → ℂ) W_m (2 * (d - (p' + 1)))
              (wβ i)).val.inChart (chartAt _ yΦ.val) (chart_mem_atlas _ yΦ.val)
              (chartAt _ yΦ.val yΦ.val)).compContinuousLinearMap _ = 0
            rw [compactCInfExtendByZeroForm_inChart_of_notMem W_m (wβ i) (chart_mem_atlas _ yΦ.val)
                (by rw [(chartAt _ yΦ.val).left_inv (mem_chart_source _ yΦ.val)]; exact hxW)]
            ext _; rfl
          change 0 = (altDomCast hcast (altWedge _ ((γ_i i).val.inChart eΦ
            (chart_mem_atlas _ yΦ) (eΦ yΦ)))).compContinuousLinearMap _
          rw [hγ0, altWedge_zero_right_form, map_zero]; ext _; rfl
        · rw [compactCInfExtendByZeroForm_inChart_of_notMem (chartOpenInSmoothLocus (Φ_list i).2) _
            heU hxΦ]
    · rw [(compactCInfExtendByZeroForm _ W_m _ _).val.zero_outside eU heU x hx,
        (compactCInfExtendByZeroForm _ (chartOpenInSmoothLocus (Φ_list i).2) _ _).val.zero_outside
          eU heU x hx]
  -- Now prove `LHS = RHS` by showing `‖LHS - RHS‖ ≤ δ` for every `δ > 0`:
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  rw [dist_eq_norm]
  let m_pos : ℝ := (2 * m + 1 : ℕ)
  have hm_pos : 0 < m_pos := by dsimp only [m_pos]; positivity
  let δ_i : ℝ := δ / m_pos
  have hδi_pos : 0 < δ_i := div_pos hδ hm_pos
  have hmain_lim : ∀ i : Fin m, ∃ ε_m > 0, ε_m < (Φ_list i).2.r₂ ∧
      ∀ (ε : ℝ) (hε0 : 0 < ε) (_hεlt : ε < ε_m) (hεr : ε < (Φ_list i).2.r₂),
        ‖compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
            (compactCInfCastDeg hcast
              (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2) (2 * (p' + 1))
                (2 * (d - (p' + 1))) (localChartThomForm (Φ_list i).2 hε0 hεr) (γ_i i))) -
          compactManifoldIntegral (d - (p' + 1))
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
            (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
              (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
                (2 * (d - (p' + 1))) (γ_i i)))‖ ≤ δ_i := fun i ↦
    localChartThomForm_wedge_tendsto hη (Φ_list i).2 (γ_i i) δ_i hδi_pos
  choose ε_m hεm_pos _ hεm_bd using hmain_lim
  let R_form : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀),
      RealCInfForm (Fin d → ℂ) W_m (2 * (p' + 1)) := fun ε hε0 hεlt ↦
    Θ ε hε0 hεlt - ∑ i : Fin m,
      extendByZeroToM
        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ_list i).2).isOpen.preimage continuous_subtypeVal⟩)
        (w i) (hw_cd i) (hw_supp i)
        (realCInfPullbackForm (opensToChartOpenMap (Φ_list i).2 W_m _ Set.Subset.rfl)
          (2 * (p' + 1)) (localChartThomForm (Φ_list i).2 hε0 (hεlt.trans (hε₀_r₂ i))))
  obtain ⟨C_R, hCR_pos, hCR_van⟩ :=
    gluedThomForms_rem_vanish e_proj Φ_list W_m hC_pos hε₀_r₂ w hw_cd hw_supp Θ hΘ_van hKW_comp
  have hR_form_bd : ∀ (eW : OpenPartialHomeomorph W_m (Fin d → ℂ))
      (heW : eW ∈ atlas (Fin d → ℂ) W_m)
      (K : Set (Fin d → ℂ)), IsCompact K → K ⊆ eW.target →
      ∃ C ≥ 0, ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε₀), ∀ x ∈ K,
        ‖(R_form ε hε0 hεlt).inChart eW heW x‖ ≤ C * ε ^ (1 - (2 * (p' + 1) : ℤ)) :=
    fun eW heW K hKc hKt ↦ by
      obtain ⟨C, hCnn, hCb⟩ := hR_bd eW heW K hKc hKt
      exact ⟨C, hCnn, fun ε hε0 hεlt ↦ hCb ε hε0 hεlt (fun i ↦ hεlt.trans (hε₀_r₂ i))⟩
  have hrem_lim : ∀ i : Fin m, ∃ ε_r > 0, ∃ hεr_le : ε_r ≤ ε₀,
      ∀ (ε : ℝ) (hε0 : 0 < ε) (hεlt : ε < ε_r),
        ‖compactManifoldIntegral d W_m
            (compactCInfCastDeg hcast
              (compactCInfWedgeRight d W_m (2 * (p' + 1)) (2 * (d - (p' + 1)))
                (R_form ε hε0 (hεlt.trans_le hεr_le)) (wβ i)))‖ ≤ δ_i := fun i ↦
    compactManifoldIntegral_remainder_tendsto_zero e_proj hp (Φ_list i).2 W_m hCR_pos hε₀_pos
      R_form (K_γ := K_i i) (fun ε hε0 hεlt y hy ↦ hCR_van ε hε0 hεlt y hy.1) hR_form_bd (wβ i)
      (hKi_comp i) (hKi_sub i) (hwβ_supp i) δ_i hδi_pos
  choose ε_r hεr_pos hεr_le hεr_bd using hrem_lim
  let ε_all : ℝ :=
    if hm0 : m = 0 then ε_cut
    else
      let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      min ε_cut (min (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ ε_m)
        (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ ε_r))
  have hεall_pos : 0 < ε_all := by
    dsimp only [ε_all]; split_ifs with hm0
    · exact hεcut_pos
    · exact lt_min hεcut_pos (lt_min ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hεm_pos i)
        ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hεr_pos i))
  have hεall_le_cut : ε_all ≤ ε_cut := by
    dsimp only [ε_all]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hεall_le_m : ∀ i : Fin m, ε_all ≤ ε_m i := fun i ↦ by
    dsimp only [ε_all]; split_ifs with hm0
    · have hlt : (i : ℕ) < m := i.isLt; omega
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (Finset.inf'_le ε_m (Finset.mem_univ i))
  have hεall_le_r : ∀ i : Fin m, ε_all ≤ ε_r i := fun i ↦ by
    dsimp only [ε_all]; split_ifs with hm0
    · have hlt : (i : ℕ) < m := i.isLt; omega
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (Finset.inf'_le ε_r (Finset.mem_univ i))
  let ε : ℝ := ε_all / 2
  have hε0 : 0 < ε := half_pos hεall_pos
  have hε_lt_all : ε < ε_all := half_lt_self hεall_pos
  have hε_lt_cut : ε < ε_cut := hε_lt_all.trans_le hεall_le_cut
  have hε_lt₀ : ε < ε₀ := hε_lt_cut.trans_le hεcut_le
  have hΘ_split : Θ ε hε0 hε_lt₀ =
      (∑ i : Fin m, extendByZeroToM
        (U := ⟨Subtype.val ⁻¹' (chartOpenInSmoothLocus (Φ_list i).2 : Set U₀),
          (chartOpenInSmoothLocus (Φ_list i).2).isOpen.preimage continuous_subtypeVal⟩)
        (w i) (hw_cd i) (hw_supp i)
        (realCInfPullbackForm (opensToChartOpenMap (Φ_list i).2 W_m _ Set.Subset.rfl)
          (2 * (p' + 1)) (localChartThomForm (Φ_list i).2 hε0 (hε_lt₀.trans (hε₀_r₂ i))))) +
      R_form ε hε0 hε_lt₀ := by
    dsimp only [R_form]; abel
  have hLHS_split : compactManifoldIntegral d W_m
        (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
          (2 * (d - (p' + 1))) (Θ ε hε0 hε_lt₀) β_W)) =
      (∑ i : Fin m, compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
        (compactCInfCastDeg hcast (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2)
          (2 * (p' + 1)) (2 * (d - (p' + 1)))
          (localChartThomForm (Φ_list i).2 hε0 (hε_lt₀.trans (hε₀_r₂ i))) (γ_i i)))) +
      (∑ i : Fin m, compactManifoldIntegral d W_m
        (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
          (2 * (d - (p' + 1))) (R_form ε hε0 hε_lt₀) (wβ i)))) := by
    conv_lhs => rw [hΘ_split]
    rw [map_add, LinearMap.add_apply, compactCInfCastDeg_add, map_add]
    congr 1
    · rw [map_sum, LinearMap.sum_apply, compactCInfCastDeg_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hmain_int i ε hε0 hε_lt_cut
    · conv_lhs => rw [← hwβ_sum]
      rw [map_sum, compactCInfCastDeg_sum, map_sum]
  rw [hLHS_eq ε hε0 hε_lt_cut, hLHS_split, hRHS_sum]
  have hdiff_eq :
      ((∑ i : Fin m, compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
          (compactCInfCastDeg hcast (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2)
            (2 * (p' + 1)) (2 * (d - (p' + 1)))
            (localChartThomForm (Φ_list i).2 hε0 (hε_lt₀.trans (hε₀_r₂ i))) (γ_i i)))) +
        (∑ i : Fin m, compactManifoldIntegral d W_m
          (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
            (2 * (d - (p' + 1))) (R_form ε hε0 hε_lt₀) (wβ i))))) -
      (∑ i : Fin m, compactManifoldIntegral (d - (p' + 1))
          (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
            (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
              (2 * (d - (p' + 1))) (γ_i i)))) =
      (∑ i : Fin m, (compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
          (compactCInfCastDeg hcast (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2)
            (2 * (p' + 1)) (2 * (d - (p' + 1)))
            (localChartThomForm (Φ_list i).2 hε0 (hε_lt₀.trans (hε₀_r₂ i))) (γ_i i))) -
        compactManifoldIntegral (d - (p' + 1))
          (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
          (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
            (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
              (2 * (d - (p' + 1))) (γ_i i))))) +
      (∑ i : Fin m, compactManifoldIntegral d W_m
        (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
          (2 * (d - (p' + 1))) (R_form ε hε0 hε_lt₀) (wβ i)))) := by
    rw [Finset.sum_sub_distrib]; abel
  rw [hdiff_eq]
  calc ‖(∑ i : Fin m, _) + (∑ i : Fin m, _)‖
      ≤ ‖∑ i : Fin m, _‖ + ‖∑ i : Fin m, _‖ := norm_add_le _ _
    _ ≤ (∑ i : Fin m, ‖compactManifoldIntegral d (chartOpenInSmoothLocus (Φ_list i).2)
          (compactCInfCastDeg hcast (compactCInfWedgeRight d (chartOpenInSmoothLocus (Φ_list i).2)
            (2 * (p' + 1)) (2 * (d - (p' + 1)))
            (localChartThomForm (Φ_list i).2 hε0 (hε_lt₀.trans (hε₀_r₂ i))) (γ_i i))) -
          compactManifoldIntegral (d - (p' + 1))
            (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
            (subvarietySmoothPullbackCompactForm η hη (2 * (d - (p' + 1)))
              (compactCInfExtendByZeroForm (Fin d → ℂ) (chartOpenInSmoothLocus (Φ_list i).2)
                (2 * (d - (p' + 1))) (γ_i i)))‖) +
        (∑ i : Fin m, ‖compactManifoldIntegral d W_m
          (compactCInfCastDeg hcast (compactCInfWedgeRight d W_m (2 * (p' + 1))
            (2 * (d - (p' + 1))) (R_form ε hε0 hε_lt₀) (wβ i)))‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _i : Fin m, δ_i) + (∑ _i : Fin m, δ_i) :=
        add_le_add
          (Finset.sum_le_sum fun i _ ↦
            hεm_bd i ε hε0 (hε_lt_all.trans_le (hεall_le_m i)) (hε_lt₀.trans (hε₀_r₂ i)))
          (Finset.sum_le_sum fun i _ ↦
            hεr_bd i ε hε0 (hε_lt_all.trans_le (hεall_le_r i)))
    _ = (2 * (m : ℝ)) * (δ / m_pos) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ_i]; ring
    _ = δ * ((2 * (m : ℝ)) / m_pos) := by ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hm_pos).mpr (by dsimp only [m_pos]; push_cast; linarith)) hδ.le
    _ = δ := mul_one δ

/-- **Exact Compact-Support Pairing Identity (`irreducibleCycleClass_pairing_compactSupport`)**:
for every irreducible closed subvariety `Z = closure {η}` of codimension `p` in a smooth complex
projective variety `X / Spec ℂ` of dimension `d`, and every compactly supported cohomology class
`β ∈ H^{2(d - p)}_{c,dR}(U₀, ℂ)` on `U₀ = X(ℂ) \ Z_sing(ℂ)`,
`⟨cl_p([Z]), [ext₀ β]⟩_X = ∫_{Z_reg} ι_{Z_reg}^* β`! -/
theorem irreducibleCycleClass_pairing_compactSupport {X : Scheme.{u}} {d p : ℕ}
    {toSpecC : X ⟶ SpecComplex.{u}} [SmoothOfRelativeDimension d toSpecC]
    [IsProjectiveOverSpecC toSpecC] (η : X) (hη : Order.coheight η = (p : ℕ∞))
    (β : letI := smoothProjectiveChartedSpace d toSpecC
      letI := smoothProjectiveIsManifold d toSpecC
      letI := isManifold_real_infty d (ComplexPoints toSpecC)
      CompactCInfDeRhamCohomology (Fin d → ℂ)
        (subvarietySmoothAmbientOpen (d := d) toSpecC η) (2 * (d - p))) :
    letI := smoothProjectiveChartedSpace d toSpecC
    letI := smoothProjectiveIsManifold d toSpecC
    letI := isManifold_real_infty d (ComplexPoints toSpecC)
    letI := subvarietySmoothChartedSpace d p toSpecC η hη
    letI := subvarietySmoothIsManifold d p toSpecC η hη
    letI := isManifold_real_infty (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
    let M := ComplexPoints toSpecC
    let U₀ := subvarietySmoothAmbientOpen (d := d) toSpecC η
    have hp : p ≤ d :=
      (subvariety_smoothLocus_relativeDimension (d := d) (toSpecC := toSpecC) η hη).1
    deRhamPoincarePairing d M (by omega : 2 * p ≤ 2 * d)
        ((smoothProjective_deRhamIso (d := d) (toSpecC := toSpecC) (2 * p)).symm
          (complexificationMap _ (irreducibleCycleClass (d := d) (p := p)
            (toSpecC := toSpecC) η hη)))
        ((cinfDeRhamEquivReal d M (2 * d - 2 * p)).symm
          (compactCInfDeRhamEquivOfCompact (Fin d → ℂ) M (2 * d - 2 * p)
            (compactCInfExtendByZero (Fin d → ℂ) U₀ (2 * d - 2 * p)
              (compactCInfDeRhamCast (by omega : 2 * (d - p) = 2 * d - 2 * p) β)))) =
      compactDeRhamTraceTop (d - p) (subvarietySmoothComplexPoints (toSpecC := toSpecC) η)
        (subvarietySmoothPullbackCompactCohom η hη (2 * (d - p)) β) := by
  cases p with
  | zero =>
    simpa [compactCInfDeRhamCast] using
      irreducibleCycleClass_pairing_compactSupport_zero (d := d) (toSpecC := toSpecC) η hη β
  | succ p' =>
    exact irreducibleCycleClass_pairing_compactSupport_succ (d := d) (p' := p')
      (toSpecC := toSpecC) η hη β

end InductiveThomGluingAndCompactPairing

end HodgeConjecture.Cohomology
